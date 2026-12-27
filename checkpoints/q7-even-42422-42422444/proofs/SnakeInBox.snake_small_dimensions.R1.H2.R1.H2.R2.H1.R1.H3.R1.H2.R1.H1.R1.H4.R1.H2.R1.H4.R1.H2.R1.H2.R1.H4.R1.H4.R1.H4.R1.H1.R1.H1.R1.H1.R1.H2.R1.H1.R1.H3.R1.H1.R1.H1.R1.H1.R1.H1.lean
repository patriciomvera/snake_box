import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16376 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 747687700647411720) (lf 548869) (lf 548869)) (lf 9445602264933595545776) (lf 135805189808295) (lf 9150485866255372320796)) (node (node (lf 117108525670533) (lf 13960151120) (lf 117108525670533) (lf 117108525670533)) (lf 6107537483) (lf 2056371) (lf 1671244)) (node (lf 94569074278532) (lf 14698586323) (lf 17249067201) (lf 139652204838996)) (node (lf 12886352016) (lf 14832803997) (lf 3318163) (lf 1130512369261789222))) (node (node (node (lf 11074183301) (lf 127555697704968) (lf 11074183301) (lf 11074183301)) (lf 1613893) (lf 128108608659657) (lf 126454307012636)) (node (node (lf 10404368998033204142098) (lf 8560081975002093977638) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 114912724082829) (lf 8523800631) (lf 126458870415456)) (node (lf 7046832167) (lf 1728663) (lf 3244303) (lf 1130500272888872972)) (node (lf 105015642841239) (lf 14967070879) (lf 3539307) (lf 1130507971886301232))) (node (node (node (lf 918820095555379332) (lf 84671790792716) (lf 918820095555379332) (lf 918820095555379332)) (lf 7822338331541218279556) (lf 892973) (lf 123156845821996)) (node (node (lf 990878240020267148) (lf 8560226107782356140102) (lf 990878240020267148) (lf 990878240020267148)) (lf 5302214727) (lf 206716307144808) (lf 112162400469046)) (node (lf 59926672416781) (lf 16711950549) (lf 3391789) (lf 1130496975293464602)) (node (lf 4228276251) (lf 15504007331) (lf 3416479) (lf 1130517868430622782))) (node (node (node (lf 14027202705) (lf 114359276273686) (lf 14027202705) (lf 14027202705)) (lf 44535120453641) (lf 974947) (lf 119859653066816)) (node (lf 2617548835) (lf 1712209) (lf 1941725) (lf 9371954905720602493000)) (node (lf 8707709976289488437388) (lf 6241869901) (lf 3162439) (lf 16846274670)) (node (lf 140200686117047) (lf 65428391780423) (lf 112160655638556) (lf 101165002031112)))) (node (node (node (node (lf 1335429) (lf 792724797103849480) (lf 1335429) (lf 1335429)) (lf 1153027620096901296) (lf 9076843046387410583718) (lf 8265060165114212745244)) (node (node (lf 116558702747780) (lf 127556503011396) (lf 116558702747780) (lf 116558702747780)) (lf 981897982156300482) (lf 9224480056518695862450) (lf 123159530176596)) (node (lf 125355869642884) (lf 1728707) (lf 3195139) (lf 139652607492186)) (node (lf 100067571941522) (lf 69825498701915) (lf 3514795) (lf 1130534359494672422))) (node (node (node (lf 1155085) (lf 936856480001851400) (lf 1155085) (lf 1155085)) (lf 125907571876035) (lf 136355080077512) (lf 112161729380396)) (node (node (lf 86871888846994) (lf 8560081977201117233194) (lf 86871888846994) (lf 86871888846994)) (lf 114912724033677) (lf 2040055) (lf 126459138850916)) (node (lf 7046733833) (lf 2023623) (lf 3227927) (lf 1130534357749841932)) (node (lf 7010591510958326464662) (lf 1843297) (lf 3252619) (lf 1130517867491098672))) (node (node (node (lf 1216014783430770704) (lf 8560081960708442816524) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1630279) (lf 15906676909) (lf 109963377180726)) (node (lf 1302559) (lf 7449731143) (lf 2089211) (lf 123157516910646)) (node (lf 97318390292621) (lf 52232909840411) (lf 3440955) (lf 1130534358689366042)) (node (lf 172627486654490) (lf 130307497681093) (lf 3539325) (lf 1130534361507938372))) (node (node (node (lf 10403094675) (lf 111061009776666) (lf 10403094675) (lf 10403094675)) (lf 57729259970569) (lf 811059) (lf 136352327729216)) (node (lf 12013838499) (lf 12396644407632502292496) (lf 2089087) (lf 9371900864724097204300)) (node (lf 7449485359) (lf 6510321693) (lf 3195211) (lf 138001058660388)) (node (lf 139650863194294) (lf 128108608643271) (lf 125354795368476) (lf 891797393312530440)))) (node (node (node (node (lf 1597603) (lf 101166881308680) (lf 1597603) (lf 1597603)) (lf 5033746499) (lf 66527500755017) (lf 8043735265026314502172)) (node (node (lf 12282224791) (lf 6494001601647080685604) (lf 12282224791) (lf 12282224791)) (lf 119860593516738) (lf 2040053) (lf 136353669906516)) (node (lf 12215181474) (lf 12544308438262509879364) (lf 3547567) (lf 2056200)) (node (lf 105015777091763) (lf 123710025195727) (lf 3424613) (lf 1130511270018580522))) (node (node (node (lf 9887797121271134814221) (lf 999907975236206600) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 125907840344261) (lf 1630363545496207434) (lf 100067101294636)) (node (node (lf 119857371898002) (lf 1044939579503476798) (lf 119857371898002) (lf 119857371898002)) (lf 8707854109071898132620) (lf 17114783927) (lf 1884262)) (node (lf 1409195) (lf 1108007568218308758) (lf 3375389) (lf 1130496975025029142)) (node (lf 9076653869361651826838) (lf 1153045214564942032) (lf 3449251) (lf 138001461477438))) (node (node (node (lf 13825720464) (lf 104463537258516) (lf 13825720464) (lf 13825720464)) (lf 1468229558850871362) (lf 8523735143) (lf 123157516910646)) (node (lf 6375596055) (lf 14966989007) (lf 2105595) (lf 9371981917422762115126)) (node (lf 130304007577741) (lf 9224371956933029675210) (lf 3277119) (lf 16845766704)) (node (lf 12684992669) (lf 130307497435301) (lf 3441023) (lf 1130534361642156102))) (node (node (node (lf 12013723795) (lf 127554355527716) (lf 12013723795) (lf 12013723795)) (lf 128106595147973) (lf 2007251) (lf 123158724870216)) (node (lf 15235080355) (lf 1008921229322191048) (lf 1720444884563509310) (lf 123158993305676)) (node (lf 4228243495) (lf 15101305051) (lf 3375445) (lf 1130517866685792292)) (node (lf 21475369022) (lf 135805324288199) (lf 139648446742556) (lf 11140382728)))) (node (node (node (node (lf 4630683653) (lf 108863999754248) (lf 4630683653) (lf 4630683653)) (lf 13624729795) (lf 8121032805) (lf 119857237147676)) (node (node (lf 1269787) (lf 828759099465662500) (lf 1269787) (lf 1269787)) (lf 59928551710733) (lf 8523817079) (lf 1785946)) (node (lf 3288653861) (lf 14295802005) (lf 3244301) (lf 16845471756)) (node (lf 105015777091735) (lf 140202833862863) (lf 3359083) (lf 1130525563669954602))) (node (node (node (lf 95118293049477) (lf 999913472794427400) (lf 95118293049477) (lf 95118293049477)) (lf 117111747289221) (lf 1630363544824922154) (lf 8412634126500250615852)) (node (node (lf 1279072873654468620) (lf 7674737355146901635140) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 5436465227) (lf 2039929) (lf 8043645207327418089526)) (node (lf 26941055131685) (lf 1843401) (lf 3522845) (lf 1130517865746268182)) (node (lf 136352328261814) (lf 15504023779) (lf 3187075) (lf 138003608961118))) (node (node (node (lf 5435957257) (lf 8560027921910960783380) (lf 5435957257) (lf 5435957257)) (lf 44535120453701) (lf 16040902862) (lf 139650191573046)) (node (lf 14966579355) (lf 16040714443) (lf 2105581) (lf 9371927879724791709760)) (node (lf 8707709976289488486564) (lf 9224371956382669815962) (lf 3408193) (lf 16845946950)) (node (lf 8523358271) (lf 9003074083391570215076) (lf 8043555121041219354652) (lf 1130525566220091472))) (node (node (node (lf 1220629) (lf 127555160834096) (lf 1220629) (lf 1220629)) (lf 15638077641) (lf 2023635) (lf 116561923440716)) (node (lf 1351717) (lf 1008921229322158224) (lf 9445881521099733975230) (lf 119860995244116)) (node (lf 4362477613) (lf 15101305045) (lf 3490133) (lf 1130500274633703462)) (node (lf 141300197744817) (lf 131407143526567) (lf 7822284264148849655836) (lf 13153894408))))) (node (node (node (node (node (lf 548883) (lf 792723697592205320) (lf 548883) (lf 548883)) (lf 1153027620231151800) (lf 9076870068535266394310) (lf 9371846795140289593372)) (node (node (lf 85771907383428) (lf 15570763880) (lf 85771907383428) (lf 85771907383428)) (lf 12175256455500821782594) (lf 1859795) (lf 136353133035596)) (node (lf 125355869642914) (lf 14295916739) (lf 17249018049) (lf 123159932829786)) (node (lf 450611) (lf 14832738461) (lf 3408225) (lf 1130514568285077542))) (node (node (node (lf 13221666949) (lf 130854232637448) (lf 13221666949) (lf 13221666949)) (lf 55530505183301) (lf 136355080093924) (lf 9371981903129110954012)) (node (node (lf 120407194837147) (lf 1044936279760633894) (lf 120407194837147) (lf 120407194837147)) (lf 112713566560397) (lf 7986798647) (lf 1835104)) (node (lf 7046750217) (lf 1827015) (lf 3260687) (lf 1130507969470382092)) (node (lf 100617327796375) (lf 17114587343) (lf 3285391) (lf 1130511270421233712))) (node (node (node (lf 918828891648401540) (lf 12349177868) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412634141899923931268) (lf 7315693645) (lf 126455380754476)) (node (node (lf 990895282651873428) (lf 8560289158177139441734) (lf 990895282651873428) (lf 990895282651873428)) (lf 6375989323) (lf 141303956300009) (lf 116560447045686)) (node (lf 11068532859376786292772) (lf 136354475966664) (lf 3522871) (lf 1130511268944838682)) (node (lf 4228210715) (lf 1035953273856082082) (lf 3441021) (lf 1130525565012131902))) (node (node (node (lf 1204243) (lf 127553416003606) (lf 1204243) (lf 1204243)) (lf 57729259986953) (lf 974931) (lf 123158187999296)) (node (lf 2886000675) (lf 53331750395977) (lf 1941693) (lf 8043735291414593568844)) (node (lf 3288719403) (lf 6241869853) (lf 3211591) (lf 1130494776941264932)) (node (lf 140200686117023) (lf 61029808136231) (lf 116558702215196) (lf 1044916484389896200)))) (node (node (node (node (lf 1597573) (lf 101166210138120) (lf 1597573) (lf 1597573)) (lf 1597507) (lf 9076870068535266164902) (lf 8412634117704157593628)) (node (node (lf 1237015) (lf 127556637229126) (lf 1237015) (lf 1237015)) (lf 113263389532354) (lf 991349) (lf 125358553464916)) (node (lf 6912663591) (lf 1728659) (lf 3252619) (lf 9371981940512506298464)) (node (lf 1499191) (lf 53332690034719) (lf 3539297) (lf 1130500274902138922))) (node (node (node (lf 9887652997286160605188) (lf 1044942872669356040) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 117111747289283) (lf 7449976875) (lf 116559775957036)) (node (node (lf 981871590655615122) (lf 1044936280431722544) (lf 981871590655615122) (lf 981871590655615122)) (lf 8707854109071898132676) (lf 16712130743) (lf 1867876)) (node (lf 7046832137) (lf 1630359) (lf 3424537) (lf 9933070356)) (node (lf 9076653869361651925158) (lf 193520556818524) (lf 3375481) (lf 1130525564072607792))) (node (node (node (lf 1302673) (lf 90169885884436) (lf 1302673) (lf 1302673)) (lf 1468216364308684866) (lf 15906480301) (lf 112162400469046)) (node (lf 2080595991) (lf 7449862223) (lf 2056411) (lf 9371954895824997842998)) (node (lf 103915728511141) (lf 12765561280206010400794) (lf 3473723) (lf 16845668388)) (node (lf 172626681348122) (lf 125909316706469) (lf 3359103) (lf 1130514570432561222))) (node (node (node (lf 12013707411) (lf 114359544709146) (lf 12013707411) (lf 12013707411)) (lf 57729796874249) (lf 13651122103079349665842) (lf 139650862661696)) (node (lf 15235063971) (lf 12396644407632502259728) (lf 69826438225983) (lf 8265123241897275113548)) (node (lf 3154468903) (lf 6241820749) (lf 3244363) (lf 1130507971080994852)) (node (lf 139650863194270) (lf 128108608643239) (lf 126454307012636) (lf 936833390257324040)))) (node (node (node (node (lf 106663500726404) (lf 1044931877552914440) (lf 106663500726404) (lf 106663500726404)) (lf 13624713411) (lf 8121032807) (lf 8265096193911231774748)) (node (node (lf 100066162565266) (lf 828753601907441700) (lf 100066162565266) (lf 100066162565266)) (lf 1679437) (lf 2007269) (lf 139652204838996)) (node (lf 15436406946) (lf 12544308438262509879316) (lf 3383707) (lf 16845832200)) (node (lf 101717107957927) (lf 140202833862875) (lf 3457381) (lf 1130512369530224682))) (node (node (node (lf 95118293082253) (lf 1044943972181000200) (lf 95118293082253) (lf 95118293082253)) (lf 125908377215173) (lf 1630363545496207402) (lf 105564659515436)) (node (node (lf 1286173) (lf 891820490707484740) (lf 1286173) (lf 1286173)) (lf 8707854107422429315212) (lf 2023655) (lf 2031736)) (node (lf 11544125602) (lf 1843413) (lf 3391773) (lf 1130507970141470742)) (node (lf 9076653868811560468630) (lf 1859683) (lf 3473785) (lf 138001998348358))) (node (node (node (lf 1187857) (lf 107762072190996) (lf 1187857) (lf 1187857)) (lf 15503794375) (lf 7449927759) (lf 125356540198966)) (node (lf 6375858207) (lf 16040730831) (lf 2056429) (lf 8265096213702441074752)) (node (lf 103915460010125) (lf 9224371956933029675162) (lf 3309887) (lf 2056376)) (node (lf 105565801250972) (lf 9003074085041039229124) (lf 3539327) (lf 1130517869235929162))) (node (node (node (lf 12013756563) (lf 96768163708966) (lf 12013756563) (lf 12013756563)) (lf 128107132035271) (lf 2007219) (lf 125357748158536)) (node (lf 12013887651) (lf 8265082710607389065360) (lf 140203773386943) (lf 9371954907919625748556)) (node (lf 7449468967) (lf 14832853205) (lf 3391829) (lf 1130525563267301412)) (node (lf 21475369008) (lf 135805324288167) (lf 100066027552796) (lf 11811553288)))) (node (node (node (node (lf 10000375941) (lf 111063023042568) (lf 10000375941) (lf 10000375941)) (lf 15235342531) (lf 7047258185) (lf 8412724189696705167388)) (node (node (lf 50029725442067) (lf 8560081973902582349860) (lf 50029725442067) (lf 50029725442067)) (lf 114912724082885) (lf 8121147495) (lf 136354072559706)) (node (lf 2617548809) (lf 9003002017000365523092) (lf 3326221) (lf 1130493675819008012)) (node (lf 135802505339063) (lf 140202833862815) (lf 3391851) (lf 1130531061228175402))) (node (node (node (lf 112711552835717) (lf 1044949469739221000) (lf 112711552835717) (lf 112711552835717)) (lf 125907840311429) (lf 1941613) (lf 112161729380396)) (node (node (lf 1279072873654419468) (lf 8560181070686570725444) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 5436465223) (lf 1693419988264583272) (lf 8412580088802280210486)) (node (lf 26941055131661) (lf 2040033) (lf 3227943) (lf 1130525562327777302)) (node (lf 136352328261814) (lf 15369789635) (lf 3219847) (lf 1130511271360757822))) (node (node (node (lf 5436219409) (lf 8560081965106489327636) (lf 5436219409) (lf 5436219409)) (lf 57729259987013) (lf 17047609550) (lf 109964048269376)) (node (lf 12819095703) (lf 14966972615) (lf 2105565) (lf 9371954901322555981888)) (node (lf 8707655931444491223180) (lf 1810525) (lf 3440961) (lf 16845979722)) (node (lf 8523341879) (lf 9003074085041038983332) (lf 100066027552796) (lf 1130534362313244752))) (node (node (node (lf 1946329093) (lf 12752191550) (lf 1946329093) (lf 1946329093)) (lf 1044949476249747652) (lf 2023603) (lf 119860458373196)) (node (lf 6778363941) (lf 1008921229187940496) (lf 9408965512754617893054) (lf 123159530176596)) (node (lf 106114751766673) (lf 15101305037) (lf 3539285) (lf 138001058676774)) (node (lf 106115557171377) (lf 127008828350631) (lf 8265006121918684200988) (lf 13288128520))))) (node (node (node (node (node (lf 1161964990027153412) (lf 101166075904008) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1153027620231151792) (lf 9076870068535266394278) (lf 7822338307344378200092)) (node (node (lf 116558702747794) (lf 127556100358206) (lf 116558702747794) (lf 116558702747794)) (lf 120410416455883) (lf 1859763) (lf 139651667968076)) (node (lf 125355399856260) (lf 14295916691) (lf 17248821441) (lf 126458467762266)) (node (lf 12282388643) (lf 1826911) (lf 3440993) (lf 1130517866820010022))) (node (node (node (lf 13221798021) (lf 1044939574134423560) (lf 13221798021) (lf 13221798021)) (lf 55531042054213) (lf 128108541542600) (lf 139648446742556)) (node (node (lf 120407060603027) (lf 8560181054193896308774) (lf 120407060603027) (lf 120407060603027)) (lf 121510062301381) (lf 17114800375) (lf 136354475212896)) (node (lf 3288637449) (lf 2023647) (lf 3293455) (lf 1130512367516958732)) (node (lf 105015642742935) (lf 17114587295) (lf 3482023) (lf 1130512369932877872))) (node (node (node (lf 918828892453732493) (lf 8560027917512914272268) (lf 918828892453732493) (lf 918828892453732493)) (lf 8412670170696942895236) (lf 7315693613) (lf 139649520484396)) (node (lf 990895282651873420) (lf 7449731147) (lf 16712016057) (lf 119858981978166)) (node (lf 11068532857727317475340) (lf 1794139) (lf 3359035) (lf 1130512368456482842)) (node (lf 172627486720042) (lf 107598678076773038304280644) (lf 3473789) (lf 1130531062570352702))) (node (node (node (lf 1812127763) (lf 1044936278686892054) (lf 1812127763) (lf 1812127763)) (lf 57729796874309) (lf 974899) (lf 125357211287616)) (node (lf 11208532131) (lf 101553310987325458780586000) (lf 1810621) (lf 8265096220299510841420)) (node (lf 3288719399) (lf 6510321749) (lf 3227975) (lf 1130496975964553252)) (node (lf 140200551833759) (lf 108203214782563847118798886) (lf 119857237147676) (lf 101165136265224)))) (node (node (node (node (lf 1335443) (lf 1044926379994693640) (lf 1335443) (lf 1335443)) (lf 4765294659) (lf 9076870067985174806694) (lf 112160655638556)) (node (node (lf 1252030385236402194) (lf 127557308317776) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 119860593524939) (lf 958565) (lf 126458065109076)) (node (lf 10847144912193109418018) (lf 14698569923) (lf 3350935) (lf 139653010145376)) (node (lf 34638307581975) (lf 12913288357382577569822) (lf 3375461) (lf 138001058709546))) (node (node (node (lf 9887797112474236461060) (lf 909835981346619400) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125907840311491) (lf 7315480619) (lf 123156845821996)) (node (node (lf 119857371906203) (lf 7674737344151785357360) (lf 119857371906203) (lf 119857371906203)) (lf 8117504253868195217548) (lf 17114783975) (lf 136354743648356)) (node (lf 1400875) (lf 2023575) (lf 3522841) (lf 16845537300)) (node (lf 9076653869361651925142) (lf 193520556802128) (lf 3408249) (lf 1130534360165761072))) (node (node (node (lf 1695889) (lf 96766955749396) (lf 1695889) (lf 1695889)) (lf 12027736546106405347394) (lf 130307430383788) (lf 116560447045686)) (node (lf 4228112411) (lf 14027448523) (lf 893021) (lf 9371972910223507357750)) (node (lf 97318390243469) (lf 122610245001371) (lf 3522875) (lf 16845684774)) (node (lf 12953559213) (lf 130307766132933) (lf 3383707) (lf 1130517868967493702))) (node (node (node (lf 14161191059) (lf 8560181047596826542106) (lf 14161191059) (lf 14161191059)) (lf 114912455614661) (lf 2023669) (lf 112163608428616)) (node (lf 11476983971) (lf 123709085573321) (lf 1720444884563640414) (lf 119860458373196)) (node (lf 4228243499) (lf 6241820701) (lf 3178833) (lf 1130512369127571492)) (node (lf 139650796011678) (lf 135805726957799) (lf 1277980) (lf 1044919782924828680)))) (node (node (node (node (lf 872488965) (lf 104465953177608) (lf 872488965) (lf 872488965)) (lf 14161584323) (lf 7047274569) (lf 116558702215196)) (node (node (lf 1543675913) (lf 8560036937906308562980) (lf 1543675913) (lf 1543675913)) (lf 59928820162635) (lf 2007253) (lf 123159932829786)) (node (lf 126456052375714) (lf 12544308438262509764628) (lf 3178765) (lf 138002265882632)) (node (lf 101717107957911) (lf 17114603743) (lf 3506533) (lf 1130514568553513002))) (node (node (node (lf 112710479126669) (lf 936859778536783880) (lf 112710479126669) (lf 112710479126669)) (lf 125907571875973) (lf 1630363545496010794) (lf 7822338316140471222316)) (node (node (lf 15944730714125) (lf 936856486981271620) (lf 15944730714125) (lf 15944730714125)) (lf 8707854109071898083468) (lf 16577781943) (lf 2080894)) (node (lf 1400994) (lf 1745097) (lf 3440925) (lf 1130512368188047382)) (node (lf 136902151184567) (lf 827491) (lf 3506553) (lf 138002266783818))) (node (node (node (lf 1140957193) (lf 114359142055956) (lf 1140957193) (lf 1140957193)) (lf 15503777987) (lf 140203773452495) (lf 1490998)) (node (lf 10671579287) (lf 13893198023) (lf 2056413) (lf 116561118134336)) (node (lf 130303739076749) (lf 9224371956933029609626) (lf 3350935) (lf 12751642686)) (node (lf 1564735) (lf 9003074085041039229092) (lf 94568469331996) (lf 1130525565817438282))) (node (node (node (lf 14161240211) (lf 12349390886) (lf 14161240211) (lf 14161240211)) (lf 15638012103) (lf 2056439) (lf 1638472)) (node (lf 15235113123) (lf 941365585509941392) (lf 9445881521099734106334) (lf 125358016593996)) (node (lf 7449600047) (lf 14832853197) (lf 3424597) (lf 1130534359360454692)) (node (lf 106115691421873) (lf 128108608413863) (lf 7379562406379015110684) (lf 1507336)))) (node (node (node (node (lf 11074117765) (lf 114361557975048) (lf 11074117765) (lf 11074117765)) (lf 15235375299) (lf 8121032777) (lf 9371954881531346681884)) (node (node (lf 6107144219) (lf 1044936279626416164) (lf 6107144219) (lf 6107144219)) (lf 121510062301387) (lf 8121147447) (lf 139652607492186)) (node (lf 7046750245) (lf 1827027) (lf 3162383) (lf 1130494775330652172)) (node (lf 101717107859607) (lf 14967070927) (lf 3441003) (lf 1130534359763107882))) (node (node (node (lf 112711552966797) (lf 1044957166320730120) (lf 112711552966797) (lf 112711552966797)) (lf 125908377182341) (lf 893029) (lf 8486484153190006341676)) (node (node (lf 86322065875085) (lf 8560226106682844512324) (lf 86322065875085) (lf 86322065875085)) (lf 6376005711) (lf 1693419988264583272) (lf 105565330604086)) (node (lf 24741897609229) (lf 2040009) (lf 3260711) (lf 1130534358420930582)) (node (lf 16644513974) (lf 15369789603) (lf 3375485) (lf 1130512370872401982))) (node (node (node (lf 11879456909) (lf 12349259798) (lf 11879456909) (lf 11879456909)) (lf 40136939708425) (lf 139654017630414) (lf 112163071557696)) (node (lf 14966841503) (lf 16040714439) (lf 2105533) (lf 9371972915721065496640)) (node (lf 8707709976289488486540) (lf 6510321755) (lf 3522881) (lf 16846028880)) (node (lf 96114251527134608588390430) (lf 1892455) (lf 105563585773596) (lf 1130534363252768862))) (node (node (node (lf 5704491029) (lf 13154844740) (lf 5704491029) (lf 5704491029)) (lf 1663051) (lf 2056419) (lf 123158993305676)) (node (lf 125905692565667) (lf 6107603027) (lf 17249067257) (lf 126458065109076)) (node (lf 12886352044) (lf 15101304989) (lf 3359067) (lf 1130507971215212582)) (node (lf 141300197695665) (lf 135805726941351) (lf 8412580074508629049372) (lf 13959299080))))) (node (node (node (node (node (lf 1204357) (lf 1044925280483049480) (lf 1204357) (lf 1204357)) (lf 1153027620231119024) (lf 8781695141208057757862) (lf 8043699236229295472668)) (node (node (lf 116558232961156) (lf 108864805060676) (lf 116558232961156) (lf 116558232961156)) (lf 120410282221763) (lf 1728691) (lf 119860995244116)) (node (lf 1026915284114751620) (lf 1794259) (lf 1157564758855778496) (lf 9371981937213971415130)) (node (lf 12282388627) (lf 53332690034767) (lf 3490145) (lf 1130525563401519142))) (node (node (node (lf 598025) (lf 891820483057057800) (lf 598025) (lf 598025)) (lf 55531042086981) (lf 136355080093896) (lf 100067101294636)) (node (node (lf 120407194820755) (lf 8560226090190170095654) (lf 120407194820755) (lf 120407194820755)) (lf 130306155323589) (lf 16712130791) (lf 139653010145376)) (node (lf 7046832165) (lf 1826967) (lf 3326223) (lf 1130517865075179532)) (node (lf 135802505322647) (lf 9371954918371161129118) (lf 3473779) (lf 1130514568956166192))) (node (node (node (lf 918828892453707908) (lf 8560054939110678544396) (lf 918828892453707908) (lf 918828892453707908)) (lf 8412670172896167501956) (lf 15906676941) (lf 105565330604086)) (node (lf 990895282651824268) (lf 6375989319) (lf 9445854497302812360888) (lf 9371927874227233570870)) (node (lf 97318390292645) (lf 52232909905947) (lf 3391803) (lf 1130514567479771162)) (node (lf 172627486720026) (lf 107598678076773038304280612) (lf 3506557) (lf 1130534361105285182))) (node (node (node (lf 10134659219) (lf 12349292570) (lf 10134659219) (lf 10134659219)) (lf 44535120437257) (lf 811091) (lf 1572928)) (node (lf 11476967587) (lf 12396576851988690042896) (lf 9445858999802391134396) (lf 116561923440716)) (node (lf 4228259887) (lf 6510321741) (lf 3342663) (lf 1130500274499485732)) (node (lf 105565935550622) (lf 131407277777123) (lf 123155772080156) (lf 1044917583901540360)))) (node (node (node (node (lf 1597587) (lf 101166478606344) (lf 1597587) (lf 1597587)) (lf 5033730115) (lf 1908841) (lf 9371864809538799108124)) (node (node (lf 12282159251) (lf 130857453863016) (lf 12282159251) (lf 12282159251)) (lf 119860459299010) (lf 958549) (lf 1736788)) (node (lf 127005875298467) (lf 14698569875) (lf 3514795) (lf 138000118751274)) (node (lf 11437512784544503578662) (lf 15101321435) (lf 3391845) (lf 1130507971483648042))) (node (node (node (lf 9887797121270329483268) (lf 936857579513495560) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125908377182403) (lf 7449698347) (lf 1409068)) (node (node (lf 119857237680274) (lf 8560226095687728234544) (lf 119857237680274) (lf 119857237680274)) (lf 8707800064226900869260) (lf 2089207) (lf 139653278580836)) (node (lf 368683) (lf 14966907031) (lf 3195163) (lf 16845553686)) (node (lf 9076626847213796245654) (lf 15101321425) (lf 3424633) (lf 104465953628222))) (node (node (node (lf 1695903) (lf 12349243412) (lf 1695903) (lf 1695903)) (lf 1468229558850879559) (lf 1957999) (lf 119858981978166)) (node (lf 6375596059) (lf 14027448519) (lf 208914994790492) (lf 126456051843126)) (node (lf 103915728511117) (lf 120410684874907) (lf 3244351) (lf 16845717546)) (node (lf 12953559197) (lf 128108474179749) (lf 3408255) (lf 1130525565549002822))) (node (node (node (lf 10403111059) (lf 91270471270436) (lf 10403111059) (lf 10403111059)) (lf 13490512069) (lf 2007267) (lf 119860189937736)) (node (lf 12013854883) (lf 123709085556881) (lf 1720444884563640382) (lf 8412724216084984234060)) (node (lf 7449468971) (lf 6241755165) (lf 3342673) (lf 1130514568150859812)) (node (lf 1581121) (lf 131407277777063) (lf 136349911810076) (lf 11006148616)))) (node (node (node (node (lf 2483101701) (lf 107764488110088) (lf 2483101701) (lf 2483101701)) (lf 15235326147) (lf 66527500738633) (lf 9371900838335818137628)) (node (node (lf 18790645768) (lf 8560054952304818077732) (lf 18790645768) (lf 18790645768)) (lf 44535388921869) (lf 2023543) (lf 125358956118106)) (node (lf 15436529831) (lf 121510330785989) (lf 3195149) (lf 138004279394312)) (node (lf 105015777091751) (lf 15101321375) (lf 3457383) (lf 1130517867088445482))) (node (node (node (lf 112711552868493) (lf 1044946171204288520) (lf 112711552868493) (lf 112711552868493)) (lf 125908377247941) (lf 1630362445313294378) (lf 8043699245025388494892)) (node (node (lf 1279072873654468628) (lf 936857586492899398) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1695823) (lf 2023607) (lf 139654620758136)) (node (lf 1417261) (lf 2040021) (lf 3490077) (lf 1130514567211335702)) (node (lf 12886417590) (lf 843875) (lf 3539321) (lf 138002669437008))) (node (node (node (lf 3288473609) (lf 127553281785876) (lf 3288473609) (lf 3288473609)) (lf 1035941177416278210) (lf 17047609574) (lf 136351656640566)) (node (lf 12819095707) (lf 14966972619) (lf 2056381) (lf 119859653066816)) (node (lf 6936768500368374268044) (lf 9224362949183415074970) (lf 3375425) (lf 16845881406)) (node (lf 4362592311) (lf 9003056068993060733092) (lf 7527046286976412385308) (lf 1130534361910591562))) (node (node (node (lf 7748434236364146507923) (lf 127554489745446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15638012101) (lf 2023651) (lf 136352864600136)) (node (lf 8338730055520019054755) (lf 1008921229322190992) (lf 9445881521099734106302) (lf 8265123246295321624660)) (node (lf 1450033) (lf 14832853149) (lf 3473749) (lf 1130496976098770982)) (node (lf 106115691389105) (lf 131407143526599) (lf 7527136358968959959068) (lf 12751192072)))) (node (node (node (node (lf 13221601413) (lf 122058139484168) (lf 13221601413) (lf 13221601413)) (lf 8338874188302428700867) (lf 136904835916005) (lf 9371972895929856196636)) (node (node (lf 6107160603) (lf 828759099599880230) (lf 6107160603) (lf 6107160603)) (lf 130306155323595) (lf 8523800679) (lf 125359358771296)) (node (lf 3288653833) (lf 1728711) (lf 3211535) (lf 1130496974353940492)) (node (lf 135802102669479) (lf 17114587355) (lf 3457387) (lf 138001058758704))) (node (node (node (lf 774704907479523460) (lf 1071984262045827080) (lf 774704907479523460) (lf 774704907479523460)) (lf 8412670172896167502018) (lf 893005) (lf 119858310889516)) (node (node (lf 846763051944411276) (lf 8560199086184591867974) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449747535) (lf 206716307161204) (lf 9150449851752004452406)) (node (lf 26941055082509) (lf 15101239497) (lf 3326247) (lf 16845586458)) (node (lf 16644571321) (lf 15504007363) (lf 3391869) (lf 1130514569895690302))) (node (node (node (lf 14026940557) (lf 107762206408726) (lf 14026940557) (lf 14026940557)) (lf 57729796874311) (lf 139654017630414) (lf 116561118134336)) (node (lf 1335331) (lf 16040845519) (lf 2007229) (lf 126456722931776)) (node (lf 8707709974640019669132) (lf 6241869909) (lf 3547567) (lf 16846143582)) (node (lf 106115691372703) (lf 61029808365639) (lf 109961632350236) (lf 9932275720))) (node (node (node (lf 117108525670547) (lf 13289062470) (lf 117108525670547) (lf 117108525670547)) (lf 50032947060803) (lf 2056403) (lf 125358016593996)) (node (lf 125905692565637) (lf 1745107) (lf 17249067233) (lf 9371981933915436531796)) (node (lf 11879678096) (lf 14832804045) (lf 3277151) (lf 1130511269750145062)) (node (lf 869299194305118384) (lf 131407143297191) (lf 105563585773596) (lf 15570108424))))))
set_option maxRecDepth 524288 in
private def p16376 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15438c80590eba24043ad858101da1d3c165842f0ec102f62c080bd009e132c064872d0e8a23841ff8740927b1f243c6472d8b0224f4076894b0e5a1d3a4adc79303861ef20f7c1ef0ec11f1e2a987c691f7132c47d495989961ef43e188e106921efa4abc92706921e623e3c78f02de1f1a4a9c2910a7a084c3dd40c9819224f42c0894b8f921d4a064c0c90ead1d0e275838c8193160416580ed129603242a9804912a6252c1658581017a013c2658741052214f4109874292ab0a4c14646c781da1b1a4a9c1c30b0203b43a74749809605fa3a0c58101da02f43a087488aa705b42a94951870a092423a847f066114f629085a90aca082c008825d0a7a09324a5c2cb05921d824a1c7c90f710ffe26483fe927b013c264845b12791436286824e927b16043b487570b0203b405e86c70e7d245649287308fab23843ea42c1922a1f4416087d6926b1474024490b92021efa47ec74b02ce1e3a3b9c77302e605d43be47738f1205c43e3476783861e623b2c90b0fa91cbe08d854e8e5b070c3ab46d98ea21c644a486c783861d3a2c0c74d0d8e16020f7c4cb058a0b240f746c7817a1cfc08d811f0ea21ae60e189348b031d5c3a6804b023e1d4c4a5875088a7075c22945518996132435c81db0db10b2e027892c83bb0c8c3de41098f3a051c3ba40bd83ba1d3402784c90b020b2c076874f01ae042406484cb0aa21cbc3ab80bd0e5a05b400a8069009202bc28e80b30b721454363802a8aa301542a8474b82da058c3d040bd8e3202f43964551809e132402c875d0e3224042a8875a8d8f04dc09e874b01ca250c080458181b21d7a1ffc3ff08bd0b2e165845b11f9154e0ba879c8aa310bc2c0453d87ba044a0eec1dd023e1d42292c2cb11f9077602581dd0301114e26584c903b21b1a0f7c75b11c21d620eec11b0ece14f406c80c9009e13240f7855302e2114c2a887650ee604d406f845b0a4a1dd427581dc8aa303640a38799028e032402784c908b61e7416584eb0092077429185a30aa124d63a781470e951d9e02580550e9624f438c445382e214f406c80c9009e132422985a30aa207743af84eb0b03116c3b0455381ae1d5a29ec93501ae06343ab445382d6038c26485230a7a012408683dd08a6117c47e87dc8a9f1d9c172878a8a4b13242a785530b52160429d8525021a01241ee82cb08ba23f20a3c0e7028d253e0e1879c929b15542b3494b83ee06024a4c1490261251e28f8048828f051c099472f812a1cba4a2c197040924ae010892a8a8b122c2a2494389ae135426580070042007406380ae8a8f17042a3493582121cba2a1c54300d2042449a872e9283035c0f549178096060228dc5550a35053602e814d122d24fe2d7855a927b05340bf44bd897a24ee26785ad0b8216fa25fc48b05fa0d7c25f493985f60eaa2a2c4990979144e28985448b5f16c42d745738b8215ca084c0d5021102f62658069017a02ba49bc18303b6071a49ac0950e5924ce264874785a6116a2e5c5cd0b9613c23a0c741085e1d1a498c4c9125f0b7c22d490585a60142068c16302ca1dda046c799120a0344046492d8992116a495c0e5020124a62648456923b2474397492789961e544708792924b019448449238992036c0cc81ec92431da43a6491f8b9a151248ec0cb0e7d246e3c183e30f95145e2dd851692331f3419787d8922f007401f462189961c1404e862092030b344804915858a0b243e5450d8ace012428685268a17142c29080489227037c09a491187c62442480c4cb120124461088250921f003409a490d8f4e23843d2490b91c21f3a482c06300ca240c3a047698ed20394482875292130124290850b0a5202323cfc0cb019e1cea3b4c7690e9604440cb879e920b065c088476981da1d8426580110ed2013c148874f0e962414483c42f0f4d2416092842f0e291da626481ed032e1da43cfc79f024a1c4a39bc42f0e6d03b607681348f9313240fb819703d10b96073813485430a4c26584c911c20a8c15087d10f921f6c15d820d04b224143ee82d7074e0ea417249058576033c02485210a161594125490381ae150a033c06701252406150828c8b9f173c2cdc5c10b3523fe02e817e8213132c47f41038206002408448ff80de02c247ec4cb058e0b0c47dc7d111c21f5a47cc04b03d923de072811291eb126427788cd097523560058011020116f62de84ce8a87132c05845118a22150a077c0ef01e21222287c1cf0706235225fc3130af212fc28785b491e70da41d548f1813a02da278c49909e103a607480128aaf128427845138a26155c0f848ef891612fa476c5350aeb16c42ba48eb8992129427b457d8b9a15f2474c37d0189239e24483c3801a003c1e148d5806a0312237c47d08de23522c2c1cf09cd0aae1bf8447046e0aaa17dc5af0b621612178c2f1009a0bea472c007001e0902471c06b0105238616a82190521237e264850111bb073427343f184ae0fa41f8848881d7133c2c885b10b8503a607480eb0911236e1bd82b491b30b4417c42e584960b942b085b90ad90a26109829b059a0a2246bc38303a2139a46ac1cf0706139a469c48b097a0f1c468c5ad0b1f17042c7447188fe11c4225837b09cd233e0368075018523362d588cb8b9a172a464c48b083a1302463c48b093a12fa462c303060a004a25dc48b0975) (q (ReplayFast.packedGroup 6 0x132c26480bd074e09fc10582110eea246c396824e8eeb132c148417382e602343c2427f8592132c26480bd074e09441f1827e8ec70054496876107c2005401884cb099202f41d383a9125a1d8413082c90e3f142c127456184c2005449687610592132c01884c9017a0e9c1d482110496142e2b085b90ada0baa00ac2a100620b6c16f80150f7a142c3d287690db3047c3c0450b817a1324150803105b6142c00ac2a100620b7c16880150f821b643d487690e1f047c3c246d9817a1324150803105a200543e081eb03ee1eda28cc42f0f7d005601882d70eb60adc01882df0ec200540b7809f02d3012429085a90aca00ae13082110495005601882df0542005401580ed0ed21e3a015c03105be00543b082d7056e005c04f802b005b05a40b98778802f1e2c08f8776802b0a8400a80ed127a1e3a00ac2a1056e02f4264809f013a00b400a801712921e3c0f581f70f19005e01882df0ec20b5c15b871f002e1c72016c03105be1d8416b82b70f2a1e0c00bc173002d005600a8211052e00b428c85a90aca1c3a150c2a100ae015436c475f85a20b6c3e647198e9e252438c47278e4e25243cb428d89960a44109828d09a60704028805d11b51d161a383270e691d0648c8738868f03341a342a183860a82396c2610e430ebc3e94625809a05fa2a9c3af0fb50b0616882df0fb50a86066803109960a8416b829100220b0409a827d124e0b24396879c8583132c16b8291002204d426582d70522082c13e89270e4215942d4852100921cb42a942a1806224c4150832305810a863128175019a00c402485210b52159415080ed0f2a1c6c394c3230f251c6e07682110e361c8605e84cb09920e9c12582610a791c6e16887970e1f098412542a18c4a05d40668031065e005c150803108d711ac2d3c3230f0111ae191846a854305d4066802b80561e0c08f87a6805700ac06f877884ff0ebc3c240df826a039c04dc1250ec500ae10880490a4216a42b282a0802f01240188147129204c409a813701be00ac19187cb0a3e16ec284851d0b7214543b68725002e09fa015c0490a3e16ec284851d0b72145404d801702361e0c38e82110055026e28f85bb0a1214742dc85150ede1c6c10880150057026c015432f82ea033402485210b5215943ca877712221e4c19785a68c4b00c4498876082131e74076878902360422310c16702e21de22d3c3470e6114f61d78796868f01940c6890885970d1c16583df823e1eaa1a3c78712861da2018c0310ebd0b2e05e84c90f7207aa150c3e304a109fe4b2802b04fe026e04d800480631d1405e874100620a840e183df00aa016416583470ed10f7e01887450e820a840e1876102de149406784cb0092147429085b90b5214542b685650b4e1da43d089590a7a1f041ef82ca85d304ec17445a78e8a149406780310e820a840e1876102de012429085a90aca14742dc856d017a07042d384cb11c214f43ac45a78f821f243db453d8996098417382930496082c14743df82760b34174c95512c90a863a080bd05d2015c02c82a1068f07043ae42e980621d141a3876102de132c3a088e10a4a033c02485210b5214ec17485290a7a0f7c14482cd0522082c1f0877e8a7b1494067876102de012429085a90aca14f41f1895c8a7b24843be45298f0211ae08f87a485d31d1429280cf00620d1c3b0816f009214842d4853b09961d0447080bd03820ba423543e187c61d32174c0cf02de01241f082e88a171ef40f581f70f6511ae1ef87cc87c30f843ac42e9817a13243be82e903d50f8629085a90aca0f8c48543df82de02f426487850f82038c1f181ed031604321a3c1c300610706166808d80c20142018c4cb0e82238405e8475099211fc018808d01da1e3c064c1ed034a0cc2046c08d0e8a1d843a080bd099203240e0877302d205cc0f5877905d307dc3bd41c1899604d4008828f05260a4416680e7026204dc23a88e108fa103429280cf009214742dc85150ada25943ba82a3007a07041c4862105d21e141f187cc811b00c43a087450a4a033c3ce87770f1e05cc064850b0a5202f426481ed0316023439889230f190a8639089010f51070626a84d3056a00f404e84c90c4900c63a087450a4a033c26580c9006203b44ab85530092070414482cd0f2214f414841c1868e0d24076879704c214940678553009214842d485650a3a16e42b6879d0e1e070448583df07c211ac2d385a50b3e0b9c21f8436819302f4029805700aa01640648051059a1ea44a4872680631d140ea877309961d0429280cf009214742dc8515054213ac3948131026a0044073828f013a00c24b2c015005d00c61498137009214742dc8515099200c43ba803d0c491dd638e811b0e351ca63a28525019e07543b980490a4216a42b2851d0b721454265874112ae1ddc1f1809d12161e5c06482cd002a255401642a1817a132c3ce8131026a04dc00880e7051e1dd414982a1002e00bc3944963809a06023dac11f0f6a07dc3d3496185720844126c26104991ee60fb87b88f470f7422b472180ae0154390477f8aca093412e877f023e1e8a4afc56d05cd160626b84d3026204d402880e70b01257615e890b84c2093a3a2c75f0e5a1d061a4875a8e5b0b64496458180be0582165c7c30f821c8c1a4890a81931e6438f8797069224043ca40bd817a) (ReplayFast.packedGroup 6 0x92e050800101da0a5c16d87c70092092c3e082d10f85092e050800101da092c3b382d105ae0b04197c42f0fa50b6e16f82d30fb10a5e050800101da02f414b87c702120a863c787c10ec2070428c429785a61f040e187968143000405e80a104e303343bf40a18142252c000424d8ece070c39440a18002028407684cb049a09c40ee420f800203b405e84cb09921d9c1d3828d0386083a050c0a1000203b4265824d0f8e0124138878f0ec210bc4a987be84e31b1c000424d925a0286000894b014105ce16e87b2826f0b7c19840a1814204dc066814705b61ef209bc0a1000203b409b84cb02e607763c787bd0ec2238428c4173800203b409b87c70092148c2d1857f01420054235874303861e6416d8792814304dc000801504c2077406680cb028e1d8439982d70f7e0844050856b0b5215940b941dd800203b409b87c7002a01240ee851f0b7615a412687c30ec20b5c3df82110141093600080ed026e1f1c02481dd0386092e076879905ae083e29085a90aca03b438d879483bb098409b8001009214842d48565021225440b9c1730f61042602481c30a46168c2bf80150e8604220b9c19d022e0f741274137800203b416f82dd028e04dc4ad4147819a033c3e1413785b20004076813700921d5c0b6874e826f1324018c7a30a4216a42b280310499000e05e84c90005000605e84c90002000e0f581f70ea5000600080030f82018405e80510002000c3e0877d002a132c23e8475059e0b4c3de840d028d000e000801500060adc09b892d02e60c8c26582b7099202f41d383af0f9905ce26582b7099202f41d382c90aa504de265802b0a4a1f7416482c50faa04da015c2b71259000e0668001000600ac4968773009214842d4856502e609fc2d38003000200ac06680bd125a1dcc02485210b5215940b9827f099613241d38385068e0ebc3a041738996132405e8553074d00ae00a84cb08fa11d416882db05be0b043af8785081a00aa001c0cd0002000c49687730092148c2d1857f08d602f40b9808d0fb105ce0668171802a1d0a0a3c76100570f8c38240038002000c3b9802b07c20b3c3c281c30f2e051c08d87708057033402485230b4615fc00a847d08ea0924206850d019a012429085a90a76005426584c908d60f8c38381c303b613ac3cc89130219000e066800105b20b4c16e87d30f0a1f341088171009214842d4856504a213243d14001813e000c3be8001017a132c2648173074e24b41d481dd04c2142c0154173802a0b6c16f82d70f7a1d843df83e3042225840508563029b16ec2b440038006027e15b82bb057e0ae449688fa80070004001892d0ee60c8c49680cd009214842d4856500561d143c0402b84c205ca001c0cd00020b6c16f82d70ee6012429085a90aca000c3c0802b0f05000e16f82db05ae092c0e180cd009214842d4856502120cbc1f1814712c2046c3b7400185c20054265809f0002082c0a687c30efa1ef406788e10f7e24b43b987610092147c2dd852f0ad2000c050420b89960af415c8764829b1d3408d86b8826f132c26487cf0fa202ce27587088003027c00a84cb056e0a843e187bd019e238416e87bf0ee61d84024851d0a3e16e42dd85150ad2028400080b3085e1e3a059c94902621c8c09b8297005d028621782830f1e0a5c4a487228007132c47087bf002a1354269820b0006083c05087bb0246046c05987c50ed609c41e78025029a0ac412142a1813e005415082b7019a1dcc024846b07c2148c2d1857f0a36033415b83470e860cac39d451b819a0adc286c7870e861e22235c1c302110f8612587808543033415b82d905ba1f2c3c081710092147428f85b90b7614542b482a1050600040e18793129204c43928137005d0a8614b87251292070c3c9424b83861e4c08d81470ed9027e15d8261013e24b43b982a10f86033c12542a1813e24b43b9826105760334125c0490a4216a42b281738492092c127820b04221dd448d87d6813f098415d809f0f861df406781730ec21dcc1f1850c82e70aec00a84c905b21efc10881730f4625820b9c5630aca16ec2d485690a420a0c024829702d61c8c4a4878e813f0aec066809f0ee6012429085a90aca098415d824f03860f84084409f85b2033413082bb00a601240b681710eb61ddc10889490262092c38e81370ace0a5c28d896480a714842d48565049600c6108875a802b02f4018801500a601643ae802d85a2014200ac09f005a132c01884c9017a00541d383af06461f3204fc2a1002a00c426480bd005a05cc4968761057e03b404f81ed031606943bf83230f261cd40b7892482e700b401880bd013e11ac264848108ea07ac0f681f7064e06ba04fc02d00620a840ee402d8062132c26480bd002a0e9c1508173013e00b449687690a4d00b604f8173002a00c42aa8761059209fc016872c8aab132400a845a8a4f0ebc3e0409f82e6132c01884c9017a00541d383a905420aec130876301da24b43b087690f1e05bc175856f0aaa149c04f4173899600c426480bd002a0e9c0b9828d0ac224b43b0853d085e1c823bfc099099224743ab877b834a07b229ec0ed0996132429e83a68ac302f42658031099200541d3828d0ac21d6a38fc3dd0e3d05ce00a892d0ec20b2405e876302e600c413f872d8aca16a4290809f813e012213fc2c90492))) (q (q (ReplayFast.packedGroup 6 0xc56003810086270dd405f4311803e0102175c37d018d0ba61ce82e7860e02f216dc0d500de02a2168c44b05650b2e026845a858b0c1c1b8838f017901d605480ad00ea02f2160c06102fd0afe10b8240857701840c041fb83f6139a06ec4af09fe0e54065401781ba005a06dc0db1209069e0d381a109110ae6008810482ab036c028415382aa054c27342b7923e16f2103c20712bd056e25780cc82af056c2718156854305a40ff81f0842f085c10a8488836313fc2578395019906a60d4847b03610a5e2478314851b123c189427f89161302138c48f0621093e24683c4849b12341e3424b8b6214aa124c5b10b21058e2e08162841f17042a0420b8b8214ca103c5b9126907fe2af855c83df157c2a641ed8abe14e20f5c55f0a5907762c48586838716242bc41c18b1214da0cec5a50b3d05d62d2859682e716942c941718b9a16620b7c5a30afd00162dd800482d3172426741658b8e133a0b1c5bf099d051e2e284ce826f170c26740058a120012084c02111c5037e24983d481a3132427d40cf899213da066c4c909e9032e26484f88193132c1a940c189960d5205fc4cb06ad02f626583508167124c1e940a189260f6a04fc49307ad026e24983d8811b125418d40658922131a02bc4cb06b10006000871680ab111c27340538182139405f4049840e13740ff403180ba0602016c0010e2500ae2918048802f0184016401580021c52001c7110003000c000873e800702f42a140018002015c3a880030002015c3a8802b017a000402b805500b2005c00a81c1006214643b04031838600ae00080570ea2000402a8718802f24cc000805900aa015c00ac7a90f82070c3934001800207bc0158001800200c400a80a10992005400b80bd03da00c4029816301361d1c0c58785034a1ce403280cb1211014e018801712661e5c076870e802b005404f8017011a00c4000805301da23f4024851d0b72145426580b30f821d8421787bf12020b3417487228167070c00ac05301da1e3402980ed0f1e0234018800111fa005426b84d10166114c1028550816703b40c5819d1229027e00b803100a6132404f81c30f820b4c22f83ef02561f1204fc0ed09921e5c169845f07de04ac3cd40538062014c018809b01be1dda04dc11f00610236066875680a7047c0e1877c8063005c0008015017a1ea4029809b0f5a02343d28031059e1604217878a811b1da43bc87ad09ae132c23e847509a609241f1840d0236153c096842f025e1e9c31e890102b9014e00087a1019a026c3d681750092148c2d1857f00a61e943d087ad019a005419187430f55014e00087a1019a026c3d68175009214842d48565002e005404680ed00a61e2a046c7ad0f520234168827e8137000400b89330f51005e04f80168063132c4864017800200c404d80170143047c4904017802e0004018809b0ed21d8429487790e5e132c4708906813700c400b8015013603b406480a101660932050c031013603b400b894f0191026e050809b023e1df204dc0a1002e005404d80b3023e169c3c3409b80621dcc00a801701361e2419583470e79032626581dc8167132c26480b2813711f423a809b0fa102860008031002e1e843d287ad06461eac06681750092148c2d1857f02e100c600b80bd099202840f68031125a065c0b94031800200c4064892c8143005c05080ed125a0b744ad40a18992005c050845b01930b7436c40a1800200c63d282dd1259005e000801508fa11d41248031002e1da4050409b881a026a00bc031002e098400a80bd0996132406481470ec20e9c04d83a90e3d032601880c901da1f1c00b82610996012428e85b90ada033c3b0878f085e0b9c4aa87be819f00c406480ed0f8e012428e85b90ada005400b8261017a070c26584c90f3a1c2417584eb07520e9c3cc40c98062092400a847d08ea0282046c24908ea11f420684cb09921e843bc87ad0f5613ac1f18706806324b400bc001002e03b40188769011a03340a387610f1e0b5c28c408d802a000400b80ed00621da43e382610996132402485210b5215943b0870908a2093a018c017017a132416f8031028e1dec3cf403185be005c12480bd08ea132423f80c905b2000401882d9002e03b4130808c802f092400a847d08ea005c050c40d0ec2026e26584c90e121144382405383861e8200bc00105be005c06783df0f0d005e0008017025a014c068816b0ef1014e05e84c900a607ac16c81690f6a1e0a00bc001002e04d407381090142059404d40a180020282084c2d9009214842d48565014224a41ee811f12c21e0a050c72f0ef1014e16c800100a61df408f87a080a70984000862100a500c6264874b00620122046c0010f161e3c0b3805380a60122000c0bd0002028415b8109125a14943b082c5011a132c26487d90fa60a341d34109856e132c26482bb057e0ae410588fb074e0ffc14687ca8143000405e8271014202f40848137011a1d7209bc75d059e1d62084c0a1000202f4264810903da062c0d28137125a1d84107806512a20b2c29e816f121104de0848001017a13240f681a5014203b409b876112a20b2c16882d7065e1e5a107c109000202f426481ed034a028407687390e62070439b4137849211d423f81368213028400080ed017a092c49687c700920a84107800101da092c49687c70211) (ReplayFast.packedGroup 6 0x2c043431b887a0c6a37ac50101991b66259840c81eb03d407380de8bd302742f446d7826a004414846cf846214ba363c0d500de02aa362c4c50fe9129e25384028d87114437e46c188a21ac235ec09306611ae618584888d170c2c04783da80ef120c04780768c7f05ec0b0446b892211aa31ec2fb04fd142e28588ee8c670d5446346218476186607f809a8c0f122c24786908bff058c2d685448be716b425d45d3809604d400680a88b9b129406545cb8d62114435a45c989320d1a2e3c93b04fd171616d83308b87126424e8658892f126424e8497036619622e0c8c70cb1135621e86aa84370ca410d435b89aa0d6a2d4c2e10b5107f613181fc8a9310f42a44551892a1542278c38309e10bbe28082ee8b7f13f447542ef83c20bba082c00d000e041208ac0e5022904362428408808b017c02240e381c604322dec39f06ad16ee27f80ca8b630d7c2d845b9887e10f437a45b186da0dac30345a984c2099a2d3c4b50772100a2d2c3010191168e06c80888b3f0d8c47842178912085c2ccc3c10025165e25984028b2703bc089424f8886093a2c8c383018d16261bf808c84e30d7c17e82708b0f0d7c17e858682cb05941d645878ae609c22c0c479090e06ca2b6c3810ad9099e2c0826704d223022c0c8b904d622ea158c375056115fe0598579890602322b6c2ff011907f612f856c83f707f40fd456f8a161512292c35f0a4915b612d88288ad70ed421e824c8a330ee406f44298a322032205c429084e0ee404d4407881611dc203456984ba22d22a9c55304fd0f7e17f837f07bd13c6225803d05690a0e0ec84f0842308441414567903215861308267116506d625581b50a6d157e22484e68abb1fd4427809510b9152e0ff85d28a33046440944c783a2131a289c7f102421fca26ac123025621ca21cc37709cd0f5608f811b11310de61dc840886b721e408f887685df12c406742e981de04420b5c309043a1222086c16b021906761ba828505d1051e1aa827e806f00dc1ad80dd0362113c0ea839509fe126c24e84650916146417786cf0d8a18c422a81470d820dec0ce81e301ae1af41bc85f3007a07440624379813a144c0e3419d86f60672177c03706b606c4227848b07aa0de41bd837d05de10e21eac1b1072a13fc1ea82d307610f5627f80dd072a06c401b81e508ca122c0ea835b0a32113c0ce84d5076206c4245844f066610e4177805100be0f5226ac63f028e18ea21cc6f9028e1b9a1eac1d1018a0bac03480b085df122c0d8844f01ba075424d849d08ca118c21c807d05de0a341ea856085df122c17784d4887318640a3860c85df118c2b98163051a10fc03e860c833b01440aac2ef076100de1ad80dd0362113c0ea839509fe1274232846109160dc41ab82c50132035c13e82d9038e152c0f7819d02d2146421c843f025a05540f386310d8200dc028435b836203740ea839509fe126c24e846508c213341ad83330abe0d141ab8099038e152c0ce855d02ab0ec424b8307072a0d5c0d882c505b2037406b833302aa0cc410c805105de0a2a0aac1b105b20374264849700de0b6c0d0815505de017c2b2848909be0bac043800b0515159616c821d0515157e27f855f06c20d7c1b186e70d861bf430a81e508aa150417780508abf13fc36287050df2079422a836d06d6014430c855f0dd9051e2308281087e051c0ce84308ac303741ca81d50ac2159c29085650d89159e06e81d5072a1b5c2b2c37106ae02640e3456181ba06c40ea85650dbe1af422a81e500a207140e3812f0132027431985610bfd159606e81b103aa0e5429081e30d9e11540e281c700a204bc04c809d0c6217cc2b0c1d1006623a22afc2ef0a8115760d8844f0d8a0b1413e84308aab17a403e868a8aa716b42c7824e8aa30bfc2a7c4b70911088e22182228a9b141446e4549844a150e1da824e8a830df41d8452189620784290453d860e02f412383308447088c20b824e8a5f0ee4297445381be02cc012845282bb0744225803d02b908a611482350025011e00f80468a770ee412984088a73129c29bc50300c914ce2458369068d14be21080b28a5b0d94247818303b61462295c165075514a60e182708a4f0e0c1584435825e10d2292c2fd0519148e1b381368a43140406543e787ce122228fc3b909110d4e09783530865144628885b68a3b0c1c05f43c7878e04da25ec48b0979146e00f80428a33110409785bd123e0712079c0f301ea122228ac06105ed1436145829106ea0d5a285c5cb0b55142646884ba89f7122c49d88c689f30b74066421b8646086c06683f704ad13de010808682cb07740b244f580e602c226ac55903e1133e27f80cc806f05ec0e6844b006e0572123c2d5048d05460a8805d0085131e1c1803d018d130635984bf88321aaa235c50309cd119e24c84be811301a405440858112001c04242478432095a11fc23f0016091a22fc05f00850a8e00f82a308a7084c12043ff8ae6163c127846704e10f86180808c87bf08dc04643db896e0cc210ac48301be02cc012821504810f6611b809a87af0e1406443d58aea15220e0c1c102c90f4e1de8012878f15d414643c5893223ba1d7c3bd0776004a1d3c46511dd0d6618080bc86af0c1c0644355927e07c21a9c19d028d0d460ea81f0868f24ec477432f8b5e23ba18dc3b5086d)) (q (ReplayFast.packedGroup 6 0x49c3698802824f10a40938129023a2022090c12110011f0e130825910551c5617f871484db09b405947c185fa01f414647bf850221a23dec1e101b91eee22588d68f3b0da41504267881e098c13346d3824604ac0948890821b11ec08643d3888e0f4a2fcc447016515e61bf82370af20f62189c43f06de058a186c00f061a0c4c3ce80bc87231b4c1b485f8850b0a141c880bc8c33112411e86188083057c02e80408eff0ef407e83d882b70e7c0ad44ef83b213bc3b142b9804a0ae412240eb887a03aa251c49d0efd0f9625183e48b8b228c432818d1161015e2e280568f73168c05e43ff87fe17ca3dbc44911a91ed622480de8da31b440094511895e0e94065418f83b61274209818f0a2215120c7c10b031d10a63da8429100d1ed63da811f0236226a3dac895024a22823d9c4e109c6031200bc4a5002e16fa3d8c01d08bd07160ed8183038902d605a88428f5b111c050406d80d201b406447ab8702023216fc45708b20b7c06541198f562274455811911451eae3d58127023a227a3d5c8990242224a3d4c5010ef6032a0cfc48f06da058a05ac0b510cd03be08b8113033e03ba3d3c06b01051e960e780c48f4703cc09947a18096013c17a479f8306071a3cec0d90151041e0128013045e041a3cdc3b9083e037a3ccc371072603223cbc3730b79041e0128106877f0efc12a8408849b123425e84610499087624180c9017e087416b4765804a1d92378c39f0de116961b985a48dd70754375479584661124297479386ce058a0c7c183031d1e4604c89368f1f097445e478d870216123c5c5470389186e1b2861a8f1302543ff4787889215e404d477581e604d23a7c03d0e9d10c621e8430886710f421945418a0a1502310c44b0c41150e21e854287b3111c1ec476f86e21dba052c37701490abe2248774855b0abc27082ac8b2b12342ca478582f601423c1c4ff072a0ec23c0c361026d1ca627f83710e511dfe1aa84ba8efb0d8c17e807d051a23b42cf477b83c60142394c393076118fe09a815e858700cc31f421185860d2410846d1830e1b4234ac7290d291de61dd822f0165090605080df077609020d6c48508ee06b21fec3fd09110bae0e782ea8b0f16b42c386348eef12d4204430586020c140584775877a03f406f40f581ea04d23b9c0c7018a01a427b4771861e004a39bc4b70e6d050e09781428edf0e3c1ab476d845e0c0c04646b989661ae23b5c4dd018d153e265854e8ed30d941d6474d83ae19622a7c18705e50296052874c85e70c1c2a740d580960bca037c0d500de024a3b3c0d701610c5600683148ecb084c00945ff891617fa147c28f0776084c04d476383b207c2187c377061e02943b182d7017d1d8e1bb80c9014a004a3acc0a301911d4625a818709111afe0ec86be82cb0d9c0b243d58ea220141ea88928da312dc35c434789161b441a34187830a061a0cac19509111bc618386f08ea31d643a84187830e004a39cc4990e711d860df802c8ebf0d9c3ae46bf83b61afa3aec2e307591d6e1c286f08eb3049408c880a8eaf2084455811f11451d4e114830b896e0c2c0c384888a4f00f42934751913e0f5440840878046021a048c09107b501ae035806d09111d2e3a5889f024620423a7c38305a11bc61bb80bc843f0c2410f46798cf21bc23a6c30f01911d2e090812b10151d1634082e30ce91d0e186828a853f0a7c2734405896610123a0c3b5044504b6096827d086d10c61da84308e13126438446f9896a10122a5c6f906c21b9a277c54b09dd16662598489077e166238ec22b011910661da843d0831142e24c850a8833106438e473f86ca1a3a39ec48f0a5510ce1da843287cb042c1f2400980120034043473b8186031400d80868e7323bc46684ee85e7013c17945c98916172239bc30909111bee31781790ccd059617181648de31bc437d467986ce0d9433c46f186d61bc216bc2d70515165e1dc85968def0ee404f459784a6165a375c38501951b9637586e48c6b10fc22086348023002400882408dcb1b941b3835d0dc51b9637283610ded161e2c387268a3f124c28f473584e21a62368c499093a126c36847338916058a398c2d705b21292397c41d0ce91cb620986b08b8f122c2e3472986ce0d7433d47118e220aca393c43f0dd91b3e22386ce894b13f4252472586d202da391c4b50782122234ac67d06c21a52377c6ef0bce0d8c34a46ef86ba0da42f246a989160d1a30dc93911dd085e10b86a88c17186c1b383690c15186e377836f0c35085e25a82168de71c8c379836f0c391c8e1b383690c1d17862f0867d06de179a2f0c36706d21782390c37306020094010808c8a1310f428485428b9f18e42e784ec8b2b11140b145298a521652075c0eb0a8513b6228849f09d91c7e11383fe8e3b03ec46946eb86be0dac1b286ea87a7028406f823b07a5156e2ad824b012d147e25b851e8a93105c2a444a5894a0332309c43d0c2518e61db8451086118a6220843f0c51184e220843f0c711826304871d0c0a0d9c309471d86d20dbc372460986d60d941b686088e3702641ab471984320b54145424d81d6093238bc3b90e2b12cc244470f89921c3a389c4170ce91c4614882cd05691c3e2578488865f1264197470589161234356463383ae18ca2e6c4fd0b99102e20580a08daf013c36b46fd801e) (ReplayFast.packedGroup 6 0xcdc036833d0952139435d833b0a7a0e14084851d04fa053c2e78152829f17c4349848f06da14ac353410983ce0cec25484e503a21aec19e853d07420cdc18384df09ae06cc09384890212053c0e880850d9a04ae42b87df02562132084c34d03a2139427182d105620f2c200810911b10b5e42b878910c50a1e242878a83cf074419b8085098a139435d855c8367049c47380a882a71a8434685eb06d21cf209dc39106da0d942fd406d80da0cf409d814b887e1a0209dc1d109ca01b40a584b7060e073426f84d709c60e6416b8423046204ec04d84850d7606ca09dc06d0462135c26f84e503a20a1c09d839d09ba138c0a9827903cd0b5e26f81cd03a2052c09d83a100da0e64272830709ae138c1ed82d70a3a0a6c26a80b30d76121425b81b3837e06ca16bc4b7037e0b5a1edc06d09aa139426f84d709ba138c118870902a60ad21ccc6cf09a90b5e16d81270f1509be30185f50eae1802036c06d09a906b6212806480db04ec1c7806d035a0d0a0d9c51f0f1506b627281d10d7601b418384e3010a06cc00783bb050e02fc0d68452836707440a58115060e135c0d981870a3e073433386b50d621b0421441b389ca074435d813b029612dc18384df09ae138c00380ff017e1e6c0d984850f160b5c262823b0f5906ce0e8806d010a139435d84e301be06b6262855c8277052c25b830709ca074426b84e306ae02f416d83db0432135409d833d0a7a147c137879a827713541fb830709ca02f40a581d106ae0b6c1ed8219096e06b409d81b3090a0e6438c41ad860e139405e81d106ae0b6c1ed821909ae138c0d6851f0a3209be07f8186835b0c1c27280bd03a20d5c16d83db05aa086425b81cd09c6095c13781bf0359142e26f84d707da06ca1fbc14b03a213941ab8115039a250208ac30709ca137c26e839f02b616f43e180bd05b20b6c08a83da8297073427284dd07ee0e7c0a585bc87ef142c0e681d100da07a4341865903b2176c1fb864c8d07142c0e681d703d21a0a285c1cd03a201b40f4866b0c8e177432f81db07ef02141fb44a18942076c272850b11de0e142d683570a8e1e42341c1b710f50fde03e8850864b0e1438d411587ee1162036c337022a06740e884e5066a0c1c26f84dd064a01b41cf87970f860b6c10d83da8c570fb40d7406d839a01b421e85d38d5e1ab2192c1cd0372073426e832503d201b443d843d0c5513be16d855c864b0e7c3cb814b895e032c061c0d70185045619b843f03a207343e086830d0a1d5c32e406d80da13940e883370d760c640e681bf0ab904262e9815680db0c1c0e884e5011a042423b832500d90426272833503a20cdc183808d0d76042408a81d109be135c30c87a6822b0ee4213410983a2073418384df09ae138c05080b30296042423b83b9037e1e2c08a84ee810706ec2ae406d8c3201b404147d1832207a213ac1d90a1509be198827504de02ca3e1c307073e16f425780cb0e1e035c09342838cc60a0c35347a18f4202a2391c38f07611aee19382db06ad1abe39186ae8c5718ac35d43d781320f5a3e0c307073e1e5c257835905b61c6419847238eae199227cc3a309f11bf623d8481090e1dd205fc6fd017d1c7e03980ae8e3b110c38f471586be1f02186c25f0f850bce24a8714850f0a1c18641438882050a006c00d05e50b0e0e782c28c7b0da405c437b80c21f1a196c37b065911d61bf871c850b0dc414243bf89660efa074c37b01d1033627f80cc86b30dcc1ac42dd899211d423e845708120b7422d430f839a18fa179c007061d07e626582f282ab061439140e98a0a0552010c02101d107d60fa81f909cd159e2b388b687ff0d9c11383fe849318f44794223891604dc25e824908c2088a3a5c74b0b15044e08988f7077a037a3e7c88d098a2202201c3b9125e100a3e6c10f01ed1c7e1b5871e878f123c1e3455f8926157a3e5c0990edd1f2620f81b485670dd42238287045a0aca3e3c2d305f1081e1d082068f8b03ec35547b9878204d23c5c593035d1dae227815a8eb3127425e4757878a16dc3a5c1ff0ec510ae215878a8a9f09e41784399892618842a740cd895a0e6422a80cc8e1308c43d647038a02080a37ec0a9015e036405e402380461bf412242ad8bd601f434641e7856a0dd414882ac8187079c065401b818a006c061446d8f7214720e0c1c10b3d0cb623684750659127e1d7809e8237127c43887ff023621da11cc2390b1100de01b8708878f0db403e83c6806f00dc38146dd801e002c04146d380fa179a366c68f00fa17b2123c68700fa179209dc27507ea091a09cc13b1092211409c88468403136427182008a4f14140e782028803018446c43fd8892026a0e2c12f03890fee2258526827f02142ae413d839e081209dc13b115204f444d413b827e04ec44b43f989b61daa17ac2f507f20be4196c44b0a9906560498321065a06521fcc2f506f60be21f6c3fb080212221f1c3f907f90b261f1820d059209421f3c3ed07cd1aee36681d70db918ae0ec81db0d750ca6194831f0911144e2ea807d0c55081e1bb875882db02d4427412382da081a08ec11d113a228c08d8820823b144c091811d1009144e4498129101513be3a5875686b70d6c28987fe893f127c43781230fdd127e094811d0fe110a624f84ee824f01cc05441218852049c36981210852)))) (q (q (q (ReplayFast.packedGroup 6 0x118c232826b00b20e2c1c3834b038e072c14a812280e701cc01b84b9068601cc01d81d101120244123408983a200dc03980af011212dc01d86ef039a197c3ab8693014e022403980ad097d02460e8803700e602bc04484b700761bbc0e6807d0bba030c2f88091014d02be3698688815b104c064868c8123074404484bf082603242f5408981121952039c03700760744377808900f212e40e684e509ae0cd406a80730ca2192432786530c8e030c20b8659095e029a039c4d709ca07340e8803b006e12e403c808901aa0cd417f808d04421bbc24580af045602440398673021203aa048c4b70e3e02b4363804f01b2024406b850b04ad01ce17f823909ca023411584b704421bbc26f84d702d21994357869f030e029c2a8841100e6085a057c4b709ae13940e681d1007600dc25c80790112035417f808d066a1bbc0ab81890486001c00f80af016a053c33d867f0cfa105c06180a70d09053e377848b029e1a5c34f816505c617a4420829910d60a2443440b5897207440e685df037e02d20c4c1cd006e12e401d81d10dde139403c833509ae022406a82ff011a08840078213015e062433785df0cda02743df4189891605a434f867f087e05920b4c48b082e03aa0abc65b0cba19940a7c4170886088a06ac33505fe02343b683df047a053c19a86510c92193c32581bb0bb60b8c04e886711020354056414f85fe061c2a8851f075e01cc056804f01b2095c048413b8842146203bc1d900ed049e21f86e68193108426f84d709c60abc29783b90ea5030e1c48274814f09fc2da81dd09ba051c37583aa81130734041c6330ccd01de0f8893f0a8901ce242807680cb09cc136403783a217b401b806506760ccc01d80730efa1d5c34d40738eae1a4201bc06506660cec01d84dd00da1a3c03e83a900e612bc1ca80cb03aa00dc3be869a80e71df434e403780e600dc1aa88ee80e7149404e85710386247c2da83a7038d01b60e885ec80cb0ccc19d803b03a2073403285dd09ba0ccc330866b0cbe0d7c17e84af072a032c04e8715078e07542b8857d123e0d2c21681c880cb07340e885dd0cc2197c334807d08cd00ee0e8806500760ccc3b781cd037e0214277403b811201cc0e681d100da019401d84b703ce020a044c073039a07440368065007612dc04184b30d42063c3284073839a07440368065007612dc03980830966030c04486db0e161b2c0eb83350dc210442514089839a0744061866b039a07440368065018600ec25b80830e9a122c2f8879d0cd5020e06186b70d4a1afc06181e9010617bc3ce8668810706ec3d74073807612dc2598065039a07440368083018601cc3038089029e1e740f386be8113079c3344083839a07440368065018600ec25984b700e6181c33185e70d1207641b682a080e71a9c35b85f106d20d1a01dc07309ca0c1c01d80c9070a01940e681d1018601b4041848b0be21a9c1b4852a8107030c35b407380e6019435940738eae0734333403b810601cc01d838500da07442d185c900ca07340e880c309ca02241b481cd03a2030c141832f0ba102262f38499060e0d9c3ab85f702760cd404683df04de08842fe84170a11020e03984df09ae0c1c0e8803b0742049c24483b30b460734061806d09ca020c37980890c3a0d9430b8335011a0f7c30182210c3e105c2a9408986d21a9a041c06d00e6122c0e681d10186058c2c1803b070a1a9c47985f080e7074403281cd01861adc0e8803b070a01940e686690d4a17bc3a588f28077074416d803b066a073403281bf027d00ee27281d105b614f40418307066201940e6803b037e029a01dc30703a20b6c19884e5017a1c6404184df09ae14f40aa8219024e01cc0c386fd009600ec04483070662139405e82d505f1053e2f781e70be102260e684e509c60222053c4df09ae18aa044c2b503021d940ab4083860e139405e81d105b60cc438c81cd03a20b6c0328089066a02140414089839a074406183070112029c27280bd05b60cc410c82d50132019403684df09ae05a420783f1031206cc38281b9029e1a9c2508650829f07340e880c300da053c03681d1039a079a0dcc6570bde1adc352893706d20ada0d9c77f068505a6271830709ca02f40e882db0662086404480a70a7a05a427281d105b614f418380bd04fa02640e680c300ca174c0d9844f086216742d085af03de06e42e086b683730f1432b86bf0f3d06ce0e681d1018607a416d809900ca01b418384df09ae06e41748405090a06cc15883c503ce16b432886630a8e075c3cf42b18cae19dc20d85c483cf17241b487570bb906ce35b86a70be2125c299416987a60ee415787650165053e2f8811586d2171a084c7130d6502260e681d100ca06ec04484ee8187139426e839f0b7a12bc061406583a2073427284dd09520cec032839f0b7a030e0658115018501960e8806500da073419b85e10212178c0d9855905610426084868f033e15643b186b482131974331865f02120cf432d4109833e160c3ae4065895201b40e881cd09ae13740f3833700ca0cec084814f091e06cc2ac858305620db40b481ed05a21a9c3b1866285a30db4272807d11e60c9405b42b18be21d8c2ee41b3891e058c0cf815386ca179a0a7c085060e178c32f86930d1207641b482a1091a1d54395855503d21f4428f410983a2) (ReplayFast.packedGroup 6 0x4720f7c6c903de1c32140c68f0d460bb432a421984321b52125c313088218d4138843f0c6d027e213809e844f141412540f785760d3c1fd40bf891203dc462404f843a02fc054804f051506360c6882482e305c42b540a5895e1bc41cf80a480af12bc183839f02b6116414082d900ad0076165801c814b1c640524073844e01ca189c48b097a12ec046c5b10b5a16bc046430d8c52171a181c6090b8d0bee24585ff026e12f42ba849b0e0e1bfc38a862284331c0417d821885ff12ec2d685950c890bee361870085ef132c21c404d809a1172020c04102b1092e265824a80db189403642ed893a099a169c3230e320d62167c3e906510aae1a48836845306c4169822884b30ca420442178d72085c0094245801e0912048c3f901220812103c2cf05f106363f3818d1019054e16984068193054c06441578ace055c2b4881c8313107c29c41578ac2096440b41078d8a1ffa065c4cb06ee157a057c1070a9500fe11e808102ad00762bc823706fe111c3b68711003a02bc3bf803f009a017c14882aa811b02341038604818303041b783610bb103062eb83630c6d01d606584b106e20e4c0c4807505b20a2c060800f01510bae17585e506be178a175c36d06c61a1a174c5f106da1a4a173c4cd0c7213b413e875a81cf048c0ae84f107f6039c487876485c71d7c17d88c8825b0ed4284812d0ad50b7e1db845107c9023621f808c85bb12e421342d591e60f5c39242d18bda0d8c34c42cb846e055a041c0830ca90ade1dc82f285631fd4013c0270ce90a86040807f075d0a662f08758852b11043174051874a0142096c0f9044204b210dc2810435068e23d81a2851301941e94281895e13e2006c00f0019032e27f80ca80cb0eec032427b860611d2133c365097904b60d9812d0e9d09960b486e50b8d039622a80e4806b00d42c8425382d2171a0b6c37d05d601a43d240a38096028a083c35f020d05a6397833509721304010872f081e1cb436782530cf205b413286a90e5e0084207848b08c2127431881690b2d0996367816d0c51081e1b186e2815702ac103425386721cba114c459036105b6157811102d9081e373836f0c29035623980d4814b081c18380a50d7907f60fe861706d6183a0fec36d06de1ba20b6c4b30a7505a62278352818708dc061415587720a020a9c26703fa209c132882e821f007c17540dd81ba0e54074877a81570db41b5860c80cb08b42fc4021897e019426484b101561cb417f8493077205541858020816b054c2f183690d1102ae396872f00ca12c426484bf092612e420783b90d9e094c19c830b0b4e0de422a810f04521bdc297827b09b2138427184490f6205a417b80b51256012c145877304da06fc055816d0bd90a0e03f8081093d0406136856502b5008601080b3845e0402010c3b9081e1bdc05987b700410a0611b85f884db0e7c17340c38702103c22380c30f5a01fc1364275892607e41de877084e70df4282858484df1a041408698820f0dac37640658e5a12fc20e80650cea103c12981070b4e0bb422d425789ee021c04f406580ca1cb2115c3cb015902d6007800b11aa112412b4065897e019405a8107896a103c1298379021e09ec11484030d1502d605a84bf0472124c20783b90f6a03fc224877905fe000c3a840b5897e0ee425a8493081e09bc18a88d504720bfc01083d1004a041c3a880b504550086249840f0166134c270802084df12fc1dc840f01be1bdc2698239045e0bcc0c28100847312e41a14101877208f411c4065897e0ee425c840f04de040422482730d9e019417b82cb0b4d09ce20783b9089202cc17882370685040620784bf04de040436782f70596094c2d341698a2a25140b4426f859e0b4c2d341698a2a0822080c40f05e2111c28c83b90bf20094080816905961f1a136c40f0ef2124c059848308fa11dc0104257881e08a41d780b2835f061c2a84113890a11dc08981ae819712c40f2839b0195093e1b386a884970dc427340a3839e0ddc05182478036010c3d24207860e081a121c49509960c042444239892a23143a841a3890e068c198408d86261e043084021804202320a9c36d02a508ae16e81688447043c3bb421983b21ce210bc3090b3107c601e8383018907be0ed88cb123e155c1c2879f013216920f6c505027907a624a878c83cf0da425e41d7825e10ca067c2df019d05c62c68171086501461d1805083931d9c058839b0b75071e05887a4838719c41b3866c836707440d940c187261e643a180c080eb01d406041c18896237a0ddc39f0a41033625680cd0f5104261b58227021211842318529049d06e638e85f28367112c01e815e831f1c0c0f18785041106261c984ce82d3043c37c41658a0a073c104415786e60f820a7c38f0a79048e0e8803d08960582084c44307fd03ae18c808681cb1dec38140c9819220ec3c788c081ab121423d8481090e0ba420440c98b520c3441940c3888e08dc1bf857e816b0ef407280de815f231404640ad8e6e1b42053c04b009e0be2048c053018e0ddc3b3406d80c20be201dc4b1072616ea01bc037066e00ec036869901131df43474073891a03aa01bc0370d65016606581dd070a23ca01bc0370d4601b401b803b03a21bbc0398699091602742cf81c10a6a14c40f685af049615f448f858b11de09fc04b88f3075a)) (q (ReplayFast.packedGroup 6 0x8cc11e84b10926109c3da803f075d023600684490972102c00d800d097200440e88449029e18fa006c4b9084e023c046801b0c52005402184b102d2087411e822f030e028c00683af0485023e047808d0c5212e4021840b013e1364270810104c9023e000817d0972109c046801b002204cc110804302d209fc04785af02ea04e415186f081471a542e3408f84fe161c1324043811a006c00084b90a0e010c047809182d2023413f85ad0916093a047c3810892074421381c6808712e4046800102d2006c283804303a2032c372827f0b5a15cc22485c7024e0884205408d80360df404682290f0502361998339003600040b484b9011a1124205844903a20df44728087029e031a046c2190c5202062e3836b0d01006e0b4801b02960ccc192403f811e06fc01f4039891609fc04682528003000419a803880ff120c15087aa807301fc2248169007203b433c831280ff00040b48339008719e4186403f890611f4143403980020cd400dc1690296006a005c3fd04ee1ed2000c039039e002c00a8169097202441c0803f0892102c11e822f008605240c3807f011e000400182b68003124c213800103f6030203fc11d00261ed40878426808711240af80bf084e03d201fc4b9007202440058015007e01fc02e851b008602042b6407f8e920e040e787a5018e01fc058403f807e03cc117840b02a2028c0798301045e003401f83af07020b4c10f809f096a102c26c84cb0262073c24980df0f4a0d3410181a7066103ce01f818704e9037e006803f075e0c042658381092607ec3d2819b013e12d40878751032a0b4c06f834d043d024625c809100720d0c22480ed8926000c13940918c5205a404886790b8d02460058039058215041c7839711fe0112023c37d039e091a01cc00b002a011c1dc803902f60ff41888091017f11240e6815f07720ff425a84930c3208bc0c3830f01da000c07983170355024601c8449039a011c1dc83fd001605ec188804f02bd00e63148169064a0ccc01c4047801612e40488449039a05ec20584270622011a048c09102d20852048c333097200e422481cd029e109c023c0f502bd00e63148169003702ac2e3400b802a002c1dc8047039e006c224815902c20ff401c804f045e061c00185508037011c0e784b90036024420584d90411024600a800b0166024200dc047002a002c04884b90166102c26984d902620e040e784b50772124c102819103be065c00d40b38772000c0598131021d006e05f851f060a006a048c04709720054005809108160d0c27084d3039e0ee4249816503da06440ef851f119e1cec0fc80b08123011c2498015001612d411c88e5039e0df40b281ed0e76064404389030122007c15f4047802a002c1dc8047089207340ac816107fa007c027822f030e000c179404f802204d2023c169042a0ccc00a800b008e013c0f082ef0a42080428c83ef064e06a2027c62902d20c0c0238505009e138c1044047802a12e402387bd0685011e31480470c12094a023c0150016141402784d309c2138c02386f7040a06440cb80150a3e141425a83b90926044c3a382cf0819044e18e83b0821f06143e640df842e004c24382550661011e04281690022011c1e681330272144c42c885b024a1f8a027c50500160ee4314816901360884472804f03ea07f4129400b8972044c0e7800b0892043a005c11309720054005816d0c5205a4245827f084e16b40b1821d047a066c06f83af001a1a520cdc4d3045e08f41e481ae82db073c1c0850502ca07b40c8819b032e04c421381c702da087604f848305061eaa0b6c4d3092608f41e480be822712e4089816902da08563148324838f124c06f847d09cd05b6199800a829f109c205801f0481044e22481cd021f056421382af0269030608980de801708e425c800b084e00540b281ed0143065c090404586fa05b40e3400b8972005400580a1010a043c04f84770926134c22484830f46109c270843b0a0a05a43de80c1008a0ec419382d6818305a409c80c0821f12e4005809f08ee0284270821d05b6043a060c0c105f5043e1b8814e8143002c16e80a08017005424988e50016073c1be816503da1cec0c8819b010e240c08782be801700440058449039a04d40ac400b808e2394008850502d2002c27083cd04de04cc09c80c10619013e1b8826e801700543de88e50972109c06f82150482002c0278047002208840b4813303ea04e4322404f86e2013a0fac4990a8a16b42b9824a835707d40fd81aa84df1dbc3d08722849f18a435187930d0107a628081e8802b005432a423387020ff4150878682eb18a424586410a4618ea093c12704e21c9a08ec449077a0ebc01c830e802b1a0418c832f0702124c041811d0892237c00a8169093a12ec2d981750d4609bc3ca82e30ce9047608e8680839308cc165411d893a0cbc08e814b049e1a8a08ec3190702020c0e7816909720cfc0de852702ca0754160811d02fe150402e838502da03142b786b5068e12b40e4428f8e6a1a3a137c6b505be1ac200ac449039e124c1398227051e09bc00a432f82d20cba1a3c729058206f40b2432f82961274340868f06d612f218cc65502960c6405584fa850305a41404319866605a418c43258bc2171a18cc5e10627052c2e342cb88421bda15dc3330d45047608b8427037a) (ReplayFast.packedGroup 6 0x4bc1ae8655028a1a6401484cb06021c8415982e70ea21ac2017c2bb0bda00ac19a84af0cea015420b8411081e1aac0aa86b08057122c14984e909fe1404351866700b2008413f85ad0b6a16dc10581dd03fe00cc2f6836911e6051c1d681f301a6059c15e805b0056251c0b7851702c60e342cf809d00f618f40a0802e806701942808059004209fc2db81ff0b5a166c258866709b6015c34c8301073e051c0f981d502ee00ca032c5010106019427f80450916008413f85ad02c6027e26a80150529019626c84db0a0213fc351804500ca17b4183816904fe16b42da820b03ba1b3416a40658bda1a3c34c8083004209fc2d685b5041615cc0ee828f0ed2088417082b50052027405c40598a02020a02bc4fd0d660cd402b871301861aaa02bc4fd0d6613fc35185010cce0d7413f85b503ba0eb417085b703fe16bc245813703e605dc07382948067034405e844f006609f43178295086901560a3827f03aa01642da4051821621d201bc449055e00dc31f404f868a0a42025c26b0ce900f6249804e802b124c00a801b80061eea00ac4c703a207c40348015007a006c02584d1098e07440f88069007a124c0288013045a0acc3a7816b0dae13d2028c4c703a207c403480150246014409181d103e2012c2688015092603dc3ba404b89a2131c0e881f100d2124c23c847b08ee1884025828907fa130c1188599084d014648b80b08097012c26381d103e201a401e8013045a0acc3a786d70161012e26381d103e201a400a803d003706cc0ae8013122e0acc05840158036015c1e784f10e9e0b34249803d03a2131c0f8806900260acc00a80b10096000c17a401b80a2074401e801b00a9015e03281d100ae131c03481f081370a6c1788341047d02463f281a51015023e0e7849309921404027401381fe03f4009408d81de0f8c1f7819301a901d603a825b04d21fea043c29d053d01d644382630ff1001e003824480e721543fe809510c1005e1bd801680bb0cf40d6405580aa017202fc45909490176224863e80af0abc00980ff0511015622483bd01fa026a028c2370465013e1c18054808f08b411d8186808b1cfc351404381f618ba020c6dd04f500fe24380ac803700f40e88383098e006c0624039867219d2019c15d05ca048a00dc069010d005613b827909e100462f6836d0d1d0006041816900020054225801106fe125446f8038802b006c21e8033093a0052019c43d00360044000803306fe10f425e84bb0a121bbc2d682210602166c2c4831b04fa11b2019c03303ce04bc3164033825e175200dc3330023004421e80b50eb200562ed81150ca1004600881cd00021414238832d007200cc1c9828501d21ea2008c011087a005405a87590035007e1c980e9019a015a008c001002203740ce80328023004400f403980221ad2019c2eb04fe1a3c34c85ad05fa15cc366828c803f0ba42e182fe8037189c3288445022900562ea85db0bc6179c22282ec802317b40088545000210f42d685ab09d217fc0cf83690d1e00540f786ee802b12540e6844b044e0b42008c62f09321062000c68102d217b41b78443000203e4126400180020042006c03703a5000600a800d00020084192401586660054304800d0042171c000c0010b7100560068021002a006c26681fd00ea00e200dc43d04a500560068021015610f42ff400d8106003400a801f000205a400d803302f60144290403382d213240bf844d0e9201740f481bb008a1b9401f401f801a140400a81e102d204f400d4015801a00040b4801b002a010401984b9003e07dc0bd81cf01ca108c4414033801a007c00a81690036073c28084b9006611540de818e8067000425c8423022e046425c81bc803f00340b4801b002a010400f80330ef612bc1d186f48067073c161803309c21ecc06380690ecd01060068169008e006a00ac001001a05a400d84c90c260054021844d03d2011c0f184f304ca01140208540808f073c25c81bd0e05010e0068169014a006a00ac001001a05a400d8015099211340f486130501010602f845f008e001c3b3401f801a14040ad401b801a006c00f8521070a1a8c12485ec803f00343de801b8caa007c020801b05310106000860b007f16e42e3401f80220ccc055801f093a192c039864c803f12f400dc4430d0100560d8800d8d6a000425c84c10d020054008801b0a8a16b42c787410019005600886810666126400a401b8d460424347401583721a3a008c0010d55003619a86748017073c17b400189720054000800b003600341dc861907fa08bc0c38761056d003600583b900360ff4224813b000200dc008863f003e013c00680408037006c0b486290086002c00d81c902d2000400a84b9037e18a401f85c680870ccc051403f81660ccc16982f102ae070a00dc00b0036108400084b902d205f40df889d115612e40df8421024a208200dc0010972002c0b483b9002a124c0be81bf061a02bc01f86f70cf207e41c7801b07a900fe0b4800b002a0c3424983b9015e08e40fc82c5071e00fc38c81a3021900fe162838f0e32084c145801b05b21b6200dc3f50345002e00d809103a21124000800b07fa0ef409a815f001b056401981808017000400a800d046a124c25c800b007e0eba005c00d0016024201fc477007d003600d8001002a12e4021800d011a))) (q (q (ReplayFast.packedGroup 6 0x2002c001067a002400284470d56112c3178001004e02cc3e28103100e1314402400580020cec19e805500090026000833d06761a8c00280430e8a1a3c01380090d56002c00780850d9a1494055805b08d6032c3f0400f8002140c01e400b80020cf419d86a3000a1d14281857b03d600f4021800a8013000419e833b00861a3c02280b300b200242bb81730a85002e3668096801300040218503052e09c400586cc800b000400a8009064e0cac190833b067a12a40218027000600140da806f106620ec41e87ed05e2029c16382930126019c00780710fc6019400880071056083400c83dd04a2158c0a68211106e0b3428640198002002400281b50676000c19e8027002a20ec053809305e2019c3f184a9064201c403283c3002300040da80430a060ee4223811708de2034156810b00210016000833b0012000c19e802706560c8425480430a06131440e881905e2029c00d809300ce01c43f08065000a0624223811708de0ab40288010800b000403184c5067a010c281805d000e0414047809f102e20144118875041a0b2400c80e10009006e00080090656131419e8027064e206440f881d00060c8428185210036017401488230056205427586b4805700041ee818b0116026404887b9101e038c217853f1036253404d82c9102d00a600084c506420cf419d837b011e0684024401b80020c9c290833d067613143e4801b009a0dec06d80488037172c4114015800200241958321067a103c00181b50166103c05f86ab01aa0052004c0010952006c207800300520cf4021802d00e6002405f83b900d6095a004c0010036103c0da8029005a01cc0048111008600ac08d402d8002103c0da8003039e0cf419d8503005a018410282f1006a143c04388f900d200ca016c001081e06d419e833b005a01b4088811701e21f1c253406d8002103c016833d067602fc0a982f8805b000419e833b040d006e0008029039e0cf419d850300ee00b40008077067a009c19d84a9036a14dc16b80090222006c09081f7002e0dec442818d107e196427584011079006e000833d0676010c281801b05e100260218008805b1314016820900da02042a740778f9e0002014c001019a13140218085067a01cc16b80770d9a1f7c058802880ef0004262833d06760bc415382a500ed0336021813e8197000426284e309ca01de02186cd000601dc02180850255005e00b8000818b03143f540c980020cf415840c7914e02e4452403d839e00f201ac1cf0069031641a83491071030e258818700c9030641e82ab0fd902fe05a86b0817b097c33a40bb84ba19d205cc2610ce902de1318674816b105433a40b3883619d2058c2690ce902be1a280b0815b0c1c34c40ab89961a62019c0d7006500fe23f803e80bb12a402e40a9898a21fa00ec01d0ce902961cf86988147190c0bc86de8017002c34c409f87d60fcc0324005800a158a02bc05704b1006e02b801a811b015c046408780ae021a04ec0570b25002e02b800a8133015c0d3409580ae0fb2047c05707cd022602b83288107015c3a8408180ae1eea03fc057061501f602b82be80d7015c035407b80ae1c3a03bc05703f501d602b84e680cb015c244403f80ae120c01f405b86ea1a6201ec00300790166112867480af124400040558e8a1a8a023c0d701b21732021c337000101060f285108077032433a40398926011c11540338ece1bc4054402f867a000200dc08509ee006c18a40118022176a015c10509ed00a642f87f9012a214a00ec075003900861e0822280030004359401f85ae0664442401d9116222412e87fe802b124c38b401180fa1932000c169002a052c04f85ed00221a640008088802b000434780110d3209fc2d6835f0e650046008814b02d20004040868e8023007422384cb0926000434780210caa020c0088015011e09cc31786b50a5a1a8a008c0210caa060c24e808302d20004008801f0d6a15142ff81db0b5a10ac47a401f82d20dd400e849300021a3c01581c1052a099c00f86a2804305a41ba801d0926000401085ed0022094c14a80290d4600bc35a802b0962070402a8666805f00a4351800102d209fc2d680210bda004410583750d1e126430d838506ae026436680b6805300040b4827f0042004412982950b6e07fc1ba801d088e132c249854d0cce00a403b86b480530d4401d402182d209fc2d6859b0a8e0dd400e80010d1e005404f862f025e008413e843708c211a413381cb0f961a8a010c00104da0b1435a80450b910076355801d0d4612fc01c80010d1e09fc2d6858f0a9100760b480010d1e0d9426a85c6800305a4000868106661a8c1b383128003000400e84d50042015c35a402180421a6400e86ab000205a424a802b09921eec317827f0b5a166c3b581d6804300740b484d506661a8c1ae85c680030074355837f092a000401084d500b21ad4017866703820bbc317844f025e010c0b8401d803a08dc0b4827f0b5a083c03f83d901f20054317809f00661ad404786fb02850076199801d00f208dc0b484470bda0dfc3518369008209fc12485ad070a082c05b80bb013200a42d2871080b30aec2f683690b91015e0b485450b5a166c2c7849900661aac2b5812d008500ce199823700fe0f6407c80150c5e12540b485450b56232c2d6859b0a8e083c35185ff038a) (ReplayFast.packedGroup 4 0xa94029800d00e900160648031079600cc012801b099201fc0208017002a02bc01b8035019200bc05a801506120c7c18e803f0026002c0248021016e001445640378192132401883cb00fe010401980af004a006c00b802f002a00dc18f831d005a002c0248197018e047c4574037819200c41e58017002a00d603d819306b500ce06480a5015a011a00dc4c90066084c02780ad0185005e0648031002a132400d80ff055e00fc0228017077e0ee404140178192005400d82af006203fc0178009002e00f402180290992007401a80cf0646064401d803900f900c6064801500aa006c018803680ab032400a8055005a0c8c18e802b02410156064801501410106014804080a3021436688570fbe04a4425404d8192065c08d404b8062014a022c0c90992007404e8045005703242648197011a00aa00cc019019100ee06480150075000600080ae8093002c05c804b117e230c1a4886c808f00b40c8807a808b064c04a4005800a028a000c047000100c60028030807b00144b1403580be0002006c005001900ce3988000805b1734000402b8b7e0002014c4fd000100762558000803700140be4019800a06da00ac4c5000100460028666801f000400e840f098a02a408380bb10f9002e060800b017a0312005c831105a0d243f440098676)) (q (ReplayFast.packedGroup 3 0x2c05986ab0772000c3fb80050012015a005c00d003201e4005400f80021ad435880bf08a2115c447400d80021ad4008802f004e156c3b1400180020062005c01f019100260cb80c8800f0054064400583220322000c0c900120014000819700560c74016400581920c9c0cc802c80030074004800f0662003406480150086002c0178005000e029400082b90046012c090400f8192002c021802f000a0ae400a8321009a1602006c0c9008600bc005800505720054028400b801200bc0074009819200bc01484c90646086c0448191005900160188041005e002401484c907960f4403f80eb006602bc00282f10552) (ReplayFast.packedGroup 0 0x1c00180010d6a07640084003803200740178027001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16376 : (runProg 6 (evenMask 217) (s16376,get4 s16376 0) p16376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h56 h64 h68 h76 h80 h84 h87 h90 h93 h107 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5337 u26 26) u56 56) u90 90) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s16376 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6793 u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1654,Z2659,Z5000⟩,⟨⟨Z484,(R (R (R Z7448 u16 16) u28 28) u80 80),Z484,Z484⟩,(R u53 Z1879 53),(R u121 Z2960 121),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2115 121),(R u126 Z3294 126),(R (R Z5787 u56 56) u120 120)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R u126 Z2393 126),Z3756,Z6424⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6846 u28 28) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1712,Z2695,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R Z621 u5 5),Z7586,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1954,(R u57 Z3031 57),(R (R Z5398 u26 26) u90 90)⟩,⟨(R u20 Z977 20),(R u108 (R u107 Z2219 107) 108),Z3385,Z6060⟩,⟨Z1379,(R u107 Z2440 107),Z3809,Z6500⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6917 u16 16) u80 80),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1760,(R u62 (R u53 Z2781 53) 62),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R Z700 u80 80),Z7825,(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1990 7),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5461 u56 56) u120 120)⟩,⟨Z1092,(R u108 Z2280 108),Z3528,Z6248⟩,⟨(R u29 Z1459 29),(R u121 Z2548 121),Z3875,Z6584⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z7197 u16 16) u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1825,(R u57 Z2939 57),(R (R Z5344 u26 26) u90 90)⟩,⟨(R u1 Z814 1),Z2030,(R u126 Z3207 126),Z5692⟩,⟨Z1128,(R u62 Z2356 62),Z3642,(R (R Z6348 u16 16) u80 80)⟩,⟨Z1586,Z2630,(R (R Z4941 u26 26) u90 90),(R (R Z6738 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6807 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1658 u80 80),Z2663,Z5005⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z7466 u16 16) u80 80),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R Z1919 u69 69),(R u121 Z2964 121),(R (R Z5375 u26 26) u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 (R u107 Z2123 107) 121),Z3319,(R (R Z5836 u56 56) u120 120)⟩,⟨(R (R Z1282 u90 90) u93 93),Z2404,Z3763,Z6448⟩⟩,⟨⟨⟨Z247,(R Z6858 u68 68),Z247,Z247⟩,Z1741,(R (R Z2718 u84 84) u120 120),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z7641,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1963,(R u121 (R u107 Z3047 107) 121),(R (R Z5403 u26 26) u90 90)⟩,⟨(R u20 Z986 20),(R u108 (R u107 Z2223 107) 108),Z3425,Z6100⟩,⟨Z1388,Z2454,Z3854,Z6516⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6990,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1765,(R u126 Z2816 126),(R (R Z5315 u26 26) u90 90)⟩,⟨Z705,(R u7 Z1996 7),(R u126 (R u121 Z3151 121) 126),(R (R Z5491 u56 56) u120 120)⟩,⟨Z1105,Z2310,Z3593,Z6292⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z2592,Z3879,Z6628⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z7301 u16 16) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1834,(R u57 Z2946 57),(R (R Z5350 u26 26) u90 90)⟩,⟨(R u65 Z845 65),(R Z2054 u56 56),Z3211,Z5716⟩,⟨(R u7 Z1139 7),(R u62 Z2364 62),Z3663,(R Z6364 u28 28)⟩,⟨(R (R Z1601 u87 87) u93 93),Z2642,(R (R Z4946 u26 26) u90 90),(R Z6772 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6829 u28 28) u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z1672 1),Z2674,Z5013⟩,⟨⟨(R u107 Z538 107),Z7490,(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1923 u69 69) u117 117),(R u126 (R u121 Z2992 121) 126),(R (R Z5380 u26 26) u90 90)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z2157 u44 44),Z3339,(R (R (R Z5972 u16 16) u68 68) u80 80)⟩,⟨Z1368,Z2429,Z3778,Z6464⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6866 u68 68),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1750,(R (R u53 Z2740 53) u61 61),(R (R Z5219 u56 56) u120 120)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z7739 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1974,(R u121 Z3057 121),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R u107 Z2241 107),Z3451,Z6188⟩,⟨Z1392,(R Z2504 u80 80),Z3861,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z7073 u16 16) u80 80),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,(R (R Z1791 u3 3) u43 43),(R u53 Z2836 53),(R (R Z5320 u26 26) u90 90)⟩,⟨(R u7 Z723 7),(R u71 Z2012 71),(R u126 Z3195 126),Z5502⟩,⟨Z1118,Z2342,Z3610,(R (R Z6308 u16 16) u80 80)⟩,⟨(R u126 Z1546 126),Z2605,Z3883,Z6652⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z7409 u16 16) u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1847,(R u121 Z2952 121),(R (R Z5356 u26 26) u90 90)⟩,⟨(R u65 Z853 65),(R Z2077 u120 120),(R (R Z3234 u61 61) u64 64),(R (R Z5735 u56 56) u120 120)⟩,⟨(R u7 Z1146 7),(R u126 Z2377 126),Z3707,Z6384⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2647,(R (R Z4951 u26 26) u90 90),(R (R (R Z6780 u16 16) u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6841 u28 28) u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z1698 65),(R u20 Z2681 20),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z599,(R Z7512 u28 28),Z599,Z599⟩,Z1934,(R u57 Z3019 57),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z971 20),(R u108 Z2177 108),Z3375,(R (R Z6044 u16 16) u80 80)⟩,⟨Z1373,Z2435,Z3801,Z6484⟩⟩,⟨⟨⟨Z290,(R Z6875 u68 68),Z290,Z290⟩,Z1756,(R (R u53 Z2745 53) u61 61),Z5262⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z7798,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,(R u7 Z1981 7),Z3071,Z5435⟩,⟨Z1077,(R u108 (R u107 Z2273 107) 108),Z3458,Z6216⟩,⟨(R (R Z1442 u84 84) u90 90),(R u121 Z2535 121),Z3866,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7093,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1819,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z5326 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R u71 Z2019 71),(R u126 Z3201 126),Z5631⟩,⟨Z1124,Z2347,Z3615,(R (R Z6324 u16 16) u80 80)⟩,⟨(R u29 Z1557 29),Z2611,Z4929,Z6680⟩⟩,⟨⟨⟨Z440,(R (R Z7442 u16 16) u80 80),Z440,Z440⟩,(R u108 Z1861 108),(R u121 Z2956 121),(R (R Z5363 u26 26) u90 90)⟩,⟨Z864,(R Z2081 u120 120),Z3260,(R (R Z5765 u56 56) u120 120)⟩,⟨(R u20 Z1193 20),(R u126 Z2386 126),Z3713,Z6408⟩,⟨Z1641,Z2652,Z4981,(R (R (R Z6785 u16 16) u68 68) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6795 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1655 u80 80),Z2660,Z5001⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z7451 u16 16) u28 28) u80 80),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1893 u5 5),(R u121 Z2961 121),(R (R Z5371 u26 26) u90 90)⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2117 121),(R u126 Z3303 126),(R (R Z5820 u56 56) u120 120)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u126 Z2394 126),Z3759,Z6428⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6847 u28 28) u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1724,(R (R Z2714 u84 84) u120 120),Z5050⟩,⟨⟨Z629,(R Z7595 u28 28),Z629,Z629⟩,Z1957,(R u57 Z3033 57),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z980 20),(R u108 (R u107 Z2220 107) 108),Z3386,Z6068⟩,⟨Z1381,(R u107 Z2444 107),Z3823,Z6504⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R Z6936 u16 16) u28 28) u80 80),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1761,(R u62 Z2789 62),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R Z701 u80 80),Z7830,(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1992 7),Z3102,(R (R Z5470 u56 56) u120 120)⟩,⟨(R Z1098 u30 30),(R u108 (R Z2294 u76 76) 108),Z3579,Z6264⟩,⟨(R u29 Z1461 29),(R Z2556 u117 117),Z3876,Z6592⟩⟩,⟨⟨⟨Z387,(R (R Z7200 u16 16) u80 80),Z387,Z387⟩,Z1828,(R u57 Z2940 57),(R (R Z5345 u26 26) u90 90)⟩,⟨(R u1 Z823 1),Z2041,(R u126 Z3208 126),Z5709⟩,⟨(R u7 Z1132 7),(R u62 Z2358 62),Z3644,Z6352⟩,⟨Z1589,Z2632,(R (R Z4942 u26 26) u90 90),(R Z6746 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6808 u28 28) u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1659,Z2664,Z5006⟩,⟨⟨Z493,(R (R Z7472 u16 16) u80 80),Z493,Z493⟩,(R (R Z1920 u69 69) u117 117),(R u62 (R u57 Z2966 57) 62),(R (R Z5376 u26 26) u90 90)⟩,⟨(R u20 Z926 20),(R u121 (R u107 Z2125 107) 121),Z3322,Z5846⟩,⟨Z1341,Z2405,Z3764,Z6452⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6861 u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1743,(R u53 Z2723 53),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R Z647 u69 69),(R Z7695 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1971,(R u121 Z3048 121),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z989 20),(R u108 (R u107 Z2224 107) 108),Z3434,(R (R Z6109 u16 16) u80 80)⟩,⟨Z1389,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3858,Z6524⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7068 u16 16) u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1787 u3 3) u43 43),(R u126 Z2818 126),(R (R Z5316 u26 26) u90 90)⟩,⟨(R u7 Z716 7),(R u7 Z1997 7),(R u126 (R u121 Z3156 121) 126),Z5493⟩,⟨Z1113,(R Z2320 u61 61),Z3594,(R (R Z6296 u16 16) u80 80)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z2596,Z3880,Z6632⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z7302 u16 16) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1837,(R (R u57 Z2948 57) u61 61),(R (R Z5351 u26 26) u90 90)⟩,⟨(R u65 Z847 65),(R Z2055 u56 56),Z3231,Z5725⟩,⟨(R u7 Z1141 7),(R u62 Z2365 62),Z3665,Z6368⟩,⟨(R (R Z1603 u87 87) u93 93),Z2643,(R (R Z4947 u26 26) u90 90),(R Z6774 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6837 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u65 Z1692 65),(R u20 Z2675 20),Z5014⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z7491 u28 28),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1924,(R u126 (R u121 Z2996 121) 126),(R (R Z5381 u26 26) u90 90)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z2159 u44 44),Z3341,(R (R Z5992 u28 28) u68 68)⟩,⟨Z1369,Z2430,Z3780,Z6468⟩⟩,⟨⟨⟨Z287,(R Z6867 u68 68),Z287,Z287⟩,Z1752,(R (R u53 Z2741 53) u61 61),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z652,(R Z7741 u28 28),Z652,Z652⟩,Z1975,(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u108 (R u107 Z2269 107) 108),Z3452,Z6200⟩,⟨Z1393,Z2507,Z3862,(R Z6544 u28 28)⟩⟩,⟨⟨⟨Z334,(R (R Z7074 u16 16) u80 80),Z334,Z334⟩,(R u107 Z1799 107),(R u53 Z2837 53),(R (R Z5321 u26 26) u90 90)⟩,⟨(R u7 Z725 7),(R u71 Z2013 71),(R u126 Z3197 126),Z5610⟩,⟨Z1119,Z2344,Z3611,(R (R (R Z6312 u16 16) u28 28) u80 80)⟩,⟨(R (R Z1547 u90 90) u93 93),Z2607,Z3886,Z6656⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z7412 u16 16) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1850,(R u121 Z2953 121),(R (R Z5357 u26 26) u90 90)⟩,⟨(R u65 Z854 65),Z2078,Z3257,Z5737⟩,⟨(R u7 Z1148 7),(R u126 Z2380 126),Z3708,Z6392⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2648,(R (R Z4963 u56 56) u120 120),(R (R (R Z6782 u16 16) u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6842 u28 28) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1701 65),(R u20 Z2682 20),Z5036⟩,⟨⟨Z606,Z7520,Z606,Z606⟩,Z1951,(R u57 Z3020 57),(R (R Z5395 u26 26) u90 90)⟩,⟨(R u20 Z973 20),Z2187,Z3380,Z6048⟩,⟨Z1374,Z2437,Z3803,Z6488⟩⟩,⟨⟨⟨Z292,(R Z6876 u68 68),Z292,Z292⟩,Z1757,Z2772,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z7801,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,(R u7 Z1984 7),(R (R Z3092 u44 44) u64 64),Z5437⟩,⟨Z1079,(R u108 (R u107 Z2274 107) 108),Z3501,Z6224⟩,⟨(R (R Z1443 u76 76) u90 90),(R u121 Z2541 121),Z3868,Z6572⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7126,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1821,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R Z5340 u26 26) u90 90)⟩,⟨(R u71 Z748 71),(R u71 Z2021 71),(R u126 Z3202 126),Z5637⟩,⟨Z1125,Z2348,Z3616,(R (R Z6328 u16 16) u80 80)⟩,⟨(R u29 Z1566 29),Z2612,(R (R Z4937 u26 26) u90 90),Z6688⟩⟩,⟨⟨⟨(R u12 Z451 12),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u12 Z451 12),(R u12 Z451 12)⟩,(R Z1867 u68 68),(R u121 Z2957 121),(R (R Z5365 u26 26) u90 90)⟩,⟨(R u20 Z877 20),(R Z2082 u120 120),Z3263,(R (R Z5771 u56 56) u120 120)⟩,⟨Z1222,(R u126 Z2388 126),Z3715,(R Z6412 u28 28)⟩,⟨Z1643,Z2655,Z4984,(R (R (R Z6786 u16 16) u68 68) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z6796 u28 28) u68 68),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1656 u80 80),Z2661,Z5002⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z7459 u16 16) u80 80),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1899,(R u121 Z2962 121),(R (R Z5372 u26 26) u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2119 121),(R u126 Z3306 126),(R (R Z5829 u56 56) u120 120)⟩,⟨(R u121 Z1276 121),Z2401,Z3760,Z6432⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6854 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1726,(R (R Z2715 u84 84) u120 120),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z632,Z7616,Z632,Z632⟩,Z1961,(R u121 Z3045 121),(R (R Z5401 u26 26) u90 90)⟩,⟨(R u20 Z982 20),(R u108 (R u107 Z2221 107) 108),Z3388,Z6076⟩,⟨Z1384,(R u107 Z2446 107),Z3830,Z6508⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6957,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1762,(R u62 Z2790 62),(R (R Z5311 u56 56) u120 120)⟩,⟨(R Z702 u80 80),(R u7 Z1993 7),(R u108 Z3117 108),(R (R Z5485 u56 56) u120 120)⟩,⟨(R Z1101 u30 30),Z2295,Z3589,Z6268⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z2581,Z3877,Z6596⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7255 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1830,(R u57 Z2941 57),(R (R Z5346 u26 26) u90 90)⟩,⟨(R u65 Z840 65),Z2052,(R u126 Z3209 126),Z5710⟩,⟨(R u7 Z1135 7),(R u62 Z2360 62),Z3645,Z6356⟩,⟨Z1598,Z2635,(R (R Z4944 u26 26) u90 90),(R (R Z6754 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6816 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z1663 1),Z2665,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z7481 u16 16) u80 80),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R (R Z1921 u69 69) u117 117),(R u62 (R u57 Z2970 57) 62),(R (R Z5377 u26 26) u90 90)⟩,⟨(R Z943 u3 3),(R u121 Z2126 121),Z3328,(R (R Z5851 u56 56) u120 120)⟩,⟨Z1358,(R Z2427 u43 43),Z3775,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6863 u68 68),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1744,(R u53 Z2729 53),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z7713,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1972,(R u121 Z3055 121),(R (R Z5406 u26 26) u90 90)⟩,⟨Z1023,(R u108 (R u107 Z2225 107) 108),Z3439,(R (R Z6112 u16 16) u80 80)⟩,⟨Z1390,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3859,Z6532⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7071 u16 16) u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1788 u3 3),(R (R Z2821 u117 117) u120 120),(R (R Z5317 u26 26) u90 90)⟩,⟨(R u7 Z719 7),(R u71 Z2007 71),(R u62 Z3191 62),Z5498⟩,⟨Z1114,Z2336,Z3596,(R (R Z6300 u16 16) u80 80)⟩,⟨(R u126 Z1541 126),Z2598,Z3881,Z6636⟩⟩,⟨⟨⟨(R u65 Z422 65),Z7381,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1845,(R u121 Z2949 121),(R (R Z5352 u26 26) u90 90)⟩,⟨(R u65 Z849 65),Z2061,(R (R Z3232 u61 61) u64 64),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u7 Z1143 7),(R u62 Z2367 62),Z3689,Z6376⟩,⟨(R (R Z1605 u87 87) u93 93),Z2644,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R Z6777 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6839 u28 28) u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z1694 65),(R u20 Z2676 20),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u12 Z548 12),Z7499,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1927,(R u126 (R u121 Z2997 121) 126),(R (R Z5390 u26 26) u90 90)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z2162 u44 44),Z3372,(R Z6008 u68 68)⟩,⟨Z1370,(R u107 Z2433 107),Z3782,Z6472⟩⟩,⟨⟨⟨Z288,(R Z6869 u68 68),Z288,Z288⟩,Z1754,(R (R u53 Z2743 53) u61 61),Z5258⟩,⟨⟨Z657,(R Z7743 u28 28),Z657,Z657⟩,Z1976,(R u121 Z3059 121),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u108 (R u107 Z2270 107) 108),Z3454,Z6208⟩,⟨Z1427,(R u57 (R u53 Z2512 53) 57),Z3863,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7077 u16 16) u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u107 Z1805 107),Z2868,(R (R (R (R Z5324 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u71 Z742 71),(R u71 Z2016 71),(R u126 Z3198 126),(R (R Z5614 u56 56) u120 120)⟩,⟨Z1121,Z2345,Z3613,(R (R Z6313 u16 16) u80 80)⟩,⟨Z1553,Z2608,(R (R Z4921 u26 26) u90 90),Z6664⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u108 Z1852 108),(R u121 Z2954 121),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z856 65),(R Z2079 u120 120),Z3258,(R (R Z5740 u56 56) u120 120)⟩,⟨(R u7 Z1149 7),(R u126 Z2382 126),Z3710,Z6400⟩,⟨Z1634,Z2649,Z4979,(R (R (R (R Z6783 u16 16) u28 28) u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6843 u28 28) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1704 65),(R u20 Z2686 20),Z5041⟩,⟨⟨(R u29 Z609 29),(R Z7529 u28 28),(R u29 Z609 29),(R u29 Z609 29)⟩,Z1952,(R u57 Z3022 57),(R (R Z5396 u26 26) u90 90)⟩,⟨(R u20 Z974 20),(R u108 (R u107 Z2216 107) 108),Z3382,Z6052⟩,⟨Z1375,(R u107 Z2438 107),Z3805,Z6492⟩⟩,⟨⟨⟨Z293,(R Z6881 u68 68),Z293,Z293⟩,Z1758,(R u62 (R u53 Z2777 53) 62),Z5287⟩,⟨⟨Z683,Z7810,Z683,Z683⟩,(R u7 Z1986 7),(R (R Z3093 u28 28) u64 64),(R (R Z5440 u56 56) u120 120)⟩,⟨Z1082,(R u108 (R u107 Z2276 107) 108),Z3503,Z6232⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u121 Z2542 121),Z3873,Z6576⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1822,(R (R Z2876 u87 87) u120 120),(R (R Z5341 u26 26) u90 90)⟩,⟨(R u71 Z751 71),(R u71 Z2022 71),(R u126 Z3203 126),Z5642⟩,⟨Z1126,(R u62 Z2351 62),Z3619,(R (R Z6332 u16 16) u80 80)⟩,⟨Z1578,Z2613,(R (R Z4939 u26 26) u90 90),Z6708⟩⟩,⟨⟨⟨(R u12 Z453 12),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1871,(R u121 Z2958 121),(R (R Z5366 u26 26) u90 90)⟩,⟨Z897,(R u57 Z2089 57),(R u126 Z3291 126),(R (R Z5780 u56 56) u120 120)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R u126 Z2390 126),Z3733,Z6416⟩,⟨Z1650,Z2657,Z4985,(R (R (R Z6788 u16 16) u68 68) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6804 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1657 u80 80),Z2662,Z5004⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z7461 u16 16) u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1902,(R u121 Z2963 121),(R (R Z5374 u26 26) u90 90)⟩,⟨(R Z915 u90 90),(R u121 (R u107 Z2121 107) 121),(R Z3315 u120 120),Z5831⟩,⟨(R u121 Z1277 121),Z2403,Z3762,Z6440⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z6856 u68 68),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1729,(R (R Z2717 u84 84) u120 120),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z638,Z7625,Z638,Z638⟩,Z1962,(R u121 Z3046 121),(R (R Z5402 u26 26) u90 90)⟩,⟨(R u20 Z983 20),(R u108 (R u107 Z2222 107) 108),Z3390,Z6084⟩,⟨Z1386,Z2451,Z3839,Z6512⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6980,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1764,(R u126 Z2815 126),(R (R Z5314 u26 26) u90 90)⟩,⟨(R Z704 u80 80),(R u7 Z1995 7),Z3119,Z5487⟩,⟨Z1103,Z2308,Z3591,Z6272⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z2582,Z3878,Z6600⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1831,(R u57 Z2945 57),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z843 65),(R Z2053 u56 56),(R u126 Z3210 126),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R u62 Z2362 62),Z3651,Z6360⟩,⟨(R (R Z1600 u87 87) u93 93),Z2640,(R (R Z4945 u26 26) u90 90),(R Z6762 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6819 u28 28) u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z1666 1),Z2666,Z5011⟩,⟨⟨(R u107 Z535 107),(R (R Z7488 u16 16) u80 80),(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R Z1922 u69 69) u117 117),(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z958,(R u121 Z2128 121),Z3337,Z5906⟩,⟨(R Z1363 u28 28),(R u107 Z2428 107),Z3776,Z6460⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6864 u68 68),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1746,(R u53 Z2735 53),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z7725,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,Z1973,(R u121 (R u107 Z3056 107) 121),(R (R Z5407 u26 26) u90 90)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u107 Z2233 107),Z3443,(R (R Z6176 u16 16) u80 80)⟩,⟨Z1391,(R u108 Z2485 108),Z3860,(R Z6533 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1790 u3 3) u43 43),Z2825,(R (R Z5319 u26 26) u90 90)⟩,⟨(R u7 Z720 7),(R u71 Z2010 71),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5500 u56 56) u120 120)⟩,⟨Z1116,Z2339,Z3609,(R (R Z6304 u16 16) u80 80)⟩,⟨(R u126 Z1542 126),Z2602,Z3882,Z6644⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z7398 u16 16) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u108 Z1846 108),(R u121 Z2951 121),(R (R Z5355 u26 26) u90 90)⟩,⟨(R u65 Z851 65),Z2071,(R (R Z3233 u61 61) u64 64),Z5732⟩,⟨(R u7 Z1145 7),(R u62 Z2368 62),Z3696,Z6380⟩,⟨Z1606,Z2646,(R (R Z4950 u26 26) u90 90),(R (R (R Z6779 u16 16) u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6840 u28 28) u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1695 65),Z2680,Z5020⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),Z7510,(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,Z1928,Z3018,(R (R Z5391 u26 26) u90 90)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z2167,Z3373,(R Z6024 u68 68)⟩,⟨Z1372,(R u107 Z2434 107),Z3789,Z6476⟩⟩,⟨⟨⟨Z289,(R Z6872 u68 68),Z289,Z289⟩,Z1755,(R (R u53 Z2744 53) u61 61),Z5260⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z7749 u28 28),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,Z1977,(R u121 (R u107 Z3060 107) 121),(R (R Z5417 u26 26) u90 90)⟩,⟨Z1076,(R u108 (R u107 Z2271 107) 108),Z3456,Z6212⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u57 (R u53 Z2518 53) 57),Z3864,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z7080 u16 16) u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1814 u67 67),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z5325 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u71 Z2018 71),(R u126 Z3199 126),(R (R Z5629 u56 56) u120 120)⟩,⟨Z1123,Z2346,Z3614,(R (R Z6316 u16 16) u80 80)⟩,⟨(R u29 Z1554 29),Z2610,Z4926,Z6672⟩⟩,⟨⟨⟨Z436,(R (R Z7421 u16 16) u80 80),Z436,Z436⟩,(R u108 Z1858 108),(R u121 Z2955 121),(R (R Z5361 u26 26) u90 90)⟩,⟨Z859,(R Z2080 u120 120),Z3259,Z5761⟩,⟨Z1182,(R u126 Z2384 126),Z3712,Z6404⟩,⟨Z1637,Z2651,Z4980,(R (R (R Z6784 u16 16) u68 68) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6845 u28 28) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1706,Z2694,Z5046⟩,⟨⟨(R u29 Z615 29),(R Z7578 u28 28),(R u29 Z615 29),(R u29 Z615 29)⟩,Z1953,(R u57 Z3029 57),(R (R Z5397 u26 26) u90 90)⟩,⟨(R u20 Z976 20),(R u108 (R u107 Z2217 107) 108),Z3384,Z6056⟩,⟨Z1376,(R u107 Z2439 107),Z3806,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6883 u68 68),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1759,(R u62 (R u53 Z2780 53) 62),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R Z699 u80 80),Z7821,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1987 7),(R (R (R Z3094 u28 28) u44 44) u64 64),Z5441⟩,⟨Z1088,(R u108 Z2279 108),Z3506,(R (R Z6236 u16 16) u80 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2547 121),Z3874,Z6580⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z7194 u16 16) u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1824,(R (R Z2877 u87 87) u117 117),(R (R Z5342 u26 26) u90 90)⟩,⟨Z811,(R u71 Z2023 71),(R u126 Z3206 126),(R (R Z5644 u56 56) u120 120)⟩,⟨Z1127,(R u62 Z2354 62),Z3620,(R (R Z6340 u16 16) u80 80)⟩,⟨Z1585,Z2625,(R (R Z4940 u26 26) u90 90),(R (R (R Z6733 u16 16) u68 68) u80 80)⟩⟩,⟨⟨⟨Z473,(R (R (R Z7446 u16 16) u28 28) u80 80),Z473,Z473⟩,Z1876,(R u121 Z2959 121),(R (R Z5367 u26 26) u90 90)⟩,⟨Z909,(R u121 (R u107 Z2112 107) 121),(R u126 Z3293 126),Z5782⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R u126 Z2391 126),Z3754,Z6420⟩,⟨(R Z1653 u80 80),Z2658,(R (R Z4988 u56 56) u120 120),(R (R (R Z6791 u16 16) u68 68) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16376 ok16376)
