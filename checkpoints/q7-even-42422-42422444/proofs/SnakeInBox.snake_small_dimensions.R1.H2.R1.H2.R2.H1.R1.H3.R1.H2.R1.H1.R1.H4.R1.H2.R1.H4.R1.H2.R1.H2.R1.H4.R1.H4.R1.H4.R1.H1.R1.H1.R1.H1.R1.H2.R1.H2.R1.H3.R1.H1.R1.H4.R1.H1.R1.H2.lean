import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s24730 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119859250413626) (lf 90117) (lf 90117)) (node (lf 837769598262853778) (lf 134702523744288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254830104774) (lf 8781532975879558823974) (lf 135254830104774) (lf 135254830104774)) (lf 3293453)) (node (node (lf 147335430619140) (lf 981886984891613242) (lf 147335430619140) (lf 147335430619140)) (node (lf 1153027620231151776) (lf 134705074077790) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7181475939) (lf 3244369)) (node (node (lf 12416458905) (lf 8265096210403906191418) (lf 12416458905) (lf 12416458905)) (node (lf 48933703852103) (lf 6051252706886319079432) (lf 48933703852103) (lf 48933703852103)) (lf 860261) (lf 15033171979)) (node (node (lf 1351717) (lf 1130493675550572552) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 8559982885914686996500) (lf 1695823) (lf 1695823)) (lf 2040053) (lf 94568201568280))) (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (node (lf 12819292339) (lf 1130507971080994852) (lf 12819292339) (lf 12819292339)) (node (lf 6376087627) (lf 936856486981271620) (lf 6376087627) (lf 6376087627)) (lf 3277083)) (node (node (lf 1433759) (lf 1026920777309929524) (lf 1433759) (lf 1433759)) (node (lf 1613893) (lf 1103496271069052996) (lf 1613893) (lf 1613893)) (lf 128108474425509) (lf 3457381)) (node (node (lf 8043618172539877081226) (lf 7822338331533634011208) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912455614661) (lf 7305658325498614562824) (lf 114912455614661) (lf 114912455614661)) (lf 136355080077512) (lf 12886040628)) (node (node (lf 126455515504802) (lf 134699301928968) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966972619) (lf 8560036929110215540756) (lf 14966972619) (lf 14966972619)) (lf 2039929) (lf 8412670144302153367576))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (node (lf 1414164371814629418) (lf 1130511269750145062) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745549) (lf 999906875724726340) (lf 745549) (lf 745549)) (lf 3522869)) (node (node (lf 14161191059) (lf 1035944469373550644) (lf 14161191059) (lf 14161191059)) (node (lf 125907840344261) (lf 138002265997386) (lf 125907840344261) (lf 125907840344261)) (lf 108203214782563847118798886) (lf 3482023)) (node (node (lf 1826975) (lf 1008918473831350348) (lf 1826975) (lf 1826975)) (node (lf 50033081294923) (lf 1071957875511640072) (lf 50033081294923) (lf 50033081294923)) (lf 69826438324303) (lf 136352327884920)) (node (node (lf 1342130965958639626) (lf 1130511268005314572) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 941365585509941392) (lf 828753601236353050) (lf 941365585509941392) (lf 941365585509941392)) (lf 2105581) (lf 14228488276))) (node (node (node (lf 110511187435657) (lf 126459138850916) (lf 110511187435657) (lf 110511187435657)) (node (lf 1432179320012849182) (lf 1130514568553513002) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1843297) (lf 3227973)) (node (node (lf 12282175635) (lf 954863183674900534) (lf 12282175635) (lf 12282175635)) (node (lf 98531217785703672605851654) (lf 1103509466953613406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805189808295) (lf 3441023)) (node (node (lf 1008911880453079184) (lf 1035947769519194202) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1679437) (lf 6272559594774731063308) (lf 1679437) (lf 1679437)) (lf 2023669) (lf 10200973336)) (node (node (lf 11745452199) (lf 1130491477735243802) (lf 11745452199) (lf 11745452199)) (node (lf 5973385285) (lf 1044936279626416164) (lf 5973385285) (lf 5973385285)) (lf 3318163) (lf 15435874356)))) (node (node (node (node (lf 155655) (lf 136351925076026) (lf 155655) (lf 155655)) (node (lf 169328347742228) (lf 1130514567882424352) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426865737) (lf 8781541983078813581350) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 112711552835717) (lf 123158188621920) (lf 112711552835717) (lf 112711552835717)) (node (lf 4765294659) (lf 134706147819630) (lf 4765294659) (lf 4765294659)) (lf 15369789603) (lf 3211609)) (node (node (lf 101715094446217) (lf 981886981804605498) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166964745) (lf 6272631650169745866760) (lf 48933166964745) (lf 48933166964745)) (lf 991337) (lf 15436177510)) (node (node (lf 125905692565637) (lf 134702523547656) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 8560009907512451268628) (lf 7449747535) (lf 7449747535)) (lf 8523817079) (lf 83569997676568))) (node (node (node (lf 1089541) (lf 13422641224) (lf 1089541) (lf 1089541)) (node (lf 106115288719513) (lf 1103496268921569316) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909905947) (lf 1071965575314260038) (lf 52232909905947) (lf 52232909905947)) (lf 3277089)) (node (node (lf 9731940489) (lf 109964048269364) (lf 9731940489) (lf 9731940489)) (node (lf 55531042086981) (lf 1103509465208782916) (lf 55531042086981) (lf 55531042086981)) (lf 128108474179749) (lf 3424615)) (node (node (lf 6375612447) (lf 8486529204579442917448) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614601) (lf 8191102041038283653128) (lf 114912455614601) (lf 114912455614601)) (lf 1630363545429098538) (lf 900819985864507399)) (node (node (lf 319525) (lf 1103509461182251016) (lf 319525) (lf 319525)) (node (lf 16040845519) (lf 1044936278552674324) (lf 16040845519) (lf 16040845519)) (lf 206716307046488) (lf 954846692342661144))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 102816351084699) (lf 1130514568285077542) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 8560226107782356140102) (lf 1826911) (lf 1826911)) (lf 3473719)) (node (node (lf 14161240211) (lf 1117018059967332404) (lf 14161240211) (lf 14161240211)) (node (lf 125908377247941) (lf 134704133767248) (lf 125908377247941) (lf 125908377247941)) (lf 128108608643239) (lf 3375481)) (node (node (lf 158331889238040) (lf 9150621000632472748108) (lf 158331889238040) (lf 158331889238040)) (node (lf 99739700883462732043010058) (lf 882780299661443080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040706222) (lf 1117002668079775816)) (node (node (lf 783720904639398026) (lf 1103512759985618956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 828753601639006240) (lf 1745107) (lf 1745107)) (lf 1941693) (lf 1409130))) (node (node (node (lf 109961364447364) (lf 15435907174) (lf 109961364447364) (lf 109961364447364)) (node (lf 106115691405471) (lf 1130531061228175402) (lf 106115691405471) (lf 106115691405471)) (lf 53332689952801) (lf 3211591)) (node (node (lf 12282224787) (lf 1026920777712959542) (lf 12282224787) (lf 12282224787)) (node (lf 13490512067) (lf 6124949611188743929864) (lf 13490512067) (lf 13490512067)) (lf 9076843046387410583718) (lf 1409035)) (node (node (lf 2886000675) (lf 1117019159479009382) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (lf 2007219) (lf 109961363914776)) (node (node (lf 16040452263) (lf 134702523695130) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 855785095410728998) (lf 117112149942421) (lf 117112149942421)) (lf 3482023) (lf 12886392886)))) (node (node (node (node (lf 548883) (lf 14631305306) (lf 548883) (lf 548883)) (node (lf 1396180759832092722) (lf 1103503965234642976) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 53332287234073) (lf 8560226090190170095654) (lf 53332287234073) (lf 53332287234073)) (lf 3178773)) (node (node (lf 1216014782356865030) (lf 1008922876307046484) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 13624713411) (lf 1130514569895690302) (lf 13624713411) (lf 13624713411)) (lf 1876069) (lf 3162463)) (node (node (lf 50031738740763) (lf 109964048711752) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120437257) (lf 7305649318299359805448) (lf 44535120437257) (lf 44535120437257)) (lf 128108608659657) (lf 16644137080)) (node (node (lf 125355399856260) (lf 1103489669972656136) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 7305649324896429572116) (lf 6375989319) (lf 6375989319)) (lf 8523800631) (lf 7822257240352062128152))) (node (node (node (lf 4630585349) (lf 119860458373196) (lf 4630585349) (lf 4630585349)) (node (lf 105565532897432) (lf 1103509463061299236) (lf 105565532897432) (lf 105565532897432)) (node (lf 120410684874907) (lf 1044957171689521246) (lf 120410684874907) (lf 120410684874907)) (lf 3162411)) (node (node (lf 14026940553) (lf 12885934132) (lf 14026940553) (lf 14026940553)) (node (lf 97926681115943860034904068) (lf 1103496271203270726) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 9003074083391570215076) (lf 3441003)) (node (node (lf 10805829787) (lf 9150620998433449492552) (lf 10805829787) (lf 10805829787)) (node (lf 128106595131529) (lf 8191120055436793167880) (lf 128106595131529) (lf 128106595131529)) (lf 15906480301) (lf 105565598990347)) (node (node (lf 860199) (lf 1103463281961631756) (lf 860199) (lf 860199)) (node (lf 5436448841) (lf 882786896731209748) (lf 5436448841) (lf 5436448841)) (lf 1121531563521933496) (lf 1026904285038542872))) (node (node (node (lf 13221798021) (lf 14630600794) (lf 13221798021) (lf 13221798021)) (node (lf 9224218816401005428890) (lf 137999850078246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424664121374) (lf 1071971067906162768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522875)) (node (node (lf 117108257235091) (lf 981890284097585206) (lf 117108257235091) (lf 117108257235091)) (node (lf 8412670172896167502018) (lf 1103509466014089296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805324288199) (lf 3473785)) (node (node (lf 158336117121048) (lf 1008922871877861460) (lf 158336117121048) (lf 158336117121048)) (node (lf 113813212455107) (lf 8781541966586139164680) (lf 113813212455107) (lf 113813212455107)) (lf 909417) (lf 119855223881735)) (node (node (lf 95119232770189) (lf 1130493676355878932) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 882793493800976416) (lf 1794259) (lf 1794259)) (lf 1720444884563640382) (lf 12482723892))) (node (node (node (lf 221195) (lf 16644030584) (lf 221195) (lf 221195)) (node (lf 864796144299327646) (lf 134703329247300) (lf 864796144299327646) (lf 864796144299327646)) (lf 141302345375905) (lf 3342663)) (node (node (lf 18143619751945) (lf 900825491073204282) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503777987) (lf 828743704423596040) (lf 15503777987) (lf 15503777987)) (lf 7047274597) (lf 12483387450)) (node (node (lf 12013838499) (lf 1130480481410842632) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 8191020978444014092300) (lf 114912724082829) (lf 114912724082829)) (lf 2023603) (lf 125354526933016)) (node (node (lf 3691421747) (lf 1130512368456482842) (lf 3691421747) (lf 3691421747)) (node (lf 134154714382484) (lf 936849888703545382) (lf 134154714382484) (lf 134154714382484)) (lf 3211529) (lf 119858981978166)))) (node (node (node (node (lf 1335429) (lf 1572970) (lf 1335429) (lf 1335429)) (node (lf 12416639155) (lf 1130494776941264932) (lf 12416639155) (lf 12416639155)) (node (lf 12691900403601361141784) (lf 8781559999676346351658) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326229)) (node (node (lf 1695889) (lf 1117015864433901664) (lf 1695889) (lf 1695889)) (node (lf 14161600707) (lf 1130531062570352702) (lf 14161600707) (lf 14161600707)) (lf 13134550210374361710628) (lf 3342687)) (node (node (lf 85232590957989897410068490) (lf 1008926176184107098) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852041) (lf 8781388844198808289288) (lf 48933703852041) (lf 48933703852041)) (lf 136355080093924) (lf 12886311051)) (node (node (lf 10847144912192639614982) (lf 1103492968507588616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448519) (lf 7231871355800711905300) (lf 14027448519) (lf 14027448519)) (lf 16712130743) (lf 7822320290746845429784))) (node (node (node (lf 2483200005) (lf 13691076684) (lf 2483200005) (lf 2483200005)) (node (lf 136352328261784) (lf 134702523793446) (lf 136352328261784) (lf 136352328261784)) (node (lf 1126020317460381850) (lf 891820484265033796) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326251)) (node (node (lf 1812111379) (lf 1008916274136809524) (lf 1812111379) (lf 1812111379)) (node (lf 117111747289283) (lf 1103509465343000646) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616103) (lf 3375473)) (node (node (lf 1302683) (lf 9150539935839179931724) (lf 1302683) (lf 1302683)) (node (lf 8560226109437932765320) (lf 909828288926007304) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960527) (lf 123158187999239)) (node (node (lf 7046733833) (lf 1130494775330652172) (lf 7046733833) (lf 7046733833)) (node (lf 123709085556937) (lf 8191291198819703324692) (lf 123709085556937) (lf 123709085556937)) (lf 2105595) (lf 1409076))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (node (lf 12953559213) (lf 138001058709546) (lf 12953559213) (lf 12953559213)) (lf 15101321423) (lf 3350935)) (node (node (lf 116558434312338) (lf 900819989488533558) (lf 116558434312338) (lf 116558434312338)) (node (lf 8412670172895966150788) (lf 138003608223832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526567) (lf 3416479)) (node (node (lf 123708011454617) (lf 1035944470984310868) (lf 123708011454617) (lf 123708011454617)) (node (lf 927853687049044106) (lf 5682263784414951669772) (lf 927853687049044106) (lf 927853687049044106)) (lf 974947) (lf 126453166194790)) (node (node (lf 1062944631225090188) (lf 134700107235348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 747687704002871332) (lf 14698569875) (lf 14698569875)) (lf 17248821441) (lf 14227767348))) (node (node (node (lf 1269899) (lf 100067101720630) (lf 1269899) (lf 1269899)) (node (lf 106115691389089) (lf 138002266783818) (lf 106115691389089) (lf 106115691389089)) (lf 1153045214564843680) (lf 3293515)) (node (node (lf 10805780629) (lf 105565599383610) (lf 10805780629) (lf 10805780629)) (node (lf 44535120453701) (lf 666607517547266056) (lf 44535120453701) (lf 44535120453701)) (lf 860263) (lf 13422362631)) (node (node (lf 15235080355) (lf 1130488177992351752) (lf 15235080355) (lf 15235080355)) (node (lf 1062963875027697860) (lf 7305658327697637818380) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1859795) (lf 10201579544)) (node (node (lf 12282388643) (lf 1130531060154433562) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 1071957877524906022) (lf 16577716423) (lf 16577716423)) (lf 3178765) (lf 136351656640566))))) (node (node (node (node (node (lf 155653) (lf 123157785346106) (lf 155653) (lf 155653)) (node (lf 169328347856932) (lf 1130507970812559392) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287332425) (lf 7453376409769309945894) (lf 53332287332425) (lf 53332287332425)) (lf 3326221)) (node (node (lf 1207006482449645572) (lf 102266124976186) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1153027620231119008) (lf 138003608961118) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7181492323) (lf 3260753)) (node (node (lf 12416393353) (lf 954865382698156090) (lf 12416393353) (lf 12416393353)) (node (lf 57729796874311) (lf 6125039683181291503624) (lf 57729796874311) (lf 57729796874311)) (lf 66527500738633) (lf 15301640199)) (node (node (lf 6778298403) (lf 1103473177297993736) (lf 6778298403) (lf 6778298403)) (node (lf 5436465227) (lf 7674566191972782178324) (lf 5436465227) (lf 5436465227)) (lf 2007269) (lf 900803493190074392))) (node (node (node (lf 1597587) (lf 119860189937736) (lf 1597587) (lf 1597587)) (node (lf 12282388647) (lf 1103489671851704356) (lf 12282388647) (lf 12282388647)) (node (lf 6376087579) (lf 1044942878038360132) (lf 6376087579) (lf 6376087579)) (lf 3178785)) (node (node (lf 1695903) (lf 100062672109620) (lf 1695903) (lf 1695903)) (node (lf 46734412161093) (lf 134703328460868) (lf 46734412161093) (lf 46734412161093)) (lf 125909316706469) (lf 3539301)) (node (node (lf 1302559) (lf 8265096218100487585864) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 7453232278088559411208) (lf 128106595147973) (lf 128106595147973)) (lf 61030076801067) (lf 112155286732807)) (node (node (lf 126456052375714) (lf 137997836812296) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040714443) (lf 8781397857995132813332) (lf 16040714443) (lf 16040714443)) (lf 1693419988264484952) (lf 8486457120597125791768))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (node (lf 1414164371814629402) (lf 1103490771497566246) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794709) (lf 8560199086184591867974) (lf 794709) (lf 794709)) (lf 3359031)) (node (node (lf 1269907) (lf 116555346772020) (lf 1269907) (lf 1269907)) (node (lf 125908377215173) (lf 1130525565817438282) (lf 125908377215173) (lf 125908377215173)) (lf 108203214755541699262988326) (lf 3359091)) (node (node (lf 14966841503) (lf 8486529206778466173004) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 855758701897170952) (lf 58829979623499) (lf 58829979623499)) (lf 16040902862) (lf 12886040702)) (node (node (lf 10994736881380117200906) (lf 1130512367516958732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1008921229322190992) (lf 7305658335394219212826) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105533) (lf 14631141466))) (node (node (node (lf 83572548509828) (lf 15301689444) (lf 83572548509828) (lf 83572548509828)) (node (lf 1432213954964701214) (lf 1130517867088445482) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 6510338129) (lf 3260741)) (node (node (lf 1253523) (lf 9150539923744552026166) (lf 1253523) (lf 1253523)) (node (lf 12027736542807803314182) (lf 1130534363252768862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9076870068535266394310) (lf 3473791)) (node (node (lf 8265006124671624741008) (lf 9150612004428334268512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535388921925) (lf 828743704692031500) (lf 44535388921925) (lf 44535388921925)) (lf 2056437) (lf 100065759117336)) (node (node (lf 12819226795) (lf 1130493676758532122) (lf 12819226795) (lf 12819226795)) (node (lf 5973385237) (lf 828755801064947750) (lf 5973385237) (lf 5973385237)) (lf 3350935) (lf 868404)))) (node (node (node (node (lf 548871) (lf 13423345736) (lf 548871) (lf 548871)) (node (lf 1499191) (lf 1103496268653133856) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 8560199068592405823526) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 774698310208405636) (lf 125357211877476) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 5033730115) (lf 138004682702958) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 3227993)) (node (node (lf 101715631349897) (lf 1008908579568877626) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259986953) (lf 828752500516749320) (lf 57729259986953) (lf 57729259986953)) (lf 860233) (lf 868359)) (node (node (lf 94569074278532) (lf 138001058430984) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 6125057704176870785044) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 7822239225953552613400))) (node (node (node (lf 872488965) (lf 136352864600136) (lf 872488965) (lf 872488965)) (node (lf 136902151184567) (lf 1130517866685792292) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1044946176573243466) (lf 52232909840411) (lf 52232909840411)) (lf 3326241)) (node (node (lf 10805715085) (lf 123158187999284) (lf 10805715085) (lf 10805715085)) (node (lf 97926090784102505085681668) (lf 1103512763743715396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130307497435301) (lf 3457383)) (node (node (lf 4228112411) (lf 9150611991234194735176) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 8781397851398063046664) (lf 128106595147913) (lf 128106595147913)) (lf 1630363545428901930) (lf 900819985864507403)) (node (node (lf 2617548809) (lf 1130531058946473992) (lf 2617548809) (lf 2617548809)) (node (lf 1712209) (lf 1071957876316946452) (lf 1712209) (lf 1712209)) (lf 1153058410315284712) (lf 8412724187497681911832))) (node (node (node (lf 13221601413) (lf 14228111444) (lf 13221601413) (lf 13221601413)) (node (lf 9224227824150620029098) (lf 1103496269055787046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 8781695123058330501190) (lf 69825498701915) (lf 69825498701915)) (lf 3522871)) (node (node (lf 1220629) (lf 125352782102580) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 138002668650576) (lf 117111747289221) (lf 117111747289221)) (lf 135805726957799) (lf 3408249)) (node (node (lf 1297089471455674392) (lf 9150566961834990714964) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291179273090748661770) (lf 8781532959386884407304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407076245678) (lf 1026940571136852058)) (node (node (lf 837765199746654346) (lf 1130534357749841932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698586323) (lf 8560036935707285307424) (lf 14698586323) (lf 14698586323)) (lf 1153058959936815292) (lf 16644407416))) (node (node (node (lf 109961364504713) (lf 136354877866086) (lf 109961364504713) (lf 109961364504713)) (node (lf 106115691372719) (lf 1130534359763107882) (lf 106115691372719) (lf 106115691372719)) (lf 53332287299617) (lf 3227975)) (node (node (lf 1499283) (lf 1026920779055136822) (lf 1499283) (lf 1499283)) (node (lf 127007083520195) (lf 8559919828922833928200) (lf 127007083520195) (lf 127007083520195)) (lf 9076870068535266164902) (lf 1409163)) (node (node (lf 3422904355) (lf 1117019159881777254) (lf 3422904355) (lf 3422904355)) (node (lf 44535388872717) (lf 7453151215494289850380) (lf 44535388872717) (lf 44535388872717)) (lf 2056439) (lf 116558433779736)) (node (node (lf 16040583343) (lf 138001058578458) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497220) (lf 882806693175001126) (lf 134154714497220) (lf 134154714497220)) (lf 3547567) (lf 109963377180726)))) (node (node (node (node (lf 548899) (lf 15033958496) (lf 548899) (lf 548899)) (node (lf 1396180759362289702) (lf 1103509462792863776) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769369) (lf 1071947978161979430) (lf 66526963769369) (lf 66526963769369)) (lf 3195157)) (node (node (lf 1187979) (lf 1117009267364134996) (lf 1187979) (lf 1187979)) (node (lf 14161584323) (lf 1130517868430622782) (lf 14161584323) (lf 14161584323)) (lf 57731139018789) (lf 3211615)) (node (node (lf 10404224882845061103626) (lf 1008918479602712652) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933166948361) (lf 7453223270889304653832) (lf 48933166948361) (lf 48933166948361)) (lf 136904835915977) (lf 1032203)) (node (node (lf 125355869642884) (lf 1130511267736879112) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 7674584206371291693076) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 8264979098121896673304))) (node (node (node (lf 1409392645) (lf 123158993305676) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 1103512761596231716) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331868874) (lf 1071984267011932264) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195179)) (node (node (lf 14027071633) (lf 918844280247222324) (lf 14027071633) (lf 14027071633)) (node (lf 112713432342723) (lf 1130517868967493702) (lf 112713432342723) (lf 112713432342723)) (lf 9003074085041038983332) (lf 3457387)) (node (node (lf 1319071) (lf 1035937873914544200) (lf 1319071) (lf 1319071)) (node (lf 128107132035209) (lf 855785093397463048) (lf 128107132035209) (lf 128107132035209)) (lf 1957999) (lf 105565599653946)) (node (node (lf 7046750217) (lf 1130484879725854732) (lf 7046750217) (lf 7046750217)) (node (lf 6510223433) (lf 7674755343157132083220) (lf 6510223433) (lf 6510223433)) (lf 1153058410180968632) (lf 1026904286380720152))) (node (node (node (lf 7231862348606289805445) (lf 136354072559706) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9224227823600260169882) (lf 1130525563401519142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577569822) (lf 8781695128555888640080) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211583)) (node (node (lf 117108257235077) (lf 105565330948150) (lf 117108257235077) (lf 117108257235077)) (node (lf 7822338331541218279556) (lf 1103512764549021776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135805324288167) (lf 3539321)) (node (node (lf 123705863954585) (lf 9150593983432754987092) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410416455883) (lf 936823495189987336) (lf 120410416455883) (lf 120410416455883)) (lf 909393) (lf 1026943869671735392)) (node (node (lf 130303739125901) (lf 1103473178103300116) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 8191237162221244547104) (lf 1728707) (lf 1728707)) (lf 1720444884563509310) (lf 1572916))) (node (node (node (lf 352267) (lf 119858310889524) (lf 352267) (lf 352267)) (node (lf 864796144299262110) (lf 134703463465030) (lf 864796144299262110) (lf 864796144299262110)) (lf 140752589668560) (lf 3457353)) (node (node (lf 48930482233365) (lf 918839889582719034) (lf 48930482233365) (lf 48930482233365)) (node (lf 15503843527) (lf 7231790284410349322248) (lf 15503843527) (lf 15503843527)) (lf 7047274597) (lf 1572871)) (node (node (lf 15235063971) (lf 1103463281693196296) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 8559955859918876213260) (lf 112713566560397) (lf 112713566560397)) (lf 2056419) (lf 126454038577176)) (node (node (lf 3959857203) (lf 1130514567479771162) (lf 3959857203) (lf 3959857203)) (node (lf 14967005383) (lf 101166210547750) (lf 14967005383) (lf 14967005383)) (lf 3227913) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 16644571256) (lf 1597573) (lf 1597573)) (node (lf 105015777091751) (lf 1130496975964553252) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987383320) (lf 936853188446388286) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3162395)) (node (node (lf 1302667) (lf 1117018063457157220) (lf 1302667) (lf 1302667)) (node (lf 15235342531) (lf 1130534361105285182) (lf 15235342531) (lf 15235342531)) (lf 1603336999258325028) (lf 3375461)) (node (node (lf 120409073868947) (lf 119859653361754) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729796874249) (lf 6272640657369000624136) (lf 57729796874249) (lf 57729796874249)) (lf 128108541542600) (lf 126455381057638)) (node (node (lf 127005338427555) (lf 1130514566271811592) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966989007) (lf 7305658332095684329492) (lf 14966989007) (lf 14966989007)) (lf 2023655) (lf 8265042148516679974936))) (node (node (node (lf 4630683653) (lf 136353133035596) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 138001058676774) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8781541999571487998020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375413)) (node (node (lf 1220755) (lf 109959619084340) (lf 1220755) (lf 1220755)) (node (lf 125907840311491) (lf 1103512763877933126) (lf 125907840311491) (lf 125907840311491)) (lf 57731273252903) (lf 3408241)) (node (node (lf 12819095707) (lf 8265123241897275113548) (lf 12819095707) (lf 12819095707)) (node (lf 1044945627757707400) (lf 936849886690279432) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8523735143) (lf 123158187999243)) (node (node (lf 860169) (lf 1130496974353940492) (lf 860169) (lf 860169)) (node (lf 123709085524113) (lf 999880487445659668) (lf 123709085524113) (lf 123709085524113)) (lf 2056429) (lf 1573036))) (node (node (node (lf 4899020805) (lf 15033253984) (lf 4899020805) (lf 4899020805)) (node (lf 1564735) (lf 1130507971483648042) (lf 1564735) (lf 1564735)) (lf 15101321375) (lf 3547567)) (node (node (lf 954846693886673028) (lf 8412634131997808754742) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670172896167501956) (lf 134705744511064) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 127008828350631) (lf 3359103)) (node (node (lf 123708011454609) (lf 116556689129556) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982156300426) (lf 5903624713299868942348) (lf 981897982156300426) (lf 981897982156300426)) (lf 974899) (lf 1117019160754192486)) (node (node (lf 1062952877763674252) (lf 1130525562193559572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 891813892295540772) (lf 1744981) (lf 1744981)) (lf 141303889002688) (lf 14630469684))) (node (node (node (lf 1400971) (lf 105565599924282) (lf 1400971) (lf 1400971)) (node (lf 106115557171361) (lf 134704134553680) (lf 106115557171361) (lf 106115557171361)) (lf 140752589553824) (lf 3342667)) (node (node (lf 10268876937) (lf 1116998273187381306) (lf 10268876937) (lf 10268876937)) (node (lf 48933166964805) (lf 6051225685288554807304) (lf 48933166964805) (lf 48933166964805)) (lf 8121032807) (lf 14227767307)) (node (node (lf 12013887651) (lf 1103469878763061256) (lf 12013887651) (lf 12013887651)) (node (lf 1062963875027697804) (lf 8560036924712169029644) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1859763) (lf 954857689203769368)) (node (node (lf 12282388627) (lf 1130534358689366042) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 7305793449980110340134) (lf 1827015) (lf 1827015)) (lf 3195149) (lf 12886425658))))) (node (node (node (node (node (lf 286725) (lf 125356808634426) (lf 286725) (lf 286725)) (node (lf 169328347856916) (lf 1130511269347491872) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769429) (lf 7674737338654227218470) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 95117487743109) (lf 102266125140026) (lf 95117487743109) (lf 95117487743109)) (node (lf 1153027620096901280) (lf 134705745166440) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 15504023779) (lf 3342673)) (node (node (lf 88520954912905) (lf 8486484160886587736122) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120453641) (lf 8560009900915381501960) (lf 44535120453641) (lf 44535120453641)) (lf 8121032805) (lf 15301959780)) (node (node (lf 6778429477) (lf 1130494775062216712) (lf 6778429477) (lf 6778429477)) (node (lf 5436465223) (lf 720657310145576980) (lf 5436465223) (lf 5436465223)) (lf 2007253) (lf 954846689523826712))) (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (node (lf 12819292327) (lf 1103490771363348516) (lf 12819292327) (lf 12819292327)) (node (lf 6107521051) (lf 936857586492899398) (lf 6107521051) (lf 6107521051)) (lf 3211553)) (node (node (lf 1695919) (lf 100064014286900) (lf 1695919) (lf 1695919)) (node (lf 55530505183301) (lf 138001863344196) (lf 55530505183301) (lf 55530505183301)) (lf 130307766132933) (lf 3359079)) (node (node (lf 2214846491) (lf 9150539933640156676168) (lf 2214846491) (lf 2214846491)) (node (lf 110514274869385) (lf 7674593206973476683784) (lf 110514274869385) (lf 110514274869385)) (lf 61030076604459) (lf 136348770959412)) (node (node (lf 126456052433063) (lf 1103503963624030216) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972615) (lf 8560054943508725055508) (lf 14966972615) (lf 14966972615)) (lf 206716307161192) (lf 954846691000483864))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (node (lf 1414162721943142426) (lf 1130512369261789222) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794701) (lf 8781560015069509140550) (lf 794701) (lf 794701)) (lf 3408183)) (node (node (lf 1466515) (lf 1117009263874179124) (lf 1466515) (lf 1466515)) (node (lf 117111478853765) (lf 1130531063375659082) (lf 117111478853765) (lf 117111478853765)) (lf 131407277777123) (lf 3391859)) (node (node (lf 1318945) (lf 1026932872340865100) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 7305793433487435923464) (lf 58829979639883) (lf 58829979639883)) (lf 16040902830) (lf 918844280247222279)) (node (node (lf 102815948431523) (lf 1130514566540247052) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322158224) (lf 1044936278955327514) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007277) (lf 15033794656))) (node (node (node (lf 900803498022609028) (lf 136354743648356) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1432213954964668446) (lf 138000118513706) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 53332690018385) (lf 3342661)) (node (node (lf 1302681) (lf 954863185017077814) (lf 1302681) (lf 1302681)) (node (lf 12027736546106405347334) (lf 1103512766159634536) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9076870068535266394278) (lf 10201686040)) (node (node (lf 1335331) (lf 1035951068054077536) (lf 1335331) (lf 1335331)) (node (lf 5436448843) (lf 7010429357724455305228) (lf 5436448843) (lf 5436448843)) (lf 2007267) (lf 102264782405656)) (node (node (lf 16040452267) (lf 1130494776270176282) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 7305676356389798494246) (lf 48933972254741) (lf 48933972254741)) (lf 3416479) (lf 16643981364)))) (node (node (node (node (lf 548875) (lf 13691781196) (lf 548875) (lf 548875)) (node (lf 1396149973036711974) (lf 1130517866417356832) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 66526426865689) (lf 8781559997477323096102) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 918813498284261508) (lf 136352328155256) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5033746499) (lf 1130511271360757822) (lf 5033746499) (lf 5033746499)) (lf 15504007331) (lf 3277145)) (node (node (lf 828750302635262088) (lf 1035930175990972474) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 48933703852101) (lf 7010501413119470108680) (lf 48933703852101) (lf 48933703852101)) (lf 8121032777) (lf 868363)) (node (node (lf 125355869642914) (lf 1103486371437723656) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 828752501322055700) (lf 6375989323) (lf 6375989323)) (lf 8121147447) (lf 8264961083723387158552))) (node (node (node (lf 1409359877) (lf 13422805064) (lf 1409359877) (lf 1409359877)) (node (lf 136901614297241) (lf 134701180977188) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1044949475108126800) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 14026940557) (lf 125357211287604) (lf 14026940557) (lf 14026940557)) (node (lf 97926681079912863791333380) (lf 1130534361507938372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074085041039229124) (lf 3359083)) (node (node (lf 6375596059) (lf 1026930674659786824) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035269) (lf 828755799051681800) (lf 128107132035269) (lf 128107132035269)) (lf 15906676941) (lf 1116992772475125814)) (node (node (lf 7046750245) (lf 1103512759717183496) (lf 7046750245) (lf 7046750245)) (node (lf 44535523156041) (lf 7453367392674450538516) (lf 44535523156041) (lf 44535523156041)) (lf 9445854497302812360888) (lf 8486511163792654336024))) (node (node (node (lf 11074183301) (lf 123159932829786) (lf 11074183301) (lf 11074183301)) (node (lf 9224227824150620029082) (lf 1130517866820010022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 8781695125257353756746) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 46732801155093) (lf 8456585268) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907840311429) (lf 1103503968455868496) (lf 125907840311429) (lf 125907840311429)) (lf 131407277777095) (lf 3424633)) (node (node (lf 158336117121054) (lf 8412724220483030745172) (lf 158336117121054) (lf 158336117121054)) (node (lf 99740291233317385855918090) (lf 7674737322161552801800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131407076245678) (lf 1035947770391609434)) (node (node (lf 837764100167843978) (lf 1130488178797658132) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 1044936279357980704) (lf 14295916739) (lf 14295916739)) (lf 69826438225983) (lf 1409150))) (node (node (node (lf 1138699) (lf 16643981418) (lf 1138699) (lf 1138699)) (node (lf 105015911309487) (lf 134702926594110) (lf 105015911309487) (lf 105015911309487)) (lf 141302345490641) (lf 3260743)) (node (node (lf 100066162573458) (lf 1116992771199942710) (lf 100066162573458) (lf 100066162573458)) (node (lf 13893181639) (lf 6051198663690790535176) (lf 13893181639) (lf 13893181639)) (lf 9076870067985174806694) (lf 1138740)) (node (node (lf 11208532131) (lf 136347898544234) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (lf 2023651) (lf 119856968712216)) (node (node (lf 1071961176664260774) (lf 1130507970409906202) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134154714497172) (lf 891813892429758502) (lf 134154714497172) (lf 134154714497172)) (lf 3383707) (lf 112162400469046)))) (node (node (node (node (lf 1138821) (lf 15302393956) (lf 1138821) (lf 1138821)) (node (lf 1396180759832092710) (lf 1130534359092019232) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 66526426767385) (lf 1044936280029069354) (lf 66526426767385) (lf 66526426767385)) (lf 3227925)) (node (node (lf 1302673) (lf 116559776301140) (lf 1302673) (lf 1302673)) (node (lf 15235326147) (lf 138001460691006) (lf 15235326147) (lf 15235326147)) (lf 1603338648727339076) (lf 3277151)) (node (node (lf 10404368998033136959498) (lf 1026937276158738516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57729259970569) (lf 7674584199774221926408) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899593) (lf 1138814)) (node (node (lf 6912532515) (lf 1103490769484300296) (lf 6912532515) (lf 6912532515)) (node (lf 7449862223) (lf 738671708655091732) (lf 7449862223) (lf 7449862223)) (lf 16712130791) (lf 837753100688637976))) (node (node (node (lf 2483134469) (lf 125358016593996) (lf 2483134469) (lf 2483134469)) (node (lf 136351858475160) (lf 1130534359360454692) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126021967331868826) (lf 8781695118660283990078) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260715)) (node (node (lf 936836693155217544) (lf 954873077803057204) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 117111478853827) (lf 138001997561926) (lf 117111478853827) (lf 117111478853827)) (lf 1892455) (lf 3539307)) (node (node (lf 12819112095) (lf 109959619362888) (lf 12819112095) (lf 12819112095)) (node (lf 1044949476249747652) (lf 882806691161735176) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449960551) (lf 109964048269319)) (node (node (lf 303113) (lf 1103472078054785036) (lf 303113) (lf 303113)) (node (lf 12396644407632502292552) (lf 8560199058696801173524) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2056411) (lf 1035911485635477528))) (node (node (node (lf 73735) (lf 14630764634) (lf 73735) (lf 73735)) (node (lf 12953559227) (lf 1103509463195516966) (lf 12953559227) (lf 12953559227)) (node (lf 15101321435) (lf 1071984262045827160) (lf 15101321435) (lf 15101321435)) (lf 3277119)) (node (node (lf 83572884127876) (lf 1116998272918945846) (lf 83572884127876) (lf 83572884127876)) (node (lf 8412634141899923931268) (lf 1130534362313244752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108608413863) (lf 3187075)) (node (node (lf 106113677861009) (lf 1008922873220038740) (lf 106113677861009) (lf 106113677861009)) (node (lf 120410282221763) (lf 999873890375893000) (lf 120410282221763) (lf 120410282221763)) (lf 860241) (lf 1035951068926492768)) (node (node (lf 846771849111306380) (lf 134702523645972) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728659) (lf 828753601907441700) (lf 1728659) (lf 1728659)) (lf 17249018081) (lf 13422362676))) (node (node (node (lf 614411) (lf 136350985551924) (lf 614411) (lf 614411)) (node (lf 864796144030826654) (lf 138001998348358) (lf 864796144030826654) (lf 864796144030826654)) (lf 123709957996704) (lf 3162443)) (node (node (lf 48929945329673) (lf 981890284366020666) (lf 48929945329673) (lf 48929945329673)) (node (lf 1035941177416278210) (lf 7305577260705321746440) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 8121032807) (lf 1572875)) (node (node (lf 11476983971) (lf 1130484879457419272) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8781316788803793485836) (lf 114912724033677) (lf 114912724033677)) (lf 2056403) (lf 10201415704)) (node (node (lf 3959873587) (lf 1130517866014703642) (lf 3959873587) (lf 3959873587)) (node (lf 1827027) (lf 999900283486847014) (lf 1827027) (lf 1827027)) (lf 3260681) (lf 125356540198966)))) (node (node (node (node (lf 1204363) (lf 1572990) (lf 1204363) (lf 1204363)) (node (lf 12819308727) (lf 134702523777060) (lf 12819308727) (lf 12819308727)) (node (lf 103972048137830297449857048) (lf 104465953390654) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3195163)) (node (node (lf 1433739) (lf 918834384642424884) (lf 1433739) (lf 1433739)) (node (lf 14161633475) (lf 1130512371275055172) (lf 14161633475) (lf 14161633475)) (lf 1603338648727093284) (lf 3391845)) (node (node (lf 837756402512576650) (lf 12885934186) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57730333745161) (lf 828753600028393480) (lf 57730333745161) (lf 57730333745161)) (lf 1117020816129425608) (lf 136350985707640)) (node (node (lf 127005875298467) (lf 1103496267042521096) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 7674593213570546450452) (lf 16040730831) (lf 16040730831)) (lf 16577781943) (lf 900803496814116888))) (node (node (node (lf 4630814725) (lf 13691240524) (lf 4630814725) (lf 4630814725)) (node (lf 34638576115755) (lf 1130507971215212582) (lf 34638576115755) (lf 34638576115755)) (node (lf 794715) (lf 936856480538820676) (lf 794715) (lf 794715)) (lf 3391797)) (node (node (lf 10403094675) (lf 1008922871206674484) (lf 10403094675) (lf 10403094675)) (node (lf 125908377182403) (lf 1130534361642156102) (lf 125908377182403) (lf 125908377182403)) (lf 61029808136231) (lf 3441009)) (node (node (lf 14966579355) (lf 9150566957436944203852) (lf 14966579355) (lf 14966579355)) (node (lf 1044949476249747592) (lf 101164197281800) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8523735119) (lf 125357211607140)) (node (node (lf 1400875) (lf 134702523580428) (lf 1400875) (lf 1400875)) (node (lf 1008921229322191048) (lf 1071938082557329428) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056381) (lf 13423181896))) (node (node (node (lf 4899151881) (lf 136354475212896) (lf 4899151881) (lf 4899151881)) (node (lf 69823216705591) (lf 1130511270018580522) (lf 69823216705591) (lf 69823216705591)) (lf 14967070927) (lf 3178821)) (node (node (lf 116558232961156) (lf 8265096208204882935862) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 134706147213400) (lf 1630279) (lf 1630279)) (lf 135805726941383) (lf 3383707)) (node (node (lf 864779649745617040) (lf 1117009264277127252) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 981896882577490058) (lf 6051198665889813790732) (lf 981896882577490058) (lf 981896882577490058)) (lf 811059) (lf 8456585227)) (node (node (lf 8707709974640019669132) (lf 1103509461987557396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369477) (lf 936849888569327652) (lf 48933972369477) (lf 48933972369477)) (lf 3187075) (lf 15033172020))) (node (node (node (lf 1663115) (lf 900822191598796858) (lf 1663115) (lf 1663115)) (node (lf 869299194305118368) (lf 138002669437008) (lf 869299194305118368) (lf 869299194305118368)) (lf 1859683) (lf 3178833)) (node (node (lf 12416393365) (lf 105565599547450) (lf 12416393365) (lf 12416393365)) (node (lf 57729259987013) (lf 6125012661583527231496) (lf 57729259987013) (lf 57729259987013)) (lf 8121032805) (lf 14228217940)) (node (node (lf 15235113123) (lf 1130491476527284232) (lf 15235113123) (lf 15235113123)) (node (lf 1062962225558880396) (lf 1044936278015803404) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1728691) (lf 1008900884732313624)) (node (node (lf 12550824099) (lf 1130494776672829472) (lf 12550824099) (lf 12550824099)) (node (lf 2023647) (lf 7674728331454972461094) (lf 2023647) (lf 2023647)) (lf 3244301) (lf 109963645616186))))) (node (node (node (node (node (lf 548869) (lf 12483117114) (lf 548869) (lf 548869)) (node (lf 1387137825643986964) (lf 1130512368859136032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332377) (lf 891803991590617126) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 112711552868493) (lf 119859653738586) (lf 112711552868493) (lf 112711552868493)) (node (lf 1597507) (lf 138004280049768) (lf 1597507) (lf 1597507)) (lf 15369789635) (lf 3178841)) (node (node (lf 101715631349909) (lf 981886980462428218) (lf 101715631349909) (lf 101715631349909)) (node (lf 57730333745223) (lf 6125057697579801018376) (lf 57730333745223) (lf 57730333745223)) (lf 8121032777) (lf 15435874315)) (node (node (lf 125905692565667) (lf 1130496974085505032) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 8191075026037589147668) (lf 6376005711) (lf 6376005711)) (lf 2023543) (lf 1008889885857579032))) (node (node (node (lf 873787397950750852) (lf 125357748158536) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 9076653869361651925158) (lf 1130514568150859812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 1044943977549987910) (lf 52232909905995) (lf 52232909905995)) (lf 3244321)) (node (node (lf 927837191354318986) (lf 954865381221548084) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 55531042054213) (lf 1130525565414785092) (lf 55531042054213) (lf 55531042054213)) (lf 130307766132901) (lf 3408231)) (node (node (lf 4228128799) (lf 954873080621727816) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035271) (lf 747672310840082440) (lf 128107132035271) (lf 128107132035271)) (lf 1630363545429098570) (lf 105565331218486)) (node (node (lf 1035927981531652258) (lf 1130525561388253192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714439) (lf 101165002588180) (lf 16040714439) (lf 16040714439)) (lf 206716307161176) (lf 9150539907251877609496))) (node (node (node (lf 10000375941) (lf 14227947604) (lf 10000375941) (lf 10000375941)) (node (lf 105015911211163) (lf 1103492970520854566) (lf 105015911211163) (lf 105015911211163)) (node (lf 696397) (lf 936857580050448454) (lf 696397) (lf 696397)) (lf 3424567)) (node (node (lf 1728659) (lf 116556688949300) (lf 1728659) (lf 1728659)) (node (lf 125907571875973) (lf 1130534361910591562) (lf 125907571875973) (lf 125907571875973)) (lf 128108608643271) (lf 3252619)) (node (node (lf 53328528793625) (lf 9150611993433217990732) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979607107) (lf 7674728314962298044424) (lf 58829979607107) (lf 58829979607107)) (lf 131407076245678) (lf 954873077803057159)) (node (node (lf 6862972516324592599178) (lf 1130525561656688652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229187940496) (lf 6125057710773940551712) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007229) (lf 15302230116))) (node (node (node (lf 109960827576452) (lf 15301853284) (lf 109960827576452) (lf 109960827576452)) (node (lf 106115691405495) (lf 1130525563669954602) (lf 106115691405495) (lf 106115691405495)) (lf 53332690018337) (lf 3162439)) (node (node (lf 1499289) (lf 8412724203990356328502) (lf 1499289) (lf 1499289)) (node (lf 12027736546106338197510) (lf 5460866824533992112136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8781695141208057757862) (lf 105563317010439)) (node (node (lf 2885984291) (lf 9150621013826612281444) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 7231790286609372577804) (lf 44535388921869) (lf 44535388921869)) (lf 2007251) (lf 12886147096)) (node (node (lf 12819226791) (lf 1130496975293464602) (lf 12819226791) (lf 12819226791)) (node (lf 5704818709) (lf 8781415882289246978086) (lf 5704818709) (lf 5704818709)) (lf 3449251) (lf 1032244)))) (node (node (node (node (lf 286739) (lf 14228652116) (lf 286739) (lf 286739)) (node (lf 11437512784544503578662) (lf 134700912541728) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 936839987864404006) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 918828891447050372) (lf 981896880496263244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 13356277955) (lf 1130512370872401982) (lf 13356277955) (lf 13356277955)) (lf 1035953273856082082) (lf 3342681)) (node (node (lf 1269787) (lf 1035930177333149754) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 7231862342004387381256) (lf 57729796874309) (lf 57729796874309)) (lf 136904835916005) (lf 16643981323)) (node (node (lf 1026915284114751620) (lf 1130507969201946632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 7231862348601457147924) (lf 7449731147) (lf 7449731147)) (lf 8523800679) (lf 8412535036313332006936))) (node (node (node (lf 2483101701) (lf 116561923440716) (lf 2483101701) (lf 2483101701)) (node (lf 136902151184537) (lf 1130525563267301412) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 127555697705048) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 10805715081) (lf 12885770292) (lf 10805715081) (lf 10805715081)) (node (lf 97926681115941660810297348) (lf 1130514570432561222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9003074085041039229092) (lf 3391851)) (node (node (lf 6375858207) (lf 1035937872572366920) (lf 6375858207) (lf 6375858207)) (node (lf 114912455598217) (lf 7453250292487068925960) (lf 114912455598217) (lf 114912455598217)) (lf 15906676909) (lf 105565598990343)) (node (node (lf 319497) (lf 1130534357481406472) (lf 319497) (lf 319497)) (node (lf 5436465225) (lf 7674728321559367811092) (lf 5436465225) (lf 5436465225)) (lf 1153058410315284664) (lf 1008889887871205400))) (node (node (node (lf 13221666949) (lf 125358956118106) (lf 13221666949) (lf 13221666949)) (node (lf 9224227824150619963546) (lf 134701315194918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756454942) (lf 1044949469739286608) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 10182981044251920580612) (lf 900825490804768822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377182341) (lf 1130525566220091472) (lf 125908377182341) (lf 125908377182341)) (lf 131407277777063) (lf 3449251)) (node (node (lf 1297089471455674392) (lf 8486511196778003169364) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291233317385788735498) (lf 891787498916200456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449944145) (lf 1117012563684425818)) (node (node (lf 837765199679471754) (lf 1103472078591655956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916691) (lf 7674728328156437577760) (lf 14295916691) (lf 14295916691)) (lf 1720444884563640414) (lf 12214255668))) (node (node (node (lf 106507) (lf 1032298) (lf 106507) (lf 106507)) (node (lf 864796144299327662) (lf 138001461477438) (lf 864796144299327662) (lf 864796144299327662)) (lf 123710025113761) (lf 3293511)) (node (node (lf 1253401) (lf 100064014712886) (lf 1253401) (lf 1253401)) (node (lf 15503794375) (lf 6124985639985762959368) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 12214951990)) (node (node (lf 11476967587) (lf 1103458883646619656) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323595) (lf 666609716570521612) (lf 130306155323595) (lf 130306155323595)) (lf 2023635) (lf 123155503644696)) (node (node (lf 1466419) (lf 1130511268944838682) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 909828290939273254) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 15436611686) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 1103473179177041956) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210304249880) (lf 8781541985277836836906) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277077)) (node (node (lf 1433745) (lf 1026940573351444570) (lf 1433745) (lf 1433745)) (node (lf 13624729795) (lf 1130525565012131902) (lf 13624729795) (lf 13624729795)) (lf 1603338648727339044) (lf 3318163)) (node (node (lf 10404369013426501148682) (lf 116561118478420) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 57730333810761) (lf 738665111585325064) (lf 57730333810761) (lf 57730333810761)) (lf 1117020816129425608) (lf 102266124582919)) (node (node (lf 6912663591) (lf 1130512367248523272) (lf 6912663591) (lf 6912663591)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (lf 2040055) (lf 954868684320047128))) (node (node (node (lf 4630618117) (lf 126457528238156) (lf 4630618117) (lf 4630618117)) (node (lf 1116998273120780440) (lf 1130496976098770982) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1126021967331803290) (lf 7674737355146901635140) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309867)) (node (node (lf 1204243) (lf 981894675969933364) (lf 1204243) (lf 1204243)) (node (lf 125907571876035) (lf 1130525565549002822) (lf 125907571876035) (lf 125907571876035)) (lf 61029942616135) (lf 3285391)) (node (node (lf 14966595743) (lf 8265096220299510841420) (lf 14966595743) (lf 14966595743)) (node (lf 936859236700815496) (lf 891813890416492552) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523735147) (lf 112163071557643)) (node (node (lf 860197) (lf 1103473177566429196) (lf 860197) (lf 860197)) (node (lf 123709085573321) (lf 936830092259754004) (lf 123709085573321) (lf 123709085573321)) (lf 2056379) (lf 83571340296216))) (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (node (lf 12685107373) (lf 1130534359494672422) (lf 12685107373) (lf 12685107373)) (lf 123710025195727) (lf 3309887)) (node (node (lf 954846693886673028) (lf 900819988146356278) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670170696942895236) (lf 134705073340504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407143526599) (lf 3219847)) (node (node (lf 123705863905425) (lf 1035944469642133588) (lf 123705863905425) (lf 123705863905425)) (node (lf 8043708269824413548682) (lf 1071931485487562760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317522337872) (lf 1117018061242564708)) (node (node (lf 1062952877763674276) (lf 138001058529300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14698569923) (lf 7674593222366639472676) (lf 14698569923) (lf 14698569923)) (lf 17249018049) (lf 13690830900))) (node (node (node (lf 1155211) (lf 11543756852) (lf 1155211) (lf 1155211)) (node (lf 860289795624386718) (lf 134703731900490) (lf 860289795624386718) (lf 860289795624386718)) (lf 140752589668512) (lf 3195211)) (node (node (lf 48930482233353) (lf 1008911882130292794) (lf 48930482233353) (lf 48930482233353)) (node (lf 1646665) (lf 7674512142180183867400) (lf 1646665) (lf 1646665)) (lf 7047274569) (lf 1573003)) (node (node (lf 12013854883) (lf 1103466580228128776) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 828753600296828940) (lf 130305886822541) (lf 130305886822541)) (lf 2056371) (lf 136349643374616)) (node (node (lf 12550856883) (lf 1130525562596212762) (lf 12550856883) (lf 12550856883)) (node (lf 1728711) (lf 1044936279760633894) (lf 1728711) (lf 1728711)) (lf 3326217) (lf 12214681654)))) (node (node (node (node (lf 1335435) (lf 112163608428616) (lf 1335435) (lf 1335435)) (node (lf 12416639143) (lf 138001058660388) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 1044939579503476798) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 1695883) (lf 954863182198259764) (lf 1695883) (lf 1695883)) (node (lf 15235375299) (lf 1130514570298343492) (lf 15235375299) (lf 15235375299)) (lf 128108474425541) (lf 3424613)) (node (node (lf 981871590588432522) (lf 136352327778424) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99135754527527676485861384) (lf 7231871349203642138632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136355080093896) (lf 12885327883)) (node (node (lf 100067236438178) (lf 1130517864806744072) (lf 100067236438178) (lf 100067236438178)) (node (lf 13893198023) (lf 747678907909849108) (lf 13893198023) (lf 13893198023)) (lf 2023607) (lf 8265096191712208519192))) (node (node (node (lf 9463472261) (lf 119860995244116) (lf 9463472261) (lf 9463472261)) (node (lf 34638576050203) (lf 1103489671985922086) (lf 34638576050203) (lf 34638576050203)) (node (lf 745557) (lf 8191291225207982391364) (lf 745557) (lf 745557)) (lf 3473717)) (node (node (lf 12013707411) (lf 1026937269984591924) (lf 12013707411) (lf 12013707411)) (node (lf 117111747322053) (lf 1130517869235929162) (lf 117111747322053) (lf 117111747322053)) (lf 108203214782563847118798918) (lf 3457393)) (node (node (lf 1564831) (lf 8412724216084984234060) (lf 1564831) (lf 1564831)) (node (lf 1663051) (lf 1044936277747367944) (lf 1663051) (lf 1663051)) (lf 69826438324327) (lf 126456723234918)) (node (node (lf 1342104577679573002) (lf 1130507969470382092) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8265082710607389065360) (lf 8781695095570539806740) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2105589) (lf 13691617356))) (node (node (node (lf 9740205143286557491204) (lf 15033417824) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 69823216672799) (lf 1130512369530224682) (lf 69823216672799) (lf 69823216672799)) (lf 1008928926708908190) (lf 3195205)) (node (node (lf 116558434312324) (lf 8412670160794827784246) (lf 116558434312324) (lf 116558434312324)) (node (lf 12027628456416746422278) (lf 138004682096728) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 131407143297191) (lf 3408255)) (node (node (lf 1008894837821472912) (lf 9150612001129799385178) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 981897982089117834) (lf 6124985642184786214924) (lf 981897982089117834) (lf 981897982089117834)) (lf 1666396739890462770) (lf 11543969816)) (node (node (lf 1062952877763625100) (lf 1130531059751780372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 101166076330020) (lf 46734814781461) (lf 46734814781461)) (lf 3252619) (lf 15301640244))) (node (node (node (lf 1155085) (lf 918836590108311610) (lf 1155085) (lf 1155085)) (node (lf 1153027620231151800) (lf 16443179096) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6913040483) (lf 3211601)) (node (node (lf 10805780617) (lf 918836585679126586) (lf 10805780617) (lf 10805780617)) (node (lf 40136939708425) (lf 6272586614173472079880) (lf 40136939708425) (lf 40136939708425)) (lf 7047258185) (lf 14630469643)) (node (node (lf 8338730055520019054755) (lf 1103472077786349576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027648652) (lf 8781695091172493295628) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9224480056518695862450) (lf 1116987275789402136)) (node (node (lf 12550824083) (lf 1130496975696117792) (lf 12550824083) (lf 12550824083)) (node (lf 2023623) (lf 882796792335859750) (lf 2023623) (lf 2023623)) (lf 3260685) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p24730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c6ab8ce103d616dc6ae4d1599c207ac2db8d151abb04fc13b822904e5345668a8d57827e355a6adc0a30a9134560108d149aab0e042a44ce19aaa33846acc1231a7e005c0818d57843a03b269fc103043a333c0314cad83e632b268ac18b1a8533866aa8ce10246337c68a81251a7d35562ee82709aa7015c03985370a7a35460e08cf9812233e431946318daa18c26a7c0a900c535362a98abe9a970e4c1c783890702270c69189c5157e0ca4660c03f198135262da8a61194a297a6a3c5b506b6270c1b08d458056020a6a1c1a9035e26022eec5b7027e08746708ccf04ee078c66f8cdd0bb9350631385f38d8e17ca68ac1af12f117766a180ed002e02ec0318d150bba188c69f8d41035e25d26a0cd4101e203cc4d14d4381de040c68a85dd0c4635060a48d3f835e25f268ac0570c0a02441c78393035e33de2da899b194a265a385c2711a1616dc69c8d15027e337c10e8ce113ca09dc4fe809d014a078c0928a370e1603b40778103130a015467b470b99be27944fe81251a7216d4011835f1492149438588511a7b0244215860514a6177422f862308c2053269dc553149934562db806d00e201cc4f28a370276345269cc5b5071e0e4c69bca49194a2912656c203195a090a69ac0a304ed270e2da807d194a0d6c4e18371156534ce1018d319976169264ac041192918f631e82029a5f292425e8aae8bf71b5c2fd4d2d95660fec5674d2b8dae18ca694c1251a4f024404186050daa17e2662c077198934962db890f0a6e2432649c3971925348e1c78393155d178e33880910bc6183a2efc5df1a4318240484d1f81220b843048d1d8d8e19aa68dc05700b22912649c0770b6a324a68cc28d05cd345e25e82e09a2b32fc0f18021039d34466528ab69a17342c2de85b90b6e3444142822504dd344e4f88ca513e534460f385b7026a3412640c0431901343e2a98a7c9a1b01040314d0b83ce16dc10d8cd29a130ca42714d05844a09da678c553133d33b62a989f499bb01c403989e699b701dc66d4cc5807e022a325c09119ba17ba310c6b70c4109c62de85bb0b6e3314682807704e2192c0f381d702ea073a671c32105a9335e25a82e68c9709c451a8d0519da295c0d589af151600fc66b4271827e33c44d78271035e192c52b427184e228542db8ce304dd33c61388a151a0a01246428a8a99df14440c8427184e233bc4d78d09028a040c6784cef99de079c6754d099a0a0124676806299df0514682804919da16f42dc85b704ee09cc142822919de018c4d74d078dae1872682ccc51a0316f42dd85b703b6077c03d81e31a0133b666285bd0b7616dc049809719da076c681c1df1a0305bc0e74ced8b6e025404b8273199e16f42dc80ab01520a1467689ae8ccf1b543334cff870a01640968cfd812218242ef8cfb8cd60b7a67cc6d70c0d331e2de85b90b6e331a67bc14919eb0244679ccdd0c4533c62de85b90b6e0a141374cef827e16dc13b8ced843633ae0d78a5699d302ec0764ce78dae184a662ca8b027e33142db818d146a06a452b8ce7043609da673ccc503ce295c0d4818d14693396194840099c709e45454c9386e20d6a317c07d192517862f0862e8d5f1b7c0c9c6d90d5d06360c68019032533862db821d04f209ba66fc5b70b6a048603c80c30241337636a860499b7011c0454cd98b6a0e441c68cd5957a32945634cc584e2333c66a81e714ae06bc4d78a8b198a335e081806299ab09c42db8cd3827e09da668ccc91469333e2db8ccd812a025c13b4ccb83ce33260b6819e8d7f05b40d045e98bd21afa663c097050a09ca662c5bb0ae6158c02180450961330e00d8025031531c60228c70998302a40334cbf8b6e16d403c812098bb162462e464b84362a2a138c21d151509be13880a104dd17b62c282bf07d517ae2f5864a8bcb090c326864f0bda179431d86c90c8a080c2d281ad041d32b6656864c997b16142d7417982ee05e42bf4cb7996e1b6a2e9c5890ba532ee3658cb98db218f265bc5ed0d92169a65ac5990b02175c11585ae996716242d34cb182e6009a657c5910ba5190e36e8642995b1b7431d4cab83e208122f3c5e70c8e0842654c57f194f0084011848e8d7314b41648378878f173c2ab86db0dba1ae21dec3bd01320f1a63cc29718f1329603e839f052e0d7a651c0f9194302ec06a4949898e15fa4a1c943128f13c427e89489287251c27a89428b6717542d94c9f81aa00840c842518b6e095c1284c9d8b6e094264dc5970b61326612c85ca992f166c17a4c95815e041403244d185ea131c268857e82e705c40b9857e99270e841af4c918b2e16aa647c0af026603fc0ae4c8d8752029a645c5d70b6532262ca85b0990f02bc09980ff02bd3216057810b00c51a4636a8690990703e405d80d699030ccc0334c7f88de0e6c1e24c7d8662019a63dc3b50cce1b5433e4c7980fa0e7c1ab4c778b7211ea236c46d0b9531d64cd842b134d31ce09b815d02be17642e54c6980fa0a446344c7181620cbc0334c6f826e11bc1cd845e98db0e6419482f498d702c4197806498d30db41cb835698cf169424b8c658d961a7636c869c98c715d42b38c618a62172a1dbc3b70776029a62fc58909d213b4277853318bb16942e886c918b71b7436d40c98192047a62cc58d0b4d0f3e1e683cf004d315e0ba81e1034d) (q (ReplayFast.packedGroup 6 0xd7c55b82870522270236cc5b50db20e541c981371a21234e0998a028a7b000c05180a10a92342c2dc85bd028a0a046b18d6f0b7616dc48e853d13f629ac43d81d702da000c050819f043e2a2a29ec0030146028404d85b5036a14f40cf8a1b11a600940b685251b0514f66b780031ac6337409180550a7a024430586b70caa082c13282610a6e179411f821f14b124764e580028a7b14e429e891c939706d44e54d179a462af41c58ac69a2718140484a0d99262a4243dc23f10f5272e5108a6f043e364a001c0a301421524001491b847e11a447b405b8b6a0e341c88d12800704cc09f81410142026c2db805b14ae285454d8ae3000629ac0e7816f035628d2001cd6f13f601c4091805519b2024430386d70c3a028c04d85b5047e044c08b8011000610ac5638ca506b60d7c55e8361052234a455689cb05fe324c67f8ad480b704fc0a08d6f0b6a016c5298a9713ee246c533823f141a0e3c1c98d119a222b0a506c91b14ce05a46b789f700e2048c051809b00aa16d404886070c121b5c36386330cd6070c2928ac3194a0d7c55b8287052212f44e0cd91154d246e050809b0b6e073c485c16f035628ba02dc133027e048c02a85bd0b6a16e41ca828100b6270403880910c121b1c335890b035e28f452485cd0856246a4e0cd6f11d1016e6b7805b11d125862e6842b08a5243e2da8a5b14c2173421589609217028c050809b00aa16d42db833f06be00941438291039e297451b890f1a91016e1ca812300aa01c404886090d8e19ac30386d70cee187430286d50bf204cc09f80a3013616d42b9856b1b1a32941ad835f09da0d84143890b05220eac6498a0d1382016c6a349c180e229044dc80310105016e0388055097a0b8402d82ff1a522702506c05513fa281c502890f897a3642485c09b014616d409f8133072a048c02a80710122181c36b861d0cee36341af8287194a1824363866b121627f45068a07060a345a485c141026616e423c809b0b6a028c09f83950246015403880910c0e1b5c30e86771b1a0d6c1b08ca50c0a1b5433e85f90b6e36842e6823f121e242c2348d47097a29326d0ca93151e11a418283b49b1b01c41ca81231b422a4421585251b1936862da85b70b9a08fc21189089b3f14944834d8d869e004408a46d98b6a0e3c1c98d8c8d8b1b64362855e9b3b27dc09b89e091a316d42db88d11236097447a4d9b8146366605085489b2f12d42a64d9589be153269bc5b51a6d286e6b18a1b1b2702846644cd1841602846684d9185fe0b826c7c39519b136365048ca5140d362e35b865499e70244679814e9b130e340484d878c1a06fc6c2c6970c6d36066c089fa9b070d7c5134d81847e29aa330c6c70cc135fe0b781da9af702ec6ab46718cb219c26bcc04903a205bc0c54d6d8c0e02426b1c07b11d9356602a808100be34fe2f985fc99eb08fc0df49cd80e606fa403c807012118f636c863c91df16f42dd81de91db16dc6ac47899ade1792327c6d90c9d17962f2878911da25e23c4c8ef0f1227340208063012e02c46b18cad93ea154c4fd48ef81ce1792457c0fb00c5228e34286590c05180631b86970c011e262f2878913d608a440c479582b211ea3c4c7890196158c2ba83ed0ee91e2645785e513d61e5445187888f2b27ac2f287951147228c4f181a911dd228e67a897913d6032c69f88a28f2b33d44bc89eb0b6e1e546b689e50352278c656825b114535b64f5821f0bc935660ba81e1039d228e2de85b9114632141404cf58bca23b647689ea93df14246a948ef843e2792476c21f11d306bc4f248a38196158c2ba805107de1fde3f187758eea0334423464d85fe27ba2f2c64d0bca1fdc12e886e90f333d40a648078d6e182a3dbc1b513c517962f2864d8b6e201a2f2c5e50c9a060465688a28c9b35ec2db85e50c9a1edc09d827703c616f42dd81d710f11ede4778d5f03c607ac4f3870b02d21eda326c5e5114617940f982430c9a1b7431d86c911d235e447648e991de158c2b985bb0b12169410184ef0a0a060425788e89aa716242d248cd88f6117a3dbc27113ce06bc4bc8d591aa517962f288cd0f6e1912466c1f50b2208423dbc6d90c9e35b22f2c1f50f6e25b42c685e5119934fe4e6827913c203c44bc80431a7d1ede0fa891d0b6e090c32686dd0c761edc53789eb027609dc0f388cd147606a410147b78ac615d411788cd0f6e081406580cd07da256a366c6cf0d9935f630680909af735bc4f64d798ac615ac2dc85ae9aef07cc10248d38b6e23e4469825d123935d60f982029ae72a441c78a9a9ae301e42db81cd039600840508cbe9adf04e466f4d6d83ea09741214d6b8156336a6b4c1eb1acf0e742a446db8dba1b6c2e946138c261b5c2f84ce193ce14944f9427384e6342c1388ce1147606a40d781b1143e262c5438d67198f02540578cc69acf32046874d5d815e03fc031427399c216f42dc85b703d604fc13982851ace28ec0d481af143e262c02180ff1ab931d663a89789acf16dc0f5813f1a0935961ce80a699c3338438581eb1abd358e0208d5c9ac3356c13b4d3787220e3469b4d5f8b6e04fc10e8276943306d450c4cc58152331268ac1eb0a91338612d8ce10a6634546af87cd0f9606c462e4d5f8b6e08bc116826e9a2b345467081eb1aba005c6ab4d5d80c602642a44d159a2a) (ReplayFast.packedGroup 6 0xb7c1738309097a294248ec11308460e6c48e8a931a162b1248ec42307522472556c0910c121b1c335830513870a3416f491d82261ede2a9890a8227108c2de85b50b7616dc48e81bd047e044c19f8ca5074233545568d9d1b42270c6c88d4100fe1edc2a081db110936861c48d910f6d36762da8ca513952ab666a842302260e8448e823f07260e145568d91154b01f42da83a106be0a44001845f06b608fc0de85bd0b7616dc5628c930772076c552887c955b01f42da842307420d7c148800308be0d6c2db8aad15aa0bfc1dc87fc9a8f0c441da4cd5822601f42da842307420d7c1488ca50006117c1ad8361050e01c409580550122181436a867d0c121b1c3358cd50bf211846a38ab506320ed266ac05505be2a9618482ff1549044e211811319aa36846ce4d9583d236526d0c423123a044c66a823f07060d141fd8d4184b616f42da85b90b6e2acc637828111f1335616e838b070a345c55f8cd51acd2af66a0814e8227108c6d0891d00e204ac02a80910c121b1c33586070dae08fc2128a0502260b7a502c3091581044e30e80710022044a48ec12b084601c42da891d00fa32945028a4111da286c4e5839319d5290603e85b507420d7c148800308be0d6c19f825b0b7a16e46a48a5d070a0bfc5318c6f07720a044054a058b6a0e8403e835f05220a1c6528055140a23b450d80910c121b1c3358ceb1396015416f82e705fe12f45204a058b6a0e8403e835f050e0cfc02a8d490bc6368a48ec4231b1a2af45028393123a01ec4768d39835e34e2502c12b084601c402a80910c121b1c3358a051ac6298456f8d63051a368e02a82df06122992502cabd084628146d0c4251b3b0fec5574d9387f62912502c12b138201c402a80910c121b1c335828d140a364c16f4a1980f616dc0e7816f1431364e1848a50940b0a3402a80910c121b1c3358a0495bf0fec52f4abd884636345638abd07f6345a55ec12b00e2015404886090d8e19ac56f83fb15792b7e1468d9306122b7a6c9c05505bd36361d48d8d1b2307a42a44d8d875234a65178cd89537177c5578a5f0706334455945df87160e145308cd1157d108e2ef84231a52360c54b81af1535360e038812b15c616d46528ab7072601f402a80910c0a1b542fc8553159e324c1cb8655138d243625e890c9a53108c2128ac29537342c5294a05897a0b9a32ac6551a891c2e3858a3a90d314dc29d8868921709c454d45df8bbe242c6948a049217177c6948d670bbe242c694c1e91a4706bc529490b9216152250ac38300aa0a3450a4cff80aa285618282e09217177c5618acf142a242c54b4a158bbe0e9c55b8305051a0e0c03880550256024430486c70cd60b8436cc4b50a89177e50a86d903d2029404e842b025a01c42da8cd5194a0d6c1b6835f050e150c25a89cb00aa0e442ef80550cd60b8417f81af148133660d78a3699ab07a44e04a158db207a4052809d085616d44e08ca506be0a1c50a8ac5835e293250aca15139706bc52249c1835e292236ccd670db11e260ed887a8db31b64502842b025a01c402a8abf070e024430486c70cd61e242a684b513822abc6ca84cd149206cc56249c1870e015418282e48f1301c42158abf025a01541c380910c121b1c33586070dae18741d38aaf060a044c00882de8db31b643c48a9703d6242e6af8a828f1316dc11f8a6700f623b40f281cf1216294a36cc6d913821e240f58cd493831b64215811100e201542da839113820eac1ce8d69139633645484ce18dae35b24e0c42b0db216d42dd89c100fa0e8c1ad835f050e0a441bf807f19aa07ac50a89ca99ab10ac4e08a05874615224e0ca9103d6357c53c46d9885616dc11f89c10db201ec47681e5039e05bc5028a1b8b6e01ec0f281cf004a16d41d1835e940b281452449c1847e10ac088807100aa16d41c88a1b19aa0eac1ce8cd114c2270466cc07d06b600ac1b08d2699ab10ac00185b50b76283403e83a306b60d7c143829106fe02ac50a80a703ca298a50dc391085601c402a85b514360eac1ce8cd114c227fc4e0807d06b600ac1b08d2899a30e74517c1e50a91286e21585b50b7616dc506807d07460d6c1af8025050e0a441bf807f142a27040f281ce942b01c41828cfe941b16dc530807b11da07940e78a4902de28160d58a2693972a5c54989bf085628324e0ca671376298c2158c9314c1183e3078090923b35241c78a6a91a7003c0df47b78b6a33523c4c5b5151e2a5c652842b15211b666a4842b14cd114e2e684528cab0d841ad453d817603721a7c78919c227ea1a3c525069d09962f9868084c708fc008801302320d1c0e14003814602842a4853d0006342c46980031ac6342c29e8d6f19ba048c02a85bd0b7216dc4e082650122098c30489e113fe0a04363823f11fa23e43358525123909961c786d884c704dc29e80031ac627046b78cdd02460154048860b0d6e195413185cd1b3a299c11f82610416364c0da8a2e84c735bc0018d6319ba048c02a80910c161adc32a82650416098c3db81b514351ede6b78003047e364c3db49c19ade000c6b18cdd0246015450a8d81026e2b8c66c80910c161adc32a8261036a3342326c2870522193416f491d8db2028c04d80550b6a173429f891d026e2824652835f140e0a1c14882e105fe281248ec0a3013601542da8ac3194a))) (q (ReplayFast.packedGroup 6 0xd6e089835b0cee27b21adc113000616d43db88e91ac623b42ef812706b60e8422f8d6f13f627842378cec8bbf16d465281130bbe044c02a8d6f19ba27ec1c980910c121b1c33589050c9a3352482c11313f60e5c67648ed874636423dbc8ed11d2358c33b87b691db23b46c888e98006337c08988e891db35bc08983a906b60e741d3838100aa27cc4fa89f100ea2ab2469c28d19f91ede089834e8cef000c66f465594d612f451b45df9ade27c22eec6670bdd0d6e0978d6f13ed098e0f58d6482271774089826304e2342c69c42638cee044e2ee81130b7a16d42dc85b70bbe1edc6c7865504c608fc48389090a8223b457142638bba1edc6c782630b6a35cc4858a97194a0e4c1ad47b78bba1edc0f48d548f6f29443db85df022616f42da85b90b6e08fc46988ed98de0a0447a48d39a4617740d78d368f6f177c2ee82630b6a2a4c3db8ab3194a2afc1c68d2c8f6f17741c08d9104c60e2c1c88abf154a2b3a2efc5dd04c6177c6c787b707260e3c54e85b51a211ede535807b11da33aa32ac5dd1b1e098c2da8ad5159e0e4c1c7835b194a2afa2efc5dd0caa296c2ef8d49071a363453345df8722177c5208a668cab0e0451745dd8caa1edc68585dc8f6f195433bc1eb04c6000c2db8277035e359c1128a4c8cab098c089807100aa16d44e080910c0e1b5c30e86330cee24143db865511a6242c5478ca5152214941a380130381234e4e089ca8cab1edc4828263138201c402a80910c0e1b5c33b86050daa17e408985b511a62a4c4858cff152201f464983970caa26fa469c7b704c6270403880550122181c36b86330c3a044c46947b7920a098c4e0807100aa1edc6b180910c161adc34a8a5b14b2270c535811315be114c6c149c38f6e358c1318a6314b6241453589c100e20154048860b0d6e1a5430386d70cee044c2de85b50b72087c468828118de114c68b490584c6270403880550f6e024430386d70c6618740f4890513862a4c1ce854d099e06ec54c49cb80e2234a482c1e91ac6298c1ce854d099e06ec53447b794a2241413189c100e201543db80910c161adc34a8113035e295c6c98a06920b1edc16e89cb1b2e15ac2b984ed022616d42db89071212241429f8cea9397098c3db89c100e2015404886090d8e19ac0d78a57146e272c5024a0788a6294a4e5c0a514311ede13187b7138304ac0928da315691ede3db811300e2015404886070dae187431981af147a234e11f88d28f6f1edc6688cd8923b0d841e047b784c62b12385c5891a61098e1318381070a0e0c5038da107f60e144e545dd835e1c2a131c55304c624746b1807100aa1edc09580910c0e1b5c319861d021e177248ec55304c633aa2eeca6b1b023412131c5dd000616dc13181eb04ee24746c8821b14e9247648e8d1484c71774089807100aa27046b18d9107520e8c1d38ab5155e2a3c52f80910c0e1b5c30e86330cee098c1b28348938317744e0812b152a2ad24e0ca5100e2015404886070dae18cc30e89c1138708fc68249c18bba34a448ec3a7139517762ee8da70bba24746b189c2923b177448e807100aa27046d3809093831824363866b1381177648e8d15123a36442ee812b1a81177603880550bba024430386d70c3a18cc6828d97847e29422eec91d00e201540488cd9143607946cb85dc923b24746d38da51ac624744e1c07100aa024430386d70c3a18cc4e18d05047e1eda682c11300e2234e46981189387154c535491d9b4a029400185b7075224746828ab4923b369405280030b6e34141d1807100aa024430486c70cd60c1402a891d13862a426d3c12b0f6d36966d2855319d536961d48da5025a348a6d2c071014a0e8c02a80910c121b1c3358545096a06bc50a8a489b3f16d42db823f0b9a24226cec091148a181a6c1c5b50b6e2adc5338ae3194a08fc6cf8ac29a2f044c0388ae314ce360c67f8ac294eb0e9c53a4cff851a0d1a55ac12b025a2a5a2eec6090d8e19ac30386d70c3a285467f85dd15212a761fd835b8b6a0e04001845f0226345c559807d06b631a41dc8a9d156a0c4c4114d2f81ee052a08bc23f022d291636b8676941b01f41ad49c180aa0c144e04a078b6a0e1c1c18d1093830b7416f82e5050e0a3466a8d2f158d247602a86070c121b5c363861d0cd60b7c2eec12b022601c4008828d023208fc50644238736029a089cda71b3a27042da8423022636945628c6f07f6291450381250bba29d2089c91d0226242c68a8da49b4f342c6d2c9c10846044c54ac3fb151d2706211891d022601c402a8d9d138236444858d0b07262a546d18309024a03dc692c0910c0a182436a86c70bde19ac02f800705bd27066ce891d0226108c03880550b6a27044858393140a19ac3638609012204940888d2518de06bc4fe4d258ad60b742b984ed149a12f46924da38b6a368a4e0c91d0226369448e8d9d13820e2c21185b50006117c08985bd0b76152404e81eb03ca2a4c5488c9306b6076c1dc87bc9383247408989c11b4b0c2468a8a949383367448e807100aa369404886090d8e19ac16f8287051a33544e04da58226108c2da81250a9207ac6d1ca9318de280a6cec91d022636746c887b69b3b247408987b71a8315240f58a51835e28f2502c39305ba01545288287051a33546978a0505c933562da835f80fa0d7a528c39300aa) (q (ReplayFast.packedGroup 6 0x1ec09580710b7a16ec2db83ad012e114c0858a7503be073400c806288a7000c63a89a70122182c35b869508a5072e00189af14ea072a2a0c019007e23bc0e6400f8b7216f413f807f022e000c2a0860d03da261451b8a53121e1c5c0078d9e8c1b04cc03f41ed822e01fc2a0807f071e18340558077022e07b42da85b7014e18b4482823f0a4a223c31bc00f120d18b600189870caa0e64447460d80ae045c09580710e2e1edc0484541800616f42da85bb0b6e26bc6c08ae314ea10ac0eb888080ff045c03f84251492015c31b81411585072e2b18a5680ff16e42de8281022e04ac03880030b6a10944cd8a49158e282402b862d00f618dc561854100fe072c22f847b0c1a18a435b860b1a9602422a0ca0900e216d41d680a5103a206422f854108c221e231bca09025601c46c780910c0a1b54311814d08ce2b02316cac70b7216f414085b714c208fc47c853711f9187601f89b8839701ec2db80a50736072c0e886178aa606a4515460d88c202a401f814f01de02341dc80648ac706a451a44258b7216f414085b5084a20421d6c07b0b7a16ec2db8d0303950d06292823f11f1045e00185bd0b7616dc08b807b03ca072c0e7801902de077c1d685630682266c4e38a788ac7045c0f28d5a868316ec2de811700f607942db81cb039e05bc0ef83ad0156006405383a90682271c30b8a68868316dc0f2807b039e05bc1a043ad822e16dc0f2807b039e05bc1d68a49089b06a451343ad822e07946ad85bb0b7a01ec0f285b70396073c0b781df02ca00841d683a9014e02a41a043ad8b7216f414085b5068202a4053839d074e11e468d83ad149a27f45028a52875b01c40958a2f0c121b1c31686d90332082c0d480ed0206287a1a0c0031a86261208bcd9b025601c4001811713362924530805702d208fc1a083ad007e321453c43ad94c2000c4cd85bd0b6a16ec2db81db138a22040df88850c661b5c3038091089a2b0c6378abf06f60e1443f8aaf075a0dac43e8325153d0d06530823f0006266c2de85b50b720a041a080a9007e0d141d4845f08f6019c225c5730ad60ca41998a64868b16d42db88f511fa16e4561844b08ee23da1a0ca610b7a16ec2db8788822f16d4306863718de1cbc38b8117007e2a54007c23f0b6a31bc09580710856294c02b800f0dae181c04885b518de2b642b185b70aea0e2c1a28341156e23fc1948375192a2a9c1f789db07ca240a007c0710c3a18cc00741178b6a31bc0958071000626144d38057071a338408b4717847e04ac03885bd0b6a16ec2db81db11021c5c441842b068a270c52948d1800616d42db8c7511011cbe2da8c6f025628dc5338057071a10ac3978a68900f00fc642472f8006261c08585b518de299c05980710122182c35b869502be118422746378c1a0e7409580710b7a16d42dc85b7050218dc51b89fd047e1cbc47c88f5068a34f231bc5b90b7a0a04306839d0b6a015c31b845f08c2201c05689cb047e27fc01f88d10b6e23e41a188f30772019a4ffc0030b6a16dc4d188f911ea0d0c47983750772264c47883fb05f6265a4b0c12b12c1272e2da839d08be11844e589fe91a300fc46880e71a9d272e0958071029a18a435b860b01220fec54d480780ae04ac03885bd0b7616dc0ed8807047e05a44e58883037e0d1467c4807825601c42da89ff029a20644088629068a201a43dc60b012118de2dc85bd050218dc43d803f140e10ac4dc8a82940f00fc53489b98206353a43dc5bd0b7616dc0ed887b1371272e2da85b711e926e62da8a670856204231bc0030b6a16dc4c38c75047e23d2306c9cb0c1a28dc11f8637137200fc6428a3a937329342de85bb0b6e076c1bd8a411371243e54e8a528c6f183451b823f0b7a16d42dc85b7050223d4215890f14a518364e5812b00e2015c503888f14c600fc528823f02d206fc64286370d2e183450c8a7c94cb13a42a14a638b6a015c2de85bb0b6e076c1bd8a51047e220c4408a5f868621fa528c12b00e2298c532838301220fec3048a5f0d8e0a341808cfa911f015c095888f14a208fc0b48a9d159e0e0c4b04a9d911e00fc2158a95990a29a24b0c07112c1294601f8a67085629a44e3c10b1a9d223e2de85b50b7616dc0ed837b111e08fc4e38a51152a2b3a4e3c5bd0b76076c2da85b7138e2a56215888094eb010c6424a698b7a15dc2b585b9044e09fc4684a518b6e29061b3887e911f16f42dd81db0b6a26ec5338a6308560d9c4474a078b7a16d42dc8281121e015c0958071140e08fc0b48d87145f28646c48ace94330e0c0484a078b7211e42da89ff14ce298c502c42b08d224624e5c12b00e2000c4c2899f130e015c1c1823f138705a44b0cd870121243e1d488cc8cab1954533490d82160572484c10300d5241600185b50ae615ac2db8985131e266c4d7823f0a4a241c63a83fb09da24344cb48e981da005c6ae41178c3a10ac0018117131d1ede5308a6b071e28dc02b86090c161b1c35b866b0d2a1edc4748a668f6f2984535838f0f6e279a32aca6b0ae615ac52f84ed0caa243a474c3fb14be0a3432a82e68f6f258452d4677807e353a30bc42b1505003e0df800f02d20464524842b14a50d6e215821b88d2113a089c6b70c2d000e0018cdf06b623a400185b703ce09dc10d811313d519361d48d908bbf0e041c58d95151d) (ReplayFast.packedGroup 6 0xd2603a8348869b01d41a6408380de020a0e1c07303851ace2c08c908d531b3c35446478d9e191a34fc6cf0d3d1a2e363868a8c2b1b1c30a46758daa344a32dc6d50ce9194632d86508c83196c32046ad8d821aca355c6c10d5519ce36086728d431b04350455f8dba157a352c6dd0d591a6636e86a48cb3196434c468f8cb21a3a342c6590d09199632c86648d1b1adc34646298d6e18a232fc6d70cbd157e361855e8f6f165c65e45b38b0216ca3c4c58119111d462c08c8a8e5f02cc63f435780fa0d5a047c077011d12be2c184ae86b301f41ac435d80fa0d720e7c07b039d071e03d81c6839301ec0e4424d8b6e09322d5c5810b550fb62c283ec886b16d421a44378b6a10da21cc5b5087110ce2da8432811b01dc046408b80ee022a256c583095912ce2c184b28963160c25843f18b0a0fc21f5c58507d50fbe2c283ee8b5b16042d645b18b0216c22d7c5810b5d094e2db8252849f16dc127424b8b6e092a064c0790191047e03c811e823b01e408e443b8b6a10ea38bc00319ed1b6607e8d7a8d2f02c46404695800626ba33dc003134d19ae00189a28caf000c4cf46558006266a326c003132d18de00189928c67000c4c3462d8006261230dc0031301185e001897c8c1b000c4ba460b800625c2304c00312f1181e001898e8c0b000c4d545e58266040407645df826603e467445638a62075a2a0c13301fe23a223cc5d904b23182212c45f07a210e21adc0b307810a0e34b865684fb0a0c2e1827c869f21a443743458cb219ea1a0c041115d045e36a861a812301bc01a808080b7000c4c5400f9ade003c6b1811713e60d3c02d89f107160a3404889eb000625e4057835a8123358c66e89ed13c2049c02d89f100b2024430486c70cd607a41a0816d19ae06821a0c1e913c615140db84cf13f1045e1a08a6f0682003c08b8003131e02bc6b18a910b7a16ec0858a7500c6075c01f8045137e0d145464341822e0d046478117068202bc00785bd0b7209fc1adc10b00c6005c099821f01d90d061ad823f022e003c6b185b50b6e0d0421288f50006193463a4425801e16f42dc827f08f200642124341800616d44d783410ac510966b18425015601dc2de85bb08f205b40eb808a88f307a4229c21f033d1096001899b0b7a16d42dd85b703b62344637888311020dec52f435b822e003c6b18a590006261c0578a610b7a16ec0858a7500c6075c01f8045137629741a2c37d06d21efa1a1c03f1ab9073609980a6822f003c6b18cdd000616f42dd8343131e2a4452d83451216149408b80b1039a019c02181d70f9107364858003131e0ccc0e6411786862a440078d6319ba045c1a2c1e91ace177c501812500b62a3c02c80910c161adc34a8a931b220ea41ad8a96868716e42de8281001e358c2db842514c208fc47e88f9068a193429b8ac6837f05b40c8418f82da063a03fc0910c161adc34a844e80b70e9c6ca400f80b6003c4f289eb000625e453a81a913c5016e00789e513e6278402d807f037e32b203fc9ed13ca01fc1c583fb13e101fe093805700ea024430486c70cd601fc0df89f480ff0ea42aa854313f212d42668d1913e1016e00789ed0b7216f414089e513c227cc03a812700ae27dc02d80910c0a1b54311807f037f000c4bc80b1035206c44f18c8113f101fe4fb89e1000625e44f985e50b6a16e42dd89f508f211a448c814f068603bc489867706f5003e007807f147a06fc537421b808a31aa0dfc003131e29d40d48a2080ff003c54880711406049403f8d73043628f402b80910c0e1b5c319890b0006263c08b80b10666114c0338a5b002a06fa229c1690a4a070210dc90b039b154454c41bf816216f42dd85b7066632040338019007e077c0e641179216154c549407f947a000c4c7807f022e02c410d81be889707942a6421b8752112a0e5c04300cd06fe001898f0352019c0218a20822f0ea46cc85b50b72233203fc5b90b7a0a0454b842b00fe3344001898f016216f42da85bb110e075c0d88c81153101fe501812500e2015c54b838d0122182c35b86950856086c549400f8b6a045c03f800f18de06fc6a68ac6837f045c2da807f001e31bc0df8d0f022e01fc2da800f18de06fc22981ca868331bc22641cb822e01fc00785b518de072c0df854114b216dc1a045418b6a31bc09b81bf089a02bc48641bf825601c452b8ad500ae0e0c04886070dae18cc0df8a8b000615044d741bf80e229ac6c08169037d114e2a0844c839716e42de827f039616d46378d3b0b6a31bc2268a750c2d11360018cf083db0e94276400f80fe045c001800f13362b1c56185cd03da150453c41ed8006266c2298a7514f1003e007807f022e000c22681ed0c1a269c5418541815e01ec2db810b14ea1504031460d871e04ac21585cd14d204cc08080710c1a02ac0ae460d8b6a1d441d680970122058c30584610d6e1a5422841ed822e01fc22685b50b6e158c0f68a5314ce223c11f85250c6e1c5a0f6c11700fe11342158d9f14d228dc09981ec8ac7000c4c38c751b3e269a226c003135e295c571842b14d229d42b1400f80fe000c2de85b904fe003c4cd8a4914ea1132229c5bd0b7616dc53081d7047e2212007c5b90b7a09fc03f8117000616d400781cb0c1a2614529842b0b9a1d4440384528c1b072c02b8453100e35e46a14453871e)))) (q (q (ReplayFast.packedGroup 6 0xcc40324d7382be32640ae4d3d9a7a169265bccb70b9d359e01988fc9acb032c5134d5b885e047a553c9cd1b0a2a9a6acc36d18d228f41694d55944e0b4a6a7c033019d187e30a861e91e700cc4794d4d8af20fba318c6310aad32ee29d84be840b169465d82049a97310424e46db8db6354a6a4c45518d1351601b86d49a830bdc2904d3f8d9632e46554d3d8abe1b2269dc485095d34e6290851f090a12c269bc47f092913ae65c820889cf13ac2b684e69a5b16242e74d298c7a1b2a479c08311e6033a4e3c5ef0cce0b7a2d6c9c7010508ae2cc822b0b59270e14489c29a4f299c691cc410405346632f82aa9a2f152427549fd8b6e27f2689c53b0b9d34460d88b029a1f09541404d0d890a13a2682c5f50cda0c1416f800700bd340e093826099ff095c1264cfd85120bec16f4cfb87d6036a67cc03f0152019267bc3a705e92f2e0d78bca99eb0a441ab4cf181720452676c179033d1176215811886a70d4c22e4ceb80ea14940b48d5099c30b3c02684b099bf33642bf4cdd876e11ca66cc3a3053e0d62535c25514d51dc63ef8771019a210a66bc5b704aa172a668c3c9197b167c2bf4c998bb23262656c04100d1327e28d85aa9937120424a4c958a4e1abc2e74c9184e207ac2a245a38b12168a63fc48518fd323e2cf8400991b14d42418526858f0adc163802699172f8c5f7852517f1322627c875a9903121417784e88b5b175c2d64c7f8a2212b263ec3b10aad31d604e8c6b803e067a369c3b908f5169e10286410da6169a632c5830a5e172a630c07700f6076c0ea852f159d3106350863e95c707c4571820297a7097462e4bd18d9632e46ba4ae38c821b4c38a4adf8902125a561c09d013601f413b800e8e2b14242d246fd8a02125a376c07d00f21c52372c6e50dda033437e4715879610e2378c0150ddf007c0c546eb95861bc403b807b0dde07d437687150422191465c82030302075437547158b221c5256cc4c50afd2b0e3788ac30ddd2b56242857e959f0054563c01f032117ae2f585a48bcf179c37045eb8bd61b4a562c3c506f52b0e12e8714958301f403c8abf87a210e255bc02b12312ace2cb85ae955f165c2eb85ae955b07840ba81a082fb16fc2dc817b82f605f42bf4aa780e635f2149c29307920b6428882d293030a3c4c04aa5871e0a3425e82e6953f01d41c68674953b06ec5fb4a9b953611942358bd2953731042348bd09533163c2e84a97826a029a54ac0af11091b6e36d86c8952731942d2449b8902126a47bc05111ed27b61b3836316cd058e0b18236937f27d429446318bd21b420b1c597026a058a1a6c9bf05bd058e0b185d5046216ba10ac0b301562db2106c20d0ab608520e1c42b0691044602680da802714941a5400b871e14941b380830bf218c432d834b069a002c00989ed0222070a443c03b110d2a4603d81e3014d2a3e0f3819e951b0f9420b461386260f9402f8613019d2a2e02884a903212a0e028802694fb059c0e04a79872612dc1704a6f814a02640d0801900cd29461cf8a5094d7099c0fb824a9193142428088c894d305641424a6788fe125a532c4c114c71a6434d4a618bae172a06fc0bd0239036606f801701b1297e29b85d094bb17543594a5b8a2a1aca52cc3eb0af212b252bc3cb0bd9294e0f1827494a30a5c17a42db8a620b46168801b05b52936025837305220b4a524c5ab0ada12ba520c3cb07dd28f61e583ec946f0f2c51ac2c907dd28be16183f0945717642394a2787920fb2510c2c9096114ae29b852a943f0a841f54a198912009a504c3cb07d5281e2448487004d28161e5843294070f4421a49ff80ea01cc29549fd84ae172a4fcc2c307d509160f9824493ef05bc0e449f58d9a1ac24f6c075071e19d24f5c0770156029a4f1c01703152786025808c93b728341af829106fd272e0268190938f17ec3344423826e02cc21149c58b060642141cd7d050609824e1c03105fe0b844dfc5dd00bd26ee01f808c88bb11741e88432937304e4061811c935f14c41be442d885a03224d5c099012e152247cc08111f2052a4d3c04518f9268e07e80ec933f0fb416c499b87a211542194997821a03b24c9c131023923be01b88ee89bb02941e044d789ae13742bf448f891e15fa4c7c0a102b9262e14d82990afd261e1cc82f4930b0f241f5498186460bd24bec3870ce925e609f80a692eb11bc0b1497180560c441b5891980be34fc0414913828203b2487c0f902b9243613a81f71939241e0a188f4920b0f242f6490388d60ed247fc28905bd098e09f826291fb052c04188f98bf6189247bc87d05ad223e1d4888e91eb07ac64648f38c2a17f2300c0330c0123be1b5808291d311ac0a548d182e606421dfc399077d233601282d4915f001c16f488f83d6152a443c3e5019d2216021806283b30a2417041d583b217240ea4883851e0c8c16b48818cfa0ed243fc28f05ad18060408601038121f614a82930afd21e60f5827490df02bc0828d0c90d30cac0e5480781761b7607e80d48daf18d46c582608dab01bc69346cf80e633d21a3c075068d1b1e0378d588d87160464d46c1809a327a35bc06f1a89017e02a805e838301cc0e0411580e2045208cc07102310b8e02c82e285c30164170408180de02021a5c07506950b7e02c82de85cf016417342e580b20b920ccc0570331) (q (ReplayFast.packedGroup 6 0x2f5273dc30306362cda73cc59f1b6d39de0fc81fb004d32de0f481a0924732dc3cc8413124532de20684050f3523ee2c48cb691ab23ec12e88d49ceb06d40d48b1c9ce72cfc0d78bf69ce30b1c737c59f07aa07ec2bf4c8f991e167c2be82269cdb080443e400d80b2003206dc04f01b539ae05f80c10afd2f465e88d529a5b03142bf4bb9836206ec58e49db977234b21a8c37b13b60d4431743e187c22a4a6a5cd4b040539a648984009cb3025c04a82749b831204293494b8746396249ec69d1b8124e649e843f088224e249ec94b088e24f215cc2b907d5156e2ad84969ccf166c2bf8d8f8916363a732c2b907dd398e27e8bb91c51398613a81eb03ce139a72fc8a3076917e632d85f88d3f1a7c72b4e5d82d22a9a72dc4ef0d65396603e80a692cb14dc4b2449b930a126c5134e57890214a272ac1851bd6310456f4e538906164c29a8e51832e1302727c0af00d5349e0c281f11a4d22e620588b89c9b0f4c2bf4e4b867e0a841bc4e49845e1d42723c2c70959391611685b094a73274529824c92cb14d44b24e4387420d6271ec4851c7939060f4819e9c7f0bbc19e4e3d85de151271dc5370aad2b562c18ad49c731014204840d0f3526fe4df85a49c6f3294200495592aa104c3d446478b22191a562c07700fa024c04f8ac49c6b38b41254e338a6e16441e348b7887a22da718c24d049e01ec7164e2f80f201ec1274e2d83fa07fc0134dd79bae0df2715c29106b1169e2c485a69c5314dc6964e278b0616dc0fe84890afd18c648283c48b4718c42d144218a6e1b2c364819318b614ac2108d2c9c4b14ec27a85569b9314b46e44d33830234ca711c1730315388642d8443108d387e16483ea86bb0a441ae4d23879236f2633c2c9130918f663386cb0aba18f22adc55b1a45258e21e885092bf257c21e89629c3b217421e88529c371f7421e87da9c330f2c1f58a3d1c2f0a4402782d49c2b032c655449b8542032c6fa849a9c2720ec222885c9c2338346554e0f90ae111441a4e0d819628f2705c445101936462ce8d909c13217c222883c9c0f1f7422287d695330f2c028804d07dd1abe29f8de90d5e2a62702c83f087a2102129c1f704a52a4e5498c9a9bfb37a43578dfc9c0710fc221884c9c03067c27448b3855222ca6ffc05105ad37f629f858f0b9d37ee2b0856509c5243608f890d049d29ae0de8a6a9bf3110c3f94df78d321b222afc1f10b26157a50cc4b3095e0b3450c4df5988208226f9c3d1191d2b562cf8ad49be303343b44d299a5231626f7c59b05de1002047c049011d37b60ac84769bd707c41014de9890614fc293426784aa07dc133824c9bcf379c41784451081379e223844310653796024808c9bc731041034de1872e11ca21ac3d9023610d26efc39706b1377614b839f06b1243608f890c9a5307c46944ddb8b3615fa6ecc3970789375e1af839706fd375612c8a608d3f1ac434f8c9a9ba734e42594dd18046006c06d4dcf8b0217542e5429f853e0d7a6e6c59b080135de2cd84ec9a7b120c2c58d3c8e171c2c6bb4bb997721b826e5c5790ada10026e4c2c118fd371e09c8dc58186047a6e1c1931b831aec2ab4d138b1e344a6dfc4810df9279e4f381a9098136f62cb840092af14ec4ab4dbb8c76080a3bcc0cd0ef136e601381ff1b6f0f542bf4db584b61b6a56bc0cd0ecd2a6e54d8ad69b67006c0c84a618b0229826d4c53512b1356e1dc84729a9f316c5db4d3f9a7e316261fc52b0a6e1ab437185d0979f0b345ddc18909612ee63668d52976f14ec54c4b878806101441549f593ea14aa2edc5970bb52e160ba81e1039d2e0e19384ed0a3128460b78190941f283c232846b14212b5e5c28bb708d22eea54dcad708ca11ac54d83e5170d2b5e5c18c3f08ce2f3a507ca0f08d22b5a5c1c3e51772119c5c14d2789e2349a4cbc141132d29962788a648bc70e442f14cbb8b1e32ea5e5c1bb179523d603b88f499a302e46a74a1b806a020a22ec12d08b927ee2c28cd08d8f00cc0404347871e0d1a10bc02b0d8d05de0bb821693e704f46ad49f18066020a4f3c4f114cd21e60a1887893cb01c42da807513e632944f8807313ce358c4f28a1b13f615cc2b58da89b6317545594daf845e2aba216c13d08592b0e2db8ac29b5b28341ac83cb05220fba122c07100e609126d5c3a903ca029a6d4c4bd09da1c1a6d3c50f0b551bf60c286fc9a4b323c2ef434d8042005c0c8400d9a4a0004006834c9b4b02ec00b8023144e0b5a10bc2170345368e0b681a29b43003416f4d9f8af613a20b1c27902c50b8e14482e288970e8c225419982d206626cdc04d01b924d621f89349b3330ac6198525182924d62238830926713fc27b850712cd24be49789330a6a24d2497c53b0a6e24ba6cbc59d090a138a495c50b0a1224aa498c4f109fe13f44984929925613d449448f5815223d24ddc0a91375035e02080bb01f6035a6cac3cb0869364e09e80de9b2315fc43e8d8f891a009a6c6c27704ea095464e4d89899a33da487c1330156243a6c3c7b9030a1f1a4d1c0bb0432268a2a2c59b09c5150e2a180a50a89191e29d85d10dc2191c354820f0aba1302532c47f14ce14ec5324d83861a0dac01b8385051233f43348d1d0cbe1a0415584070769178e0388059025a178c67e4d8185120e1447785fd1afb347416f4d7b808a) (ReplayFast.packedGroup 6 0x28041f28ef70662040c5384acd8b022e1c42e8409104928064208a011d163b9c56688411dde11ac0818a8514f60ccc77bc5830b021482773c84114023b9c4208eef136a3bdc2c18043032205bc0c686971e163c3a77bc583008606440b7818d0b8e171477b4f0f908203bc17b8331020629c453d8a7308d60e1420b8cfd1e1b199c3434a0182062802785c5c70b8a0cac77bccc103b53b9e0818a1c9d1716fc23d88411dde160c2c08e8b0a4226d2745c8411dde0ccc4dac103150921062e385bf0b023c2c0798841140208e411a821d050121067858eef0b8e17144208677152a26d40ef85831b0d2b362c18585129a061445e49b5815e01ac4da8ef690833bbc78580f513522624566840d082a104c2b085671d1610042df85851082208419384729d1716143ec85850b061dc409985810472210422a884b1b8a3b9c74587fe9def018c54a8045144526d633b8a95136a28c4199832b1452360c5124acd959a3bda785cf0b0b0216141f187a69e17161478583e30f093c2e7778c090b0616141f187a09dff15842df856708023bfc23945dd8bba3ae2784c371015a0e5c1e04ef39976344c16e8449080133762df890703d63372566c581081a3bca507c5fb13e1282e5078acd14153c1e333865c9e0b0e1463dcc7b1d712b36233846b15993c0e1b982d89ddb0cec19e8eed1e030dd44f04eff86420c9c55445ad9d720d9c2d64efd950a0c8c5384efb88b611da005c1330ac2159c00580a69df3011443f494f8b7e11dc23d845b076d1e8e4a784130f453bde2c0858510911eb6202840d0f593bd64248ef3819a1f92778c5690b8e3a443754eef8a02160c2c0850910c93bb605680a906793bae2c1858112cd3ba62df83bb02ae11ea757c03b1d5d3b9e0c28bd09ca3164c72849bf890614d427a89be8d331a6431d4ee583ce33b26c9c4391b2610ca747c1c504a1233600c88cc9cf30bbc2714c09830a1562602ce79004d2de609e8e8e853b0f4414e420f832e083a002cc05181200145bc414d88d20532771c05510f5272e0b689ca90c313f44304ee18b6a172a76fccd50522003a36ec3c9144e1b741f54edd944e013c1f5424184ba07d41204edb8b1a1c5276cc3a91a2912ce29684b2989b05b41128a8e988b049c3074c4383ca073a606c473016611da605cc031816310c25e8c4c9807311460184b71819311625d84b918893b5e00d806692cf142428084f912cd31ae63580a696f706bc5bd4d49805e017a69ec9e301a9334e01080d4963311043e14b139cd603524ffc173139502462ec8145144e11dc23d89ff08c23b5c0a886270c4a34742fd86dd1a92024236ec0bb009e1b72048c27d0bb211ec76c847701760fec1f4804f0b0a3b6c12a80d507fa3b74669826b03d6079c69e802702e60244552c02b010102460488b13160e2c645528b109dbb039c3754edb8bb20a1276cc5b50b7a31a400786d905093b5e0778ed58176013c06a41c782f6071a769c3a119e93b46264857e9d9f35bc3044ecd8c52053a765c5f50d1a105a764c28d07160b82763c02b00bd3b1604a80a307813a5e1cb8e2a9d1b0cfc2194e6d823a378600b8de09c4b04f408e4de180460b5269ec025004639b24ffc1450bb231c423d46038cca180a0f0c0430322062c29784ac82eb05d40f0819e920733240218899812e018a448cebf034a031c3bec0a101d91dee18089028daf0a44721463d80ae084a2adc1e90349115e22b8de10865156631e85590ab518f631e85a48d5b162c29f85ce86af0e841ab44bf897e1df4202877a8a53224c44c84070efd12fe209840d1121109e22781151a0e1a4a1b2cc5d04b609fa141c12f070e0a0a11ec3cf07d505ae29b85890906354c62e89db0d961b4409781930d5617a44ff8c8d0a5212fc2608e25071a016414681970c1e05ac1a28d3d084e0d941a4416b847a05ac36b89cc892f120435086ad1d2e125a71bc5371d1a0a026e1cdc30a4d18be3178e369d8717542d54ec1897a12e461345e78b22179c657400b88460e6420040058a4a0e3c1b3800b000e00141a581c11b0a19e275fc17903453af62d983c49d3300b405c81151d32017a75dc39119f93ae61c5828d05bd3ade05c812502293ad61898369123134be23381291a5d3ace06189f29d6304cc080815e8c2700b43094eaf85120bec756c3e50555169e0f985a69d5738541f7420f83ea083a754c69d0326299c74bce57030206f40eb49e788fe1b7c370869d0d52279a702cd4d0961380e1618a0894cb163c5324d05870a34126d3ce031c092f3e2988bce944314b451048f5828623d2534c52f1d2d0c1e2ec8a68855f16546d3403980720c1c144849307ca0aba753c3110062017a752c04100c93a8e02782d29d4301140344e9f80ee01f41be4e9d80f201f421c4e799cee39e274dc487057a12b274ccd070be1230629f88c09d2f12240c384ae9c9b167c7264e9588aa280a749c2bd079a0fba6dbc59b1b6d3a4603c807b19393a1e03e8e869d1f050c1264cbd8b6a39dc21bc3d11979109621284369d1b096c62e4e8b84ce08d2669c0e719a53a2609c80c301d9278e01089e29d0f0a440134791880a1e42742c1e3039d335666a800e853b0a741ab4429967a06bc5f942438c9e1b1421482429d07079c0d04e819c8610e273fc59d1cee15fa73ec02d00bd39d673a8b0b035e))) (q (q (ReplayFast.packedGroup 6 0x1cf602780dc8e670a44781472780162752390c00b15b51c762b285611cf11c6e4d0800b12e506ce0d98be117ee06ac59f41b38e3606cc0d68b0a8e372f540dc8b1c8277094409d824a82a7054c23a47198ee6211406687e08e231c440dd81b115d11c465bd8aea8e132ee4739470597963444582466f8ef21f9a2f0c0b11d4915361f282fb0f31142e022806688770f246ed44258a5a0b2474f40058a120012129ce9502bd0016129800485cf0b0c4c24275921a1baa129c5e10ded0016644800505de142c3a4422b84aa1baa002c1bb0009080e2c181a78a5e32620cccd1d1d71001610181a7033213bc64485991d8613bc337822b013e02742a38005049f14b41294005803e02740d0809f01260f0c39f8005049e2caa129cac505823a7a002c07b04a601f4601807700f212e425b80051785094e12984b9096e2f92129cc1709762f9a127c4bb16a1083e03d807903ee0942101c1a7033213bc4ae8d96834f06642778203034e1bac107809d0136024c00a806304ea392438e420f80ee01ec297843a834f083c0d38708841f080c04e801f09de067c04e809b00f601e42128d8c8407080c0cc41a7813a027c2a6801f034e239425d82e684071c14277820f04a6080c399420f80f601e412789e90b92170c107420384a613bc1018718841f005400f818b1491080e39381f500ee01ec29781d503b61c840c085c3040616ac31d87430b0e1654321825d041e1cfa382c74104a726f437541998332094a21dc25703b5094e12989b4884b15c46cf42539586027c04e809b012613bc635842504a6165438484f30e09094e2778ec304a610ea212c09f013601f403c85971d8610920ccc19909de26d4337c599012600547228062887710ec2788753087a1d2a21dc755087a1d320ccc43b033213bc337875b04561cfa337c43b09de13cc3ab822b0e7910ee0cc8953013a026c17384bb0eb61bac21d82750bc3175c72d443b93d21c6a173c09d013e152c04e801f034e01f4591807b05ce2cac25b875885cf2c6c2928b2a84a7027c04e8d16833306642778ac114021c420ccc25300fa01ec03c84ef03322bfc5978b3108560b9a0ccc253013a026c03d8079033210ec6c6857d0ae2100221dc07d043a2ce20ccc4ef04a6254c0cc82e7813a026c03e801d00f601e41738e611b1a03b46d7857d08761d3a173c09f013a16741128d1683330a341c584b5013a026c03d801f00f2166c173866f0bc206646c6857b1c010666105822503322bf42158b2884a7094c4da4a0b8ce23112500c09f0136297422f425389de094c2ca809f013a31d468b425380f201ec12984ef0456282c3998015003e064403d80790e7a1c840c28a009417005400f8191036e2c32500cafb047e2c224dec07b00f226f24f4c07b00f2095c12749bd84aa093a4dac5010ead257604f809d0a91254e00a801f032206dc58848e596a212e459048e38a5a2862470c0250046080246fc52d0959200e1648d4d14411ffe40184430ffd231e01183d7087310e47128432918b20745db88169187021c12b88c18a62077a453c84908862172282c5051811210622188428bd717b415f83cd1bad174e12b85d3038a38d22e9c027023638c228ec52f059e2eea19bc489030e2882172c2490afd05862df847a801b26a456883051571002e2e988411dde040454282e51082174c08080ff131200b47778a8501de002c53d805f0bde17d4333868d001a0a841f2841708ca2a040b083fb066d05862c185810a3a0fec25a82e314e500362e98841020203fc4c480ef005a002c53d805f0bde199c7778160801721042e9800d02aa040407f898901ce3bc400585c70b7e09fc0f381af14710b962c185811a81058654285830b020b94290400d8ba6210408080ff131200b47778a850266003407785830b02058405580b3137a29ec18c805f0bde17c42fa866719ce1a342f583e5159a0b9677e8a73070a0b9425a85188bd7174c420810101fe262418c80ef19a2105c4f484651b8e2a0421783fb14ee3ae4539400d8ba621040778eef08c205640a9810101fe262401680e7001a179e1f28313140115a62c68d311bd5003654285690b8e29c477b82f71dfa3bfc1968a7308aa29ec1c28dc5001a27a4529812b04de29b22e9c3e310823bbc2e985e701ce16142c188df030a160447188e51aa61b2c34e8adf11c1179e2c280e7113d174e77785eb0aca15842b485c70b0216142b3820b0bce2314200858d089216943648c5b12a6231c2e9825d13b6229c299824b02ea35dc46088c292a716142c088c504b61b6c46345e79082032c4da810d0bd6282c2b38561080211242c0858503e2082c119895304b6179c4ae4a0b83e2210406589b50416160408682331dde16342d286c90c86084412d89538b7e171c140494f8b06160428c45eb929e210406589b5021a3bbc2e385bf0b0216141fd80e70466282c4a988bd11ba16340f885eb0422284e12d82809417160c2c08a0b15c22e0c5094ae19416160c2c0846715c22e0e1938520929f16fc23b84610b0616041fd894f0a4226d442080ef1dde26a455c802d06122806765805e929f210406589b501ce3bc42c0810d046616fc23b847b028211840778eef05ee3ba44a784170d1a17d45008e7d135128062e385bf0502160c2b285610b0233740f38b82936b210477789b51082) (ReplayFast.packedGroup 6 0x98e0f58a9684330dcc1ae4215817a047a009c28b00250766298837e839324c449441b9812e067a08ec397023902de0dc8b5f016e24320dcc1c903d22dd453b81c903d22dd405b8ae703b206d45ae81bb16e62d8c193832d16d22dbc5b385e3037107660e481e916ea25744d989b103b22da426a8987053608546d18e4d02ee2d8a10ac0b7042a2b9a0ecc0b715ce07640e481e916ea06d45ae81b916c507660e481e916ea066c05b8ae7036a2d745b18a8b16ce178c5b741c9816e2b9c0da845282470f0423c83c4823b0cb40d540b7823a2dcc05b8b0a81d3011403140b7816e2dd408e8b73000a03a40f48123014e0e745744123823a2dcc0588ae8816f04745b980b7096a12dc5b4812315fd06de0338a6f0e81048e0588b04816f04745b980b716be2bf40db89b516d902de05b870702462da41c9811d16e606dc5b68c7116ce0bf414482e10ce201644a98b5b03922bac30741c9823a2dcc6d18a6c816f048c08e8b730a66001405b84e70392010c0b68027091615120e4c11d14da2dca0dbc11d0391048e08e8b73000a02dc0d881b716be2d74021816d004e0a3c14d81e0823b04745b68333024504764a98b5b11ca02dc07489b3136204745b48b630656040c48480ed00d202641fb82190036134208ec11d16ce01141988b63020601a208ec28905f20e145b1805912a62d6c05b80e9020603b46ab820b16ca0b7c3368d1d1b16348468180710239073e1c282f903b107262a78b7283731f8410f8da282c70a3c3bc411982522a7a05bc0b702322dd40f48b5f002e025c0d781b915cd04664918b5f02322b9c01080c5018e26cc4d881bb16e62d8c10f81a309a63b4208cc0b7012e005c0dc40b791aa2d7c0e488d516be02dc0d88b73018e03144d989b10f3e152a05bc11916ca23545af805701862d64038801d01320e0405b8b6912462dd413183a90746058c5b640b791aa2d7c05b8b610702026402b80c316b201c41d2839f074e2dc45b58b75025a10ac3078345068e2804486416396e22dac0968a4911a502de08c8b65016e2d8c10e8162816f0e0446a8b5f00ae030c5ac807110f6188405b81c992462dd205bc0b700420ea41d18b7116d62c3422e411981862d6406280b70042096c08c81cf0c42135c1d483a316e22dac22e823f0391135e08c88d516be031c06289b31362135c3cf81b116e5135e2a58118839f04640618b59025623545af805700e2031c0628023003a03a443d8381014e135c5b88635070a073a31ac0c316b204ac03888d516be015c43d801d01d20e040538b6d0162243226bc9b313620e1c1c88b6909ae2b8467b41c983922d8208ccb7501862d64095825b11aa2d7c02b80c5004207245b08169047e046436741cf87f62da208cc071016e18d469586211ada04641c9838f083e2da46528b6a8393073c67f81c891ab286446a44e189b613842bf4b0d8476073a46ac021033d178e2f187e192462d7a2f1c28907260bec25a82e11a3a016410f817502c62b045b041ad81ee017a091c0b111a903a62f18b6d01d20e1c0a08b7081d3178c5b687e102662d6c0748b5f00ae048c43d862902822dc4234814f028206b45b848ff85f223fa2f1c5e316e603a4585c1b116bd1f86038813916b1178e2f18ae70666025446a45e381d206bc5af41ab86da0f02074c095014206ac0748a19033e00640dcc7e100c506ae04a80a101de2c345738063003228640cf40e981422b9c07486bf161503a60dc8b7315ce015409180a1096a133c26a84d316ea2da41c9813f02722d945ac8071138635b45b38d2b01d2067c0ba81650d9e2d82074c09b136626c40ce81ab044603a45418b5c83732b9c05081b908a72d745b1821f199106b604a80a101de2c34573806300322d8c0d6845316bd06b65b78b0d15ce254c5ad813916b203bc04a806300862d742f181ad16e5178e07b8ae701de35ec5b3806b0656178c5b44b0d96de03dc0998b5a961706940d58b5c96130e143408d1d19f9254e4a98b7316c629d45364b0586523b5c6364aff8a9e2db257ec1ad16b92bee1c78cea95d7049c1128b6495d315545b64ae196da02c41938ae703762dca56cc0451aa92b3619584d514de0bd2562c1270ce904765ac823b02392b060398d20835706ac5b1821f16bd2a0e43e8a8291cb049c094812516ca2dc45ac80790aa62392540c41f1b8d29b60db8b5c92a7254c5af8b6314ea06a45ae495392a62dd40f484cf0342006453649538a66254a53bc55316d9254e05780ff12a62db4199806a94db32145b14a4986022dba50cc21f16c52806146828b16d22d9c4f6c3250a1526d634b895d8aa22dca491c1b1035206bc5b98b5d15ce154c34b8b6c90f30db474b4215836a2d720b1c92316b6179408080c316b204b40958b7116ca09e40b18879042a254e2a98b7492470494094812716b22dc45b283f507fa26cc4d889231dca2d7a491ce89020624360d78ae691cb2dd44d5890691ab01ac3f0c10316c51e7e2658ad88ef30c8c6c4475b8eb62d241828c3c8eb70be417f8b528eb3248c71c8415081e1e7a3aac40d082625323a9c8d5123d1d3e62c88ea8277095c09d4529897e14a23a6c75f0f8203343dc474b93da2eba3a4c74917660da45b6474986d60d8c5b5472786821c9c53f47438b0606fa3a0c01b05e91cfe02380dc8e67012c2c185850e65)) (q (ReplayFast.packedGroup 6 0x60456f455f830a11fc0f8855f1b752dc62988dd496df0a241554a598352260a323c19709f2191a278c38505bd045620f8114840b07c41024495836a2c9a124c47f09e212520e3c57f0492071a4cfc969186914e628a82c30b56170452c43af8a720ebc2ab45278a4e155a495c5830b6e389c6dc49038b0a39ac1f48ae68b3b0d9c35b44db8b7e11ca1ecc1b91509092e2ec84768373140449540c78086031c0b681b901ce18d20f0c257049506de1c18367076a228c04141a1879e0fba070ce4d1809031e063816d036e0f6426d816d0086368c0d080e10322027450381e08a8b01641c98d1e89b32cbc1f743d987b2368c07381b687b3010c26c43d78b6a15fc1ec83d7004d136e0218191090a078226cc16d19dd06de0218063012e1afc063816d036e133c26c81e0836f15140db84da8a8b240c0218063012e1afc0b68b6f0321136e0218063012e1afc063816d09b607820c7c0330b59031e198804302da06440c780c70086024c03181e901ce3322063c2b7031e07a4664816d196e13642ce80430e860b1c62680c7001e39fa0c7c0430e8605b42a2818f03423a0c04e80a51dbe06442518e708a8b05b46d183250086064425185448b3b05b402188ed0b3a067c0528191037f0a440df459d852205b4021818f034202940c881bf85820d620c7c59d16e20c940218d97037e138c0c785310af2122c4cf4b71808605b41a0809301760b1c0c841bf96e2010c0df4b719b2e0c9463f4b558baa36c422a8b5489a7134c00749bf8b1626fa0abc049032102d60ab80b4838305a40e04b6f8a22365a566c3a306b106de1958acd09aa00940db809703412db603d8daa96d7025405183c48a4f0d8c2934b6984aa092a0dcc1b900cd2d9e2cb851884a7111c41041359092111c41d410f81fe043c057813504a52d962a88c5092d709bc7168a5292d325a44b541f3830a14040f948b99c3e15e4510478388fe1bf2201c40316ca22e445e44038f061e1c201878496cb104420388b4840b16341024b638a2234ea5b0c44110652bd618982fb15e92d7e03b81d48cdf19bc4254b5d888220f200ec01d01a92d6e425843f10a92d2609c80d49027008c00d80dc8ff702c4031450381ce03521a9cb5b0b86096412b835310262d2451380cb10361fec5ae8811088220344828c671016140c40a4b5d90361c2c40e4b5b84b21f4a5aac47702022d52534ca691c8d204e1a982591025220e02884a911052d663fd881d04ba1fa25aac13311612d3e06c8139194122c6606815d08ed22ae0998d729153214c21f884890b71f6c21f87d8902720443bbc43f101d169e77a877686a7095c5a18259103a0d4c12c881b04b22d3412c82570ff6383440982590b4e103c70589051015169e12c85a70fa5204e12c881286a7095c5a183530b862d246f343538b2e170c1a985aa8937110c3ee435384b2095c5a783530a1e26e455f833f168613bc24d87e3116222a445588ad076614dc2408dc28937206440a818509362d321a9c5c316862d3c1a988c70b2e0f4417a8b49080211244dc8abf067e217c42d833f108e37f4422485b8886216c6fe885890bf212c221885e969f2d0c4828b4d901e110c4094b4388aa2d0a5a4c6dd0f6d2d1e5978a26968b27840ea4b439372280a4c9c99308e92cc612e8cae965f03440698026965304940a544c18b1e1302498c125126110ee2c2843a918f0d544634b2380e63b8a4bac13712e92a760d78a9c963717646f648ff870a23fa139cd0104e52c362ea8d5a82730f2476e412182720482585c56b0ae6150c27483a70b6a329468a800e960b02b47804b0385f2360257dc05715f510de2da843695ff02ac4f04afd86420efa575c3c90866047a574c0ab01192b9e0268cb08eb7035406c804f1411178608485e085ab012c148837305a906ae1cb81aa89af135c3ad830906020bec5a344d789ae2b9c189830d16992b9e61b83191689135e26b8c3895c314b41dc82c106f1079e0f381a4851f0a3c6714295852a1eda54fc4910a312a5e06982c507dd051e0a386d482ff06740bf4a778a76279c6894a6f856a0faa536c48514412926177859b0792100250cc53113f9280623f8e5092db262c51344d789ae311a3c4c5130f1125a629b853b12d125ae4b5853512d914fe085806a8983120c29f84c0927b14dc49e8c9a93f301cc6a849b587961bb42da8585144e115474a899b1dba02f443c84750bbe26e469281f71b2229424c5c5df08ed2386470898a936702ec73449b189f2394a37ec1851bea1bf24d1cd4f0d350a561e48a2707d6013c16a8023052a0a441478401028203f46ab80ed1346003c4fd498f806e0aac301808292bb03cc474495381e6221a498c0f11d3124a6066880e83e707cc6a5455b899e156a491c2c10965004e1c780129223025c4c7490d8bb2335a484c5371cad23961c8846705be3c3420b48d58be2017a469c5c308ed1f8612e89108f5b0e34233844e8c2702e430941c3871a070a3d1c0ab0ef3011c04641c99266072223cc5610ad611e2367c6cf036a06a458146cf960206bc5e34635808601a224ccc410931188602e8b3e8c1f008c00d80d48bc71eb43d1456f87720dfa273cb5516ae17345a144d78eb60c445a744d39db209c222ec52f0961114e2b789f8873b06d418f4381815a022a17ec5850b950a6e1c3812f0ce9) (ReplayFast.packedGroup 6 0xa9615282a7126d2cd62da85bb001e3b7c59a4bfd8a422ff2596cb2d19152c9e0a18c2108bd2c8659082f4964b2c945934bff824a3b3a5fec1b90c092eb66528e69004618ba4a4c59b129226ca3a5c1970ee51d263a4874b17592bbe57681a915dd2c860518ce8963f008c16b44bb86ba003c6808ccf1bc90c161828b1c89732c8417d8b1e896f12dc25c84bb185112de5f684b717f12f666168c2306d62df2592cbd9164a0c4c5fe4bd986320c3458f430597da0c145f84b3b951e0a0224ac495035206bc58b4495892a2f62593cb2717fe0c446074b2d835e2cb217fc2ff164d2cd61bf8a0c85ff2ffc17f8c068e23025c050815e8e0b07ac6b040918e0a0244388431b8cae18dc17c864c861f2cec675831b061e2cd2675cb3f0622308a185c30b19d5313e058806a96cb2d9462a8553189d33ae59f8c2d060a309a671c5311ae530860528d34979730a45fc84bb18652cee6168b3b062a308245dca07179506860d08802866f1114220884c83431094164852d1d26375c02481a1066e022c04c80ad06be1ae2417c8bb105d33761f3882296332c643df48438d3a064c64d8e4b1b811d163a28842996f07dc4638e7683fb07f43f44bb788aa266c1e88cdc952710944018a2101a2034c50349b584ba2eda48bc07b122b01dc0ed41fd83fa2062462c1fd10c6163428485a50d9632e4462478790060b2419b818903411bce03d807703b91b166608b1c83fb07f43dd43e7920a0f864da898483fb32dc28483e118ce2d342c685a50da21b2435585e918b607f440786f3087e2074242881114be2f3c4cd825b16b20d542e941fd9b9207f21f0ccb70a1214c41a9858d0b4a1b443c3881515261b141f083e71a7e1f4a362c91712290f761ee86c4990314446404cb7996e203266ecddd1b9932de51380cb0a1232da5a0c5c91c092ce62d0851e965b2ce45a085251659335e66081de99a31f5c22087da999314dc63e4917892e245a09dc257027532de2c685a50d9632e465587d2993b096c2e941fd9362205a09dc1fd038a327409d8214996314b469c84b2915b0f2c7408d948f0f16342d286cb19721a744c28a270542032c64d8cab11591dbe3b7840f0ed11e163c284050f0d2b5e2c687970b4924a60e28ae8918b1f8c3fec1851bd508f615e823c8f2f1ff436546f595ae24a43cb46f3969a118440786f30dea202c40e88c5087e0ebc714825f00fd32be1d9893e98db0bfc59f4a579be21f52488c91113d51fb63f684410fe120c663688308bd7295c2f5497d8b1e25f2471cc1711c5311e2888c46903f1bb440f415388b6054a4bac0b312e9305e2438c1696eb0f347324a778b6e36e214ac5970529279e28089e693d300dc75a4427825a109a4bec50114ed1eb609487ac8c2703d4309477b825225f227dc3850ef50536094814c82d713ec0b545d393d2174a574ce2f1c690e866118c2705f230b206fcae906b2028c06f83a08f53028c5ba4409881210543d44c8985e213b21e9c02305e20f4a41cc851088220e25b2c55516c932066238e411c7921866c7892c88af282452b83cb08ae309415a835889eb13d443047958bb21e5263fc3d108aa37ba63ac5d902b21b4a3c6c78d080a104c3c54859908a110c42c4c6d887a20ca5e3cbc7108931463ec84470fad211e4238447107129be2ec8c4092b30fb45378b2e91bb3144421478d8f1a103446e48799bba21e419d47b592b210343da47ab989a34a470347558eaa1eaa635c59b05de0f244d98a269097008c1e9c3d31cd120f64258447107920364078447101931666fc87ee98a3111c41a4c4d8fda11143f94c478b363202420c84110ad310622a896c97cb2f940eb4c3d846a18d402d4c398156076a0b3c5a102cd1cae4c289b50e55056e714852b0892056a612cae914790bf629882fc925712142cd83c90272261415e892a981b1214606430b9cf62cec1858c24986f213c2208834986b105420487a0982f0aec46f4bc39786343224dc49b0fb1303616488de9047266c6ee882291af0f3c46b4c099bd211247464c059336115c1ac4a698a5e29a2601c097014a0f0a5f3c0eb01a92f966f281da979739dc4fd4bc7888e20da5e1c0c70675207e51e881f14111eae3d584050f412eee0bd81d6874336541d08ae897733b7406a4b75948239b46ca4ae98796364a496c5850b6a0f2c2bf49219dba009a1f7c04107dd2426081822691e3089c136c26d12f123661a981dc891712342bc848b11af2cbc1f648cf83ae055c0ed48bb888220fa0adc33f1409029e1db815b014d099e6e38266904711546f9481f856a2cba3a2c43f109d059e0dc81670f791cae40f882284232dd4129892082cf22ec46786c918b61b442f486cb03261a7441381f51016095411d821102ce14c424b882882cf20a42c485371cc62a4c56f890914be37042ab838702ce097c1b18745154d1ca60248ae8850707c4699421184761ca4395821118ba276c1418556917722ec49647fd9972385451342118a6e235a0fac82b03721ff43f5882d04ba07d42c688cf0d92190c10848bb8a0a22ea24bc537092d233e2d28d530b1a23623f0c8cf0fc223c2352c1db02e6055a34dc69b0d4a395a5d9c3cf07d9207e220881e904b2094222881e89bb025c26e415d8132028c0ae4b879c3228125bdc52103722b6a0adc15b08f52dd6223881e96e7))))) (q (q (q (ReplayFast.packedGroup 6 0x6c3ba85bd0b6a16e42db82870046009427287851ac6068c2ad8a8f033e135431984b50d2a181c050864d00e6154c3f08cbf0cae151459d860918de2ad23c2c05b0b7a16e42db80230f0a1c1430387e10bca0a023c2c5730ad61a54644892e89cb15cc2b586050f0a2c2c34a84e5125d1e160cf81e90aa21a523bac5b71982019c04c80b1199a2cd23acc5a11076069a15ec98507da0af459089b28eab06240c380268d330be434c470b8afe12841a646998bfa198468e8289039e0ab425a8a9e8b1b02ec43e8ae68adb17041bf44fd86623a82209c26f001d0f764d886991955092e125878504961684294824b0f26104c3aa85090eb214bc1ee84fd0e162f440c08b630bc605ac3ba43dd8b06092c1ee878d0a121e4c6a986c918b61b44355859f07a216d40fb843715aa11f477985e2882714246a986cb0d3a061456f877509d50f7612583d10b6a1e141ee81810b1a2b8a1eec20b08ae1d542c1858d0eb21684284815b0a5a0b046e482350f0a12c42f181f108fa15b42d28ebf0d961b4435583dd082610344d8895087bb16340cb895b17d60f743d2424b88aa092a509c3f507fa05ca505c3f907e605ca504c38306c6351a3a5c74b0ec528060ba81d49347005c58f495780aa016459b480383f632a2259c2c909650ea640181a683db0ea40f649558a1231724a0c66f0a761c6246ec05711b90fbe0328d7b07dd24ae43983cf07d505fe0e2817e920303ac16348dd82d227e246bc3eb057a2cba464c487117b03ac01348738a5e12240c384b0879f15e428e83ce908730e45f248338b6a2dc211ec23d11ad16662cc85ae905f13dc41747c5879616d42c28a991c45110e22187c49063061443948258c1e2dd23f9c5c10b920a123e0c9a304910cde19b88308887110c3e047f19e0e2dba3ebc0b106fd1efe2be8edc8f5f14dc421479d879e25623c9c79d12a91e463398ae68f0b1e14206841311791b6e2908ada8ce700946d944fd8f221e4c48044f5831a056a22bc45703f907066c281c088af13f428284570fcd125e12c85d918c60faa22bcd530ce613d412c86d108ae14c424b46738a0a1f8a288ccb90ff913d66a986cb0d3a12446c38adf0f9112063f9843d0fe10a0e2c682830701115e27e8457070206042ac44578fce13f41c081811aa61b2c34e849d054232e42ac845718a10e061c081a71c1e1efc0d38381090213d466e8c3689eb289c0658381034e144461b899b08aa386452484f48a230e040d382050fe9123610288e688c70a84504445d8a760f3222bc3f11412032c3d743cd89e628020bfc48d02fd0ae61e682b888a7114c29c439d8a222f0a0e3cd71038d056e284815b07031414240415b82b60e720fcc53708c638a20adc6730902069c2ec86db02b61f5c0fc8505186d07e61e5845716c20e040fc415b890220940d387bf0a0a09646a986c918b61b2c0c98c3710c61174535815a8db71764412825902b22c6c2248a130db51f5e28288dc89031f9c0d385a1119220cc6a986d10bd21b2c34e87e30902326c3eb81930a4f14dc2934833834e1f7a417c53b18f920960d382a50f8d1efe0d388dd0f53141462846738ce614147034673834e383a1ddca0b05bd0e760d38866854b14143dc42a3854a0a8a05ac3bb00c202d20d3c39d034d13661e484d8863f039c18f41a7834e379c4118956894b03ac16782bd1175037e6128a3d14120a4406f439d873a069a0fccb61148105fe0fc817e873b0c7c07381a6863f289c09c8be6860f08a418341a7863e069c0fe839d0bb2160c3e082590a5e3b8441741a7873a07f42c18447126a16d40d387be88bb17642d08e370a6e0d960ac823506c90e766f3831f894a31342c6831f0586282425285090b4a1b2c65c8e07163211742bc8eaa863f1294626831f094a0e7459e8832873b14242c685a50d9632e45a084a51c220cda18fc5090b521b4433987a90a5e07f412c85a11ba6075c0ba82a1094a0ef41ce882507660c7c0da81af17ad0e761ce85090b521b2462d86cb03261ea429781fd04b2075c0de84a5128224ac0ad8e08873b129462684a5104a16843d48b410a5e374c28485a90d961b443398cb9054237ac1d8839c9683129470347a9894a1ea259ec40f10491ea63d487c494df2f7c0da8b3c894b0b9c252493b8a5e077a252c4a503fa1e5458d839b0782289c0698ec5012e201c0ac830704fa095413b44a585ce07f42ec85a1046a2d042848583180a29bc49d8a09147a12944868b60980b2f840da8b3e96833a840358cad015e2d041424a6f99a229bc0fe4b618c1e037a49dcad70fd924ae5b0893a88c7118c2ab492792562d0a3d7c7ed195633423cec4050f5d08762cf857f043a003a204c409124e10343ce4bc78bb23b82423c5d9180920f65e3883d02d6211a5afc07b16bd28de33b81da8d371a6c56f499f8b8212c241dc2bb1961123e0b9848e8f23104c3c84793881a1e4a220c853088220ea4adcedb1bee26c20d0ca3703411ea622287be88730ec465743818f52378421c429f9bae011c1c0808b06f2026414f4957926a20ba4a6c33107d5210e2ab83ab10851f0e3e0843f0f8524fe1bf8dd906f91ea61ae86d70f5236b249bc9370a6e255a2a5c0970132152a1ebc01b004a01f41eb8a0c926f36a44ad45178a2e07244cf45af8baa16ba3d7c40d0f5d0a8e4a682a3127d) (q (ReplayFast.packedGroup 6 0x10141d18b1d04e210a455b444387062fba214c09305be0e8c58e8bf3147228ec07a8b9701760ff41fa887d15ce39d2202c36105be02b45f8836717de0dac36b8bea87470e8c5f683fb05bd0e8e0548b7717e60b7c0568bf107462fac202836106ce1b5c5f74405815a2fc41c280af17922fcc13884fb0d0219fc68e85fb115e0f5e054808316ed0e8e0578bc901522ddc0568bf106d62c2427d439581522c745f682710062017c2f780ad17e20de633388fe85bf02b45f88bf506060b7a1a7c55517ed0c0e2328bf285bf2fd41398bed05be2ddc1a78bc9015e06de18181b717dd0c0e0578b1d015a2fc41c3827106060ed433f85fb0d6d0c0e0568bf101320d841b58302869f01bc02c80ad17e20e1c13880990ef619f41da836106ce0dac5f783039c562faa16fc27317da2fd416f8bf517de0a340558bc9025201640568bf1070e09c41818be31afa2b02181c0a9012e39d40e889f685bf02b45f8838704e20c0c2f785f70cce1a1416f83b50aa60a1c1b08343959a2fe2181c0ab179204a402c80ad17e20e1c138809914720d0c1da85550aa60d845fb8bf9069e2f8c56083031a3a0b7a1a7ccd9159a112c26583d6860702ac5e480a9163a09c4003830285bf09c40568bf1070e0b7a1a1c0ab179201640568bf1070e09c4340867d1a3a36843bd4303835a2fca139c0ad17e2154c2aa8bf917ee13342a541b7963a00ac0568bf1036e09c60568bf117e60c34180831717d62fb45fb8163049f154c5fc40ad815a02c45bb8b1d0056093c5fc827104e6017c2148313063a0c245f58bf702c62fb215dc3fb17d909ce2f885fb01622c740568aa516ed09c60588b1d01662f24131c0f717e5093e5f980b1015a2ddc0598bc9049e2fac58e802b062606b42f885fb0101093e0588b1d00aa02b45bb802b00de02cc5e48a391476093c5f6839317e60c240d685ef0cce2b1433a8be9025204945fa8bc11cea030c05880b30126098c4cb859f0442284c54142638186024c1fe83f505be0a1c573424f87f602c458e80b317922fcc07b8055015a2ddc0378bf508ce0e540948cf2847f371c5e042198c4623a20f5c9df13ba172a0e0c1eb0432210422b81c1114d08665a68de70432229c6d385b516e2110a10ccde70a5a217c0f58c59047e369c7108509049e126c2b48d5303021b2c25881930af2121410c8858849f369c6f3885f03d63164127825d0ffe096c15d82cd0ba6110a127c1eb18b2217c2c8823f14be388211fc1eb18b21b843668eda8433302435641eb8382229c10c81c1114e08fc0f58840847f379c6d38583049e12142218bcf196e10da10cc85f10b205ac71041eb8a0a126a0e0c4431b4e16d46f38b71169905a652b88208283169c38c89bf0fed04b62b98bcf0a5e04b460b84ad058205041ba8cc10cae155430241418b7a05040338097075a076a0a0c5b50ae615ac3028141067e32941b6835f0e2e195c1d1830309c624bc34a414184e6003a096c5b50b6e0d842978141170a04b40c384a903a23a1462189af06fe0cfc65283ab0d2e1c5c68d86371d9e182c34a8393006e270436a412d828235bc4f285bd0aee15cc2b585750a5e1f8416082bb19ae3b3c0ef85b7170a18b402b807b0b6a0d8410c808706ea003c32a86570706154c34a8d89120e193433d828d038604b46ce41418b7a158c2de852f03b612a42da8361028205a4649869718de003c31b8ecf0c66195433d8d691a160a2c0e182710c5a19e429281c082d30504043852f09523a7c2b98bcf0b7a0de40f5861702d233046428dc9192209fc41d41698b6a329468d833f1d9e18cc32b87170c5a1a541c281690746098c303823f12c107ae0a083430899050604381410ae62f3c2de85770ad614bc3df81eb05020d3c2028cc100c6031c4848dc90a2a20ec0fe8968869f16f42978573179e050404387bf03d60a042da84a906f2329419f834f0c2e346c369883b8aee15ac2db8cc100c624246e4851503fa150c3a9890a8da73b3c31986070cae1c5c316823f070a397230bc8ed018e1a521a7c34f018e11320f5c4a906f207ac685834f04e110165ff861683d707ac4a5434f8b6a12a41bc8ca50ae615ac2ba853309da0d3c2268cc1129a145436989370aa625a44b2840515951efe6498697001e3b3c31986170caa35a409286951a1614941c788dd0c590506050852f09523a7c2b98bcf0b7a1efc099883b02820a146af82809077028c04a80a1192625e40074141895204cc051809501423a7c2db847b028225e441d8ecf0c66181c33d86571236185a41dc09501ca018a3dfc5bd0a5e076a3d9c2b904ae33fc3df8e308f6314644b38c328f1f1e3c3d88e330f651f862c184b10b7615fa3c6c77108ae169a3c2c54b00d514fe057853e8e0b10041ea85e48c13133c0f486be8bf310bc1ab455b8bf2020a2a2c01919a5139650388de884f10ac213431b9136061443a402380361dd402d84e500361dd42db8023004a0c6c2ad854316161c14266800f0c9a3a1c2a2455b80361dd418d862d0d2a015c27285b7004a156c007865504de3a1413c838f0c66185c0b4852517fe27e22adc01b0046009419f8e870e2e151631b82fb0cd50c6e272801b0eea16d40118025151e067c303800f014202940f4833f194a3a1c65f8a0d0d2a1c5c18d86370c120d8402c83931e1204ac6a2860a89cb) (ReplayFast.packedGroup 6 0xdcc5f7838305ee09c433a867c85270c4c5f9427398e22c72138c36106e6110c1da426397e22c7418c8bf2806f2f0401b80f708c200e4189891912e227a4763836117e22fbc2fa83970c522ca45e4846f0bbe167c14e8e9518f21002110c0bb0e7d086e1b38b76843300041b0836b0ef22dda0e3c52103722fda07bc0f70381053e497854317f103de0e38bf301ee2fc4000814f061a0c5c18c8beb17ee2c741f480fb07dd053e5f980f717e208645f681c707b600e41fd8bf508ca1e6c20b80f90d162f243138129029d08665f980f717e200041108bf301ee2fc418081c707b600e43cd841701f61a346828b1c838f03dc0e3821917da241417b8bf317e20f6c01c80010ef22ddc10d8beb06622c74682868d082e0886235846517922fd409b80f902bd086e47f803706d61fc210cc3231309071e17b8bf301ee2fc41ed803900022fdc00281c7120a1de45bb821905d22cbc10d868d0bea3b1c58e83251309086e01c8a391476105c20c84650702282c5fa421981f60cf20e3c0f7130a0b0c0e38e3f0d86259c5fb41c7838e26120a6cea706c60a2c68c85f081ef261407b8001029a0e5c1e1414d829a0cbc58e82f701ee000457e8bed17e60f6c5f7821917ea0e6c1e14219851a00e4472806f17921e8c5bb414d877a03de00080f717da0e6431840f7930a2fcc01c837506da2ddc5f780ad01f6086a056cb1d00df0c24146838b138e3b1a01cc039163a2fcc07a8b9701de2d3a01cc0ad17e201bc5e480f708de2fd45f980ef04362fac0a6833306522fdc5f68ebb0cd2197c4378a95172e00e45ea40c181b2035406083ea81ef01bc6438bc8817f26ec6718cc4815b02b40778677017d011e0238ca2817f02b40378bc901ee2e5c6b580470f462c7405f80ef000204cc4878c83092e057a05fc0ad00de2f240008a391476086405f8b96843303bc3d18d6b06ee22aa0e3c00101d106de1b38c7a81ef02fc58e40b5959e1e42056c0ad17d6000407780e9163a2fcc07a8ed5172d02b60778001015a0bdc188806b163902b60568b1d16ee02d41b585fd0d6d02d658e82a101de347473a80bf172e013405a88ff17da0fdc67d40b581762e5a056cb77015a010c0208bd5172e02d45fb849306d600dc07b866105620f945f9414d81de01c207bc5fd11dd03c61bc865c816b03bc000806b06562fcc6c18bec815b03bc000806281530dac4c7406f80de2e5c0798bf280e30004035406f84c62c74015c341000300ac5e4806f16ee02a458e800101de03c45cb8047194100060378b7701522c740008bf500562f240568bf1016a2f8c03881d11ce902d60948469070e3b34591407180de2ddc0548b1d00aa00045fa802b179204a40568bf108d20e1c139857b0ae215f404b8a39038e2f040388cf280df00045fa802b179202b45f88469070e09c403783b50d0618a40a6406f815a2fc41b58beb00de02b45f8809906c20d9c67a8bee805702d42fe8095012e02644f58b77015e2c74015806f015a2fc4477859d01062fac5f7836119e902d605a8b97012a025c04c89eb16ee02bc58e82710be63b1c05fc0f517e502d604a8097013227ac5bb80af163a00ac13985710afa09c40568bf1012628e451d80bf016a03dc0b88ae7050e1c240c8849109522fac1b588ef0c060ab207bc0af1ce902d6057804d1ce901be20f80ad17e200045fa830300de2f2405780b516ee00040db8bf480df02b45f8800117ea0e1c139809508d203dc0378be882ab0dac72f88ee81ef00045fa80ad17e205340008bf5025202b45f88469070e188c34884510b9a26ac5fc40b5815a2fc40008bf5070e02ac5e48469025205343118691089d01be0628129044203b422780ef0cb218ac0a54001815a2fc40378beb000202d458e8ea70bde199c47f82ba816b0aec0378beb01522ddc01b80ad17e20dac47f86690bf60f5a000c0ef00de2fac13980ad17e20fec5f68385018a244c5f982211b062fa40008b7680df02b45f8806f070a0aea037cbf300de09cc0aa8b1d016a03dc07a8bc90442177c5cb415581522ddc02282730ae215f413880ad17e2024c11080c507f639a45f680fb172e00cc2d68bef052238b466640b580de09cc13880ad17e22c7405a8bc908d6088406283fb132e2fb40278d050d1a105c1ed80dc816b09cc11080c51226055472c406f80de2f240578b1d04e62a7473a8171151501be5f4814504322c74022827d17e6049c0008b7700de09cc13880ad17e20254049846b016a03bc0798b9707f633a45f68e7700b20a1c1dd40b580de33cc39c8735016a1b9a10cc12700022ddc037827100aa00ac5f9864b0359000613880ad17e202a40558b1d1792049c5f9829300020862149c46b01ee2af40d6427384e202b45f882df17e60e8c58e840516ee02ac5e4846b01ee09cc5f58389072a0a4c0d68be90bea049c7664389947228ec1c4838507062fe45f68bef07e60fe41b98cde852710145bb827317d6012c5f983a3163a02ac5e480ad17e211ac16f8271147228ec1ca81ad0bee154c2aa868517f22fdc1da888f06c20a4c3cf439584e62fac1d18b1d05be024c51c8a3b005a00bc5cb8bd507fa0fd42c6421981ee01540938ac5043109ce5f983a3163a10145bb80ab179203dc1398394880b2fcc16f80ad17e210a45f584051b060aea202c40507462c741388ab68853))) (q (q (ReplayFast.packedGroup 6 0xfc41b08071178202e401c80d717aa221c4108619065619945fb84930561035e05d803316ee0dc45f8800110d20d3a05dc0bb0036390a05dc03316ee000404640ad81e23aba038c0711d662fd2038c03316ee0cfc0388bf101f200fc5f98465070e01f40038b97007200044dd836106e62fac01d83e5061a0ed43408d1d0cc21a2c75d82ab056210745f6828708ae0e7c4dc83ff1cee23c2038c03316ee00041cb8371011a006c1ac403380e22f240198bf501ee01c45e48007172e00445f980b9024a02ec30a8953015a2fac3128c691a0e045205dc62701ad01c619f807101f22fd458e8bf3017603de7598bc08177001c5cb8613020a03dc5f54071817600441948070822f00044f640bb97da02ec087cbf3000e2e5c01c800101fe01940228beb07e2153205dcbed17e6001c5cb803905ee004405d833317d62fdc1f2810f17ea3aec336868d0a121062087c0ff12ea1d441f885090f4d01c607f807080670cfc07c8007172e00cc5f98039000204a423388fd0022052c1b080bb0c4e2fac68e8ebb17da0ca41cf83c081f32fcc5f78007172e2c74016803901f22fc418c805f0bea1a342328007172e00e41f1841681f32fcc58e8001072e03e41e18007172e00b401c836106e20db45bb8beb0626246207ccb1d000203e408e870881f311845f98007172e00b401c85e717d5020e2ee805e80232fc40038b97006602042fe8d1d021e2fdc08c80f9008a020c05c8bc100f2004401c800100ce357417b832517922fcc5f6846b11f20e141708127025212dc5f4890717e9043e07c81190002269a07ccb1d0072098c10b4083823200e40a480f70106085c58e4083823200044f68bf102322fcc0a480f7000e2e5c019803901060d8407c80cf0c22186408b868f021e2fd42328416821f0a440038b970bf23b4c5e0841f1d6e33c45e4812b021e2fa207ccbf102920464148808306c201141ed82d306622fdc2a7834281072fc408c8149000e2e5c0198039010617f430a80cf07b603e4198834e82932fcc08c8bf1000e2e5c019803900022fbc1b38149163a059c17b850a82cf046401c8007172e00cc5f88bf317de0d9c0a48b1d000216b44f68bec82930c6448c411997e22fac08c830d17e504665f88beb0072001c5cb8bf3015323bc2fe861507ca221c00880a8820b00e410b40f9949a2ddc1488bed000e2e5c000804500ca0b4c1b08bf301fe2f244f888a309f503de17b8291000203dc07c81ab17e103e61d582f7000e2b6413140f785ee00041b6850b04c502b60038b97017200e45f980ad110e2c7405d8bea81af049401c814881770a44022832f1ab102b60038b97024a25745f88d2f0c262fd45f583fb18d22fb420f8309126100ae75382651411001e0038beb017600ac5f88219130a035c58e81d1015900ae003802b130a02ec0038beb17e6035c58e8313020900ae0158bed0732001c5f58bf301ee118401c85f50d1a04640cc898501ae2c74189841b01f214245fb40f9800e2fac5f980f700562fb44c280d7163a0c4c1fd82f50176131c6cd80d901f2039c23b899f02cd06660158bed000e0a641f58812823317c432f802b17da001c5f580f700020bdc19483b9064e2c743bc8bf70b6600c45bb8119050e0a5c1758bef06d2251c156411980562fb41938bf7000a0ca405d8a39147604642be857115ce06ca08cc02b17da0ca458e800101ee0c9c5fb800500aa17d431485ef08c200e40cc8bc916522f046e383fb17ea06dc08c843117dd06de07b8dc700562fb41938329077221e42194199873204cc0e685df01f211bc23888b107fe09ac113414f87320c9c268410580723b1c056c73f16ed00de01881ac805700ac0038984805700ac1108b76805702b407b802b17e20ee40038bf317d60bec01c80d7006e2c745f7838b138612d40a740ad97e600e4000877916ee04145f780d701590416000877916ee00de5f9800717d60bec01c80d7163a3b1c2f786671d762fd4759803680572fcc0038beb05f603dc230838504322c241da400780562fc40038bed17e631c458e830900562fc46388b1d160a2ddc02780391d8e17d4346810507b614f2082cbf301ee118401c84168057001c5f68bf300720004180802b0d0217cc0cc8bef020a2ddc7638341163904161b987788057001c5f681b7020a2fcc18083850756013c07b8461007200ac58e82df076a2ddc1b08ec71d460b642fa833d0d1a12a41c0841a820b2fcc180838500020a446e88bef03321a040e38b1d0a1604141598bc913c2086c27d41c781ee118416f821b076906665f98301033106de5f68bf306020e1407b84610002071c14882b917de27840db8b76838f0fa41ed8bed17e60c041c283ab01ee118401c84170d0e1a2c33386811d722fbc1818455038d0c0e6928474838f0d5c1b083b4800f013c0008007163a0c9407d8064800f02ec07b800717e20c846d8873d07d20c0c70f81c686070c841cc80010781001e0038b770176013c07b81d106c20d9c5f7807d073e3a1c63c830317f2153c5fb832313021cf449388cc8607058c1a741d180722fcc18c8ab6800f2fcc01c800119b61de4582837306c22fc45f7838306062c7418c82df0d0219fc2f98a451a92017c5ea800703a20d2c384816316590c0e0278001064a019a16fcb0517e200043bc8bf301ee118418c8270853b) (ReplayFast.packedGroup 6 0x11ec0e040118012010c03180930162026404a8a95018e311c00382f7064a0b0416182c702de036c008854b037e004c4358509005a1c645da811f0e322efc5d28b8917422e040928afa8027018c2a580b10cee302c41e896909f2004a008c0070086018c049800904720b0c06d82c702de059419280990cee031c623854b037e0044435850917522df46cc8601182900260638c470086001c004832501d600ac01980e300c608dc2a58010806703ac0fe886a8057160c0218009064a03ac25582c3065e031c623800701c6018c54a854b005621ac11a827d199a24342f18b64805b092c5b2402b894612ac2c1802a8027004c6258bbf031e2dfa015c04300c6152c06380970cee278c1a98a37075a39bc11a8011802200aa009cc1118a612f462440119d822f2a004c0e3018e00246238043000e19dc03180970132278c1a9852f03b606f42a382e7018200444b485a717550046284814117510026075800701c608d2003c5970a7229740e040018002004c0038beb06422fc4191834e800f2fcc00082f7000e2e5c0158b1d005a004c0198bef00720f940a68bf1064e1c22000c02b163a00445f5829300222fac0098009179200cc5f78007172e00045f983f107ca0ffc01b836106d22ddc01d8363077e2fc201dc3610b5e24943948380806f00e4003801107e22e5c5f58bf307ca1e6401580e301ca00cc5f7805517ea0e341458b1d005a0aac32e865b0692070c20f811f1781004601d8bf100662fbc009803702c62fe41c7802b163a2fcc18c805517ea1194008405587f6004a01dc00100260e640198bef006e058c5fc838f000e2e5c1fd83f717ea10cc1e28461047e02e421340378e1200ae009811717e600245e48007172e00e45f583e501fe0fc43b5401397da00245e4803317de001c5cb8039002600ac6438b1d060a00b4041402b80262fc40048bc902662fb40198bef000228e451d8461005603fc05f8b7706ce3c1417b810e8057004c5f8803317de2fb41c58b1d060a0042009cbed00122f240198bef000e2e5c01c801308c211bc5f98bf5005600dc07f8b1d00de0c245bb8eb9160a19b45f5868d151900de0198bef00723a244cd8bc108561db2015c0091792004c23780e7000e16645cb8dcb144e323c2cf866f0b4e096c4aa8c5f1281004e0048bc900662fbc5f68007172e00e40008c87163a00b45f9806f06122ddc75c88d5160a19b432f8beb0d1a3abc1f28361083237941c0401180122f240198bef000e2e5c01c802d0056017c5f585f70d0a0ed41b0836715fe2dda004c01300222ddc01b800900aa1b12004c00900262fc4234803317de0e340948075007233ca01bc00900262fc4234803317de0e340038b9705ee00dc5f5803b05160d8c1da86810cc23ab45f94037806e2fb4009801116ee00245f88469025200cc5f7807500020c9458e8055053a278201bc2f7002600445bb800917e211a40198bef00020a340388beb09e23474340803680e300cc5f7828d0012004c5f88469071a0d8c1da86811a3a13c201fc3691acd004e5f9801317d600cc5f78007172e002401f8bc11502004c5f5800917e6001c5cb83e508ce00e4038868701020bdc20b408197e601c43438007172e00cc5f7800900262fac1c683e508ce0a2c01c80010f5a105c34982fb148a2fb41a48399123901c60198bef00121a443d6403f817210ac4a9861f1d6d004e6388b1d17e601540198bef00120e3409480750072119c679400997ea00cc5f7800907160aea004c00916ee001c5cb801317d2049c5fa803317de01d41fd8bed00b235b42fd86c6801300245f58bf500e200fc040407180122fac0098be917e62fd41fd8bed00b201c4040cb0517e101c60198bef00ea00042358c450d0a00de13889e08013004c5f4812717e600cc5f78075000e2e5c01c82a107ca00dc58e8071001201645f680ad16ee020405d836317e20fc41948746817700cc5f7828b000e2e5c01d80390556198c08980ce815b0da4479407180662fbc03a8bf300262fa40938037163a001c5cb807101022ddc1b48a0f1ad9020617b8cc080e32fcc0098be900662fbc03a8127006e2c741458007172e0f9401d8d210cc20aac1b0836913762dda01bc0550626192c01b401397e62fd40a2803317de001c5cb8001028601c41cd8a9117c602045f5803b07ca0a2c0098b1d021a015418980370bde17c42f9865b0cbe0aac1b48b7700ee241c5fc8ac1068e049420f8bc10242030c13689128027001c5cb8bf301022fac1f28bf500662fbc01c800100262fe447a890716ee01e41b488f301722f02009c08117ea050c000807107362a440198bef17c614945f58001015a0ccc34b8bd514fa18e41a2891d002502b62a88bf6810301c41398bf517e6020418482ba8103001c5cb802d00e22fcc0d685f10bf62c140408b7680e300445bb8bf117ea000403b8907049d00fe5f98301057500ce0198b77017600fc0568bf500e22f045f98007172e00e4000808d06e20dcc5f88beb061a11941f28417000e2e5c05c80390d12339c44340bb815a2fd419f80f8815b001c5cb803316ee2fcc01c80bb06c20dc41b98bf117d602b458e8ea70be2197c75782ba815b02ec0198b7706e62fac1b88bf106c22fcc0038b9701ae02b45f640d7817600cc5bb8007172e2fcc1b98beb07ca00ec1b88bf1061a)) (q (ReplayFast.packedGroup 6 0x26f4024808d032b212c0d58194809309542eb8a5b0b2e2abc1178cb5069a01240cac1951cd1012612a85b70bae1acc2778a5b0b2e32d42c08323064e01240cac57d07a2371c12640498ce606040b9848f032207bc024820703b218fc6ee86a10e92299c4a283dd11b5060e00885d714b61acc01d8aaf045e03640b28cb5011609542cb858118c206640a6832b109605de0d58d5682cb32d4557808b0bae296c359822f031a053433b84fd06660cac055c0b7031a361c5c58b9517262e3c5c88d830e950236195814c8117315c0bb81e716d101e6557822f0ec208ec06c8cb500f21f8c2a18535177a2e8c0cb8195113e229445084070b1e25f44f387dd0ba211240978b0d04c2227432982a91a56273434f407998ae05dc0f381e08077175c00886b309de296c557822f196a032c01d83f10e32022c3b881971a4e11fc3a68353011a08ec33789410c8e299422e897d00f2097c0c186a70d52064c35e8557070e1fdc7548e570a4e14c43918aa6811b2abc1178cb501161f44337825d0c8d00ee2eb80110d6613bc52d8aaf045e32d41508d650e32022c3b8894100f10046557822f0bae32d42c085970b5600ec065808d002218d405583f10e3205a404581970c5a2c940b28399130e330c3fb81230a6a152c6098b2b06263002055c4a90a35022e3b187ef019a1f3a008c0cb144e0234557822f002219dc24a81c3196a1c640b4808b0ec6102c3f7408b8bae165c2d58aaf045e19dc24a835309de32d42c081970b2618b404586cf050203cc12d8d570ec208341ea80c50c8a19242bf85110d5611f43b884c3093e0b740b2408b86a602ac2f28eb1002e022c0e98dce83872abc11780cb144e1d32008c5d70b2e16ac0e180110a35070e04680cb155e08bc65a81dd03861d7a0eec0cb0e9a07461ea83ec83871794076809500d6070c367408d955e08bc65a808c80772abc1178cb5007602360d181a500421df2045c08b011a0d4c2b1403b8bae165c2d58aaf045e32d42c0803b03a2028c30681dd03f2086410d8e69018a07b210dc049196a2abc11783d5043609640458221812a03b210dccb5155e08bc2cb81d10c1a298210bcd57050107e665a8aaf045e165c0e880a30299078e1ea8d2c83bb32d4557822f0b2e0744051860d0bae16ac2c0814d03ba086410b81e3080215f40fc41e3955e175c2cb85ab043232d4117821b03c6278c48941e38bae165c2d584a109522abc1178cb5109616041a98c6110e606240ed828114ee078c0a182768437175c2cb8c9e842f165c557822f196a160410b87048433129c28d421784f631ca0fcc5810b2e175c2d58cb5155e08bc0e8860d03da0f240e683d507ea03b42f28d57050209644698b6b09ae1ef20f6c70b1cd107760e8814d0c1a025407683d5018a1c2a0e6c4a911ed028e0358069012a005c076403b955e08bc65a80a3039a00ea051c60f164100ee2cb8aaf196a00ec1a98cb5155e175c2d5803b0c1a175c632851a807708bc30685d70b02077407685e501460bd401d88e083bb278c0a641d1829203620e6c06b00d202643a041c7973a2e7c1868b9883871254079814c837f17940dbc0c51b6d06ce5ce80b717362c0c5cc41ad8cee22140ef41ab8042005c6538a7683432abc117849503330d346ab418f930a0f241f68323029104461a6811082cf2e3c5ca830d1725059617f84b906260c245fd416382c630ec1848b4a82c70bec1898b508047008c66a415d904a0a7a0a6caef036a06bc5c5414b813e363c0f64149879226ca0a2c4fd195a0fc2090c15d0241030616481a11172013406040818a1202046a94141879617b406f40c181820fc2098caf3175e0c645d8412d8302032c1d441259172069a090c131122104766d18a0082330b0c49541178b0a326208ac4250f0d044e2a18516814f1764053410f8b6a12ea086c3d1108d04162dc812c81f3373c0e040f78bb2289c23b8139194503c623f853b0dbe1b84371869d0d5217a41248cbb05f2155a06dc42d05c9035e67c806b1d421f5a067c501030a378c24e40c982fa077205fc77f10ea033444940bb8dea1f4a056ca21034d020e1b0838081031b2462d86d10bd207e2003c515000d002611c800880fb39ac3ad4079879a298c69b407182ea332c0eb406f809a34f202acd530d9632e41048cd0807709a468740398636287201bc2b9124100ce29b85a280272234009888b1b0e15643dc40138a122232004c01300121c22009c01300120bdc0b68033096a0bbc6408957006e01e403d807d000a30546158c27178a3b241c58d1d044a307c0958ac0806f160c0198485002605b4640800900b639bc2cd82ef058e0e72019c0131b46002402d86bf013a05b448085830066167c111857f07ee0cea019c0131b461afc04e816d000e2324073804d031228bc019850909f221aa019c74d175100b65c681b515e100ae2be80c91b19002600480139246069c00382e7026900461a9893a8013010c00486ef06a63182004c00900260b0c008832f0f2a0702004c01300220adc0048755000e039c0fe888c8027004c021807b0dde0d4c2978914802700240638c470086001c50384e514d20b9c00981c11986377c4cd883d1271004e2c180430012281c25682e7066a0ba42e085bb0086009c505847303810046004804300c6024c5038011095a0b9c2e080b1152a) (ReplayFast.packedGroup 6 0x5d42b1804500c6372403e80e90126025c04a8099014e014a03ec03b0a8219dc13e87f3151e0dfc00c87fa80c719dc7508c4f1c9e15b4142404587e20afc750402b809601f4015819f013a0112015c04b147a05d403c803b0032066c0318095015e09f401583ec80fb031c0ba867703aa000c01d8079009601f400c801f0336018c0348095013202bc3f980a716c6014a03ec003018e00ec02581750cee07540ad8057151e09fc2ec807c80a71e34029408b93aa275c2e540858b360f4a03ec0bf00a5015e02b80798346069400c889880af015c00c80210442018a02bc259198a08ac2e4804b0076031c0018045033e2a3c04b80a104fa01ac074815f16c615bc3c6815b06362e32022c3f1008a2eca029c529174d012e01d886f04fa1514547403b800608d2008c16d02ad000e557822f0bae32d400885950b56144c00180a3155e08bc3b085d70b2a16ac2878513196a012c513805300ba01e4337803b0af2131c2628e690fc6268c29b816316ad00ee025803b144e2abc11785d7196a014c3b0858100ae06fc0db89131aae234c140405780ae19aa03ccaaf045e1d84029805d0096289c57c805788161f6201dc04b00762abc1178761196a16541e985d70b56143c28985810fba01e41a68057099a135403e8a27155e06343ee822f080637fc45b88b502d220cc4598bb080fb2abc117805d08222be451381a10cde0fec27340579cd215d42be83d10792073445b805709ad01e6557804b045e32d42ca85d70b56144c03c8579098e132473481d10806125203ccaaf0fba08bc3b08cb50b2a175c2d585130b021f5402e84110cd6078c1d98b5300af2dac07640538bae16542d585130fa9012e65a8aaf045e16542eb85ab0a1e144c2c080d902921b0426a84c700a6012c3ee88b7155e1f74117876108221252025c07901b100ee557822f0ec232d42ca85d70b56143c2898827009600ec06c8149098e015c20887dd00f30fec4b64057955e08bc06c85810cd639ac5a4403b996a2abc11785d70b2a16ac289850f00961d84413805d00ae00ec57c40578816289c45f404b904e3a840358cad00d218d40a28c4f012e00643b88056800700442eb85950b56143c2898aaf045e32d400188270076012c750806b195a01a431a8c4f012e006402bc167033e06a40e340538b6a01f2025c03b0bae16542d5850f0a26209c2778aaf045e32d42c0804b01b21834029807916e2063402b847b08ee0eac224878f00ba361c57640578c1a015c0df407980960702029c60d0a1e144c413858105a2014c1de813109ae0a8c26383fb087206fc54d8af700ba1e82029c60d0b2a0f4c28785130b0201e402981bf098e1c1203cc60d1226078c1a6805789920532029c58108ea3b1407683d5018a053c6de404b8dba2aba01dc5d70b2a16ac2878aaf045e032c5138770800732d4557822f002216541e985d70b56143c28984ef0b02000c01d80570e9a0d4c025834d042e175c2ca85ab0a1e144c65a8aaf045e0f4c2c08003007613bc3a6835300960d342f2404b955e08bc0c2874d00f205a42c08b1700a6012c587830d010a02cc58a404b85a20b5c02588c080a71d340b481850bae160458080f300a602140f98b0f0eca286416840858c360c3417d8b1516220e640914053960203cc06c805305ae2c3c1f2876a80a7021402982db03bd01e667c863503aa06f43fb869b0a6e19ba02bcaaf045e32d400885950bae16ac28980a30022015c557822f0b0232d42ca85d70b56144c287800300760364306818515da2dc40c6405780062abc1178581196a16542eb85ab0a26143c01d80d907a606145768dff15e606341a98af904220c3457a8af705e60d6c05b403b830a051451381490d82135458383c9144e05243608edd098e350c5894003800632d4557822f0b2a175c2d585130b0200ec02b8a27155e08bc0c2816900f2081c31f86a11b7e20a203cc55d0df9015e06c81490792131c7358bb88077000c2eb85950b562abc1178cb50b0200ec1e48a271292032c0f78a1f019d00ee2eb85950b562abc1178cb500ba0614277803b093a1a8c3208deb0ec500ee02e84ef054e1e2c72a87a480230044557822f0bae32d42cb86b3031e00ea024c0570ce900ee01d80110bae296c3598597155e08bc65a858101b201e433b84fd06660cac024818d1b0e02ac4e88890809300442eb86b300f20cac1998aaf045e13f433b8cb50116012406c803b14b602342ba85b518ee04745938dbc823b175c1a9828080f32abc1178cb501b200ec00885d714b6165c2c0860d112201e40c6814c80f32abc1178cb50076036404585d70022296c1a9828100f2355a05bcaed069a085a046c11d036602340cb87cf0f061fd2045caaf045e036401d80110bae296c65a85e50a8201e6010834d03460532024caaf007600442eb8a5b0b2e32d42c0804900f202dc174808b04f226f40d585e4811701e405b85d70d660cac12a8a5b050232d4557808b045e03640cc814c816f32d455782550bae296c2cb822f0b02212c05b8c6102ed02de12a8597155e08bc65a8581137a0652046c845088e2dc441b4079996a2abc045822f01b2175c52d86b3031a053433b84fd06660cac05b818d1b0e1dcc5ca8b91171e360c5c94049996a2abc0458255045e036401d85d700221acc2778a5b0b2e16040b280790306)))) (q (q (ReplayFast.packedGroup 6 0xe2050c5bf02663bea04fc585097d026e2c281c080fb0c6c4e7406380c6000c40540639056018c41688290a12354c36885e908c214dc4aa89db1c760e1c37c807d0cfa0ed41b0872b04a5018e3ea882b0a12018c41381c1012e0c7c3f540978ad204b410240639056018c22b40958a5a02b454983a905920572049c01706150226044848503ee083c2db8583010e0382046ce9b165e12242568903095d02260c3817e810704141014049863e020c024408783122f3c0d340838a12354c0e08b5b0a1216a46a980e718fe1022024c7150b1614242d48d5301ce1ed2013c027009101fe0138d2080fb009c14d407b804e01fa03cc02710f501de6118c6d184d01d61e788d707d901ae22a8b1a8083142401fc5a50d9632e46ba8800802f00fc02080170132025c5438a8500d218d400c801b17c20bd40d48001033e088c1fb84e08083005c0578bcd016230b46608b7d184e01641c2803f00d23a840148c2317b20e843b4814702a900fe00b80b1185a02bc66080ef185e03ec5e6846b16fa2ea436385ff0c52054200bc06b00ce142c0208c231752005c618803f184e30bc14480ef07ca0bec47280ff179900fe00b8c3100ce010428581cb00d6330407780ff18462ea461783e516fa2f3409484671ace00fc1b08bd9010630ac63c83991d7a29044244017802e0fec613401780ce142c6118029002e33045be828900ea2f1409e811f13e6107c615838b06d2156c1a4407599822df403580670a16308c0208ba900ea30b403b81cb01de02e461783e505f63af44798083105501de1d2839b184e30b403ac50b1846019c0208ba900d603bc6608b7d05f202a46174073856a174a036c86d0a6e21c2032c7110845018e18f81c0809703642c28b12804f1c34389802700ea01cc4fa89ee804f1ba402587010e1e175401386ff00c610fc02986fa8097009c21e86fe804f1c4c013807500e61c3429586b50ca2012c0324027804e012c39b804b0e1e11145aa873a804f0f4403d802704ae012c0ff811b16f203ac529402780f61c3c2c08a1900c6095c2988dcf009601b403a807303820ae403c80270ba610bc1238ed90bb6306403e80770e0d01ee03182570e1e14c46e7843508660d54036807b0b0e163c38381c100fb01e4716886080f710cc38683550e1e018c12b85311b9e01d40398c3f04b6174c03c870f00c6095c29880f880f3022429885eb15320b2c461893e80ef14ec29a875c80cb1cc4122871e80c735bc4f2404b80061c3a023c047063e319c00f83e103fa1102023c06507ce14c45138985003e0f2402382d506da0d446528302808f0c7c00f806507ce289c025804708b608541a98139057201dc4b587b303ea021c4c2837500f214c40fe87530226018c24582371d4a307459983191835018e2cd8a270b0a39ac031404780ca26141ba8a27008e11d2025c31f00f2019429883530b0a0dec23681fd009501e62db8412809701941f38139144e261400f831f06a6262c6d28dc70b72012c03d809b013a09d2025c065057214c400f831f0792161401b802704de1d4c089859b02e6012a032ca27003e0c7c4c28e1700ca07f44cd844080cb0c7c0fe8e1280c70c7c1a983c90b0a166c21d820102e22eea02bc6a503ad014e1a982fd003e319414a401f863e007c6358053063e015c22b89850586007c4b48543046a1ec202bc057144d01866bf81de80af261402982c300c2241416282b5003e035405e88ad00ae257a030ca27003e261416280d5017a3a541618905186d015e360838080a7261400f831f0792000c2cb8a2713660c8c11885b0803f261400f82b507922a5c1a98053125224140a08337144e03f46d8805680a7014c15a8b5f168d014e00f82b505860f2454b835300a62844574405380a60b0c1e48a970b0a23442cb8057920a050418f82c30882115c61b4027804e38b4747401f920a0c7c09f8061003e3084032401f80ae0184513890507020b0c18f835300f2007c03d809d013e3a4403185490af6000c5478d7710d61cb43ab8d270e4901e615a83c9152e241418f8353165e07140eb86dd19461fcc031ce591689018615a82c307922a5c029831f0b0a01842cd817301c6207c01386eb00fa289a030ca2700c60184196813f05860f2454b831f00f201f4610826f0f2a117a03ec13b032101e60688061056a0b0c02983c90b0a1bb45b38ae680c7018402b82c31a461462030ca2700c601841a0406385860f2402b80d10b0a014c05a8571120a0cf443c82c307922a5c0c8816f159e034409f82b500a6241418f83530b0a284c575896b1b1a2c6c601405785860f2454b89051bba0a3c02b8063058624141e48a97051e377415a8053063e0d4c2c28ac700f200845058aeb140a25ac3ca833680f30f244ac406396be0c7c48282ed00c601941e48a970f3a24141e48a9706a60c8c15a8e2d07020c7c01081c503ae09442e0811f0d6631047094065999a278454881d480c7241416183c9152e0a3c6ee805782a6050c502833680a7241418f8353079216ec2da83ed130a0d740078ccf021e1de40ef404b82f6236201dc04b05ce15cc28e81050b6a00ec1e483eb06ba003c1e4858501ce014c02d8cc700c9014e2b9821c809714bc4c2803b06a627ec25186f30949011628d86c2807707ec51381390a0500ae015807900ae012c01d80c70006) (q (ReplayFast.packedGroup 6 0x160c2c08011000a1c74006402f800a003400085830aca15842c0810301fe2a1404d89671a120582014c00d000a00042c1858106620c941978dfb0023259c008400d8b06160477b81b9001a000401485e10016171c2df85c5011500a6031800b0b06160401780291dee06e4554830d15a100be00280630016160c2c08ef71bf6072455c830115a1002e2c1858116f6001456e800100160ccc2a98ac88017001456e855115b5001600085c50b8e00140058583031a010c4e2861d00c1002e018800b005e001400085830b8e16042e28a2d063618740ef4031805e001400081030002160c2e385810b0a171433b80d903be01f2017c005000200bc08580af0b06171c2c085c5006200d428481ad0cee03a411c84f506fe0ccc56d4035800a000429f802e806300c40028001005e042c01e84db006a313a01ec031000a00040178a75021615842e385c50ace027c099840103be075c1d381e513d500d600085610ace339426d40318a661124018850913b500c62e385c5000a00040178a75015e04dc5b681d7021616140188781081a2252018c031000200bc43789d880630014000802f14ea02bc09b8b6d0892042c0188533001623ea018c5c70b8a075c2c28781112a033443b402f8b0a14cc0178449006214244ed80350cdd00c600280010b06171c2df85810b8a00c4031803d0212141c29081ea807b00042e2863501ae0e02018c02f0892161400285330002171c2df85c50062276401a850903d6276c199847b0f2500d60028103000100c6000858502120362017c09b0b7e11da002c005013500a600085830b0a3be2002c0050b7e11ec00080af0e4d001600085830aca15842c0800d06660ca454280a3000200341998a85000a07a405083b6801b160c2c085210b02160c1ec4001805200bc0068001006202d42e285c70b060634467801903b60d342c08585037606bc5258a550a4200d4077811113a603d4527403585ee295425a8035147e3a9c2f78667039e0bbc52140358b0a220c3998a43148e285406e867113a617dc73e4029806a05bc4e2804d00a200a46bc802f001a00042c0803d037606bc52589b7147e274c52a88ef06d60c4434c8ab7148603d42a984cd15b900f600080351af205bc4e28051005200bc0068581133a260c4b789910362154c477836b135226b434c84cd132900d60068031806200d44bf4031836a2962017c00d0b06160428c8967016e26a2006c5830b02003428c8967155a26a401885830b8e17140b68064801b0034017800109aa137c008cad10aa62b92006c02f000200344d484cf135a154c4ce400d805e00040068ab11572133c2a98aba801b00bc0008011099e00340318339007a00c2008c4b50002160c02780590aa62aac0e786690bf623bc0da89c9002228ca02cc58115a62a841c989c301de01fc53d404f807a013c0da8a28809f154c0da8a32805f06ec017403d80a21d0a017c0010aaa2672000c05f000200bc277833b05de013a000c001037600ba000c001007a2664399836d00b100f6017805f064213bc776803d000201662e285c703be16041c087ca807b017c1908995051a0164000897f007a0bdc017836106ea25bc50d85fd1a3a29e476489ad096a07a42a3405f815a00ba027ceeb005d00f601784ef0b0615942b08581014500d60d78a16805f000401e803500e2013c018832d005e0bdc05385ef036a017a053c32d0cce06d417b8a2505c6288a038c035000200c425a894e80b315842b3839b080100d601a871b0db2262201ec0010b0616042908070806b00f425a8001009e00d417b805912fe28c4512832d005e288c053805f8b0206bc02f8a1701de287403fc21f0469016601a82f7009e00f425a85610ace06d44d4898d132a0cb402c8991051206a44c184cf135a0e4c1708d1d080201fc1cd85850b8a049c095897b12ee02cc637846f018610bc1e1871b0e7e0df201ac04f0002160c2c0806301521b6c03185830b0a06d44c6899500b20bec4c882d106da0dd41b0899912de0e2c01a86d5024e04bc4bd872f134902a64bf8a25061228b2027c03d009e160c2c08b82809f26a456d82ef0b8e16fc2e28063015202ac027808b801607aa01ec001129e01c2017c02f132200f44bf4071935200c60da8a308003022c00085830b02259c000803105de13bc19d40018062160c2e385bf0b8a000419389a900e207ac4e580b7835e2952038c03100020c9c3904001806202d4000833a80cb233c0c640018b060d342c28d9b0b02160c000818d069a171c2df85c500ca02dc11985e5050206bc03889d2816f087c0d789d280cb16042c180010a320d3456780310b8e16fc2b380b70472355c1408def08de019205bc0010b06063408080b9043e02dc0d78a3e8173171c2df85810b8a08cc1408071001602e205bc21f016e02e60d78a4e816f0f942c28229101d02d64d08583069a16140058d9b12e500c677b8063015a26a40548030815b160c2c081b8800300040458a708157160c2c2832110fd022e02885830b8e16142e2818d0ce6271416c837500c100062c18581131206ec54285210a320c9c25a8a7314fe022c0d78000814f17bc33382e28117171c2df85c50c12029c544808b072603d44e140a9863a0c4c554403195460c5456d402f806200bc51140a7809a1d0a051c4e912cd00e62c18581031a) (ReplayFast.packedGroup 6 0x13e00488a88087002448f403f801204d201ec0090b4d00ce00489688063002470e402d8012384a00dc0090f950056004881a802700244044011801221c2007c0090fc9003600487f8801721b4004c009001607040078336801700240e08c670015002600487cd001a002c0418009103900360068823001a002c2da81fd0406069c661810d03f900360048b5d001900260088009163200c40058009001a319c3bb4009806207f407380090702002c2d0801519620b343ac8125006207f4034823901b2004c73a802d0a3e067437288bc802b002c00483810a5a00c40fe82c10ade0ee4073803e8013002c00484a1006207f422a8a03006607dc4dc4009806207f400585a1007a006c0288043002a039c0044015806207f400585090b42018c073899b04720c3c00a836f1bbd00f601881fd0022002c3788cc313c639dc5038032806300443e485091aa61b2462d86d10bd238a471d8449075628aa008c00b0022020c2978259007a20e4005852f0022020c2848d5304b200f400685d91c6e210c0de84208023002c0fe804f00aa0f6c21f880d001a004446384850dee021c01840558b42011c407404f801607f40448010809315bc01fc4551d2a11d451581208027002c29684af0af23a7407588e2802320640b58816801f003c0058011120a004c2cf87c5024900464828010801f002c173800b001e004601d8012801f002c0d38a990dda16d4007801313c6330c45d400f9c06002e02487c700160124433400b8092218c00782570476013c2848d530d92316c36885e90b1216847148e3b0a6e297c1c3812f00220984105800b0bb20d9471b40118092362c3818078801f013c007806306a600442848d530da217a402485a1199220d440a85d9004238dc1838e4f17f9003e007825900ad003e0078049100a0e040c085091aa61b2c65c80491aea1f7a007c9050772003c01f805480af012440a403f8b6a31fc22a859f1d2a0f4401f899280ab01243a2400f8a6207f42ec803d08f2008463181fd18ea0ee42848a2b175a11246da800e809f020442b804988ae0c7c3d48505009101365678b5e8093115c02486cb0fc60a9428486d10a6217a43d787e6804314c401040018002015a020c00101b500fe0008802807b00045e34039800227fa01ac0011d7d00ce00084368063000465e4025800227f2010c001193100660008178802f0004676401580c612b41878077090e12144c340138062004c31a80150062004c021801103fa062c12c8c6100e9005600a80310026010c00885a100c60084012848902e2061c283877500ce02640588017079624b464b8019144e0424049401786be1ae419b40158062004c021801500ce02c43ca81fc802b00c431a8013806200442d08015002e00cc009806f144d00ce51380310066005403740338b42011c00bc033002a00c40c080170f5500ce00a80c1002100560088c670dba004401889850952005428483bd00c62cfc6168319185d00560fe8001002200c44c284a9095600542d0801302b2243404786eb047a05b4048401980021bc40c5851f02e2399a00ac0110032005400d82cf09b100c600881a7006229b459c84b28063000400881a70a5a07f40e08083121a2d0c3e1401780c610543b7401188ae004400587f48023018c00b80310022115c61a80330d9632e43b88cab0fe900ce659874e8063115c0188035002e289c0658d3f0fe900c6019803508ae00c400b8063081e28f4065850907ce123201ac03300d60702019c4570e8a004622b8017144e032c00887f4806313d422b8031002e018c0e08035006623aa01ac035002e00c40e084570fea018c2078797196500d603180170062070422b88e70067143456b403188ae219c00b850908ae1fd443181f11aa61b2c3648c5b0506000432785890bb20964298802f178e20140068bd31662097412085230485005e22b85a10a42005c46580630a1a354c3648c5b00621f7458d84491c521f8a018c063081e115c2d08521002e232c031850d00661f743ca83ab006100ce03183b3006300cc3f1401780c614342d082350ec2005c310402b81e2344a014c2a700c500462848204801b20440088035001a00a401887c28023099c0084029801a225c01a800d005600a428488310ab100d6008831f10b500be0008a18801b0044133800d0fb600ac014802f01060e040c088550b120102006c84f002200ac01480490da217a4365869d10aa142400685310f5e2142017c02f109900c6015802910aa1624284803f030202541c0402f805600a4284885508c200bc031840f076600cc4b1402f8382241419b402b996a0042014c8a9063e0046001801110a5004e0c481870a5e045c5618119047a30f2008c029002600440158cd10fda142404b402b822a020c06585091c36081424040118382020c00840298f86004c42a802b0052018a015c509145e2414065812503020152014c0130052319c3f640298a0e004c04b8c6719a1004e22b884e802324d441f400d87022dcc41c400b84162312002c4f70a0e21aa000c00d000216fc0058333000a03fc23d809a800b00042b28005001a002c19585610b02160c2e283330a3213b406380290b8e19dc1bf81df002600ac27a821f0071002e006800b000a00042c185c70b7e16042c285c5005e036400883291bf6259c0454011800a))) (q (q (ReplayFast.packedGroup 5 0x14c22c826f00450006009835301a2034c1e4801b002a165c18f8019009a00046e6880701ca2acc2e085b90072005c4c2800900163a1c16a80c88013363c1a98597137200240eb4001802a004c00c804d05e22cbc06983530792165c4038ab30b8216e40be80008033034c00d8015100e011200bc0a5002e052a009c01301fa36c2009c0151b0e03ec00a818d01a2006c2cb831f0792186c009801d003e005c00c809d006e137200fc0fd1ce9004e00a818d0006004c73a8495020e1b3c23588888027186c06983c90036165c18f8035002e006404e8b2f05e2201c5ed801314dd007607e8bdc8037006c00e80fd0f6d00764c285b9003e00542cb818d07920c7c00e87890d8600d41988e74803b03f400dc59700060c7c0a48985064608c43614015803600542298597063e0f2415e401b802a165c18f82af0a1e121404285c10b72289c67084ad095e007448140158b2e0054157850f090a17042dc85c3144e023425789170de1005618f89850792289c76e8597100e2acc36185b9006a12a407d8e7480270c04031401180ba018a007c40b00c500362ea829480172afc22f40098b6e0102002c015001e0014023801a800b003c00a8009000a03dc00d802100ae134a002c015001e00241f382b9000a166c1e4862e801300140078bb700a1001600d8015001e00342db80050042011a002c00d00aa005402880110b1e14ec013800900c600141d8882f078e1aec2248193140a0cfc6f4800a80130f2c376811907d6002476e82b5193a004a013c00f001a005402883cb00220154016825b004e00ac1f58edd00e500ae4a1800900aa018c0158449170d009e0078015001a16dc013402d879616dc0098009004f080c0234013943e1f02006c015001a037c028400d80260054008890500c601540138933001203c44da831f0019005602785b5007e003c00a80210035009e0138c670066003c027800b0a86266c02a84830a3e018c002833f14a2370c625830118a9009e0168055001e0d8423082f715c231d419f800b006613e464686b10d52120c6e180430b1e325435784c119760e440978027110100b60078c67009e14b401682c107720122016cc6700c6001428f80330a86036401e8bbe801f0704016890500c6016400784ef181a0012007c059006200b40e0800b002224141e5841f00c628d4065800f00be003401d801a80bf14dc0f88591195618fc31d85e918b6190c1d78e3b0ba2173c31e83b304be01ea02cc011005a070448280630062002402f800b08c624f41d9805880bf00b40e0890509fe018a004c00910c90166004885c80af00240364055801221aa028c0090881) (ReplayFast.packedGroup 3 0xbc066801680130024011402f8f06002a004c00b08fe13cc0c280090abe065c0c2859303e20f7c27586450425002624c8dea800b001400440278002009c0e04003800602ea016c0030de900ae0018b58800b08b400240278baa0012011c0030fd100860018816803f000c40e401d8006203a00dc0031029006600187ba802f000c3b340158a1e0012009c51300090036000800d0381001e0038004801b2974002400b80061f4a004c0051b620022001c003000900260e08001800a289c18f85970002052400d801500060f2476e823100d2016c361851b098e012a000c01b002a000c18f801300021754006896d005e)) (q (ReplayFast.packedGroup 2 0x3400d801d000a00a4009800380060082002c00b003600342778185093a1a8c3208001030a1ff4104802d000a008a001c0270032000c10580070a5e007c012802b0c8d001e004801a8007002400d8001000e007425a8023000a005c00180d9003e0044007853b15f21e145de40098002007400480050016) (ReplayFast.packedGroup 0 0x1001a005400140018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24730 : (runProg 6 (evenMask 217) (s24730,get4 s24730 0) p24730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h24 h28 h30 h46 h56 h64 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s24730 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4971 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1282 u90 90),(R Z6310 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7611,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3378⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z5227 u22 22),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R Z1656 u88 88),(R Z6558 u28 28),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u57 Z2512 57),Z3691⟩,⟨⟨(R u75 Z578 75),Z5544,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1823,Z6779,Z1823,Z1823⟩,(R u56 (R u20 Z2679 20) 56),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨Z864,Z5976,Z864,Z864⟩,⟨Z1977,Z7066,Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4783 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4992 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u75 Z1379 75),Z6368,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u46 Z2297 46),(R Z7743 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3446⟩,⟨⟨(R u71 Z330 71),(R Z5321 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,Z2590,Z3780⟩,⟨⟨Z651,Z5653,Z651,Z651⟩,⟨Z1845,Z6811,Z1845,Z1845⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4264 u32 32) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6014 u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z7105,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071,Z4862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5014 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6420,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7812 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3570⟩,⟨⟨(R u65 Z422 65),(R Z5377 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1750,(R Z6660 u108 108),Z1750,Z1750⟩,Z2635,Z3830⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5734 u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1873,(R Z6847 u28 28),Z1873,Z1873⟩,Z2839,(R Z4464 u32 32)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),Z6072,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R Z2079 u120 120),(R Z7322 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3201 126),(R (R (R Z4927 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z185,(R (R Z5042 u14 14) u78 78),Z185,Z185⟩,⟨(R (R Z1574 u23 23) u32 32),Z6472,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,Z2454,Z3635⟩,⟨⟨(R u75 Z522 75),(R Z5469 u117 117),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1788,Z6702,Z1788,Z1788⟩,Z2659,Z3883⟩,⟨⟨(R Z808 u78 78),(R Z5831 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,(R u121 Z2949 121),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z1167 71),Z6236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2147 46),(R Z7529 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3326,(R (R (R Z4947 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4977 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6328,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2256,Z7617,Z2256,Z2256⟩,Z3385⟩,⟨⟨Z292,(R (R Z5240 u22 22) u32 32),Z292,Z292⟩,⟨(R u1 Z1663 1),(R Z6566 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2542 121),Z3726⟩,⟨⟨Z586,(R Z5565 u127 127),Z586,Z586⟩,⟨Z1827,Z6794,Z1827,Z1827⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z909,(R Z5990 u28 28),Z909,Z909⟩,⟨(R u7 Z1987 7),Z7080,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57),(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4998 u14 14) u78 78) u117 117),Z35,Z35⟩,⟨Z1426,Z6382,Z1426,Z1426⟩,⟨Z2308,(R Z7753 u28 28),Z2308,Z2308⟩,Z3472⟩,⟨⟨(R u71 Z361 71),(R (R Z5340 u32 32) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1729,Z6622,Z1729,Z1729⟩,Z2602,Z3787⟩,⟨⟨(R u7 Z714 7),Z5693,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1851,Z6815,Z1851,Z1851⟩,(R (R Z2741 u54 54) u61 61),Z4321⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z6022,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u71 Z2023 71),(R Z7135 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5019 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1490,Z6428,Z1490,Z1490⟩,⟨Z2401,Z7825,Z2401,Z2401⟩,Z3577⟩,⟨⟨(R u65 Z431 65),(R Z5406 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1755,(R Z6674 u108 108),Z1755,Z1755⟩,Z2643,Z3858⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),Z5745,(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨Z1893,(R Z6859 u108 108),Z1893,Z1893⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4508⟩,⟨⟨(R Z1072 u117 117),Z6098,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3208 126),(R (R (R (R Z4933 u14 14) u22 22) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1582,Z6488,Z1582,Z1582⟩,Z2463,Z3644⟩,⟨⟨(R u75 Z531 75),(R Z5495 u117 117),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u107 Z1793 107),Z6718,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2663,(R (R (R Z4055 u14 14) u22 22) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5864 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,(R u121 Z2953 121),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u71 Z1174 71),(R Z6254 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z7588 u28 28),Z2171,Z2171⟩,Z3335,(R (R (R Z4953 u14 14) u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4983 u14 14) u32 32) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1364 u11 11) u28 28),Z6338,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2260,Z7625,Z2260,Z2260⟩,Z3412⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z5270 u22 22),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u65 Z1692 65),Z6580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560,Z3750⟩,⟨⟨Z615,(R (R Z5597 u32 32) u127 127),Z615,Z615⟩,⟨Z1831,Z6799,Z1831,Z1831⟩,Z2695,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5998,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z7088,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57),Z4816⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5004 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6394,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2339,(R Z7766 u28 28),Z2339,Z2339⟩,Z3517⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5351 u32 32) u90 90) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1738,Z6634,Z1738,Z1738⟩,Z2611,Z3805⟩,⟨⟨(R u71 Z733 71),Z5700,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1860,Z6826,Z1860,Z1860⟩,(R u126 Z2818 126),(R Z4371 u32 32)⟩,⟨⟨(R u24 (R u20 Z977 20) 24),Z6030,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u56 Z2042 56),(R Z7148 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z3121 u108 108),(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1498,(R Z6436 u108 108),Z1498,Z1498⟩,⟨Z2425,(R Z7845 u108 108),Z2425,Z2425⟩,Z3596⟩,⟨⟨Z470,(R Z5435 u32 32),Z470,Z470⟩,⟨Z1759,Z6682,Z1759,Z1759⟩,Z2647,Z3862⟩,⟨⟨(R (R (R Z784 u8 8) u14 14) u32 32),(R Z5770 u117 117),(R (R (R Z784 u8 8) u14 14) u32 32),(R (R (R Z784 u8 8) u14 14) u32 32)⟩,⟨Z1898,Z6868,Z1898,Z1898⟩,(R u56 (R u24 Z2885 24) 56),(R Z4645 u127 127)⟩,⟨⟨Z1108,Z6116,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7464 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1602 u127 127),(R Z6538 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2500,Z3651⟩,⟨⟨Z557,(R Z5509 u32 32),Z557,Z557⟩,⟨(R u107 Z1805 107),(R Z6738 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 Z2667 56),(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z5956,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z6898,Z1954,Z1954⟩,(R u121 Z2957 121),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u57 Z1239 57),Z6268,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7592 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3352,(R (R Z4958 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4987 u14 14) u32 32) u78 78) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u75 Z1370 75),Z6352,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2266 u43 43),Z7677,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3420⟩,⟨⟨(R u71 Z322 71),(R Z5296 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1700 65),Z6596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2584 u58 58),Z3757⟩,⟨⟨Z625,(R Z5625 u32 32),Z625,Z625⟩,⟨Z1836,Z6805,Z1836,Z1836⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4204 u22 22) u32 32)⟩,⟨⟨(R Z943 u23 23),Z6006,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u71 Z2010 71),Z7099,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3048 121),Z4839⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6410 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2346 u110 110),(R Z7799 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3525⟩,⟨⟨(R u1 Z392 1),(R Z5356 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1743,Z6646,Z1743,Z1743⟩,Z2620,Z3826⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5715,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1867,(R Z6842 u28 28),Z1867,Z1867⟩,(R u56 Z2828 56),(R Z4441 u32 32)⟩,⟨⟨(R u20 Z986 20),Z6052,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2067,Z7164,Z2067,Z2067⟩,(R u126 Z3195 126),(R (R (R (R Z4921 u14 14) u22 22) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5037 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1541 126),(R Z6456 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u107 Z2432 107),Z3613⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5453 u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1763,(R Z6692 u108 108),Z1763,Z1763⟩,Z2652,Z3875⟩,⟨⟨Z803,(R Z5782 u127 127),Z803,Z803⟩,⟨(R Z1920 u117 117),Z6885,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2939 57),(R Z4696 u117 117)⟩,⟨⟨(R Z1125 u88 88),(R Z6154 u108 108),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2128 121),(R Z7497 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3306 126),(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5218 u22 22) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1638,(R Z6548 u28 28),Z1638,Z1638⟩,(R Z2504 u110 110),Z3668⟩,⟨⟨(R u75 Z573 75),(R (R Z5517 u32 32) u117 117),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1819,(R Z6744 u108 108),Z1819,Z1819⟩,(R u56 (R u20 Z2673 20) 56),(R (R Z4073 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),Z5968,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u110 110),Z6964,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2961 121),(R (R (R Z4750 u14 14) u78 78) u127 127)⟩,⟨⟨(R u121 Z1276 121),Z6288,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),(R Z7596 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372,(R (R Z4964 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4972 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6316,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2253,Z7612,Z2253,Z2253⟩,Z3380⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5231 u22 22) u117 117),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1657 u88 88),(R Z6560 u28 28),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u57 Z2518 57),Z3692⟩,⟨⟨(R u75 Z580 75),(R Z5547 u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1824,Z6780,Z1824,Z1824⟩,Z2680,(R (R Z4097 u14 14) u78 78)⟩,⟨⟨(R u20 Z868 20),Z5978,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1981 7),Z7077,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4994 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u75 Z1381 75),Z6370,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u46 Z2299 46),(R Z7746 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3469⟩,⟨⟨(R u71 Z331 71),(R (R Z5323 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1723,(R Z6614 u108 108),Z1723,Z1723⟩,Z2596,Z3783⟩,⟨⟨Z705,Z5665,Z705,Z705⟩,⟨Z1847,Z6812,Z1847,Z1847⟩,Z2732,(R Z4269 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6016 u108 108),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z7106,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3092 u58 58) u64 64),Z4863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5015 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6422,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7821,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3572⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5378 u90 90) u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1752,Z6664,Z1752,Z1752⟩,Z2637,Z3833⟩,⟨⟨(R u71 Z751 71),Z5738,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R Z6852 u108 108),Z1879,Z1879⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4468 u32 32) u127 127)⟩,⟨⟨(R Z1049 u23 23),Z6076,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2080 u120 120),Z7325,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3203 126),(R (R (R Z4929 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1577 u23 23) u32 32),Z6476,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,(R u46 Z2456 46),Z3637⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z5471,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R Z1789 u43 43),Z6708,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2660,Z3884⟩,⟨⟨Z809,Z5841,Z809,Z809⟩,⟨Z1925,(R Z6891 u28 28),Z1925,Z1925⟩,(R u121 Z2950 121),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u71 Z1169 71),Z6240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2149 46),(R Z7568 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3328,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4979 u14 14) u32 32) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1341,Z6330,Z1341,Z1341⟩,⟨Z2257,Z7621,Z2257,Z2257⟩,Z3386⟩,⟨⟨(R Z294 u78 78),(R (R Z5241 u22 22) u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u1 Z1666 1),(R Z6568 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z3727⟩,⟨⟨Z589,(R Z5571 u127 127),Z589,Z589⟩,⟨Z1828,(R Z6796 u28 28),Z1828,Z1828⟩,(R u56 (R u20 Z2685 20) 56),(R (R (R Z4105 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5992 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7082,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),Z4803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5000 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1427,Z6384,Z1427,Z1427⟩,⟨Z2310,(R Z7757 u28 28),Z2310,Z2310⟩,Z3475⟩,⟨⟨(R u71 Z362 71),(R (R Z5345 u32 32) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1734,Z6626,Z1734,Z1734⟩,Z2605,Z3789⟩,⟨⟨(R u7 Z719 7),Z5696,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,Z6817,Z1854,Z1854⟩,(R (R Z2743 u54 54) u61 61),Z4323⟩,⟨⟨(R u20 Z973 20),Z6024,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2030,(R Z7136 u28 28),Z2030,Z2030⟩,(R Z3118 u108 108),Z4883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5020 u14 14) u78 78) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1495,Z6430,Z1495,Z1495⟩,⟨Z2404,Z7832,Z2404,Z2404⟩,Z3579⟩,⟨⟨Z440,(R (R Z5407 u90 90) u127 127),Z440,Z440⟩,⟨Z1756,(R Z6676 u108 108),Z1756,Z1756⟩,Z2644,Z3859⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z5766,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1894,Z6862,Z1894,Z1894⟩,(R (R Z2876 u120 120) u127 127),Z4628⟩,⟨⟨(R Z1073 u117 117),Z6100,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2115 121),Z7421,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R Z3210 u110 110) 126),(R (R (R Z4935 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5049 u14 14) u78 78),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1584,Z6492,Z1584,Z1584⟩,Z2472,Z3645⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5498 u127 127),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1794,Z6729,Z1794,Z1794⟩,Z2664,(R (R (R Z4056 u14 14) u22 22) u78 78)⟩,⟨⟨(R u1 Z828 1),(R Z5868 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1937,Z6895,Z1937,Z1937⟩,(R u121 Z2954 121),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u71 Z1175 71),(R Z6256 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7589 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3339,(R (R Z4954 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4984 u14 14) u32 32) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1365 u11 11) u28 28),Z6342,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2261,(R Z7629 u108 108),Z2261,Z2261⟩,Z3413⟩,⟨⟨(R u71 Z318 71),(R Z5275 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1694 65),Z6584,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2576,Z3752⟩,⟨⟨(R Z620 u14 14),(R Z5601 u32 32),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1833,Z6800,Z1833,Z1833⟩,Z2700,(R (R (R Z4119 u14 14) u78 78) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6000,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z7090,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),Z4819⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5005 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6398,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2342 u110 110),(R Z7768 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3519⟩,⟨⟨(R u71 Z369 71),(R Z5352 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1739,Z6636,Z1739,Z1739⟩,Z2612,Z3806⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5701 u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1863,(R Z6839 u28 28),Z1863,Z1863⟩,Z2825,(R Z4372 u32 32)⟩,⟨⟨(R u20 Z980 20),Z6032,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u56 Z2047 56),Z7158,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z3123 u108 108),(R Z4893 u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5034 u14 14) u78 78),Z87,Z87⟩,⟨Z1499,Z6440,Z1499,Z1499⟩,⟨(R Z2427 u43 43),Z7848,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3608⟩,⟨⟨Z481,(R (R Z5439 u32 32) u117 117),Z481,Z481⟩,⟨Z1760,Z6686,Z1760,Z1760⟩,Z2648,Z3864⟩,⟨⟨Z791,Z5772,Z791,Z791⟩,⟨Z1899,(R Z6874 u108 108),Z1899,Z1899⟩,(R u56 (R u24 Z2888 24) 56),Z4652⟩,⟨⟨Z1112,Z6118,Z1112,Z1112⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7465,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R (R Z4939 u14 14) u32 32) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5200 u22 22) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1603 u127 127),(R Z6542 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2501 u108 108) u110 110),Z3656⟩,⟨⟨Z559,(R Z5510 u32 32),Z559,Z559⟩,⟨(R u107 Z1808 107),Z6740,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u20 Z2670 20),(R (R (R Z4069 u14 14) u32 32) u78 78)⟩,⟨⟨(R u65 Z847 65),Z5958,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,Z6899,Z1957,Z1957⟩,(R u121 Z2958 121),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u57 Z1242 57),Z6272,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2226 107),(R (R Z7593 u28 28) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3353,(R (R Z4959 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4989 u14 14) u32 32) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1372,Z6356,Z1372,Z1372⟩,⟨(R Z2267 u43 43),(R Z7736 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3441⟩,⟨⟨(R u71 Z324 71),(R Z5301 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1701 65),Z6600,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2585 u54 54) u58 58),Z3775⟩,⟨⟨Z644,(R (R Z5631 u32 32) u127 127),Z644,Z644⟩,⟨Z1837,Z6806,Z1837,Z1837⟩,(R (R Z2715 u84 84) u120 120),(R Z4236 u22 22)⟩,⟨⟨Z956,Z6008,Z956,Z956⟩,⟨(R u71 Z2012 71),Z7100,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u107 Z3058 107) 121),Z4842⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5010 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1447,(R Z6412 u28 28),Z1447,Z1447⟩,⟨Z2347,Z7802,Z2347,Z2347⟩,Z3563⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5362 u90 90) u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1744,Z6650,Z1744,Z1744⟩,Z2623,Z3827⟩,⟨⟨(R u71 Z745 71),Z5725,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1868 u108 108),(R Z6843 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2830 56),(R Z4443 u32 32)⟩,⟨⟨(R u24 (R u20 Z989 20) 24),Z6056,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2074,(R Z7167 u108 108),Z2074,Z2074⟩,(R u126 Z3197 126),(R (R (R (R Z4924 u14 14) u22 22) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,(R u107 Z2434 107),Z3620⟩,⟨⟨(R Z490 u90 90),Z5458,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1764,(R Z6694 u108 108),Z1764,Z1764⟩,Z2655,Z3880⟩,⟨⟨Z804,(R (R Z5785 u117 117) u127 127),Z804,Z804⟩,⟨(R Z1921 u117 117),Z6886,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z2941 57),Z4704⟩,⟨⟨(R Z1126 u88 88),Z6160,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2136,(R Z7524 u28 28),Z2136,Z2136⟩,(R (R Z3315 u120 120) u127 127),(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5222 u22 22) u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1644,(R Z6550 u28 28),Z1644,Z1644⟩,(R (R Z2506 u108 108) u110 110),Z3670⟩,⟨⟨(R u75 Z574 75),(R Z5519 u32 32),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1820,Z6765,Z1820,Z1820⟩,(R u20 Z2675 20),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z5970,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1974 u110 110),Z6969,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2962 121),(R Z4774 u22 22)⟩,⟨⟨(R u121 Z1277 121),Z6292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z7605,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3373,(R (R (R Z4966 u14 14) u32 32) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4973 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6320,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2254,Z7613,Z2254,Z2254⟩,Z3382⟩,⟨⟨Z285,(R (R Z5234 u22 22) u127 127),Z285,Z285⟩,⟨(R Z1658 u88 88),(R Z6562 u28 28),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u121 Z2535 121),Z3696⟩,⟨⟨Z583,Z5561,Z583,Z583⟩,⟨Z1825,Z6791,Z1825,Z1825⟩,(R u20 Z2681 20),(R (R Z4100 u14 14) u78 78)⟩,⟨⟨(R u20 Z879 20),Z5980,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1984 7),(R Z7078 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4995 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u75 Z1384 75),Z6374,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u46 Z2304 46),(R Z7749 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3470⟩,⟨⟨(R u71 Z332 71),(R (R Z5326 u90 90) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1724,(R Z6616 u108 108),Z1724,Z1724⟩,Z2598,Z3784⟩,⟨⟨(R u7 Z707 7),Z5670,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1848,Z6813,Z1848,Z1848⟩,Z2735,(R Z4308 u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6018,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),Z7116,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5016 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6424,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7822,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3574⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5380 u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1753,Z6668,Z1753,Z1753⟩,Z2640,Z3835⟩,⟨⟨Z758,(R Z5739 u117 117),Z758,Z758⟩,⟨Z1885,Z6856,Z1885,Z1885⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4469⟩,⟨⟨Z1054,Z6080,Z1054,Z1054⟩,⟨(R Z2081 u120 120),(R Z7360 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3204 126),(R (R (R Z4930 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5045 u14 14) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z6480 u108 108),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,Z2459,Z3641⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5472 u127 127),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R Z1790 u43 43),Z6710,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2661,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z811,(R Z5846 u127 127),Z811,Z811⟩,⟨(R u46 Z1926 46),Z6892,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2951 121),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u71 Z1171 71),Z6244,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z7571,Z2151,Z2151⟩,Z3331,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4980 u14 14) u32 32) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1362 u11 11) u28 28),Z6332,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2258,Z7622,Z2258,Z2258⟩,Z3388⟩,⟨⟨(R Z295 u78 78),(R (R Z5245 u22 22) u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u1 Z1672 1),Z6572,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121),Z3729⟩,⟨⟨(R Z598 u108 108),(R Z5577 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1829,Z6797,Z1829,Z1829⟩,(R u20 Z2686 20),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5994,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z7085 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57),Z4806⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1430,(R Z6386 u108 108),Z1430,Z1430⟩,⟨Z2334,(R Z7761 u28 28),Z2334,Z2334⟩,Z3501⟩,⟨⟨(R u71 Z364 71),(R (R Z5346 u32 32) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1735,Z6628,Z1735,Z1735⟩,Z2607,Z3801⟩,⟨⟨(R u7 Z720 7),(R Z5697 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1856,(R Z6819 u28 28),Z1856,Z1856⟩,(R u126 Z2815 126),Z4364⟩,⟨⟨(R u20 Z974 20),Z6026,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2031,Z7146,Z2031,Z2031⟩,Z3119,Z4884⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5029 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1496,Z6432,Z1496,Z1496⟩,⟨Z2415,Z7842,Z2415,Z2415⟩,Z3589⟩,⟨⟨Z456,(R (R (R Z5414 u90 90) u117 117) u127 127),Z456,Z456⟩,⟨Z1757,Z6678,Z1757,Z1757⟩,Z2645,Z3860⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u32 32),Z5768,(R (R (R Z782 u8 8) u14 14) u32 32),(R (R (R Z782 u8 8) u14 14) u32 32)⟩,⟨Z1895,Z6864,Z1895,Z1895⟩,(R (R Z2877 u117 117) u127 127),Z4632⟩,⟨⟨(R Z1074 u117 117),Z6108,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),(R Z7451 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3231,(R (R (R (R Z4936 u14 14) u22 22) u78 78) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5052 u14 14) u78 78) u117 117),Z194,Z194⟩,⟨Z1590,(R Z6534 u28 28),Z1590,Z1590⟩,Z2488,Z3647⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5504 u117 117),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u107 Z1796 107),Z6734,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2665,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5871 u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,(R u121 Z2955 121),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R Z1177 u88 88),Z6260,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7590 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3341,(R (R Z4955 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4985 u14 14) u32 32) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1366 u11 11) u28 28),Z6348,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2262,(R Z7650 u28 28),Z2262,Z2262⟩,Z3415⟩,⟨⟨(R u71 Z320 71),(R (R Z5276 u22 22) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1695 65),(R Z6588 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2581 u54 54) u58 58),Z3754⟩,⟨⟨(R Z621 u14 14),(R Z5611 u32 32),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1834,Z6801,Z1834,Z1834⟩,Z2706,(R (R (R Z4120 u14 14) u78 78) u127 127)⟩,⟨⟨(R u20 Z921 20),Z6002,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1997 7),(R Z7091 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121),(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5006 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6400,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2344 u110 110),Z7796,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3522⟩,⟨⟨(R Z386 u88 88),(R Z5353 u90 90),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1740,(R Z6640 u108 108),Z1740,Z1740⟩,Z2613,Z3809⟩,⟨⟨(R u71 Z739 71),(R (R Z5704 u117 117) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1865 u108 108),(R Z6840 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2826 56),(R Z4421 u32 32)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),Z6046,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R Z2052 u8 8),Z7161,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5035 u14 14) u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1530 126),Z6442,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2428 107),(R Z7851 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3610⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5441 u32 32),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1761,Z6688,Z1761,Z1761⟩,Z2649,Z3866⟩,⟨⟨Z801,(R Z5773 u127 127),Z801,Z801⟩,⟨Z1902,(R Z6878 u108 108),Z1902,Z1902⟩,(R u56 (R u24 Z2897 24) 56),Z4656⟩,⟨⟨(R Z1123 u88 88),(R Z6130 u28 28),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3302 126),(R (R (R Z4940 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5206 u22 22) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1604 u127 127),(R Z6544 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2502 u108 108) u110 110),Z3661⟩,⟨⟨Z561,(R Z5513 u32 32),Z561,Z561⟩,⟨(R Z1814 u67 67),Z6741,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u56 Z2671 56),(R (R (R Z4071 u14 14) u32 32) u78 78)⟩,⟨⟨(R u65 Z849 65),Z5960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z6900,Z1963,Z1963⟩,(R u121 Z2959 121),(R (R (R Z4747 u14 14) u78 78) u117 117)⟩,⟨⟨(R u57 Z1248 57),Z6276,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z7594 u28 28),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3355,(R (R Z4960 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4990 u14 14) u32 32) u78 78) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u75 Z1373 75),(R Z6362 u28 28),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2268,(R (R Z7737 u28 28) u108 108),Z2268,Z2268⟩,Z3443⟩,⟨⟨(R u71 Z325 71),(R Z5316 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1703 65),Z6604,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2586 u54 54) u58 58),Z3776⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5649 u32 32) u117 117) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1838,(R Z6808 u28 28),Z1838,Z1838⟩,(R Z2716 u84 84),(R Z4248 u22 22)⟩,⟨⟨Z958,Z6010,Z958,Z958⟩,⟨(R u71 Z2013 71),Z7102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121),(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5011 u14 14) u78 78) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1458,Z6416,Z1458,Z1458⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7808 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3564⟩,⟨⟨(R u65 Z418 65),(R Z5375 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1746,Z6652,Z1746,Z1746⟩,Z2632,Z3828⟩,⟨⟨(R u71 Z746 71),Z5730,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1869 u108 108),(R (R Z6844 u28 28) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u56 Z2833 56),(R Z4448 u32 32)⟩,⟨⟨Z1023,(R Z6062 u28 28),Z1023,Z1023⟩,⟨(R Z2077 u120 120),(R Z7169 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3199 126),(R (R (R Z4925 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5040 u14 14) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1566,Z6464,Z1566,Z1566⟩,(R u107 Z2438 107),Z3632⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5466,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1765,(R Z6698 u108 108),Z1765,Z1765⟩,Z2656,Z3881⟩,⟨⟨(R Z805 u78 78),(R Z5788 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1922 u117 117),Z6887,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z2946 57),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z1127,Z6162,Z1127,Z1127⟩,⟨Z2138,(R Z7526 u28 28),Z2138,Z2138⟩,Z3318,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5223 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1653 u88 88),(R Z6552 u28 28),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2507,Z3689⟩,⟨⟨(R u75 Z575 75),(R (R Z5520 u32 32) u127 127),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1821,Z6766,Z1821,Z1821⟩,(R u56 Z2677 56),(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z5972,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1975 u110 110),(R Z6999 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2963 121),(R Z4777 u22 22)⟩,⟨⟨(R u121 Z1279 121),Z6300,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z7607,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3375,(R (R Z4967 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6324,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2255,(R Z7614 u108 108),Z2255,Z2255⟩,Z3384⟩,⟨⟨Z289,(R (R Z5239 u22 22) u32 32),Z289,Z289⟩,⟨Z1659,(R Z6564 u28 28),Z1659,Z1659⟩,(R u121 Z2541 121),Z3725⟩,⟨⟨Z584,(R Z5562 u117 117),Z584,Z584⟩,⟨Z1826,Z6793,Z1826,Z1826⟩,(R u56 Z2683 56),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z897,Z5984,Z897,Z897⟩,⟨(R u7 Z1986 7),Z7079,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4996 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1389,Z6380,Z1389,Z1389⟩,⟨Z2306,(R Z7752 u28 28),Z2306,Z2306⟩,Z3471⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5330 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1726,Z6620,Z1726,Z1726⟩,Z2599,Z3786⟩,⟨⟨(R u7 Z713 7),(R Z5671 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1850,(R Z6814 u108 108),Z1850,Z1850⟩,(R (R Z2740 u54 54) u61 61),(R Z4320 u32 32)⟩,⟨⟨(R Z969 u67 67),Z6020,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2022 71),(R (R Z7133 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1487,Z6426,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7823 u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3575⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5381 u90 90) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1754,Z6672,Z1754,Z1754⟩,Z2642,Z3854⟩,⟨⟨Z765,Z5741,Z765,Z765⟩,⟨Z1888,Z6858,Z1888,Z1888⟩,(R (R Z2874 u117 117) u120 120),Z4473⟩,⟨⟨Z1070,Z6092,Z1070,Z1070⟩,⟨(R Z2082 u120 120),Z7398,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3206 126),(R (R (R Z4931 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z5046 u14 14) u78 78) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1580,Z6484,Z1580,Z1580⟩,Z2461,Z3642⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5488,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R Z1791 u43 43),Z6713,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2662,(R Z3997 u32 32)⟩,⟨⟨(R u1 Z817 1),Z5855,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z6893,Z1928,Z1928⟩,(R u121 Z2952 121),(R (R (R Z4738 u14 14) u32 32) u78 78)⟩,⟨⟨(R u71 Z1172 71),Z6248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2154 46),Z7577,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3333,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4981 u14 14) u32 32) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1363 u28 28),(R Z6334 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z7623 u108 108),Z2259,Z2259⟩,Z3390⟩,⟨⟨(R Z298 u78 78),(R Z5260 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u65 Z1689 65),Z6576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2556 u117 117),Z3732⟩,⟨⟨Z599,(R Z5580 u127 127),Z599,Z599⟩,⟨Z1830,Z6798,Z1830,Z1830⟩,Z2694,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R Z913 u84 84),Z5996,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z7087,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57),Z4807⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5002 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1439,Z6392,Z1439,Z1439⟩,⟨Z2336,(R (R Z7764 u28 28) u108 108),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5348 u32 32) u90 90) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1736,Z6632,Z1736,Z1736⟩,Z2608,Z3803⟩,⟨⟨(R u7 Z725 7),(R Z5698 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1857,Z6823,Z1857,Z1857⟩,(R u126 Z2816 126),(R Z4369 u32 32)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),Z6028,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u56 Z2036 56),Z7147,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R Z3120 u108 108),(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5030 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1497,(R Z6434 u108 108),Z1497,Z1497⟩,⟨(R Z2423 u43 43),(R Z7844 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3591⟩,⟨⟨(R Z462 u14 14),(R Z5431 u32 32),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1758,Z6680,Z1758,Z1758⟩,Z2646,Z3861⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z5769,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1897,(R Z6865 u108 108),Z1897,Z1897⟩,(R u56 Z2884 56),Z4644⟩,⟨⟨(R Z1075 u117 117),Z6114,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2119 121),Z7463,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5053 u14 14) u78 78) u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1601 u127 127),(R Z6536 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2489,Z3649⟩,⟨⟨Z546,(R (R Z5505 u117 117) u127 127),Z546,Z546⟩,⟨(R u107 Z1799 107),Z6735,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2666,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z5954,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1953,(R Z6897 u108 108),Z1953,Z1953⟩,(R u121 Z2956 121),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z1235,Z6264,Z1235,Z1235⟩,⟨(R Z2187 u110 110),(R Z7591 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3351,(R (R Z4956 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4986 u14 14) u32 32) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,Z6350,Z1369,Z1369⟩,⟨(R Z2264 u43 43),Z7672,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3417⟩,⟨⟨(R u71 Z321 71),(R Z5286 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1698 65),Z6592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2582 u54 54) u58 58),Z3756⟩,⟨⟨(R Z623 u14 14),(R (R Z5616 u32 32) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1835,(R Z6802 u108 108),Z1835,Z1835⟩,(R Z2713 u120 120),(R Z4197 u22 22)⟩,⟨⟨(R u20 Z926 20),Z6004,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4828 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5007 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1445 u84 84),Z6404,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2345 u110 110),Z7798,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3524⟩,⟨⟨Z387,(R Z5355 u90 90),Z387,Z387⟩,⟨Z1741,Z6644,Z1741,Z1741⟩,Z2619,Z3823⟩,⟨⟨(R u71 Z740 71),Z5710,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1866 u108 108),(R Z6841 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u56 Z2827 56),(R Z4427 u32 32)⟩,⟨⟨(R u24 (R u20 Z983 20) 24),Z6050,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z2061,(R Z7163 u108 108),Z2061,Z2061⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5036 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1535 126),Z6448,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2429,Z3611⟩,⟨⟨(R Z488 u78 78),(R Z5450 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1762,(R Z6690 u108 108),Z1762,Z1762⟩,Z2651,Z3868⟩,⟨⟨Z802,(R Z5779 u117 117),Z802,Z802⟩,⟨Z1919,(R Z6880 u108 108),Z1919,Z1919⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),Z4688⟩,⟨⟨(R Z1124 u88 88),(R Z6132 u28 28),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 Z2126 121),Z7496,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3303 126),(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1605 u127 127),(R Z6546 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2503 u108 108) u110 110),Z3663⟩,⟨⟨Z564,(R Z5514 u32 32),Z564,Z564⟩,⟨Z1818,Z6743,Z1818,Z1818⟩,(R u56 Z2672 56),(R (R (R Z4072 u14 14) u32 32) u78 78)⟩,⟨⟨(R u65 Z851 65),Z5966,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,(R Z6961 u28 28),Z1969,Z1969⟩,(R u121 Z2960 121),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u121 Z1274 121),Z6284,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z7595 u28 28),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3359,(R (R (R Z4962 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4991 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u75 Z1375 75),(R Z6364 u28 28),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2295,(R Z7739 u28 28),Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u71 Z326 71),(R Z5317 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1704 65),Z6608,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2589,Z3778⟩,⟨⟨(R Z647 u78 78),(R (R Z5652 u32 32) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1844,Z6810,Z1844,Z1844⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4263 u32 32) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6012,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2016 71),(R Z7103 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 (R u107 Z3060 107) 121),Z4861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5013 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1461,Z6418,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7809,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3568⟩,⟨⟨(R u65 Z421 65),(R Z5376 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1749,Z6656,Z1749,Z1749⟩,Z2634,Z3829⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5732,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1871,(R Z6846 u28 28),Z1871,Z1871⟩,Z2836,(R Z4452 u32 32)⟩,⟨⟨(R (R Z1044 u22 22) u23 23),Z6068,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2078,Z7172,Z2078,Z2078⟩,(R u126 Z3200 126),(R (R (R Z4926 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z5041 u14 14) u78 78) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1572,Z6468,Z1572,Z1572⟩,(R Z2451 u127 127),Z3633⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5467,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1787 u43 43),(R Z6700 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2658,Z3882⟩,⟨⟨(R Z806 u78 78),Z5826,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1923 u117 117),Z6888,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4734 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z1128 u88 88),Z6164,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2145,(R (R Z7527 u28 28) u108 108),Z2145,Z2145⟩,Z3322,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5224 u22 22),Z247,Z247⟩,⟨(R Z1654 u88 88),(R (R Z6554 u28 28) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u57 Z2509 57),Z3690⟩,⟨⟨(R u75 Z577 75),(R Z5538 u117 117),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1822,Z6767,Z1822,Z1822⟩,(R u56 Z2678 56),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨Z859,Z5974,Z859,Z859⟩,⟨(R Z1976 u110 110),Z7036,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2964 121),(R Z4782 u22 22)⟩,⟨⟨(R u121 Z1280 121),Z6304,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z7608 u108 108),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3376,(R (R Z4969 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24730 ok24730)
