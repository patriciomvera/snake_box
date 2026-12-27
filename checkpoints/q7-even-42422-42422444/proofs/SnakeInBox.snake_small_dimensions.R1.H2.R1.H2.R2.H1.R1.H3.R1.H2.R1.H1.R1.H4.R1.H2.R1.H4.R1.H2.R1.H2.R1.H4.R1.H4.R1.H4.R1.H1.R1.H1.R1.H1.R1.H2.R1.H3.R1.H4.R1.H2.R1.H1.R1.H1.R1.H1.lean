import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s41162 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 882793498230161434) (lf 90117)) (node (lf 55528088969251) (lf 1144016568389681192) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 9372062994310682837068) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 16845832272) (lf 7315693645) (lf 7315693645))) (node (node (lf 40134926082057) (lf 1008889888475185176) (lf 891813892429758502) (lf 40134926082057)) (node (lf 103915728511141) (lf 116560447045686) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 666609718919331852) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 8191020976244990836744) (lf 8523817079) (lf 8523817079))) (node (node (lf 792721505079361672) (lf 17046757502) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950489) (lf 1130511268676403222) (lf 16711950489) (lf 16711950489)) (node (lf 17249067201) (lf 8191264170624869285896) (lf 17249067201) (lf 17249067201))) (node (node (lf 12416393353) (lf 9150359763266782461976) (lf 12416393353) (lf 12416393353)) (node (lf 9445602263833815416992) (lf 102261695660090) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 909815095591780372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3457387) (lf 90170691551268) (lf 1597573)) (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607107) (lf 137999716098084) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538449985582) (lf 1130512371275055172) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1400971) (lf 112159246352424) (lf 107764488110142) (lf 1400971)) (node (lf 7449485359) (lf 12483117114) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 1103489670241091596) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 738678308946083848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 1026922976333217803) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780440) (lf 8486340043499488362550) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241869901) (lf 1130496975293464602) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 666609716033650700) (lf 3383707) (lf 3383707))) (node (node (lf 156136825372684) (lf 837753100688637976) (lf 156136825372684) (lf 156136825372684)) (node (lf 14161633475) (lf 9371900858127027437632) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1103489671985922086) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 792714903646765076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 122056528871486) (lf 1409392645)) (node (lf 1333091880732491784) (lf 7527109346167288709164) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 59928551710789) (lf 1130485978969063432) (lf 59928551710789) (lf 59928551710789)) (node (lf 958547) (lf 134703731048522) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 94567328989228) (lf 1071978764487606334) (lf 647185)) (node (lf 11215841098488869093392) (lf 123158724870216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 7231862342004387381256) (lf 2105595) (lf 2105595))) (node (node (lf 10256524826167014998022) (lf 954875280517398604) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1126002723126591642) (lf 9150503894947532996662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701903) (lf 138000119103530) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 87970325970956) (lf 3293455) (lf 3293455))) (node (node (lf 999887088878043286) (lf 11543085096) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125907571876035) (lf 8412670170690432434248) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781959) (lf 138000118300714) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 8191264177221939052564) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7453250307880231714852) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 9371864818334892130348) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 134699301715976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 828739306377019400) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 737291) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 125358553464916) (lf 12282388627) (lf 12282388627)) (node (lf 1843413) (lf 137998642053140) (lf 1843413) (lf 1843413)) (node (lf 69826975227999) (lf 101164197068808) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84122774184073) (lf 139647305891930) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 864793390150582330) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 134706147623022) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440925) (lf 882806691430170636) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 737320) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 954875278302806092) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030211084331) (lf 1103492971191943216) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375445) (lf 7305703369191469744150) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286727) (lf 3375461) (lf 6272631660065350516762) (lf 286727)) (node (lf 125905692565667) (lf 1008918473160097832) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1035951066443415642) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941709) (lf 138004682702958) (lf 1941709) (lf 1941709))) (node (node (lf 79791760605869320014209030) (lf 1116976279532273688) (lf 1071957877524906022) (lf 79791760605869320014209030)) (node (lf 103915460010125) (lf 126456051843126) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 87970326421516) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 6124994647185017716744) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277846) (lf 15435907174) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398212635) (lf 134700241387542) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105537) (lf 5534689831825006821388) (lf 2105537) (lf 2105537))) (node (node (lf 6107160603) (lf 109961363914776) (lf 6107160603) (lf 6107160603)) (node (lf 5033746499) (lf 1035930175990972474) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 1130525563267301412) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457325) (lf 6493992585651732906004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3244399) (lf 909818394931970086) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 138001863581764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 138001863278660) (lf 16040911023) (lf 16040911023))) (node (node (lf 5167751181) (lf 9328869416) (lf 891820490707484740) (lf 5167751181)) (node (lf 4228243495) (lf 112163071557696) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1103492968776024076) (lf 1728707) (lf 1728707)) (node (lf 25233924212) (lf 101165808287752) (lf 25233924212) (lf 25233924212))) (node (node (lf 5704425491) (lf 102263910383674) (lf 5704425491) (lf 5704425491)) (node (lf 34638576115739) (lf 7527136373262611120182) (lf 34638576115739) (lf 34638576115739)) (node (lf 794717) (lf 137999044558874) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 7231799293808627335180) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 7527172385566955733016) (lf 2080595991) (lf 2080595991)) (node (lf 42336097181763) (lf 1144019866924826688) (lf 42336097181763) (lf 42336097181763)) (node (lf 65428391780391) (lf 1103492970520854566) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 101165002522644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 999906880153960516) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9371783753541599313964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 87970058035208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007715) (lf 1130534361910591562) (lf 1007715) (lf 1007715))) (node (node (lf 1187979) (lf 12214919222) (lf 999907975236288582) (lf 1187979)) (node (lf 11879702701) (lf 136352864600136) (lf 11879702701) (lf 11879702701)) (node (lf 1827015) (lf 1130500273425743892) (lf 1827015) (lf 1827015)) (node (lf 2105589) (lf 7231871349203642138632) (lf 2105589) (lf 2105589))) (node (node (lf 87421443301523) (lf 1026932871938015243) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565801365676) (lf 1144014369366687798) (lf 105565801365676) (lf 105565801365676)) (node (lf 105785658228184424664121374) (lf 16845832352) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 87970326118412) (lf 3227927) (lf 3227927))) (node (node (lf 106113677861009) (lf 918828887084204072) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 1144024264971337800) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 1130514568553513002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 6272586621870053474326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 9060024331) (lf 7305703376888051138596) (lf 319495)) (node (lf 59926403964941) (lf 8486511174787770613804) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465223) (lf 1103490769484300296) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 630578719991365640) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 15301640199) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 137999447932950) (lf 1843401) (lf 1843401)) (node (lf 14093884496544902529118) (lf 101164197216264) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715631349911) (lf 1117015861950873696) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115557171377) (lf 900822187169611834) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321377) (lf 1103475378200330276) (lf 15101321377) (lf 15101321377)) (node (lf 3178789) (lf 7305586274501646270484) (lf 3178789) (lf 3178789))) (node (node (lf 6644129827) (lf 868392) (lf 6644129827) (lf 6644129827)) (node (lf 12027628456416746422278) (lf 112157300310092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801067) (lf 1103503966308384816) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490133) (lf 891795194289569814) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 6494019610548032061466) (lf 286739)) (node (lf 1026915284114751620) (lf 136347495645224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646789) (lf 139646433312858) (lf 1646789) (lf 1646789)) (node (lf 15906480301) (lf 138001997414462) (lf 15906480301) (lf 15906480301))) (node (node (lf 900803497552822404) (lf 1105960) (lf 828759099868315690) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 105565599039546) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 1130493675819008012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 7305586267904576503816) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 1026920779927552054) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719513) (lf 17046683754) (lf 106115288719513) (lf 106115288719513)) (node (lf 50033349713947) (lf 1130534358420930582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644392003) (lf 900825484630753344) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076771388835266596) (lf 1103478676869480486) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 738671708118220820) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3482023) (lf 891809493980594224) (lf 1597587)) (node (lf 1035927981531652230) (lf 126455380754476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263389532298) (lf 138003608412254) (lf 113263389532298) (lf 113263389532298)) (node (lf 1958125) (lf 1130534361507938372) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 136348502523944) (lf 999907981276201030) (lf 112711552868493)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879364) (lf 1103503963892465676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007723) (lf 909815094786473992) (lf 1007723) (lf 1007723))) (node (node (lf 116558434312338) (lf 900825487919087680) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957909018) (lf 864791191127326774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 137999044706330) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 6051225687487578062860) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 9371846792941266337816) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 9372062987713613070400) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 1103503965637296166) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440961) (lf 7305793440084505690132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 122056528871504) (lf 11074084997)) (node (lf 102816082665643) (lf 900814490588217388) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1103473177297993736) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 138004682096720) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 12482723851) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 123158993305676) (lf 11879686289) (lf 11879686289)) (node (lf 1630359) (lf 134700107022356) (lf 1630359) (lf 1630359)) (node (lf 2007277) (lf 6494019600652427411464) (lf 2007277) (lf 2007277))) (node (node (lf 12282159251) (lf 1008922874092453972) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 1035927976967716918) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 138001863934020) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 6272640659568023879692) (lf 3490073) (lf 3490073))) (node (node (lf 864779649745617040) (lf 1116987273641295912) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 9150620998433449492552) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040039) (lf 1130534359763107882) (lf 2040039) (lf 2040039)) (node (lf 3293515) (lf 891800697216483350) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 891813892295540772) (lf 1368199)) (node (lf 11068532859376786292772) (lf 9371972904725949218860) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 134699301863432) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 6124985639985762959368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 15435874315) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 868442) (lf 34638307581975) (lf 34638307581975)) (node (lf 1646745) (lf 1130494776001740822) (lf 1646745) (lf 1646745)) (node (lf 9445881521099734106334) (lf 891787497708175368) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715631349909) (lf 1144039658134208523) (lf 101715631349909) (lf 101715631349909)) (node (lf 141300197695665) (lf 8486421110491804434490) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 134702523777060) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 738678309751390228) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 918834384642424872) (lf 15235063971) (lf 15235063971)) (node (lf 13893181639) (lf 1008918473831350348) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261609002) (lf 16845832254) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 891795194960723990) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 101165405175834) (lf 1106053)) (node (lf 1368103) (lf 1144040757645852712) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1144039658134257764) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 138003608223806) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 352267) (lf 100064886702120) (lf 7305793455477668479024) (lf 352267)) (node (lf 1433647) (lf 12482986042) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 792710508083281932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023655) (lf 6272586614173472079880) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 900822189384204346) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897432) (lf 7527109351664846848054) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584816600607743361050) (lf 137999447965722) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 666609714825691148) (lf 3318163) (lf 3318163))) (node (node (lf 102264984453258) (lf 136349643374616) (lf 102264984453258) (lf 102264984453258)) (node (lf 15235326147) (lf 954868680159297600) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 101166210834470) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 747678907372978196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3473779) (lf 108864000491590) (lf 872488965)) (node (lf 26940786663433) (lf 6863008545114027376684) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1103463281693196296) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248936113) (lf 1103503967784779846) (lf 17248936113) (lf 17248936113))) (node (node (lf 7527046280383705464964) (lf 900814492802809900) (lf 130854232637520) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 1130485979774369812) (lf 14295916741) (lf 14295916741)) (node (lf 2056379) (lf 6125057697579801018376) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 109960491647048) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450858) (lf 918834385582129206) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1826911) (lf 137999716450340) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 738678309214519308) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 1143997876692271128) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 8412634141893413404744) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 1103478677137915946) (lf 15504007335) (lf 15504007335)) (node (lf 3178821) (lf 891794095449096212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7305658340891777351716) (lf 13221601413)) (node (lf 837765199746654346) (lf 8265060173910305767468) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062970472097464516) (lf 1103478674856214536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007251) (lf 720652915320127496) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 16577716423) (lf 1130512368053829652) (lf 16577716423) (lf 16577716423)) (node (lf 1941693) (lf 828759097586614280) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 126452897726554) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 9372062982216054931510) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587295) (lf 138002266587210) (lf 17114587295) (lf 17114587295)) (node (lf 3277083) (lf 765688906628022284) (lf 3277083) (lf 3277083))) (node (node (lf 8265006124671624741008) (lf 12885426216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7822338331541218279556) (lf 9372062992111659581512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876169) (lf 138000520953904) (lf 1876169) (lf 1876169)) (node (lf 3178833) (lf 828752501456273430) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 10201686040) (lf 828759099599880230) (lf 40133852209157)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7231790284410349322248) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 126458870415456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295834777) (lf 134702523662358) (lf 14295834777) (lf 14295834777)) (node (lf 1148555360443678942) (lf 882780299124572168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393365) (lf 139646433312779) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620096901296) (lf 8265096210403906191418) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181459491) (lf 1103489671851704356) (lf 7181459491) (lf 7181459491)) (node (lf 3326247) (lf 101165808386068) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 1144014369366392872) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 138001998348358) (lf 1941613) (lf 1941613)) (node (lf 3277151) (lf 747685509408800794) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 891800697484918810) (lf 155653)) (node (lf 55528357437477) (lf 105559156588584) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477224663142137864) (lf 1008922871206723668) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315693613) (lf 134705074077790) (lf 7315693613) (lf 7315693613))) (node (node (lf 79790579942186610048679940) (lf 1026904286984699928) (lf 909828290939273254) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 12214550582) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1130484879725854732) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 8781316786604770230280) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 17046683659) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 15301689444) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867118911640) (lf 1103490770423824406) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105593) (lf 999873890375827464) (lf 2105593) (lf 2105593))) (node (node (lf 6789122479188201341064) (lf 100065759117336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 1116994970223067194) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 134701180911652) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 87970862989332) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3506539) (lf 765703206855852070) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 105564659515436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 138000118751274) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1103492972534120516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1663115) (lf 112159514787880) (lf 108863999754302) (lf 1663115)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 1130511268005314572) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 747685508200841224) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161240211) (lf 1026922978950807610) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 837769593363054646) (lf 136352328261784) (lf 136352328261784)) (node (lf 761947) (lf 1130500273828397082) (lf 761947) (lf 761947)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873453092876) (lf 9371783742546483036184) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235375299) (lf 1008911876090445888) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 1130511269750145062) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211583) (lf 101165002375188) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 891820489096872004) (lf 2483134469)) (node (lf 1400875) (lf 837764094731173932) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130488177992351752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 138002265931850) (lf 1007735) (lf 1007735))) (node (node (lf 385055) (lf 1116987274916986924) (lf 8191264203610218119236) (lf 385055)) (node (lf 11215908654132681342992) (lf 125357748158536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827027) (lf 1130493676355878932) (lf 1827027) (lf 1827027)) (node (lf 2056429) (lf 738665111048454152) (lf 2056429) (lf 2056429))) (node (node (lf 10256632912558071889926) (lf 112159514902604) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953559227) (lf 9371864823832450269238) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701855) (lf 138000521756720) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 882793497290637324) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910169) (lf 819749693805658152) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289283) (lf 9150539933640156676168) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 1103489672254357546) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 999880487445594132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3506559) (lf 8781415881189735350308) (lf 1105927)) (node (lf 26941055131661) (lf 954857686116761644) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 137997836599304) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 7231754255613330292744) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1138778) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 126458065109076) (lf 12550824099) (lf 12550824099)) (node (lf 1745097) (lf 1130534358286712852) (lf 1745097) (lf 1745097)) (node (lf 69826975227967) (lf 882806691161735176) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101715094462613) (lf 1026943867054456843) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028272) (lf 9150449853951027707962) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556802128) (lf 138004682506350) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473693) (lf 891813890684928012) (lf 3473693) (lf 3473693))) (node (node (lf 3422855203) (lf 15033172008) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 59930565173291) (lf 1130514568956166192) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 6493992588950267789338) (lf 155659)) (node (lf 125905692565637) (lf 1026932871938015272) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646791) (lf 123152416637018) (lf 1646791) (lf 1646791)) (node (lf 1941677) (lf 134703328297022) (lf 1941677) (lf 1941677))) (node (node (lf 684626317392527492) (lf 1143997877296545816) (lf 891803990382592038) (lf 684626317392527492)) (node (lf 130303739076749) (lf 12214681654) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 134700912967692) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 6493929528659879837704) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 100064886997046) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 137998776270870) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107127827) (lf 112160387203096) (lf 6107127827) (lf 6107127827)) (node (lf 5570617411) (lf 9371981919621785370682) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426148) (lf 1103512761596231716) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522861) (lf 828752501322055700) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3285391) (lf 91270203179046) (lf 1335435)) (node (lf 819750800901554310) (lf 11543461932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 138001997799494) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718415) (lf 1103503967650562116) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 123154362794024) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1130514566540247052) (lf 1728659) (lf 1728659)) (node (lf 2039993) (lf 87970057535496) (lf 2039993) (lf 2039993))) (node (node (lf 5704458261) (lf 1116994971498381370) (lf 5704458261) (lf 5704458261)) (node (lf 34638576050203) (lf 864791190053584950) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1130511268944838682) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7305586270103599759372) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 900803494398197784) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 9371972915721065496640) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 999900282278887444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 108862389223494) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 864785693569187884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 137999447818248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007699) (lf 134705073340496) (lf 1007699) (lf 1007699))) (node (node (lf 1187975) (lf 12214255627) (lf 999910174259544138) (lf 1187975)) (node (lf 12953460911) (lf 139651399532616) (lf 12953460911) (lf 12953460911)) (node (lf 2023647) (lf 134702523645972) (lf 2023647) (lf 2023647)) (node (lf 2105581) (lf 7305658325498614562824) (lf 2105581) (lf 2105581))) (node (node (lf 100615582834835) (lf 112159515033676) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244535) (lf 9150593966940080570422) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382577569822) (lf 16442982462) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277079) (lf 828752500785184780) (lf 3277079) (lf 3277079))) (node (node (lf 123705863905425) (lf 94564040146984) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840344261) (lf 8486511190180933402696) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 134701583564842) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457353) (lf 828747003898052630) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 1105931) (lf 792723699739787300) (lf 581639)) (node (lf 26941055082509) (lf 1008900881645305900) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 15301640203) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 15033172058) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040033) (lf 1103472078725873686) (lf 2040033) (lf 2040033)) (node (lf 14093884496544902529086) (lf 999900281473581064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 1117015862219309152) (lf 10805780631) (lf 10805780631)) (node (lf 106115557171361) (lf 9150485882748046737466) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101304993) (lf 1130496975964553252) (lf 15101304993) (lf 15101304993)) (node (lf 3195173) (lf 675621313334919188) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 16643981352) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1117004865827717196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 1130525564072607792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 7305793441184017317910) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 828755800259641370) (lf 548883)) (node (lf 125355399856260) (lf 139646433181736) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 9150621011627589025888) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 138002265882686) (lf 1957999) (lf 1957999))) (node (node (lf 900803498022609030) (lf 327691) (lf 101166881423408) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 109963645616186) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396576851988690042896) (lf 1103473177566429196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 675614716265152520) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 87971265945626) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 125354526933016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 9150485886046581620800) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 1130500274633703462) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 6494001592850987663380) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3359091) (lf 96767761317936) (lf 1597603)) (node (lf 8486322024707295297670) (lf 11543593004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112163810721930) (lf 1103458883646619656) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040960177) (lf 1130514570432561222) (lf 16040960177) (lf 16040960177))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 1071965575314260038) (lf 112711552835717)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879316) (lf 1130525561656688652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007707) (lf 87970057682952) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 105562445135936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 9150449851752004452406) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 1130525562596212762) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 9150503878454858579992) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 7822338331533634011208) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 1130525563401519142) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506497) (lf 7453367392674450538516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 1071978767843180638) (lf 13221568645)) (node (lf 102815948431523) (lf 9150485875051465343020) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 1130494775062216712) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 1103512765488545886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302667) (lf 12483387450) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 125358016593996) (lf 12953460881) (lf 12953460881)) (node (lf 2023575) (lf 137998641905684) (lf 2023575) (lf 2023575)) (node (lf 2007261) (lf 828755799051681800) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1026937269984591883) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 9371981917422762115126) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862863) (lf 134703463268422) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522841) (lf 828753600296828940) (lf 3522841) (lf 3522841))) (node (node (lf 1008894837821472912) (lf 1144008871808172072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311429) (lf 9371981927318366765128) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892553) (lf 134702523875376) (lf 1892553) (lf 1892553)) (node (lf 3342667) (lf 909815095725998102) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 83571943735320) (lf 101166076264484) (lf 1630343)) (node (lf 11068532859376786243596) (lf 1116987273641803820) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 137997836746760) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 6493920521460625080328) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 1106026) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 16643981402) (lf 65425170161703) (lf 65425170161703)) (node (lf 2039961) (lf 1130496975025029142) (lf 2039961) (lf 2039961)) (node (lf 1153061709118619886) (lf 74772159905800) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10805780629) (lf 1117019160754192486) (lf 10805780629) (lf 10805780629)) (node (lf 141300197695649) (lf 918836585679126586) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 138001058660388) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 747685509006147604) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 954863182198259752) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 9371954907919625748556) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261412394) (lf 134703329247300) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 8191246163922941165590) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 765702107344224292) (lf 1138821)) (node (lf 56627600613411) (lf 136347495776296) (lf 56627600613411) (lf 56627600613411)) (node (lf 50032947060803) (lf 1144050653250650218) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 134706147213374) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 614411) (lf 102263909990440) (lf 7453367408067613327408) (lf 614411)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 828747002958528520) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 918836587893719098) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 837769592289312822) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 1103472078994309146) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 837756402512576650) (lf 139648178307096) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 8265096213702441074752) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 138001058676774) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 6494019607249497178132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 111063023747146) (lf 1409359877)) (node (lf 26940786647049) (lf 819749696221659180) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 666607519896076296) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941681) (lf 1130525565549002822) (lf 1941681) (lf 1941681))) (node (node (lf 918828891648401546) (lf 918828891312324652) (lf 891820483057057854) (lf 918828891648401546)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 1130488178797658132) (lf 14832804037) (lf 14832804037)) (node (lf 1007725) (lf 6272631650169745866760) (lf 1007725) (lf 1007725))) (node (node (lf 30238247673875) (lf 1026930675263766600) (lf 30238247673875) (lf 30238247673875)) (node (lf 1126003273486450842) (lf 8265060179407863906358) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034767) (lf 134701315784742) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 747685508469276684) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 9150620972045170425880) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 918844282260521032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1130500274902138922) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 8191246162823429537812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 6494019616045590200356) (lf 11074183301)) (node (lf 837764100167843978) (lf 8412634126500250615852) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990904631520952460) (lf 1130500272620437512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 6051162634893771505672) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 13691347020) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 139651667968076) (lf 3691405347) (lf 3691405347)) (node (lf 14966907031) (lf 1130514567077117972) (lf 14966907031) (lf 14966907031)) (node (lf 1810621) (lf 7231916385199915925512) (lf 1810621) (lf 1810621))) (node (node (lf 153933305790484) (lf 126453166162010) (lf 153933305790484) (lf 153933305790484)) (node (lf 96114251527134608856825886) (lf 864793389076840506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 16442982480) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293467) (lf 7453250294686092181516) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453030032) (lf 13422362664) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412634141899923931268) (lf 954875277229064268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040009) (lf 1103489672657010736) (lf 2040009) (lf 2040009)) (node (lf 3211601) (lf 7305649325995941199894) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666230281) (lf 900803497418096664) (lf 7305703377987562766374) (lf 22541666230281)) (node (lf 95119232770189) (lf 105565330604086) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130534357481406472) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7305577260705321746440) (lf 2007269) (lf 2007269))) (node (node (lf 10805715081) (lf 16643981323) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 15033253984) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711852185) (lf 138001058545686) (lf 16711852185) (lf 16711852185)) (node (lf 17249067257) (lf 891787498379329544) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715631349897) (lf 1144050654123114616) (lf 101715631349897) (lf 101715631349897)) (node (lf 1153027620096901280) (lf 1008908577555562554) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15504023779) (lf 1103490771363348516) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 87970862841876) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 102260621656104) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 9371981929517390020684) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 134703731900490) (lf 7315742821) (lf 7315742821)) (node (lf 3318163) (lf 765699907918315546) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 909815095994433562) (lf 286725)) (node (lf 10773096719422698307588) (lf 109957203165224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 1117009263874228308) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 138003608961118) (lf 7315497005) (lf 7315497005))) (node (node (lf 79791760533807327459983364) (lf 1035911486239457304) (lf 101166210482214) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 123157516910646) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1130485979237498892) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 720658412878348296) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 837769590141796359) (lf 1543675923) (lf 1543675923)) (node (lf 828762948696850582) (lf 136354743648356) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52233044189259) (lf 1130512368188047382) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018049) (lf 1071931485487497224) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1144016568389943354) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 137999715794980) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3162479) (lf 101166211137574) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 109962706092076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 138000521404464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718439) (lf 1130514570298343492) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 116557292929064) (lf 111063023042622) (lf 1155085)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1103490769752735756) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 765699906710355976) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 1035930178205564986) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 134702523695130) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 8781316788803793485836) (lf 3211529) (lf 3211529))) (node (node (lf 156136825323532) (lf 864774698452910104) (lf 156136825323532) (lf 156136825323532)) (node (lf 8338874188302428700867) (lf 1035933474257322048) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 1103490771497566246) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244351) (lf 882806691967041556) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 909834887606386756) (lf 4630618117)) (node (lf 58827831877675) (lf 8264979109117012951084) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688525) (lf 87970057986056) (lf 51132458688525) (lf 51132458688525)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 1144008872681259052) (lf 999906875724660804) (lf 647199)) (node (lf 11215908654132681310224) (lf 126457259802696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728711) (lf 1130494775867523092) (lf 1728711) (lf 1728711)) (node (lf 2056413) (lf 6272640657369000624136) (lf 2056413) (lf 2056413))) (node (node (lf 10256632915856673923078) (lf 1008918476045942860) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 1035927976699183158) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 16443179168) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 891800696545394700) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954585) (lf 837764092583575592) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311491) (lf 1035937872303833160) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503777959) (lf 1130511270018580522) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 1071938082557263892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3539327) (lf 828759099465662500) (lf 73735)) (node (lf 59926672416811) (lf 1035922479141044268) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 1103489669972656136) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 7305541231908302716936) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 14227947604) (lf 12550824083) (lf 12550824083)) (node (lf 2040021) (lf 1130488178931875862) (lf 2040021) (lf 2040021)) (node (lf 69826975096895) (lf 891813890416492552) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 21475369022) (lf 900822186095870010) (lf 21475369022) (lf 21475369022)) (node (lf 15101321437) (lf 1103473179177041956) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 909828289194442764) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 15301640232) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 9371900864724097204300) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 134701986218032) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 101165136740374) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 6272640667264605274138) (lf 286731)) (node (lf 94569074278532) (lf 1117004865827602472) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 126450951569498) (lf 13490512009) (lf 13490512009)) (node (lf 15906676941) (lf 138001863180350) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379382255801213173892) (lf 94567328481320) (lf 7453376409769309945894) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 136351656640566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 137999447851020) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 1008906381149601846) (lf 5570224147) (lf 5570224147)) (node (lf 1107986675685179542) (lf 139653412798566) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909905947) (lf 1130525562327777302) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 720657313635139596) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 116558433779736) (lf 6107389979) (lf 6107389979)) (node (lf 6644359235) (lf 1144016568390074426) (lf 6644359235) (lf 6644359235)) (node (lf 13134568224772871192612) (lf 1130534359360454692) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178801) (lf 7231862348601457147924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3309935) (lf 891806195445710890) (lf 1597579)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 138002266234954) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 1130525565414785092) (lf 17114718383) (lf 17114718383))) (node (node (lf 95117487743109) (lf 126453166161960) (lf 107764488208452) (lf 95117487743109)) (node (lf 7449600047) (lf 12885639232) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 134699570298892) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 882793497022201864) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 1144016568994218042) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 8412580088802280210486) (lf 32439015923739) (lf 32439015923739)) (node (lf 761941) (lf 1130512368456482842) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 7453160222693544607756) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 8265042148516679974936) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 9371981922920320254016) (lf 55530505150531) (lf 55530505150531)) (node (lf 65427854647335) (lf 134701315129382) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 1071957876316946452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 999907979665588294) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 7527172396562072010796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114897932) (lf 1103472077786349576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811091) (lf 138003608223824) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 12214951990) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 116561923440716) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826967) (lf 101165002874900) (lf 1826967) (lf 1826967)) (node (lf 2105565) (lf 747672310303211528) (lf 2105565) (lf 2105565))) (node (node (lf 10268893331) (lf 1117004867103031372) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244527) (lf 8486529194683838267446) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 16845635646) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 738667308863750156) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454617) (lf 1008900880973791272) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 1026930673317609544) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 138000118448170) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 792721505414152214) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 100064618266635) (lf 101166076117028) (lf 1122439)) (node (lf 59926672416805) (lf 9150593961442522431532) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 720657313366704136) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 15301959780) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680279) (lf 15301640282) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843353) (lf 1130493676490096662) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902398014) (lf 1071957875511640072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462601) (lf 1144037459110920203) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115557105825) (lf 9371846811632964010042) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821409) (lf 1103478676735262756) (lf 17248821409) (lf 17248821409)) (node (lf 3227941) (lf 720660612706942996) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 17046683688) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 1144026463994593356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830516477995) (lf 1130534360165761072) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 7453367393773962166294) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 765696603209416730) (lf 548899)) (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 9371981940512506298464) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 16442327102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 1138728) (lf 101166881570864) (lf 106507)) (node (lf 8707709974640019669132) (lf 112162668904506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502292496) (lf 1130494775330652172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089207) (lf 8191029983444245594120) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 100064887128118) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 7084387493895012302902) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 134700913082394) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 86871821664394) (lf 126454038577176) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 101166210785318) (lf 15369789637) (lf 15369789637)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 12349341758) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 136350985551916) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 1130480481410842632) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105583) (lf 134703462613062) (lf 2105583) (lf 2105583))) (node (node (lf 774698310208405636) (lf 11543863340) (lf 111063023091786) (lf 774698310208405636)) (node (lf 11745452199) (lf 12885770304) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 1103512759985618956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007675) (lf 999887087334047752) (lf 1007675) (lf 1007675))) (node (node (lf 116558232961156) (lf 918844284206678088) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 8486403093894271664182) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 6493947545257412608012) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 9371864807339775852568) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 918844281186779208) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 1103512761730449446) (lf 16040911075) (lf 16040911075)) (node (lf 3522881) (lf 882786896194338836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 6272640672762163413028) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 7822338316140471222316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 1103475376321282056) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 1130534363252768862) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 12885426183) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 126457528238156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005383) (lf 1103489670777962516) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 7231889363602151653384) (lf 2007229) (lf 2007229))) (node (node (lf 6715326495144419672198) (lf 123154631229530) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 1116992771199942710) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 138001998151750) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 7305658327697637818380) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079192) (lf 12214255656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377182341) (lf 1117002666804592712) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999689) (lf 138001058758704) (lf 16711999689) (lf 16711999689)) (node (lf 3457357) (lf 87970997207062) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 83565568262155) (lf 6494019617145101828134) (lf 1122313)) (node (lf 97318390292645) (lf 1144008871808679980) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 828743704423596040) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 868363) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161687) (lf 17046683738) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101239497) (lf 1103478675795738646) (lf 15101239497) (lf 15101239497)) (node (lf 1153061709118619870) (lf 999873890375680008) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 101715094446217) (lf 1144040757645852683) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197630113) (lf 9150503897146556252218) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 134701180764196) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 765699907515662356) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 1008906378532012072) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 1026932872340865100) (lf 15503843527) (lf 15503843527)) (node (lf 109412288167125515646877738) (lf 138001864130628) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 909809593470238742) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 101166076919844) (lf 1204357)) (node (lf 56628540153895) (lf 1144050653250650152) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 137998105485324) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 138004682096702) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155211) (lf 109960223064104) (lf 882802289357127728) (lf 1155211)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 7231817306008113594376) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 102263641817146) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780440) (lf 8264979114614571089974) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321755) (lf 1130493676758532122) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 7305577262904345001996) (lf 3514795) (lf 3514795))) (node (node (lf 1812111373) (lf 6863008534118911098904) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 8486457142587358347328) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 134701314981926) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 828759098391920660) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 12349341776) (lf 2483101701)) (node (lf 1333091880732508196) (lf 9371765739143089799212) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 59928820162635) (lf 1130484879457419272) (lf 59928820162635) (lf 59928820162635)) (node (lf 2105521) (lf 1103512763877933126) (lf 2105521) (lf 2105521))) (node (node (lf 918828891447050372) (lf 94567328858156) (lf 107757508788286) (lf 918828891447050372)) (node (lf 35737416605737) (lf 116561655005256) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803989) (lf 134700913033236) (lf 14832803989) (lf 14832803989)) (node (lf 893021) (lf 6493992579054663139336) (lf 893021) (lf 893021))) (node (node (lf 30238650343447) (lf 109960491778120) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126003273486385306) (lf 8486421108292781178934) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825498701915) (lf 137999850668070) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 765699906978791436) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1116976278525526040) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 134702523826218) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 8781541973183208931348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 828755800930730020) (lf 13221666949)) (node (lf 837765199679471754) (lf 918828889097732140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 134702523547656) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 6272523563778688778248) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 14228185172) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 14227816532) (lf 12550856883) (lf 12550856883)) (node (lf 16577716375) (lf 81371712847892) (lf 16577716375) (lf 16577716375)) (node (lf 9445858999802391134396) (lf 7305703361494888349704) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 153933305774088) (lf 9329000538) (lf 153933305774088) (lf 153933305774088)) (node (lf 96114251527134608588390430) (lf 8412580091001303466042) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 16845635664) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 828759097855049740) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 13690830888) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 8265096220299510841420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354878750920) (lf 1103490772168654896) (lf 136354878750920) (lf 136354878750920)) (node (lf 3244369) (lf 828753600967917590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852274697) (lf 918817895927611416) (lf 101166210334758) (lf 40133852274697)) (node (lf 103915460059277) (lf 109963377180726) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 666609718516678668) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 7453151213295266594824) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 16644137080) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950537) (lf 137998776123414) (lf 16711950537) (lf 16711950537)) (node (lf 2105599) (lf 8191246156226359771144) (lf 2105599) (lf 2105599))) (node (node (lf 10805780617) (lf 10200875032) (lf 10805780617) (lf 10805780617)) (node (lf 1153027620096835744) (lf 1026922976333479994) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15369789635) (lf 1130512369127571492) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 882793497827508244) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 102261695397928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1117004865827848268) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 138002266783818) (lf 7315742797) (lf 7315742797)) (node (lf 3342687) (lf 101165808435226) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 87971265642522) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1117002666804314152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 9150611997831264501844) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 134706147819630) (lf 1941733) (lf 1941733))) (node (node (lf 79791760605864921497911300) (lf 83571944275992) (lf 999900283486847014) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 125356540198966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 1130488178260787212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800679) (lf 6051207670890045292552) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 837769595577647158) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277862) (lf 139653278580836) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52233044189211) (lf 1130514567211335702) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105569) (lf 8781650052977196253192) (lf 2105569) (lf 2105569))) (node (node (lf 3959676955) (lf 105563317338136) (lf 3959676955) (lf 3959676955)) (node (lf 5033730115) (lf 9371972912422530613306) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1103503965503078436) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 6272631656766815633428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3211631) (lf 891803996422455334) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 112161729380396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 16845283390) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 134703328395332) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740152582149) (lf 116553870016523) (lf 12348686398) (lf 24740152582149)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 792721504474628104) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 102261695397895) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 9371783759039157452854) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 138001058578458) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 6272568601973985820684) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 9371810764144247308312) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 105560230543424) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 1130512369261789222) (lf 65428391780423) (lf 65428391780423)) (node (lf 3277119) (lf 891813891221798932) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 107762877595716) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 134700912934920) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 1103512764146368586) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 12214255623) (lf 8781650085962545086532) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 13422641224) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728663) (lf 1130496974890811412) (lf 1728663) (lf 1728663)) (node (lf 2056381) (lf 828753600028393480) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856606773254) (lf 1026932874287022156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 1116992771199811638) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 12349341819) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 909815095054909452) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454623) (lf 864785690750451752) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 1117002666804461640) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1130512369530224682) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 720660612841160726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 83571943604235) (lf 792723698531827748) (lf 188423)) (node (lf 24741897609229) (lf 94565114265644) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1130511267736879112) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 7453115184498247565320) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 15033524320) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 136353669906516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745049) (lf 134700913049622) (lf 1745049) (lf 1745049)) (node (lf 69826438225983) (lf 909828288926007304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954929289) (lf 123152416636939) (lf 88520954929289) (lf 88520954929289)) (node (lf 21475369008) (lf 8265042167208377647162) (lf 21475369008) (lf 21475369008)) (node (lf 123710025212065) (lf 1130494776941264932) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522845) (lf 101164465651724) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 15435874344) (lf 3422904355) (lf 3422904355)) (node (lf 56630151028807) (lf 1008918473160212556) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076801099) (lf 138000521101360) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473749) (lf 999900282413105174) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 828753601236353050) (lf 548875)) (node (lf 125355869642914) (lf 1144030862041055272) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 1144040757645852762) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 134703462531134) (lf 15906676909) (lf 15906676909))) (node (node (lf 900799099506311300) (lf 327687) (lf 891803991053746214) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 139650191573046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 1103472078054785036) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 7231799291609604079624) (lf 2040055) (lf 2040055))) (node (node (lf 3422773267) (lf 1026920777309929483) (lf 3422773267) (lf 3422773267)) (node (lf 1107986125593821334) (lf 16643981418) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 1103512760656707606) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 50029859659795) (lf 10201284632) (lf 50029859659795) (lf 50029859659795)) (node (lf 5570650179) (lf 9372062984415078187066) (lf 5570650179) (lf 5570650179)) (node (lf 13134604253569890156580) (lf 1130496976098770982) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211569) (lf 7305649324896429572116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3342703) (lf 101166882226224) (lf 1335443)) (node (lf 1035927981061849222) (lf 125355869110316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 16845283408) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1144045712428351662) (lf 1103512763743715396) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112709673787525) (lf 9329000488) (lf 108863999836230) (lf 112709673787525)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 137998105182220) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 891800696276959240) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 1144016569262653498) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 8486367065097252634678) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761933) (lf 1130514567479771162) (lf 761933) (lf 761933)) (node (lf 3178765) (lf 675616915288408076) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 900803495471939608) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 1144019866924957760) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219142) (lf 137999850012710) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408193) (lf 891794094777942036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 111061412479050) (lf 10000343173)) (node (lf 96218878664867) (lf 900814489514475564) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849541) (lf 1130493675550572552) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 134706147213392) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 13690945612) (lf 12953460909) (lf 12953460909)) (node (lf 2023623) (lf 138001058529300) (lf 2023623) (lf 2023623)) (node (lf 2105533) (lf 8191102041038283653128) (lf 2105533) (lf 2105533))) (node (node (lf 12282175639) (lf 1144026464867303500) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 9371972910223507357750) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603743) (lf 134703329050692) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 7231862344203410636812) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454609) (lf 1026915279751708712) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 9150611991234194735176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1130525563669954602) (lf 1892581) (lf 1892581)) (node (lf 3244363) (lf 101165808402454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 112159246352395) (lf 882806693040783396) (lf 1237127)) (node (lf 59926672416781) (lf 1026915280154820652) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 6051198663690790535176) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 15435874394) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 1103473178237517846) (lf 2040009) (lf 2040009)) (node (lf 140204310388959) (lf 882780298319216648) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416393367) (lf 125351439925259) (lf 12416393367) (lf 12416393367)) (node (lf 106115288670369) (lf 918836584605384762) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564941984) (lf 1130500274499485732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 8191048004439824875540) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 837769590141796392) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 8412724216084984234060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 16443179070) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 882787995705966614) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 891813891624452122) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1117018059967332392) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646729) (lf 1144037459111002208) (lf 1646729) (lf 1646729)) (node (lf 61030076833871) (lf 16844980286) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 100059182333963) (lf 891809487940730928) (lf 221195)) (node (lf 8707709976289488437388) (lf 116560715481146) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502259728) (lf 1130496974353940492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 720660611901636616) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1144014369366392843) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 7379535399074901999670) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357895706) (lf 87971265994778) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 102265185853578) (lf 10201415704) (lf 102265185853578) (lf 102265185853578)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 134702523793446) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 7305658332095684329492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3424627) (lf 107764488863812) (lf 1089541)) (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 666607519493423112) (lf 1679437) (lf 1679437)) (node (lf 1958065) (lf 138001997496390) (lf 1958065) (lf 1958065))) (node (node (lf 918813498284261508) (lf 837764098019508268) (lf 122058139484240) (lf 918813498284261508)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509764628) (lf 1130534357749841932) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2089211) (lf 1071944681372106760) (lf 2089211) (lf 2089211))) (node (node (lf 116558434312324) (lf 918844284475113544) (lf 116558434312324) (lf 116558434312324)) (node (lf 102816351084699) (lf 9150485880549023481910) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160135106764) (lf 134701181567012) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326221) (lf 828747003226963980) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 1116976278525394968) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692805) (lf 8265060189303468556360) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007367) (lf 1130534359494672422) (lf 15504007367) (lf 15504007367)) (node (lf 3547567) (lf 7453376399873705295892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 828753601907441700) (lf 11074117765)) (node (lf 783720904639398026) (lf 918828888023990316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 1130496974085505032) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 5460866824533992112136) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 12885426187) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 13691076684) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 1130511268542185492) (lf 14967005335) (lf 14967005335)) (node (lf 1941725) (lf 765686708812726280) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 125351037190155) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 1144014369366818870) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 134703731703882) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079184) (lf 12482723880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 1144024264971468872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040037) (lf 134701986070576) (lf 2040037) (lf 2040037)) (node (lf 3490125) (lf 6272631657866327261206) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666164741) (lf 10201653272) (lf 828755801064947750) (lf 22541666164741)) (node (lf 103915728511147) (lf 9372062976718496792620) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 1130525561388253192) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 666607515802435592) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 1138794) (lf 10805715085) (lf 10805715085)) (node (lf 65424633159703) (lf 125359358771296) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239449) (lf 1130500273559961622) (lf 15101239449) (lf 15101239449)) (node (lf 1153061709118554334) (lf 7453367386077380771848) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10268876937) (lf 136348770959466) (lf 10268876937) (lf 10268876937)) (node (lf 869298094524989600) (lf 9371864826031473524794) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181492323) (lf 137999715647524) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 792721505279934484) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 1116992771199516712) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 9150611993433217990732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176132714901618730) (lf 134703463465030) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539291) (lf 738678310154043418) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 891802896910827556) (lf 1335429)) (node (lf 56628540137507) (lf 100067101294636) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979639883) (lf 137999045009434) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 1103490773510832196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 109960491499560) (lf 891809488611885104) (lf 1269899)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 137998105034764) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7305604282303086018568) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 102263910252602) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475160) (lf 8412553067204515938358) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869909) (lf 1130494776270176282) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 7453151215494289850380) (lf 3547567) (lf 3547567))) (node (node (lf 156136825372692) (lf 837753099614896152) (lf 156136825372692) (lf 156136825372692)) (node (lf 15235342531) (lf 954868681233039424) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 137999849865254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7305703368091958116372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 108862389141566) (lf 4630585349)) (node (lf 1333088032240467976) (lf 7379535393577343860780) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388921869) (lf 1103464381204840456) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753462198448) (lf 1130534361642156102) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 253969) (lf 1026915279751708683) (lf 108857020432446) (lf 253969)) (node (lf 91880723694654925561987088) (lf 13422510152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295802005) (lf 137999447916564) (lf 14295802005) (lf 14295802005)) (node (lf 1711434936395595868) (lf 828752500516749320) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84022336846697872777953286) (lf 1117002668079775816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224218816401005428890) (lf 918834386655871030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034719) (lf 134701584220202) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260687) (lf 101165808320524) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 1143997876692402200) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 9371864833728054919240) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911015) (lf 138001058709546) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 909808493958610964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 765702100767555620) (lf 13221798021)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 138001058430984) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 6493884492663606050824) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 1106010) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 123159530176596) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568218308758) (lf 81372115501076) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2089087) (lf 792708306576998408) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929301) (lf 139647037456474) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251522628260181950494) (lf 8486367067296275890234) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457348688) (lf 138003608764510) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 792710504392294412) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 14227767336) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 8486457149184428113996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084363) (lf 1130512369932877872) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342673) (lf 7305658333195195957270) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926016521) (lf 954846692946640920) (lf 882806693175001126) (lf 40134926016521)) (node (lf 130303739125901) (lf 112162400469046) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1103463281961631756) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 666607517010395144) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 139653010145376) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101141145) (lf 1103489670912180246) (lf 15101141145) (lf 15101141145)) (node (lf 17249067233) (lf 909801896888844296) (lf 17249067233) (lf 17249067233))) (node (node (lf 12416458905) (lf 94568200896536) (lf 12416458905) (lf 12416458905)) (node (lf 1153027619828400288) (lf 1035930175722438714) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789603) (lf 1103492970386636836) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 891800697082265620) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 1116994970222805032) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1144026463994724428) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 16443179088) (lf 7315742765) (lf 7315742765)) (node (lf 3375457) (lf 87971265495066) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p41162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae4598924b21ed292e35b86b9148e29d41a78a4a975f01a435c91830446479c6904b579a3e34a4334865d0d72339418782f116462cc635b8b3106960d5c5d74b318d6e2d5c1a78b30a4970d545915249a3060d5416252479c2611cc70e5245813e1ae412d8259005e037c8b25243836a461a10bc1bb042d490604f86b9247948fe04f86b90076334c91ec115033146ee16c83570661453e07b91ba90bb217c42e914ea47734842f58d2ea47303ec0b3808aa1d743ac621523788ea480a908c47508e2484291ac0f5237145de06680d322ed48ce31785bd09bd48c6361863ea38f471c30ec0690e7e1dd4063861d045148be1249209818e467c3bf477d90961df26b5cd6b2412325a916c0f5011544a60289128a45737248938dc6a45307942d58228a44f20ec3b9522599e6331c62b922382b204fa910c2350472313a6b5c26b04c635aa90fcc8d197e067468c521d82da022a90dc83b0e4d4866637912718d5481e0348239240d485e0338140a42b17ac6d5521388e611dc908cdab224e369a8e2c06723891e6e42f879aa41f0e54231520da24e38da905c0ef189548261308c90a40f00ec04152059b5616ac7194731909a1cc2901d17d0581439e68f8d2f0b56449c69647218ca61afc87388328ddb1c8437652018ce61c848a751ff9c6e136c72651918b16194c8c88808a3fb21343bf51fb80d247928fcc73910961cba8fbc059017147d6075826b058146e604e91b88e1f00e438c8087044a1c8c00a870f0f7e0faa8e1c47308ee38ca38dc7c9018e1c6c3a147198ede1ddc38787190e461f1c8e151f38e7a031a38ac0c70e721cf438787150e461f0c8e1d1c3010d47c61c291ef818e0fac39e91ed90761f0a8f5c7770ff61f1a8f4c06900d6369a8f3c1dd04b947960f28224a3c716ac8f0c38907dd477e2d583eaa3bb00bc12e51db9bc6449c6ef4217813e085a004c09904c603ac00451d9a24e38ea8ebc749027d475669691271a5d474e0418003027d474636186c10c7d473e8c38d268f1f1cc4426878ea393472406351cd90761d228e5c74910761cf28e4c73f238f445409f51c5818e1cf438a8749028d0b0e063874105861e4e38c8792a387001c1f5400985420afc8bf878d0012019c035870f19e634143be9127049217ac68351c1812e026469051bf81e603bc63951bd8c2a28c28ddc09d22ed1d164258744a373013405a519d80ce46728dbc083018e45ee8bd87228eb320ac3ac51b58d7207cc12e51b3882e023a8c9d1930edd46c6425876ea35f01b404551ad909a1d528d5c1ed04b943be21b86b7224e114471f8e311ca201ac234838507f6469c72a847d0ab6157487751a990961efa8d3c46900d606b48d2c0c70e7a468e38a87c307d146860638755233f213439d519d8212466e063873d0e2a1d240a0519980ae02d28cbc74b10561dd28cac13f01061d148c9c84b0e45464642f8832a21b028c886518f8e321dda8c6d12709bd462e430918990a620728bcd1791ca146063bb80c70e321d0210bc6b92301083e107801f042d461e35c9185813e065a8c1c1e50445460608d819aa2ff0afc8bec0c70f1a45ee4258738a2f303cc15f878d0e1e1ce4063846708d245ca8bbc055016945d623a847122e738fc8938e48a2e307ac115409180da02428b7c3ff1ca145b6340915f0dd545ae0108033041945a6375872190ba1c84427c84f0d7d459e07d808aa2cb1ae48b1c09f0335436634090d88f331bf431286f28e3f1c7c3cc516183ea07dc338515f90ba1c8441e86a0a2bb14a42b0515b829e0c2a8acc6830d41455e0c6819ea29f1a048a7515583e200d28a9c6890dd91eb61b282fb0f5a1e5642f8794a2a31f8c4298800a29f1abc376514d8c121b7241bc8370ca5452e3b087e590861f923f6c7ed10be1d723a8c6b70d1a1bca38ec71d0ea11f863f0914990be1fb28a3c7ed10be20f28a2c0ff05a9450e35c833b067a0b8c12b5141a27619c289fc2d30596039289ec6310db944ee01780310b0944e60fd82b704ad44de15a8256a26b14d430683cf08b144ce2af91319082210c401512f803a00c41ec512d89b61354092512b80da03f4045512980da105c048442d873610b2893c0a308f60e6c21a512582be448e089812ca24304b40178212a23f1dbc425878c867f1ae41a2833ea23b1ae419f511b8d6e1c0488cc3470db9445e06880e103a54456415874a8b830fdc2dbc5b70b8219c2889c0d701ba00d2888c6bf101a210c42a41f183de07c4338510f814631dc886c47d0869442e355817f0a05442607d81b702ce0742883c53308bd44162338494a20703ec0db816703a5440607d806d02f6022a87fc0fb00da05f4209808ca1fb05cc28150fb8a66118a0edc0cb01b2075a0eac1db019a075287cc0df03ad43de35b86b9171943d603680fd011d43ce03690f1882a023a877c3e9092243b63df884b0fb110b6051847b085943ae637850f18ed159e0dc81d103a61c2c2b386dca1d3144c35f87ed21cf217c42750e5856e09622f9c6b30bfa10742f950e38ce61a8c2c590e1907e202e429880a8f131afc3c4883110ad437e29986dca1bb1acc290841d0a31436e28e8514a1b31a8c375883d21af217c42e50d582460652354c6730d51434e33986850d49434625284a70069433e35a82d906960cba866c1f3056a08ca350c6730d41) (ReplayFast.packedGroup 6 0xa8c0f280990d6e1cfc3ba80c70452168430b862f22ea395203bc6690cba1ae40ab808100f601dc11e8239046e33146b98dd524be36fc6fc80d501b6037c07182b31be20c1c7048df519f649440aa832b005e007401884351bfa08342f582c723572cc45b04df58546079403282f11bea473a6fcd25f1b7e0a8c0f2815700ca19a432e8d4901fe37c418391ab19f60bc46fa92431a4d37d60d780990d7204241958b170822102c6fa8e011bf20e14234919f802e031c8cf8710a357026409c806f036e49440aa81ab065600bc014801d01ca119410680c704be1d0412391238ff61e126b7c6b91ade36ec05091aa998b08f40ab869f0d8e1b04662929b0d3e08f466282372246049c92c8d39042e49dc90f5123a50e1a7c11e8cc502ae19a432e8cbf063e0c3c02d9122a52b079494a835906ba0cac37386371a694a5635b87a50f5220ec3fd87730e8208a406385a108f245d4159862e9993332469a525f83da497a943c69f047a331411b8d38998b08dc11c808102ae4a2c6624cc986563742662cd6f02ae3314664815919ee085c0db8d2302ae1ae40ce8c9b01ee4a3c942812b03a62a4c27a8a96998b19a432e805b063e449418746a783da0a4a11ecd9f047a0ab414f8db70c6e364a11ec23d192a02546628d9b250e049c03d80810d3e01943539294a5370df419146a7827219cc0ad875309a213343db8da71b66212423a86a7018e1a0c3a183ed25331eac3e4529582ae19a432e9291861e0c7a943cd9f035606bc943423d998a490468f9291047a06ac6cf5291a522364c14f8d9ea5230a649098d8f054e4a52909c09d0d7209e412c423d998a490468f8d9b02ae1a7c35b86b92426359c9478323063e363c6cf929106560aec11e8aa4a427490468f809700f60204032823b1b26484c063873910961f6490980f900aa02746d78493252f10dc05b5213a4264a5631b8db6a523015436386690cba1b04187912506f933166cd869f198a056467882171a3e4a440ce8c94a52747e40635291998a056467882171a3e34f46cf81ab012e01ec040815700ca1ae49458d9304760a7c6b38323063e0d84174928f1b1e0cac549835908161ea46d78da70ff611a492a528f80ae09ec0f6820ca51b1cec063528b86de0c8a944d2431a794a1e68f821719e14a166dd832b1bb14a06050877aa4eb26941b3525f8d72028413a825aa4b305646745167833a327a5ebd21b0e65292e084813e937f0cac123484180e245c2352c099048d08f611e8314832f057c0cb926124b64a0410982170cd219745eb80d901be0c3c2e7822c862b19cc92f419782be490c4208c2102be085c0cb9259013e496c4f486c70cd2197436183150d020c3c10c877b051e0aec352823d847a21120cbc84102be496c4f4928524ea26fc8b38311042e19a432e830f1aee292c0cb8d6f057a2ad20cbc09f0d720ac416a80cd032d4a160af925b24c20834940c2170cd219740f5830ea4e70af41b35261813e1ae49304841a4b249cc33989e90476057c92d86b924be210442187b124ea26fc8b3831115422ad41b1c34f06c549d6921815ea4e7057c9218314a4e31b1c36186b9052e0a5491ec2af04b90c560af925b137e459c18a8b0e8ef71ae4939423d90621dec11e5167842e19a432e8308997748f465f4bd7a30e057a3cec8530f3926fe0af8997042e05966748159248232fa0afcd1902ca49c465d815f188601b4027916682bf27a492d815f1a46349c69482391a3e0c0467281af053e49c465d823b1a3a016c032816505d21adc355832306c249d41ae89bf0f4a020441d8bd70e92138c0a38103026549d65878681132e2bc4040924d158e138c5724165a4e232ec0bc8d2682bf49c465d815f00da013c07e81770115057e621816524b619a432e815f06120dbc68c4b5780b607ac4d0c2cf0419057e0b292711976057c08989e916ae347c11b928082cb496c0b2815713422d5c334865d24ea0c1a5abd25b0602349a4d0c9e902ca01ec0ab8d2900ca2d5c1588d1901fe0b5412f89a103a14a0e3ef91b58f561cda4d0cce5035e197433380d3037246d46998d2123820a9426f925b05d2449c6978471018e1cec39e884d10761dfc3a482490022051a0b2d2711976496c334865d1a5226840bc81650611268635b86b913414a0668e927f80b604b293ecd1d24f703e414182d4a4e349c4693817f1a3149e60788d30a4ef027407c82832331269692b87b0934326fc4d0834f134949c69388d2724eb1aac1915271a4e2310c036927701fa49d293bc06d0d8e1b041be80fb24eb105c049527383e60ad412e5271a4b6349c4f4899702b2339468c830106de347c11c8d22a4df265c0958ae4a4db0ac411546a38d4649ae35f883f10a62142934c8310ef5499e2e284dea4cb1974333816b09bd45ee063917b0109498600e8198a4b72a2c930925b0d6e0d5c588415f8d8e1b040b1815f06f54936339924ca2e30ac48b85263a2621582930c6b91541496e35c8aa124b62a2a92fc6810d4549762e282308fdf214c3f7525ba4b2497458786ad24be454c92d8860a4bf2bc429e84eb15f5497634486ad0ce61a8c41f925b90a61e748dd52598d6e2c4292bc843108149563a080c6a4a734a410b8cfca4a333ec10b8d26a49f19cc340924d8d4a127428f883f09661f8e42987e2a49709746e04b3186c2)) (q (ReplayFast.packedGroup 6 0xcac4f74917834e038406f80d30d72097412c803304be10d48bf84731c89151603282a905e2187407782271212025c0b281a701be034c8c68545122e1b9c23c92a8922f1ae48bc8cc904be0962113c0e101be1adc31785a1223e089a484c2a902ca069c06f80d3122e2ebc3b78773109620ec3c687a506ba1b9c69a86371a4603bc162461d85e20aa40b281a701c2019411c82370c3a346448b8d271a4634741b7925f24f2242494a8d208c3b08dc11c82f10552069c07080df00ca1adc35c80971406350c95192a503ca0cac59383590f4a1e9c41d882b0ee6187411491751ac5280e11b823905e20aa40dc89f11ace38141b78dea93e3037c2a2832b1ade185c1b7818d1655185e6df925f1ae5151635c8545163500261618165253a38646a68d29012e002411c82371be237641b7922e801305946948d4d0586492c09c86690cba0c3c94e8e19047a01944f88df10012280c70e86370c2e03bc95e4a0382ca34a404b924b0272069c06f8065055611e49438617140608943bb87fb0e821f1c06392b901d2384c64f850f24262e9c2f58dc0940716ac70891271c26143c50152878556019407792868013059469480972496069c06680df01a6019435c836f0c2e03bc14e92bd1c3a11e48bf825f04b23704004919984c2327c8cc8d76a57b0a7407080df0d6e18bc2d08225223f447c16252af84ba350294ec1b91a9948be0d380cd01be01949258dd91aee0b5492f927b0c6e4a7412f8dc1193e387415180e908f248ba11ec139047a19a432e830f255d4aee1fb83f9010d4abe6a68df106c24aba95cc0e101a6449c21a8e11070611d41f752af82fe1aac18e523390a6484641a865293e3492c08481a700ca27c48f3c9f9044527c607080df01a61b1436186b9053a0a8c6ec8dc104ba484c0198c9f086a385c22f8e13087e27c28c6c0650212069c8f389f98eee1fec3a68146847b0d84161813902ca19a432e82f1061e08f448b899d1ace1adc35c89f9069e27ba6b3c0970552069c06680df00ca08e411b8deb1b120b5492f927b0c6e097c6e78cb31caa39340f2832b01d211b49048246933b0bc4154899c963b07941958b1784be091a4cec1b90212025c2648d551aba069c07884692389245e69981b91a3108f659882f1255e0aa41b0813902ca038406f865d0d6e199c29c899d047a1b9c9198d34847b1adc48b8539027205940d380650d8a1974361866709be449c6978471083a2d0c58b80c7238a1cf4008883b0ee6088c11e845e962f059493c499d8272059429c81c1255e06342a2c109012e069c35b86b9164e151429e91c5163a0714274899d00fa2c5a161c13902ca19a432e86671a3e34f40dc830f1b3e36cc161918d16b71adc35c92af06960d545c242c39a7a06e46d9921101be04e46cf86690cba0c3c0b28d1f012e069c07080d300ca1ae46b38d8f04ba0964019825f086a36ac2878b2b059e364c077829f05852cae35b86b916562ea41ab8b5a9acf34f40dc8db30272367c0b28d1f0cba1ae4333832b1ace46345ad4d679a7a367c15281b91b6648446b38d9306de366a6b3c1651a3e025c0d380cd01a6019407782c304be098c1308c952332359a8c6c50f231a36aa95bc065046e00f404152b3859e0df2958c32b06b149f690d8790a497037c06986b903ba07949255259899238428bac5a10c5d37e66e8925f1b1908f60b280df047208dc93e8d2282cb08f40de821725024ac46fc816508f233148ba4df98cba199c04c809b231a37220b2d281036a35040da821702ca4acc92c8df9034e038406f80d901a6019435c8199005e00c40818435027e1d2c415873f0f8a031c15282a7045a384c70e85a10b92478470852b5854a0a6c6ec52b3836a4a8a958c1b5037a357a956c0e101be1adc23784731c763954950c5c90c5d4a262f58e44a4b3496411ec23d2511499e1568dd0a4b30ba40de821701be036432e866724ce08c2905c3fd07d5473e2d0822c9bf3085c11e8cf1250233cc0c2819701c2034c35c8cc51a2217ac683843500620662662c0e101be1adc65dc5bf0c5d08f610b8df9036a01d411e8cbb2416350a65dc23d036a32ec11c8d42997733140da8217034e034c35c91cf0552465492c8cbaa3cf037c06986b92306088c8e9d1e71a81465603291d30ff61ddc1118011000a465211ec1b5037a08f46af51d380ca1cac3a691d2a41f11e48ba423d847a473c66282170cd2197410c830f0d6e27e40da92a0847b06140cb8237047a483c94e8d76a41f037c11e81b5046e4a8c0c28197037a4a9404c81e5256217ac90792ad24f63622958c1b5253d4abe35b86b916920d3c58d520f836a08dc9518185032e03840de92a503ca026406986c50d8617ac956920f1c894ab61548cc5036a069c0328479018e1cf441d8773045216ac955cd59224e355211ec1b5046e4a8c1b091cf047a4a92954c0c706ba1cfc953c82b0f4d4a966a0925f1a714a8e0788d5c847b0aa46628185032e06d40de81a701c2037c032823d10561e9c1ae8d5f25431b9c94fc6371ac5473e0da8d4c998b33148e7529da4be370407080df01a61b14361927b0c6e38742f58e13241f10c49078434a50f031c39c884b0f1a0b12928c36104be0b528e7c2171bf306d46744df5a42632126eac47108ea341c8938d04998b06d41788d4c8c2f37641788cf6847b) (q (ReplayFast.packedGroup 6 0x19493380c71946460458b4ca3a3ce08f4004816501c2037c06c80d3254210d490583951a552c5e0b28009250247048f381a700ca08f493380c70e7621343bf8755198a033406f80d901a62c5c651921f1a820cac92881930022041c1238cd704be016405a4ca3962e059400492812382479c0d38065047a499c063873b109a1dfc3aa8cc5019a034c69c832b2572064c95d80130022328c123825f016a4aac1ff8cae9a73002465fd2811a810bd62f085e905e92c5e004928102ca470411e926723ce069c03280c70e7621343bf818d198a1cf441d92b92576062c3a48d51037e2c5c6748cbf02b2050258bc16500124a048e08c8d1a8234e48bb81e1162d4aee6a08d3903c2099c1234d51831a3542651c009250208f493391e7198a05948e081a7019a037c06c805d00aa325c9288ca29aa30024940823d24ce479c66281652382069c07080cd01be03640698d631a82357c92881711aa20e5421a52b98012059406f80d903d649dc116921f00b64abe2e78212a557059400492812382479c0d38065047a499c063873f10561e9c39e883b0f86331406680df01b20fac2d092a984620b54174836106b1494603280c70e7e20ac3d3873d10761f0c39d884d0efe0ff41c283eb0b4208b411881dd05d2091c9288358a54300249408165253f065c94ad23b1a6910a62f58428a4cf0a9493352878a7249e61f1922f8cba199c26f520b8e7a20ec3e18383006601941fe91cf07d5479e11e91df88ee11a472851d9a4361f728ebc1e903ce47563028720a3a71adc95051c3854a0cac009801503261084126518d806608aa8c0c3e30cba199c8bcc1b70372137a38ac0650e29447e38d83ec922f11cc48b4df587d20ff47184917922e11e46fa42f585ea0bb43904df588ee06e45d74dd5a24e39126b7c83b23ad359e8e18e3f08de3922676c739018d33168e8823d998a0022113d2b5053e3702004c009036e34f400481b7047a357c00481b702ca089c68c4a0388e211d48ea422799da280c07080df0d6e089c31785a1001206dc0d38065012e359c95182c308e211d49554d6781be034c35c81dd03ca4aba680c5bd1bbd33b61138613001206dc11c8cec99ef18dc6914ceda53e350a5d4c1b71a99280e00481b714060aa46a64a03801206dc69e4227844e27be4f782ab055a367a4f7cdb705523872113c009036e358c113823d02ca27bc6d98e191a66280c6e7832b175211cc23b8bafa3b239125d4ca031b9e07940b28d33012e069c07080d300ca031c39d873d109a20ec3bf87c3049a17ac7229127086a38ec1c183950b56482c7164a0382ca34cc04b81a701c2037c06c80d300ca1ae412e803303ba07b421a8d891c8a08dc01e84730586031c2d085ab0e7238ec4258cb893df089c00481b7034e019423c8baf13de33b404b80c70e7a20ec3e18a031a7a037c67b8ba9047208dc6b74cf7836e037c06986b923a52ea623c81a700ca025c063873d10761dcc39c884b0f1a1b0436381b706fa088c1748cf70dce2ea46ac850f16b533de06f80d30d7237046ec825919e3097c1604ba9812e11e435b8ba9250e143c6f14ced801206dc0b28d1893df00240db816513de34625d7c479044e05940d380e101a601945d781971a3e33b48e08d212476031c2f59127086a1cf48738d2d07060e5441d8d2b0f86482a676c165034e038406f80d901a6019435c825d2426497c01981dd190e347404a8039046e031c16187390b4216ac4258d2d19731c8c95d4baf88f2089c00481b7034e019404b80c70e7a1cfc41d882b0f861fe44f78a031a9a35645d3c6e70a1e152a58ac6b71b823724373850f181d280e07080df01a6019435c8419086a00cc1c1839504ba37146c789f1245527be11389ee93e316ac90549ef81a6038400481b708f2069c0328097018e05c421a8383224e1cf441d87c31a7a35746aa83ff23bd267635686b70d721b9c1958b8506be2e34287850d0a0e17a42f08dab185a242617982eb0e4105c635c81711a9915162f58b80844f00240db92a282e3356419585eb0a1e2e02004c23d001205940d380df01a6019435c8ce519e2343404b82271baa05c4679825d006607b467682370a8a34441558909058603bc0748df519ed242607080d90b4216ac682840b07ed1516004816519ca08f468680d301c21ae406f817119e6097467881ed19da08dc6ea8227012e069c03286b70c5e16842a282c3055233f2161d181044905c6004823d1a1a3754678822702ca339404b81a701c2037c03286b7054605c4688862f0b420b0c11287770ff61d04063854581e2342a161c2390c6e33da0b8c00919e208f46868dd502ca339435b81711a0e143c2f58c110dce33f20b8c22702ca339404b80e101a601948938431086a341421b803100420e0c1ca85ab1a0200fc1fe83eb0f7e1f04425884d0f721c441dd8017095a041c65c8ce919f605c4097423d801206fc0dc8ce8844f037c06986b903ba079412e8cf2801319a432e8139058608f4004830f044e151230ec1a713f11516178861d12120424154813902ca069c032899d038215144f881df23cd245e2398477255515160b286b9038238146f5836f1656063458a4227858608f400482f1027219a432e830f0c3a2424154806501de089c2a2899d122e39524cec2f10c3a26744844917812e0aa435c89171b9e) (ReplayFast.packedGroup 6 0x391472684671aa206246e792c103563862960cb171c8a4b0470c51f788ce01941c491f6a5831adc31785a108ce03c404b8065054a031c39d873d109a20ec3aa877f0f86470c95185bd1c754a8e03291f787fe0faa0c4cb171c9a03c404b800900ca1ae4050877b04b209746d9825f004a07b40728d8905a208dc6f5829d0312480a6a8cb171c8a39346a88e188317062c00b4d51962e120c71d83ff01a2035c23380f1031a025c03281ab02e2373c15280c70e721cec425884d0fb21dfc2498437083a10e421f824b1c5a32cc5b3c25f23ed05c603286b90ef609746d981ed055205c46c44b1796ce0a6407180d50a1e2c5c8f38e131c2e10d41c18d38962f2d9c15c82b30532038c06a85070a1a143c0d6818d012e019458b8d51224e10c421a843707060e548ea8daf1bce38dc714823901de11d401f83fd02cb059406351d5835a025c03280f108d634e40638e210e7210048e7c84b0fb2124a8bcc3fd0e29354603286ad185a390c6f18dab01e211ac0f28239018e0b0c39c873b0e7a212c426883b0f1a1dfc3b982c1049a088c2ff857712112c5e5b382b701b6143c0d68b1696cf35440c680090d8a1adc36086c3239e18bc8bc80a3086210d4013839501ca118c07b856f0ba6479c5b383ff16db0ff47144b678d6e1ae45b6853d16cd45e66a89178a39f3544287847f1c25354600486c50d86354415291cf0146449c23f8431086a009c96051cf9aa20a94951850f035a063404b80650d6e4aec72180f108d6031c39c873b0e7a212c426883b0fb21dfc3e18773239e18bc2d092bf1c66474c6d582f103ca08a28e7ce4308d603c406b80dd239d354628781ad012e47546a880a308fe009c21a52a380de063400486c50d86354415292a30146449c23f8431086a4b060728383072a118c07b8d551a723572951c50f035a025c03286b71c8603c423580c70e7a20ec3e192a30c5e168495f85bd1c654afe23592bd80ca0ffc1f652a3812e143c72180f1035a019423580c70e7a20ec3e1873b109a1dfc39c884b0fb201bc06b91cf81a2120c71983ff239e4a8c12352ad80260fa28e7c06503ba00540f283eb239e36aa951c6c50d86097c95180b50176016422c52a39c8611ac36286b70d861ae422f8cab01522ddc29e84909aa3143c0d6809723aa4a2458bd22b162e35428eac6b91c86372423580a10ef6097411e81dd03da4752950c02701c94a2635c920b81420adc12e803308fe10d28eac0650d6e38cc7218dab1b02120c078846b055208dc31785a105852c5e23a850f012e002436286c3047a028c23f8431086a00cc1c1839508c62c5c07b8d3901ca469e15b8dcc847b019435c8dc91c8602843bd82b701e208f26a8c50f00121b1436186b91ab2028c23f8431086a00cc1c1839508c62c5c69c8dcd056e097269cc09701e20ffc8d34b178d720a6414f80e504ba03e46dd423d84ba0ffc6d581ed055236040b8c0c7046e00f40b2c73d2436021a004c16502e203c4698817101e2002407080df0d7208f40dc8b17241a34e487b91d51aa238647228e55065615126a8d1d51a7205c40788b17241a1adc35c920b17022e1494486e71aa14a2600480df01c205c40788b1721ee3942905c17101e247541958e16a3ab00240b880f123034a046e650f7a3a638da69ccb1702e203c49068e43047a143c0b880f10372393258bd181047b4a8c0b8c00902ca038406f8b1702e234b489391d3254105c658b816500124a048e081a701c2037c0328171047a06dc0dc89172416031c39d873f109a20ac3aa877f0f9a1fe469c91d31a72449c35686b725121d0c87b810903260cac1968c271c32384c2f58429084e304400a838f072214bc37091d504911d0e68887431c394a266e0922b1b9e2e9c6e84d399a0a371c70887438212186e1958192847b08f40b88b170d6e1ae469c87432512449c923832b170a2e0430d92aca51338fc6b3918d88da48323a1cd39047a037c0708009162e1d0c48b81bf02e2059494091c1034e0194063873b109a1d543bf87cd1ac6355489390f70212064c1958d4ca1ef33f468391c308511d0e11e8009162e05c49408d411ac6353435b86b9065635545c28b81224e1b9c94442f58e86031a0b8cb1702ca002494091c1034e038406f80d901a601940b881b70372479c48b91772416031c39d873f109a20ac3aa877f0f9a1e9c11e918d224e4ae495d832b0d5a148c8eb8e45185a143437390f705ea0d7a8ebc52306561ab435b86b90bd6143c28891c3171a092c126842518621b8c8eb52bb9a1a143c68352b99caa143c8b9518da50245dc1958e3f1c76143c3738e3306be10d4174918c922f245c15282a71c22474c70e4917a50237046e391d324cd05c60b8823d122e358a956d17308ce3942955c83b0e2505c60049281047a05c466bd26719ad05c60b8823d031a2c5c0b28009250247040d380cd01a60194063873b109a1d543bf87cd1a7235548938d63253a35648e185eb084a092c21b80a904be02ec646520b81c2037c905920f1c764ab46ea520ba3a638ec2358e3682e300249408b1722ee08f46af850f22e635548938170a3cf384470c912722f3143c7095177a456143c6e74d518bd6384a66bcdc1054e3872662c43524160e547064b1787c619743339179162e3532651c6e70a952c5e004823d02ca4a048e091e7034e)))) (q (q (ReplayFast.packedGroup 6 0x38ec0b88715047237aa4d1d127134638ea0b8d1271c76028c157817113470ffc726426d8a0e09b44cec0f11c9924b66d98e550cca197435c8e3b0b9a1d062d58b888b530abc909426d8a0e391470c81890a0e3954239809700ca06ac15680c70e7621343aa877f0f9a09b494091d71b9d09b60c485071caa11cc04b81ab00ca0ab4063873b109a1dfc6d9826d1b9e17ac19581e5049909b62838db30312395423980970356019415680c70a1214443a08deb047209b22d1c5ab07dd09b605082ad018e1cf441d877318621ab435c920304be096c0ee81ed0586088c6c485a90b460bac13687208e83028439d884d0e221ce4425872f0a0e025c03286b9055e484c12c825d1966097c0ee8039083738b420d818a8a0f0624283899d125a1d049618189241e025c0d6899d0a0e24b43a08e1d054e0194063873d10761f0c39c884b0fb2385c8938e11014601944d149f1818e1ce442587d90e7a20ec3e180a313470ffc249843707d20e0c2194741835a025c1958741056247423a0c74101e2394437380f11aba1adc35c8a0100f6268c0bf8e008e830a949078065018e1d043fd882d0e7e20ac3d3807113e21b9c1af82e91a72188a4f8d20f00ca031c39f882b0f4e1cf441d87c30e72212c3ec8071224e38fc7288b1706be0ba44f88d398b4208c24f8c065018e1cf441d87c3257d24b64ce8507031224b469c92c30312141c4ce892d1a72028c0718435072a0e0c14c920f035a025c03280c70e7a20ec3e181891c3a01948f38d9f13e2383269cc0a301c610d41ca8383086210dc14c865d224e19942e6920f035a025c03286b70d720cac69c80c701e2483472886e7171637d62d58dae9a730a6432e86650b9a06b435b86b90e7e20ac3d38d390dce0d7c5c591d5140208746d74d398e7a20ec3e1920f00ca37d471f492d925a34e4961c0f11c2d34e60c4920f012e06b44ce892d1c3a0a9c03280c70e7a20ec3e1873910961f6432e8507224e19942e686b70d72385c69c818d171638448bcc5ab1b3d34e68938b171c2124b60c4865d0a0e449c33285cd133a06b404b86b70d720cac15292c30dce2e2c49680f11a7124b637386c10d8618fc9078065018e1ce439f884b10561f643d3835f06b60d8437386b70d7224b405180090d8a1b0c8bc8431086a0394962c39501f2118a8bcc6e70d6e1ae432e91270cca17345c5920f01a245e42d592c51b5d45e635b86b922f2369a962c0090b560ffc24b855d1a7a49940ec52c3a58603c472852c39b6e0a9432e91270cca17349078065018e1ce439e873f109620ec41587d90f861e9c8938e3f241e4b0c58b8e50a5434a8421a4b1780ca0ffc58b52c38d6e1ae45c5835f22f308745004b17814614f41f48491070610dc219499d933a2c5c65cd2811b812c5e0c4899d1c3a141c051920f035a025c58b8cb901c60a64157843523ce367c6ec83950b5603bc11c91791c1932e658b8189133a387428390ed13de028c35c825d006610cc21b81ed04b2097c893920f035a025c03286c10d86031c39c884b0e5e32e269ccdaf0b5638da58bcdc1133b141c051899d01c60a6421a8383162e4a048bb8d391b992c5e4ce8b17055e06248e852c180ca36dc71f8ded1c6208e401f83fd010d2c5e0c48b171ba12676283818921da26749409177250237341ff920f012e06b40329267018e1cf441d87c30e72212c3ec92bd0b4201c4051822d0066497621990ef886e124a876c0ef01d203c46e68de7242632ba4cec18913de141c89380a3241e06b404b80650d821b0c35c80c70e72212c397899d162e096412e825f006607b42198437197318fc9098cb91c5b00e40554cb9995e32546538c9107fe16ac11b8714962f1b9c0c4865d0a0e449c33285cd0d6e1ae48bb8d8f0b5606345c5499d8146025c00486b91ba2096412e825f006607b42198d8d086e43bc01e80ab196d24260b481d08bd3031c3a087fb105a188a286ce490cca197435b86b90bd1141e0c4850f241e06b404b80651c8603c42838299018e1cfc41587a70a1a372470986c10d862424158863e9213143c4ce8e488bd317349028b8a8a1b1b0436182af0c7d141e2878e4301e2062472485070a1a483c0d680970012019458b8cb91b920a9c063873b0e7e2134415877f0f4e17a40388e131c921adc36086c30d720cac373892f01ca356407f863e8bd3384c6d581e5054e30b40d680970d5a0cac3738247049a0d7c2ff85e9121132e603286b901421dec12e8dab004a00cc0ee81ed055636040638237007a1ce4161884b0b4232e49024b178a1e390c07881891c92483c0d6809700ca037424383e3162e372415380c70e7e20ac3d391e70a1e392415381ad06561b9c1af82e924ba26760d682a713392c5e06e80d70312143c724920f035a025c00480650d721dec12e8dab005e07740f682ab1b02031c11b803d0e721cf4425883b0e461dcc041822302ae0ba40aa92bb05e2384a0c4cb170312028c893847f086210d471d843707060e54716803f07fa393404b806501e211a46a8829905660ae46f58db31c3208e40d581649aa311a407886b70c5e168424990ed2545062658b8e450a121444618818d012e01943568e4d01e2119c0c4829905660ae415b8deb1b6638646e7823903ca06ac063873b0e7a213441d877f0ee6480c126918304ca17b44844189962e) (q (ReplayFast.packedGroup 6 0x3c407480ef018205c403285a31c86379c65783890b52373419585eb03d221343e083e90d7201fc4fe41e98eaa1dfc3e681e8831705c440e841908fa106c0c58499241a1c9e35b846d197645ca24cc0a302e211f421a8395224e388435b80090ab6157421884371b4e1dbc31b8ddf241a08e401f80650802021c393883b0fba12623b7d127083245cc2368e368317106c0b886b7103a11f40c5847708d2394465d8163814611f421a8395070600c40138637054a025c00480651b5e379c71481e5047200fc1fe80870e46212c386876f002e460c083810905d23384685815502c6380220dc1710d6e002440e847d0ab615740518435072a0e0c2188437224e062c15281ab012e019406387390e7a212c41d87d90f86106c710920d1a7310042484b6d814610d41ca802708621b0c15880e501f243ea20dc06508362db41f4481d82e2207469c91df2319474e15c91d2a3bf05c440e8d3908ce43a62648e36903b062c15281ab02e2025c03280c70e7621343aa877f0f9a207487481e9231b132471950e9903a062c1528171140244148b791e321d2062471984db1a0d45be35b8cbaa20b132471f50e982e21adc0048a010ab615740c582a5012e06ac03280c70e7621343bf873910961f64195853923c60794126841d03124414680d1ff1a1530b603285a1058608e468041898356025c0c44a018902121471f481d83160a9404b81ab00ca031c39e883b0f861cec42687cd0efe1d5419581710a721ab440e81e9185a307450083e8983b0ffc7214a018efe025c00a838b049a148c2f090e883d30cac15281ab012e1ab435b86b90a2214248e185eb084a0934494824b171a10dc30281e103d2079c12f86e301521c8460e8c2100ae02f240ec1710d6e20745008e49090a32ea500c18b054a025c0d58065018e1cf441d87c30e7621343bf87552386477c15c916f07d120768c6818b054a025c0d58065018e1cf441d87730e7621343bf832b02e214e435686b70d724afc6d58de303ca08e4126824723ca17fc2bb85ef0b5a207442988610dd2280295fc18b054a025c0d58065018e1cf441d87c30e7621343bf875502e2002435b91c30836168c8f3c55b0ad235728efc18b054a025c0d58065018e1cf441d87c30e7621343bf875502e2470c20d8da2a31b463431b8e48a31b062c152809703560194063873d10761f0c39d884d0efe1d540b891c30836368c1598e509b47019435b85a307de16843178e508b471214728441b80ca106a0c5c1ab02e2025c0c584190b46324494491df231a45ca648c41924561dee2348dcc8b4711f40518435072a0e0c0138033224e019435c85a30ef64a2412e89ef055e031c39c873d109620ec39187c32582368c6488da69b4701941f483ef07fa16ac6d145a38d6e002423e855b0aba028c21a8395070610c421b8419245637142d183fd0f7e212c3ec84911b99062e0b8826d031613246b3418ba3ce0ab40d58171012e0194063873d10761f0c0c592811b92484c92ec4c91b8d484e94083890b4701946e6841b87fe0fa20c5d1e7055a06ac0b88b170316106c0b881ab012e168c8f1c4c91b4d168e1568065018e168c06d84c91923028439e883b0ee61ce4425878d0e460ab400480650d72377c11c8c9104be096c01781dd03da088c6be82e905e24adc682815702a9324615682c08b47028435c825904be132439c884b0f1a0ab46ef82390581106e156809703560194063873d10761dcc3e183e3083636ac9028de30472089400a83ee8837025c03280c70e7a20ec3e1838908360fa41ff8dae88370e2403280c70e7a20ec3e185a28317028404b8065018e05c435c82af24be16a412c825d04be07740c584c91c661cec42687110e72212c397809700ca35f4653803d0835062e04b8065018e1cec4268711192200f48f18dab0712062a8f1c0650b5608dc1614c918e762134388809700ca360464883890072062a58bc2ad012e06ac03280c70e7a20ec3e18dc91b1e478c6e384db162d478e03291e2a3cf05c413686690cba1ae46e88e4901421dec6db91e71ace107c26d830f1a220bc40c68b22a3cf3744050877b1b6e27bc0d5809700ca031c39e883b0f86479c71f84db031234428f3c38922de01941f451d78e7a20ec3b9873910961c8c6e880a10ef636dc4f7800900ca1ae46fc82af046e077c95b825d0446055c012802f05d20bc40aa8d1084db1adc242826d19770ae465d426d8c6e30c413684c9234d47561789194a34f34e471990ed88ce38da69cc46f08d2390a618c29f0552364a136c637090a06ac04b80650d6e031c39e883b0f861dcc1368c311b8e141c15b9174986312140d5809709b6268c6c78b17831233ca4d1c6b7056e16f4317450780ca1ae46d38dc71bbe028415b825d04720774112426d8d6e1214032823d07120fbc1f485a107fe469c317418982120bc48e241718312141c13681711c3226764ce809703560cac8e891271346395471d8477054e0194063873910961cf441d87c3162e01c439f882b0f4e1cec426877f0fb20ac47268c3125461684116823103ba0ba4126861506bd30c6051838324b92c5e72a8e3b08ee01946d985ab07d905c60c485071caa09b48938e3b08ee028c04b8dcf0ef636cc15585ab162e38640d58170962f141c6e780ef21da0abc6f5417181461dec6d989a3224e) (ReplayFast.packedGroup 6 0x45ca11ec141047a18dc4f784c916392dce05082af01c92c7631b809703560194063873d10761f0c38a8da70312133468249b9814610c238ac06507fe2dda11ec1ab0282025c0328481090a11f44f780c70e7a20ec3e1823d1b4e2dcc6d5423d812e06ac03280c70e7621343e6877f0e72212c397847d0902038c06b81710d7208f41ff8a011c662c7421384230bd6001c710423d812e06ac03280c70e7621343e6877f0eaa1ce44258723090a120423e8171047a38cc58e91b5084508f604b81ab00ca031c39e883b0f861cec426875502e208f41958549a55a064a11ec09703560194063873d10761f0c8eb8b170b56497c38a91f7046e36020a0c171012e019411e8d7d0c2e152470c8d9f1c2206b403991271c2618dc4f78e1d018e1ce439d873d1096213441d87230f9a1d2496683830026005496583f907ee168426882c319fa02040a0461788d6119c5d745499afa08f40b880090d6e1ae431b89ef12be01cc2a48db31b6e1b9c5c289610656363c69e82af01fe03922a4d127012e06ac03280c70e7621343e681710d6e1ae45e486170a920cac5c292c90356025c0b8873b109a1d5426887428a931cfc41587f90e7621343e681ab02e2025c2a491d68c2f0fe4039809703560194063873f10561fe439e883b0ee61cec426875502e21adc1c18013002a0fdc0c985a1065608a4161818923ae0d5c0408237194626e430b816f1a192f26893873b109a1f343aa873910961c8c0d58171012e019435b86b9254a2f241958b850326000c042815725824b2621492c8a58300246b192d91c112f2689380730e7621343e68171012e002435b91d725821b9c5e492d52456108c20284391b894a9639d884d0eaa1ce44258723035605c404b800900ca001c0098085010e064c0ab82370656185c95292d981fe4b0a4afc6b70d7238ec71f86e7170a257c1958dc725ab0abc96a52d780ca031c39c884b0e46021c00282c2a5ab1ae4050825925a70b4407252cf81fe074a6bec23d02e2025c03286ad0d6e035c07184651afa38646138e11035a449c2418e1313de387406387390e76212c426872f0eaa1dfc3e692cd000e004c00a838f0722064c9678dc1065a17ac6088249084e1b8430292d188761c82967c6b90b52096464f825f087e02aa966c4290846370421f85a9193d4b2e8938e1300ca1b143618383000e0e1c0438e0d046e35dc203859d00be49dc22f83daa5931b9c72245498d8a1adc36192c10dce1524246842317da48ac2d4845ea58339146e784230b5210fc6594d7d847a01940b892c108ca025c0d589ef018e4b1c6be873f10561fe496481ab08ca062465184d11a194b1e39d884d0efe1d540d5809722e6475c8e192c6a59306ac2328db3194636da963c73b109a1f3423280d101ae05c404b9173084610dc21c843f1c6232dc02c80b6a5870dbc0e84d7d82e21adc35c8e3b1b4e38fc3738b850656371c92f8d7d046e284a960c1ab08ca038c06b80970d7211fc2418e331b4e0aa406387390e76212c426872f0eaa1dfc3e68b1d0846001c8e18e219b8e16a412c8ca704be02aa58ec2a901a2035c04b8437087210fc7108ca70b5201646e38b1d017146d60d5809700ca001c8e180871b8e08dc92f8d7c847b025c032846907fe08f431b89ef258238640d691b4a58308f431b89ef07fe11a404b8065035646d6063873d10761f0c5bb511f9b1e16a464a4b7787c60fa41f683830712468c9028e48847b0ffc234809700ca08f470c8d9f035a18dc70e89ef0b56447a3e4cb77193d08f623483e3012e01940d5823d13de121c063873d10761f0c39d884d0eaa1ce442587d90e4606ac06880d707fe11a40b88097001201941f483ed0706001c0098433010a064c21b8157065612448eb855d0b56074c69e423d88fe06ac07180d707fe11a404b80650d722da406382a5055208f46c783890b5209641f48c9504be1f2421f91b51c592da6032873b0e7a213441d87550f860fa40c5c1ab02e2025c009838903260cac11e417183164b0c5b481710316496295fc00707d12da65b4818b1c2d2da60b886b700122da42ad855d0316479e1ff846900ca32e41f483830712468c7094df588ee0f8c0328df507060e248d19205183a0fb28d1c0a3086937d623b80651bea0fba65cc7bf10961f6424b4b69831605c42408e1103162da470b4b7387fe01947004b69831605c423e8e13031a32e40c58171090a38745b982a707fe119407180dd012e01941c485eb16d208b40ee824d23461e025b4c6b907fe174c5b45179818e1cf441d87c307fe38061c483e89973062c0b88b7308fa32e47098171090a197424086650b9a062c70e86b90bd645e45c44cb9831605c42428e1d16e60a9c23e8465012e01940c880c70e7a20ec3e18d9f0b5647dc7094b7382e2121436086c30c7e062c65c818b02e2121470e847d0902199432e85cd031a384c20d8b7316ef16a46e04b738316327a20dc6c50d86029421f845f0d6e1ae45b98b770c2a2dc20c5c1710012062c07380ef01d203c46f3876f065632bc04e841b197620749068e00a3bf0bc4714c5eb1645380629c86690cba1ae472191ff1a0236bc18782f10c6e2c8c2f58e509977120471b441b82e2062c07880090d6e106c8f3481d80e20ac4072441b82e211f420d476f995e16a46e644999ba216a465b441b8316))) (q (ReplayFast.packedGroup 6 0x31c39e883b0f861cec4268755048605c49428548830f05040c3818b18620a746cf418b830e08f41ff809700ca1adc063843d25120adc8ba818a887b025c03280c70e7a20ec3b9873b109a1d5439c884b0f1a1c8c0b88d8f1b8208e40438003000a064c111834b0589061e0a08dd91b764a240c3423d82821b04361863f090a256c23f8141012e019411e92b5018e1cf441d87c307fe01945b48e011c2508f623f843d25020ffc11e443d82821b04361863f090a256c21e4545865627ea21ec47f01c6035c1ff8141012e019435c8545087a09740f681871b3e37646bb829d047200f40b2418787fe050404b80651862061a2a2c47f01a2035c1ff8141012e019495a80c70e72212c3ec849316d210dc6cf8e131bb210fc21c82392406327c5b38e0c887b11fc11ec141012e01946dd8dc1053e061e5b480c6828300240a092810562061c232823d087a43dc90785451c3a11cc1c74545a41e05c48748426887b08f4232846f08ea0e3e35b8e4d1c862db42ad423d88ca1adc234846d08ce185c8b9855b23a62db47194187830e08f4196c1ab1c2d08f611e818702820ac49408171065a43dc70b85451b9a10ec728432d99760cb46e6838f1c2e109c21dc6b70d720cac3738b84871f3944196c4831c6d08f60c3814105624a040b880970012019435b823d0c6e335c063873b0e7a213441d87cd0f86385c196861b087a156c5b68ba5183a0e241c88da2865b025c03281412502061c31b8cd7065a031a11ec18702824a0404b8065047a0e3c66b80c71c2e1cec42687cd030e0e3c0a0928102e2025c5d7843d08fa168c1c88e42871f1214726423d830e0504940817100ca08f466b8e17012e01940638187065b05c435b86b914ca0cac5c286e71ca108f604b86ad0d6e1ae423f8e431c2e30bc6e68389054a0cac0638b81170a1cec2f285ed0dca21343aa87cd047a064a0c3c141056201c40b880090d720e3c19681ab1a9a03fc0728187123d0cb61c7814108760cb48b7854524b238622a2d28102e2002435b86b9084e156c8828b6d24ba0cac5c085eb2319109e35c8e3b1b9e3954893832b0a8a3912196c09700ca0e3c0a082b10876245c063873b109a1f3494081710d5a1adc35c8637084e309c6e08e1d1c22449c1968e1288770e3c0a0928102e2025c00480650d6e0ffc21d863719ae031c39d884d0f9a186c6e08e1d1c320e442ad8b6d1c25186e39e883b0f861cec42687cd0eaa05049408171012e002403286b7087a156c5b683e9174a004c30d443d82e2025c72a8dcf133a0e44722443b871e0504158928100e205c404b80650c6e335c063873b109a1f342138dc11c3a0e4470980a31989109e1c7814105624a040388171030a002435b86b9084e03fc072891f12c21b9c664442782824a040b886b70d72358c3738b85065635021c8c38908510e3e3e7838f0356256c2408e10871f1f3c0a0928112b2335c0b8809700ca1ab435b86b9018e1cec42687cd12be309c6e08e111c3a449c2408e131c320cb62f592cd17023044213838f07220cb4370843b087a1c824afc1412502256466b809700ca031c39f882b0ff21f3c0b886b70d724b1c651895f06562e045c285eb0c2a2dfc2e28e3b08fa38ca4afcdcf0902371a3e7c959028205c404b806507fe2c5c0d581a912b6387467e847d1c260e2496687cf10761f0c4af4b1782824a044ac8cd702e2025c03280c7162e1cec42687cd1792386470e847d1c260e249664bc982824a044ac8cd7012e0194063873f10561e9c39e883b0f861cec426877f0eaa2c5c06882b100e205c45d7832b0326004c00892a3048e168412f92a8975f4a046e7847d174b1cf441d87c32502484c6e44b1787fe25640a0809700ca031c39e883b0f862c5c943895f92be37c258bc09700ca031c39d884d0eaa1ce4425872307c614e424383ff01a2035c0a082b100e205c435b86b914ca0cac5c2925116ca064c3738e310206000c0838395010a338c219815700ba0f240974a658e7e20ac3fc81711946475a4afc2b100e20c0411885a107d925660a0928102e2025c03286ad0d6e1ae4242847f0906256c4ac8e111856371c71d8e3306560a945c08b85018e17942f686e50e7621343aa877f0f9a064c8e1823d847a108a4adc1ab035a38624acc09700ca256c063895912be0a946f8495f82824a044ac8dbe92b7256423f83ff16d237c24acc483090a050415880710cba199c31382310602137a0c5c73d10761f0c39d884d0eaa47dc951818b1c251c5670e8d9f0cca197435c83e30b5617344ac895b181a2dfc07282af1b820b241228a648283050470b814102e2002438a895f0c6e43a423b8e5092bf119431b920f1caa11dc2398dd512bd1c560d58141012e019438a8b170c6e27bc063873d10761f0c7288df523c61c540a08b170356025c032863713de031c39e883b0f8639446fa85390312340258bc1710cca197435b86b901ae038c240848508fa168c65d8daf1c8617342d58c0d16fe303c2f5834f162e2e9458ec2cf04b11c560d5809700ca050431b89ef018e1cfc41587f91ca239340d58171194508f62978111021e1c820a0cb1d047a367c0a080090d6e2ebc2ad86370aba49641ff8cb90e292ebe0b880970902121423e8e111c3a384c2d5838923ee4b343e08b77909a1f3211ec23d163b11a423684670c6e) (q (ReplayFast.packedGroup 6 0x99631b8077065a16340b882652502499c06e9281087a085c35c80d70012066c017810308ca49b417485071a16373404c91c4887b01dc698426580ee0cb42c6817101c6035c31b80090d7227bc21e8d31042e066c0178103022a0974906850704c9163607180d700ee065c00486b90b4611f46988e43033617ac017825d1b9910f632e83e3065a01dc333858c865b119407180dd01ae18dc03b800900ca1ae4078843d065a05c4393928124ce1b9410b819b005e040c08a822d0e921064893922b1a0a336404c8159018e49b439e82e91add1d262e284868e4f01dc21e832d02e218dc4f78726865b038c06b8077032e2804264847d065a17ac719472781e2119407180d70012019435c86e5042e066c0178103022a09741328419224e48ac6d38d0519b202641788159239109962328077032e01941328099018e1cf441d87490e4e17ac6d58d070ede336a393c0651a22338c3b78db684cb119407180d700ca01d41328d8f19e6026c17880c723964892372c0f108ca038c06b8077032e019435c8d2d1a6a449c91d8d2f24be16a412c809b1a3a321c12f80c7007a10fc8fc80aa887b038c06e80d70c6e01dc0cb80090d721b9410b819b005e045412e9267087a08b42d0872708fa1dec1ff80f108ca038c06b8065021e09946838cdb013200ec0ac917a8e4f18dc39386e4887b1ae407180d70012066c017825d022a040c10b8077032e19a432e830f0e4e11f421e877b835e3444683871b8bd633ca21ed26701e2119403b819700ca1c6c3878099018e1cf441d8749087a01942d58d1119c61dbe17892228e370f8c32e86650b9a03c423280e301ae019435b810f1c9236ac1328d0719b6079404c871a8e4f085c93c471b85e205648e38b528e1f37442d58d8e8dcb03c42328077032e019469a82ad0dca4a048e0923b08fa05c44f846e580ee34d415683ff01e211940cb8d1f0b561b9491d847d0dc11b9603b806524be16a468e8c87046e1c3a370c0771a6a347c2d583e30cba19942e682ad01e2119403286b702e234cc37389750c37031c39e883b0f864af22c6cd31042e137a2a4c2a91b1d15168e991871a59141e03b800901e2461c698438fa3521c8a11ec07700121ae46948dc1013e08f2196c07700121ae4696823d1b8d099603b80090d7234bc6e4823da3ba066a0b8c1af0366343410b8d3282c7031c8e78738821f019404d871b23ed01ee6cf8e1d0cca19742e68e110b56303203bc00902e201dc07780e901e201ec332865d0d6e1ae46f38e171ca21dbc195843b17022e1472685eb0c2a390c5bf912708fa0e3c2e6407b80ee03c407480ef01ce05c400486b91bce385c657876f05660cac04e891d01ca121424189fb00ee03c46ae81710d7201ec932899e80ef099411e810f08ca01dc0b886690cba1ae470b916f065636bc0b18e37224e390c2388d0123fe0bc41878b1a82c7043c232916f00ee11bc23a8e4302c63932136cb5b165508f6132810f028237043bd922b083211c41368dce8283119494489a3234d043e1328077065a025c032823d0282043c9408227018e1cec426877f0eaa460470b807702e2025c35c832b123e064c0088107048e097c131826119c232bc6c2916f00b6034405a443da42a36da087c10f04cb05048e8411180ca031c39e883b0ee61ce4425878d04724922087c10f047a01dc0b886b91b5e044470b410f847a01dc35c8daf1b9a385c15480a1056e097412c81ab03ba097c087423d80ee05046f34077828205c4334865d0d7201dc232846908da119c30b91730e4e476c132912709b6384c6d5823d04d90996236846908ce45cc0b886b91b4e3844719823925121514648423d861e341c0c3c32b05e22c6a088c2390a8901de0a086c10d8601dc31f410f812e0194063873d10761dcc0b8823922fe088c1748b5a80ef061c0a08171012e019435686b70d7208f403b928122de089c242847f0906256c6158e331c7638446e380c706561cec5c08b85109a17942f686e50eaa1dfc3e691c30326108c088810f25a101de0c38077035606a44ad8e1109b633f203bc187047a15240a0809700ca1adc03b8e111b3e268c11c829d1b820794616862f01aa033c901825f04c6466203bc187047a184c0a08171012e019435686b70d720a7c06387390e76212c42687230eaa1dfc21e832b17022e1403b819308020044088810f048e0994130850716fe15dc34385af102a205c42f8853101220d42c6865316fa30842ce8c288a0f16f46168da6887b050404b8065030e08f414f80c70e7a20ec3b985490a0e371c21e80730b7a0fe420083f707263712283c6b7056e268c31785a10a0d15260b8809700ca1ae406b80e3090a120c4ad8da71c220aa411c80c70e721cf4425883b0f1a1dcc90182c504be2d6c12c82e92306371a11ec613028205c404b80650d5a1adc35c8dd91bbe30940d591270906268c6f191d31b764a146c98c3103ca2e045c28c2d018e17b45bf873b0d0e21342d78755102e064c4298111021e48420c3c1410d821b0c0c3863e83171b9c2d58c0e830f08f48b780090d6e061c0d5895b0ab615748f3418787fe050404b8065030e4ad406387390e761cf4425884d10761c8c3aa87c3031601dc1958d9f04724afc043407782e2025c03286b916ca064c0018087010a176c03b8b828317025c0328141256a) (ReplayFast.packedGroup 6 0x4aac399442780120644637419b804a007c90e41918012314c6398c4f186a0aa4021843f01da029e94980aa80f7199432e86b9014e18dc2a281ab0352256c7098d9f1b82387467e84db0bd61734708807b0b5606445c440a7a38200240cd86370a8a121c2c680a718c637c46a6811181fa0dbc0bd81d0814f19a432e830f02221adc35c832b014e36ac6838e4900d2079408482f1164e2c8c30a826593f208a2053c32b0cd2197418781110d72143407e80a7084e2e0413285eb05e236da213c32b0a1a03f405384c9083d108620f842704da10ec1b78e08883f143c95d82f11b65029e19586b9120a241c58d8b23083e09942f58421021236dc0f28189028e1d2c41587170f06005c1238037014e097c05a8cb68b1b121c31b85450cba199435c85cd0b1a17b4709458d8cba18dc33285cd090e1514334819b061e1ae4195858d1b56341c724920505e22c822c6c4870c6e151419586690cba066c187922f0a1a163407e806d0d6e156c27684e901251636195850d0d721ab4387858d16351c3e32e86650b9a1ae43728db70bd62cc46cd836f16c11b9635c82f11a0a344413287408d5b0cac35c86e517022c6c2f586ad1b6d1b96195850d0b1a1b8e69e86ad85e233a22c6c0d101ba1b1436186b91646107458c845f08b20134878450d80121ae46298c4123be31ea243c6370a8a19a432e819b061e04446e08dc91b1e33cc6e882f108e60ca40c4800918ae03f403686c50d8637340768c97009a121c22c8409011d121e026809d01fa02da21ec6b71b9e45dc196c6e716910ca66e88c230cca197435686b70d72371c2e6870f16422d145a98b510652144428486e30bce177c39041878cd2197418780090d72314c6208c6321d6061a0cdc19b0c6e151421e832d033618dc2a284870a1a35342a2858d1ab20cac26d86b90bd62e04370c50f1abd163626d83e32572141e2838e548a1b10f4286832da212059c03786690cba0cb2286c65d0cca173421e80fd0d7214347098d9f1c22387438a85ab0bd61632286c32b0dc2392428686e7099a3912370c4cd0a930cac35b86b90a9217ac5c686e71259152672a850f0a0d151694a815e890f18dc0cd854509a210f4243854d220515166ac865d0c6e19940cd854509b6173435c85490bdb367c7088e1d0b5617ac2d1c07b0b1b06345c445498656197433285cd0d72358c2f58b891a7a16ac6aa45459ab2357c2878d4d0a0f10ec6b1443d8012199432e86b918a6318c6378c7b065617ac5c090eb09b617343a08c6a865b0dbc1838155003a48e211ec0091895066e03781112382002462b8dc91b1e01a431b8dd108e635040b3823d0336031a11ecdc91ba211cc6c780690e7a1cfc41d882b0f861fe411e832d1b9d08f66e48dd108e608f4690419b8336373221acdd10cca19746e385cd0e1e2c52196c4db1b8e0e2438783ee847b2e9c6e0419b81da325c026922c8223044415282a31b3d04462a48dc080ef143c702400980ee00242c68d28801308f4088800923a2065e23f916e8013044403b800902e211f4266843c801308f46188111224e028c20c807700121ae419691db1a5a369c0778217033608e408a8196865b08f408891270146002432e86b90cce0cb410b819b006210d423e84de865b30c4196841900ee019469a8d231a3e439c23b80ef0472141c8d183951a560ff496b8719001a0892283c07708fa1b84698432da24e01dc004806508fe4a248d18031072a45946958d231a5a347c8e0803f07fa03bc11c80870e46212c39c80c708d234c2132c71b1a21044611e91d100ee0024132832d0a8a0cb4132823d0012461c0884505938e27141a789d2832f34142838cd8822330c403b8d2f1a5a347c26480771a5a268c69081e5032e17942f6809b1a4608e40778c1f00ca1ab435b86b902e234cc50182c3018e044439e883b0ee6480c8c182450d160bac5c2850b0a0a1c82196c009230e0cb2283c2f102b2465221ec07700121adc0d7817119d210c62b4855a865b099403b8d2f22de08f403b8d2300121adc196855b0ad23462196c0771a3e08e419682b71a420794237809b053e03bc0cb80650d6e1ae40b880c70e721cf4425883b0f1a1f643b982c1058a088c698824506aa0ffc249841d17090cb61c48077032e1adc31785d31a620ffc6a8841d1409089e95a82271b75099611e848504ca085c32e86670906137a132c077090a05c4283848308ca01946918d2f1a6234b414f809b22f108f603b81970012019435c863704ca34a49298e1d013e066c91f8031022a334c0ac823d01320a9c2f58e13224e10d4708846508fa141c70b8e1907fe06c48bd423d84ca08f41578dc084cb18dc00486c50d86099421e9281230e0cb40518431086a4b1440e443d84ca01dc00486b9087a168c0519127086a34b4018819a8b4710f431b82650012461c03b80091a5a0cb403992d4887b18dc4f7826500ee002403286b9087a10640518431086a10dc019803107060e548b28d2b1a6a347c873803f07fa11dc1f787bf0f821f1c425884d0ff61ee43888777077a0eec91e8077032e17ec2ba8c1f00ca1ab48e08d2103ca47949148017046e0bcc17584a1232110f6004863713de461c21e458d8012461a21ec3e31ace01dc0328d351a3e34bc19685ab0712497c1f78d1d0f8e077c11b87fb0eee0892196c077253d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c1be86690cba061c187826d0a1e107c6c482350445061e6af850f08361262088c1ab0d6e044406f80e10c5e16840c38dab1b9235640db82651a0d061e35b811101c2037c31780cd01b206440db81b9086a1ab42f681868d5b033406c80090bda315a21ac07b0d5a10d40c346ad8d8e1b0c14986690cba0c3c0048c571b76363c6e78cf30a1e0bc424c8a3b0a0e35aa0c8c6b70222038406f862f019a03640c885ed04790646334865d0222036406680e10d6e037c31786ad037e0642356c07b047a05842f6c04d0813174c047411180f630c40d58097001204446378dab1b9201a40f2832b1ab2102402691011bf910266e48de3001231bc36386c50d861ae41498cab04c603ac123877f109a1cec0638e4308be11a45208e330912111c51f84091c4916a602691008b470a3c05c458d8e7e031a20dc16d2459058636386c3052635041958d430dc21ae452182631919044603d811102c2363c195841b0b1a01348808d9a8b1b364c6c78daf0d8e1b1436186b90526117c64a843f04c6290220dcd3d02c301ec08886b702c2106c218c4850861152620e8a40883701a461881ab086a152419581e50b1a3934233841a8b1b10d4026850f2202126220dc0fb012e37ac079841b018d1526026806d1b9e14362878499087b05ec91644358d8e1b1436186b90526117c21a832b0a1a10f46f38e4d04c6143c521450d8d8e1b0c14986b9193632cc2878a431ad61264283c0512201126636386690cba1b04183837904d910f635c843f14822dbc131850f1bd510d636386c3052619a432e86b70d7236ec64b8dcf1b9a143c21f8a5716de2fb46b5835700a244041838b3882c301ec0888c3102c203d403481ab012e350419581e5065a106e39d884d0efe091c12f91b8865b357423380c701e6350a0b0c07b0d8a19a432e86c308be05842668191861e06420b0c6c70d860a4c35c8d410656357c2878b6f148602a46464111986206ac04b800918a631cc62b8c5b00d203cc233832b03ca031c39d884d0efe091c12f826304c230d4627809d00ae08f407b80b480f71ae403d80d301be069c0888d291a5e347c04d8069055205842a28d3524be16a412c84731a3a321c12f8043065a029c0768d30865b10fc6984161857633da088c07b02222ea4334865d061e4a740048c63038237c40bd836f06310446088807b01be034c00486690cba1ae431b832d18de36ac0b0830f1a0e0bc420d84351b91106e72486b70d720cac59386e71c8a06e46ac4161865a058403d432d822201ec06f80d30d720cb40dc841b04ba121c11e441b80f60cb4334865d09320c3c31b841b022110862f591aa8837106c0dc80cd01b206440268426865b19a432e8499061e18dc08883e300f6037c06986b90382108412e848700121adc6298c4118f643ac63b82f10659108621e832b0842141a21ecdd11b1e33cc178843c8a0f1ae45918b1b0bd64ae224cc07b037e06dc31b811101be034c35c823d065210d6243825c865335046af850f0876141a132c2f102120aa403481e504c9064636286c308be350419586e303171ae45918b1b083a2c62088c09700f647a431b8d670222384c6cf8e1d1c22492c1c485ab175233f4084818b0bd637043e4925f1aee010c0c8418b8cba367c31b8e1d1c2216ac33285cd0d72168a088c65d00f618dc33285cd01be034c33486b70d7204446d58e49240a05841878d0705e22c845a9832b069e372458e8b2e82c306dc6ac411180f618dc32e86650b9a19a4088830f02c206e40c585a91ac60ca469e82f10dca0cac67943298d720ca41958e288837002462b832b0a19062e32e86650b9a358c69e86c30d8a117c20d86ad09310586917811180f618dc06f80d30d8e19a432e86c10d7206dc0df818b0a92044412e819b060e0dec370826c822310d46e7407b80121ae403d80a1055e09740888c43090e01ec08886371a6a347c6978d290b521b1433486650cba1b0c2e68d2d0b5605841878ce505e2117c24c41618222002462186b900f60284157825d0336349a088c6b900f60284157825d00120444631848700f6090c08887c924be35dc0218d9f00d218dc9238e1d1c26025c35c80a1055e09740ee8e11071216ac0b08cfd0212064600b8711109a1f048f041618cba0024631807b0d720284157825d005e00942d4866902c1044604b86370d7201ec05082af04b2097c2d4925f035604440c8448781fa009400f8427881e023a0c8c009032231ba088c07b01421ae4157825d004a044400f80fd01ca0fc40474191801231ec2398c5300d206420cdc0fd033504460d580970c6e27bc03d85a90cd219746b3858d061e04446d58d071c8632ac076818882231b0c36285a908be028492f82af0d72096412f825d012e06ac213865d0cca17348f481dd0486121c2f6841b1b36044469e441b8d861b1422f86b705e2342c6428d05087e106c2d5835717f517b62d482430d6e1264356911f0bda36ba24cc49916891ab635b85ab1c6e329c2f6c43f167e18545a1449996a2107459e4487812e344472884991bf238fc0848486884f359c8f484268b1b197431b8d6723d21ae403d80a1055e0974017802504b2097c2d4925f0cd2109c0b0c0fd03360c1c0aa816102ce487a0c5c65d0cca173400486b718a631ec63590eb031631da243c389008610fc07680ab002e) (ReplayFast.packedGroup 6 0x3bc9034329868e0a3a136c06f036e059c0aa424b8c220a3a123cf47033a3e02113c61108b1085e0d5806905e2292a0f4c59d07b5062e0dc856903a505ee8e687a482c312f409b41418ff61ea2060c6cd0db60de2045c37f0d9e0dda03dc7ab0fa501de0458dfd011637c403b80c10116031c0a081850cd2197410b830924b61b043638379013e1ae403d819924c201b4017822b019e46ca0a0c07724c201b436286c302820334047841308b1022e03b9243011505068c38076811701dc11e818124c201b404580cd230d044635c923c818301dc92180c0818f002462f407b80f609b2060c077047a01b407e9261236501ee20e8cfb00f60bc46cd407b83162ca203bc07725020304697854500f634b4035846f018e34646918d291a4e002462180fb2502348415291c100e205ec283808b1a3a007401b804d00a609842078c871a5633940758443035e029a063c0c100ee4a0431b85448183031c6f880c700ee03040048c6301f601c40bd808b009e01348b38cd2818f091c060807700e219a432e824b018e04448848309028205847044141857201c4334865d061216fc118411181f605ec04981d509fa0c8a063c0c1049603ec12380772502031c11381ab238201c436386c106c20de40bd85070126022c00f801d009e0134194840f08360ba495887a90f4e1e8c3fd882b109a1d6c3e887830222336c0ce8caa822306ac8e18141022210a43a1411183d237b46c681e10221106e038831f0baa08ba207c071036e0c040aa4329849601dc03880c101f61b0406386c706f205ec045801f05720ca2125c2470656031c060824b23a110260f58408849701dc204801f2502092c07b809d0d8e1b0c20481eb051e02d2204c2b9065b01c4194c5bf0459092e0048c5b18de1b1c36286c30d720a4c61a8263148e290c22f8548848f030403b928100e236fc0048c5701f605ec194808a82c3106c6fe40c780ee01c406086372502335c0b080c70d8e103c3618247052a013407f843b0115091e07f82b100e219a432e82d508120dbc00f926d045a0c240b385d30125031e19581ab2502470400486b918de31ec23982470bd62e040f484c9109a31ac39d88270712031c0048c7301da30d435c8c7b0bd624a423980ff056201c419682d504be092c30f87850b421fec11687d1003e4a5c212440f8a0e103a204c36f01fe0ac403886690cba48e41848409046110ee0be80c0886306dc072440f80e219a432e805122e248e4184432d80120dbc62f416180ee0304940800918ae0584194c04f009a331c0ce8c9682c300249408c5701fe01c4045817b1b7d03066a680c11ab1050623384731ca1030606091d100ee01ec15c80c10d8e08f40d59281044e470403886c50d8645bc06b80d1090a05846a08141009a0cb439d873d109a20ec3aa877f0f86470c194808f045a10540f584590b450ca603d814100e2168419483f9011d0ca621883eb1aa903066a68d590c6e01dc11e8329197e0cac06080fd2502335c15880710d72358c2f58b8103d22134413861f0b4208b400f91b2865301dc94091c1065218dc11e80fd0356335c038843b065610f40638481084e103c2e2802107ed031e35c8d67018e01ac49385eb1c7d10f619580fd056201c439d873f109a20ac3bf87a7087a0b5412f824b137e07740f0822d081201442f58d8c887b0cac07e81ab056201c41b082cf25624aa41748409003e49b221dd28119ae0ac40388dd11b9a11cc21d8dc7090e1714116443b81fa01ac1c480c70e7a20ec3e183e9250201c41fc83fb011e014c6e2443188de43b2194cd4d1ab201dc31b928106510646904824c828301ac6aa407b8906474a03bc077087601ec0a085451a4e00240c38c4282831adc218407b887601dc697809b00f634a468f8c310282349c691800918861b1c35b86c30d72141c0c38d1d1a420a3c11a82610a09050669481711a4601a46998a030012310c03686c70d820d841bc85071a3a08d40c88141190d10ee03b8d18886b0284872407780f61b0436180771c2610d431f86b7087610c60dc84308877367c70c850f1be237640048c630a0e35dc11a81871bb235dc36386c31b820a3c13089ca886b01dc6a64421856e18ba20fc06d00a2023a0c5c6b703160d3c5a1441b8d720cac21042658a221424390418781f601b405086b902f6141c0c3808a848f002462b90eb087631da0c8c26b01d645fa0c3c01f009a49c412d4141809a10f203bc6c100f601dc91841118656025c3bf81e9048e098c65b407780f6002436386c30d72044405082b704b2097400f802503da0a5c0c3814100ee31bc21e8dfc82831b0c363807b0222028415b86b904b209740f68297030e03dc0ee802518621adc070862f0b4206442f681b70012314c9108c4100d2089408482f10c3901de36186c700f6044405082b70d72096412e81ed052e061c07b8025003e30c40d5809702820394242848323d2099420d843d00ee126220dc6b9056e028412e81ed04b2097c0048c53237e488490142658012316c2868dea830f356403d811101420adc35c825d004a007c35b8187019a0384317840904790646012801f0012102462d41878d861b1c05082b70d72096412e81ed052e0774012801f030e121407280f50479061e6a1823d01ea039424191e91a7a025c0d58c31065a1cf441d87730d82)) (q (ReplayFast.packedGroup 6 0x307629886dc826f04548b14131826e00740984c118ebe2002607c39b07ed068e3b381a2981b1ef440f4bed8c0e1b721f0c60b0db90f5e1eb802107c12f2638186dc975f1ea43a14ba98a7a14742b04b1d8bf62c725d3c7e31016162432684b0974b0d3c1994b8d879e13025c4c14f170b1a7426f4b838d3a0c225c0c73f16ff1e942fa4b7d879e167a5b7c69d029e0c225b6c7650e852da689886a096cf14f428b4b658f52211c3504b618fca12ca5adc7090db92d4640088030fc6495c25986470d412d262bf857d00692d1616492d296870d1436e4b1b8a3e2c6a59fc62d01c926964d28364967b1a5437a4b398f4a1cfa598c79b0eb92cae0f68256963b026c04c8b1c9653495c40f4b278a52025c04a81a096471fc4590d2570d412c762ba85f49637127428c4b198d2a1be258bc0690f8e47b48c791f3001a089258ac09d01ee0392532c01d0419292e36c86db08b1194e2d887a30ca5291e02c80b686bf0cac1af4a439372468c1ca90fa9483016c1094a3f87d60e3c0434a3b8cf6084a022c0eb088601140554a0581d6110c02280a6940700fc1fe83eb071e0212500c04d016d09b608d826c93f7008c0ca49f98376046c8b149f18d2a1bca4e9c0fd00a643ca4e5c1af05e204fa4e3c1b522c526fe0768045088e02aa4d1c417011d213607f884c8c6718cc36e499f807a021a4cec1591f0125d607f914f00aa0a1c05b81370a6a19f41ba495f81fe07424adc0df03a1256614286dc873b0e7c1ce8670925b4a641f4419181320a941958190924f14cc22c491fa326089210bc2f1042e465c111437586ea0db436e491d8c561bc248bc49d0a2524260db81d0920b1034046485f880e0fda42dc3690db9216634a86ff10af153c37a48558e5a1dbc24b484d836e2132429c1bf02a9214631e86dc909b0dbc484484b850a02d2415c04f1055210e15982d4886301bc218483b8e021bca41cc5350db920de3558502906b0e141f448338b2e19c2209c413012120c60198212905f07c4109428b85160a2436e482d8f760bd43919299010e001c1f4482b82ea46ba186c1a902120c32413c0250419209690d80869043120c1c983f690370e141f5429182260552146c2910db20a3240cc393080e0f7240ac05701ee0a2405a480f8b3a0f72406c39307b90e6635f87b506c90e5e1cc83970ce1201e37f86950a9e1bc23bac775222a051a402c69d061d1ff634e8306861b47340a34305860a198c18647fba3d60faa3fcc109028d1e0e3c192a706b1029e04a80a6858701a416146ed8d5e1bb22e0c0730b81043e237810e8e3301ac38c47f5813226fa3f4c0f11a710e4604d839083130aa40c447df8d5e48023ebc6af21b11f5602d9120884f01cc21347d388d24a8a3e7c0951c591f3635a91ba8f971abc8b647c98d5e454a043c065010d020e0328082810b0194042408980ca02222fbc6b10bed17d635885f48be31ac42f845ef8d6217ba28bc6b30a2d144e35985128b1f19d42c745918cea1642111c069044502ae04a80aa849302641244193812e064a1f5c06b07d5109604d842487d301ac1f443ef80d60fba1f6c06b07d908a60348228844b01a4112414780ce051a0a1c067028505160338144827f019c09f44238136108a25bc677096d12d633b84b4896719dc259424d81320932374c6af0dd10cbe35a832e8a331acc28c45158d6614523e1c6b321b50cd635a833486671ad419943318d6a0cc2258c67709611bae35786ea8b2719d42c945898cea16222c5c6750b15103e0b4840e8f7f210c41b479790861e5a3dec84310191d0642987408ebf214c3af40179076005a3b6c83b0ed91eee4258cec8e1b212c38647b7909620923dac7b70f691e863db87a08f171edc3c547678f6e1d9a3a9c7b70ea51ee640388048f57201c3fa47a9900e1fa23d3c8070fad1d9640387648f4b20c441047a3906220623ccc8310fa91e3641887ca8f0b20c4407471390be1c4a3bfc85f10351dee42f88148eef1eac41747738f561ff23b7c7ab0fbd1dae3d587bc8eab1fec4164711909a1c423a5c84d0f751d26426876a8d7f216c35f474390b21afa3a0c8510d7d1cfe42b86be8e7b215435f46539072194a389c8330ca5005e38980168e231c4400b470d8e1a005a39dc32b03560a941ac473981ea01348d7472780e249b238dc6b70f311c5e05091388e2b028489b40bd813a02f205cc09d017108ae038822a885f028c2174433814610ca119c071046508be038822e845b01c4116423180e208c212ec0a104b90956050825484af028412b42598142096212dc0a104b51be635b86f88def1adc37b46f38d6e1bca19dc6b906751bc635b86f08deb1adc37a43f780e60fda0aac06f02a90236036808c812701b404940b7813a02da05ac09d016902ee04e80ba8b3f19ec2cf44c18cfa1302047c06d011d0d0635c8340867b1ae419e43398d720ce2387c09f21a9065604f81948333027c0cc46e5883201da088c0a10221185e234861682e306ac0b846e380124862370c05121e91ab602990fe8c3b01c486645ed801231ea2eac00918ed168e0048c728a9300246374545801231aa286c00918cd14260048c5a8a0f002462b45058012314a27ec009189d12660048c40890f002461e443d801230d221dc009188510a60048c6288371bfc36e437f80de06dc0b4815486ef) (q (ReplayFast.packedGroup 6 0x8a26a0c1af028d34f607a808e9a7309243c387770c3d09c6138861e9a670f5402d859e9a6326943544d2b839e15ba694c47f074610ba68ec73f1a331e942f74d158f4a1fca686c3431845341e4c9812b15c133f609588dc99f701c4116802b01c933b641f880b0b111fb628a87ed0341339635c83430db91a4e31286930de13386251869d0ce1241e300890699931c2c88c4cc5809e0242492c3b5124715d42c4491f8d2e33ca483c3b30b1112be32684af0b2111262b986010b1211243d388108a27147429e8512917b0d541b248b79d8e41fc1fe90808e3f247c04342698ce614a435141a3834609a445b89070e3e035400d802b0456226c45e821d124a173c491821104063f6448382f120d922f645b80a3013a006c050802b20ee3d4c841826304ce41e482b863b0422167422e908520fe10e448d4269917a13ac45e82690346230c454894d015233141228976998b02740508f56917b09a445e88fc8e371a4c38d4cab84d63d5a4aec2030b2522f60d180d3019213cc0e98cab031a034c0648029003622f427284f303a604bc4ae494b843a194a485c90b1e5e10e4794490b887e110c7f748b598b61582134c1a3116a09a4485491581520682454c5331151242e485818d0142027c8098245122909a638f81a3116a238c33980d5013a0284015809f0a46063416c86b520263cdc7e582690d7e1e8419882f10456403a488c1cd070123b63d484b091a7181468648c18e8220ae41f86a88347068c41548a98c12349a451c685113319cc35148958bfa2302415c37311691f5e29785231285179e04e801b014200ac109829486e70d1c04e80a1059e33920d1c1a311a509c63aa925483471c7c04e80a1013e0dcc0d182710bce1f5c6708cc50a6a22a4451818d01523cca3ebc01b06de440468a818d1151179e015825f003608343eb80d5005608ac12f80c90036028482a882b20b608e42f38eba905703546468d1c8faf0354015822b04be02843eb882b1d8a08ec83a8c8d204520ae06a80a1046e34ac6468ea48faf032400d9101105633822f3c5d9011d09c60d183730e3e0354015822b04be006c108889904e2179c488427184be00ac00d821101aa08ac13887d68bcf22540508d0684e3180c05080a30dae1b3404f8203201241848318cc90bce162c409878b04e2233615d863e9133068c38f825f0056006c1088895003618dc68e91011a511f5e0508899112a341a3d6c67306ae1f5a0d1c3730e3e1aac47e80d5005608ac12f8245119a323428d86b50ce6245466487ad024e331429a894b0c0a02a40d186be8f5b027c67687ac919b097c04e801b005633ec19588cd041a23b267dc25f003600ac67d43738e3e34641b98cfc9a2b0354015822b0142027c7e4900d2022405474c82f11a2934ae11b82351da134a606a802b0456028482a905b1a0e3aec68ac2391131233613382611ebd0dce1b5837301aa00ac11588cd1a52097c00d802b041a02740508d07112a19ec36e860d11b602a47a88f2705e23d6267ec25f1a32006c015820d19fa34a43848d150c0e225468e4d29848a23da67dcd31041a33ea67ec09d0142027c1b48d2b1a5233f4698c09d013e099c1308f349a570da412f801b0056083467d8d29831a238a476cf4d04c6419a44ac895040623b2693c0a3013a117a4aec95d1a470914670c0a119c2348c0ce8f749a4702740508f3c9a3b028480d4d158dba238c04f818d1a29346605180769a230274050809f031a02a467d8f3504c23cca686c5ff1295342e20e85ee9a0f417c7eb82f120a9341624e84b29a0310742fa4cfd9e6609ac8084cfb813a028404f8f312012098c8054ced99da0bc47e34cf78072020a679c7010de91c7e38f802901a633cc0aa45b58b6a19c2679c4f311f933b604f8ff899d328ec14a4ce58c160a4a3cfc5ff048a0cd42f887a50f3d338e39f87850b113386050809f1ff5336e3d285f099b315ec3384cd3803600ac1094b39967217c2664c18d12b924ce35a87408f5b027404f89331ffd1c7e469802901a605540b787ad02d61c7a3d6c4d3099a234c09c890b0f5a1c2416c82fb06ae1bd44b042fb8d0a0bea499cf7b033a3d023d6c8d3121604e43d68932998f0e24627471f831a32aa17dc2fb0d421c7c4244cc58052006c09a4cbf8a7a145265dc039010a2f5c3e747ad8d0a0b641a587ac99730d1c167838096c32d8439e4cb7975e12c2659c6db070132be33986a1107e202c3a086490b1532ae04f8ffc994f0ad40f9822c99470ac46484c9f83f207ec3384c9b8fde325e4008560992b026414d9254992307ac116470d80d2077c386485f8726217a646c0ff06de0b52643c5ab07d9321604d84710f7531ee15481b323e5081611b81df040931de07780f120d531ce07f81b901c931be7d484011f49251e028808c90bb217441e493ba1c21a8249ac93b126a0ed44a3493b87720ec449d4c6b887e10e478d4c6789061bc2631c0f71e41317e02d813298b71ee43a14c578bd61882629c10502123c2a627c7110e49312e3d783649887019c8cd4c4180be30f62ce8212986b017c01a4c3181f605f40464c2f8b021a6c3384c2d859a0d1c30880b1052530ae2cf860d0c1e02f2607c47b181d2d462928b510abd30a62f882430671309e27084e907b1309607c80b898470b7419c4c21a1ae1ba260fc5730b15) (ReplayFast.packedGroup 6 0xbbc2768e7507f2139c17bd10b1cd90bbe03684c309960bbc2b48e6c85df01b461d80711ce201bc7358c371cea0fe4031887112d239fc7088469187239dc1778e8305ee168431b8e7300da01c473888ab0bba08d42ce8e6e85ef21c417b89649cef0364065806d01e639b4739836f03b130e6037806d1cd606bc73b42f780da3a5c61d80711ce201bc7358c371872121c03182ef05ee3a0c16b85b49d2f01b40388e7105560a7474186371ce50bde8f991ed07de004c1c6838b238a0bdc71b42ef8b560aac8f991ed07de004c1c6838b238a0bdc1778e378d421c4c41e455f80da15742c7855f1c6e39fa74ac7c523da44548f9800b242d38de2ae8e370b1e157c03681791dd139e62ba85fb0b15395635488888b4b18ec086c63d0dba0da4191410b853a018c94692551b3e1c448c785ad0b4a042c08682230e2604ec41e86a111112d4606c80cb03a6411a2afc55f16a22d6e0bc8e36914b0d1c5ad48a18e1233922afc58f0abe01cc7dc455f8b1e0ff47da88a51142157c6d98f908abf01c47cc8237027a157c45848a180e23e6409e83cf0b3a3e4411b88b111421aa42939132914b0fe41fe8fb500e23e6409e880f1f2208dc4524dc182fe37525a8c58f1f522d440b98dd496a30fe409e8b5102ae37041fe8503097e40da5a8c58f027a2d44444855f8d52157c4234e51a15e39361fe90ac96a3139c724480f804e006440748a591622d444524e498046006409a458f87f204f4039806d0baa163c7728e051c923e9c25f90fd207139262c780730baa01b47728e0500de3f8c0389081091e05640828e490e461d144e590a29c9301b40398ee500de3f8c0ac807121024adc8388e458b3a36ca71fc59d05060842489d003033a3d122c7ce21080217541fc813d00e6163c0ab8e3f1baa244c8214bed8cf62fb271fc58f02ae38842ea80d90196074c445c07300de3f440ac8f7e8b1f388420085d5091e0fe40398027003238fc2c784e711160f74722488b911610040398e4582fe410a445c07300e205fc44590269c8711544ac488b82fe1674039806f1fa205fc44580731c861c8c95b901e9c8701cc3a29217028a04145c6c2f11f5d222e0bf8073035e40fa2c7c4010baa12341fc813d111221f4354883f108a20f440587a321ae163c4418503110f128c29a8b8c8b1f163c44288870c26189444588738d021ba22c7c6830ae616cc2c7823710e5221e03980710d3217342b885890bf6221a71fc13d02f2222471dc6a9108e38ce3dc915c9c43175403680731c4205fc7574e2180e6175403680d90196074c7574dd182fe074a489c179097e140a2eac3ff0baa18d437e80dd01b2156c03680711d9e3c1c2d5807300de374471084df0d3a1a644894e2180e601c403786610cd619bc2e6830f122517561fd83ff0916123c06c806d00461754719806d00de3a3c0388e211d9138de01180190259108e1c484229c67065474e4e2183123bba2eac3ff0916123424783f9027a01c4037806d0baa140c0ab8e211d8e3a344378e1913f63a6c0d4919c9c4317541fc848f09160ffc88589fb00e201bc0368ea31d0a3a5c0c48eaa93f703644fd45d59c42037406c806d0d6e156c2ea4e2187f238a425d84bf1c420ffc719813d09ce0c8a719c67d0dba0364065806d00460064672836b068e02d48b18e319cda38b672c819d1d2d38861fd83ff0cfa0fe406c80cb00da008c00c80c71dc612fc25d8e751c421c247148ce50dba0d1c05a91631cc2067474d4e29804e0064304859b07b5389606c80cb02ae07646f54e2180da036406584e703b23aa2437c06d012a026c4378e6108a23b9a70ecc4309ce219a70cc2ab053a3bb431b8ed8947f3814772495d802a001451f413d8d56139409e489d8c06257243dc4011fd504f609e84f31c3222742778073004e006443d83ff0802175c1ee90a8827b13bc46c8e1900da009c00c84f310fe175c1ee813d1105386606c80cb004600640ab86ab09ca385e09981d31bd538460398e111c270ffc2008fb09c2301cc0368e0d9cf60fec73c4e098a3a1bb209ec3b51dc504ee09e813b233d38161ff84012151380639191a907d137f601380190b360f726fcc60f223537d630786dc94070e145014df180e601c40368ecb20b208ec83d4deda4fa0b026f5c06f1bc6379e0368ea89bc73de40ac8fce8eeb1dd41144ddf804600640994dd982b23f926eac0d90196074a6e8c06f00da3a541788ef498433bac7f381591f551ffe61087fe8abf1ee4294855e90cb1ed44324dcf8c22085244ec6ab1139373613a82d49b930d0c1be4cfd99fa21da6e3c2dd061d227627784e5113937160408ea89b8301cc81c489d80e601c40368027003200942eb83dd042642bc8428ee9215a41cc1fe8237113936fe11c823720c936ee00a83ee9b6f08e44394db3803200941094daf8bae084a674c6d519d136ae20b80929b4f1ca43e283ff07d2368e00380849b3f0a7416147198e3208926c9c25d04ae363e16e8d8d868a0cea6c4c1df1b0b0aac1124825904a1f726c0c04d01ea0232209c053082535f688983f69aef120c1fb4d6f8b8a324248ec6fd123935ae07080d102d607626b3c4511ac70e542174d5f8ad2075a6aec6970de51f46212861f0eaa1f426acc50f03251fe60d487f89aab019c0d892549aa303dc05a4d4d89520e8c3384d438546)))) (q (q (ReplayFast.packedGroup 6 0x157c03c806f00e63f8c0ac8105215e03c40418205a16206c4235806f00e63f8c038908100c60c1485182a905e221b48e4408380fa01cc0378fe3215e01c484085390b1e020c178818b860a2432041c073214501f61fc887b1cd201e42af81e90e6a01cc036854500de05fc722808302b201f47f88fe11fb63fa40c584891e55062e037807300e205647ef817f0076032c031809504d6062c1028ff30eda11ac63d448981b2032c00c81d103a602d405b856b08ae3322041c55f00f207a439a807310f639146b3817f007601bc44580f101061c8c3a284891b6e3f8408289cb212d12260398e450e6a00ec038907b00de01cc0388fdf01e205fc43380631ace020c391908b053e06bc3dd848908ce21f476784512119222e2af81e900e605fc39a8071211e36dc84f487b83d20364065817f03a6157c03981e902fe3c9c036854501b2032c2b5856d10f6220e7a386dc90f707a42af80790d5605fc43d81591112220c270887e91071aa441f85f907f21824303893510fa220c2958ba690f701cc037887b1fe11cd61b786ab06b305fc19141e98abe01e403990391bbe40c40f48e9d1d320a1c0398d5300da15144ac845506b10ea631d895886b3410c200904a83d301cc7a280e900de3f440828071204e049c445803b01b6036406580231226458c192903f035e0aa417889cb23aa1d3411b8141203e0d641b082d504be09d4816807100e6409c0f282a301d202541fc8063004e006435287812246486c00b8735256e1f3c80f8437075207a48214ddf80f201cc0378fd1020a01c481381270abe222c1bb87230e8a272c81f4dc189760f626b3cec900e637c411b9068947701cc00c8025147635ea413c019104d157e036807300f23b94757807300da01bc748810502fe01c4039806d1d9601bc74880d90196008c0c581d11dfa0dbc0d88edd1de23bec14e80f305e211ac0c491c51d3e21b42af9162971b009c00c85311d492d6e33584c085ef140c177c5350946130203cc2ef00f201cc0368b8d00f20bbc5ad82f699bf01cc0368cdd9d5a3acc1fd8eae98770254031829d01d63a048bf4c3780e601b45c6cee51dc60fec7744b5180de01b4747896987f63a4a17bc06d1c2239fa177c2f708020bbc03990af16b63ee242dc69909bd0f9e13580aa85ef01cc03c82ef21522d6c7d842ef87fe0ff403c80731f6a0bbc0bc8e5085df0ffc1fe80791bbe2d4203cc3f9004e006403c83d909ce00641fc802700f230ec35583d909720bbc29c807300de137c34e831e80f330ec011801912d20bdc0368e7f18761aac1778b8d05ee216c61b81b10a6610dc23a83f91cd201c46b383e71e4211447cc8cdf19ba3e847df809b071201e21f3c3f91cd211d421b8533186e06c46b383e71f41359e03684870c7625641b88f21007203a46e04c3780de3daa42dc2f700da121c1778b8d08ea30ec1fc8e6900e201bc61b86ab1ed63e6466f8cdd0362216c790845508a2115c7df838912b23e8404d8079853a08e40778063000647cc0ab807923da042c1f78011043e47124acc0db01960dc416a863d12b1216e036848707f239a421b803901d20f9c7d0863b1ace37041b8c37110b537060388f9901b6032c03182d50c6e097c7e282ab014d359e25d910b1f050f9e074803900e23e640318019004a08e414e83e7014e3e4412f859d042130de0368e7e85ef0bbc5c6847518760fe403683ff186e0f3c6b3855d05ed359e0368d671d2e01bc73581b1086e036406580631e9a03cc7368e7302fe4b0a6b3c0950136395c2288e7c986f2e341ff8c3b07f2009c00c83dd00da39b40bf84e11ba92e3661d82ef00e630dc7dc8b8d0aba37047bf4b8d80e601b473d8f3d00de3da40d8846b01e201c47cb83f900c6009c00c8d6723e60bd4913876f171a0f6c7a8c43709292e362ce8f8f046e077c5c682229e9b0bd43b784949e8f0dac0e84f4183be088a79ec07100e63e5c14e82ab1f3e18dc7de4d6781ba01cc04a809b1e3a359c7db4c37986e30ea79bc245219d3cd6039806f0cd6197c26f4c3b80e601b461d84bf1c9339d47d383ff1f5130ee7248fa9187640f2724cf3500da0ffc7248e749e6b01cc7248fa6987705cc61d4f318cde3cbe33184de800703bc11c829d0f76310c391800301053ca68d180769e4f38d4783c4011c3d3bfe0f282c29deb0a8c8fd4ecf9d9203bc039807120b23d5401e826b0f9e2f5c0414ec9857608e46f8485d90ba0c52752c53307b13a760658019016d0f9e14e81df04d60f9a74cc0cb003202d21f3c0a701560f9c39992270449367e11a8d9e9d03036c036802504be09547408e5b04c23972740c26304d63aea734c027003219f433d83dc8dcb0374036802723461526372854898733bfc2218e688997147c68242ef899630e41774ddf89c2377a73bd04307fe411a61dc4bf1bbd30de25f8c36987313847244c3782f2377a4b4c4bf02f204ba4b2d05107fe4132455c5cf07b921c611b90728abf1a746e344cb8abe2392177c4cb05de01cc0368e7b0abe22ac2af82ef00e63ee426584e700e601b473d8e1100e23e5c1fc880f10e23e3a265c2ef00e63eec2b48f7e85df0bbc2af84cb07fa0ffc4b28fb49157220404088aa92cb25947228f9092cb01c47cc8871846e22aa265c2ef07fe3f0c2b48f8285df0bbc09ec4eb02790bbe2af806d1d02) (q (ReplayFast.packedGroup 6 0x18e012806300de01b403e8079040a3914743420580de0094036806307f2062c24c807d00f239a45c686ab09da169474580711d1208d4448406387f201f4012807900de062c1ff8fd5171a39a42b68e2900de05fc036849900c501e60378b5107fa0ffc7f7402580fa01cc012820507fa0ffc03c8e770ad243140d8822480f3062c03e820507fe1aac03c815906ee0f9211ec535098108962ae8079040a056403e83fd06ee041423a808309c21d3c275887f0ee622242a382250d5108160128377031601e41fc8205106e049c06c80cb00da008c00c84a3098214d40e98195016e38b2102c37709c208f2012c3f9004e006410288ab09c201e40c58377004a100c1d486ab07c9100e102818b0d5600941fc837700f2100c0ac848909c20f961f291311ca9122601380191155100e0c58e45040a1aac01283a706ee01cc038806d08063b34761878d108a37542b486991e6a173431b86a91dbe08d44584205840a00941d3807902b2100c3c6884500e2062c0368ecd0d5601f447785ad0d4223e2102c3f903161b9473482050d5600941bb80d90196222444286830d42211c3dc83e5171a13842b68dfd110508160c586ab004a0e9c1bb807d00f20fe41d48889110a1a0c3508845108e1e343dc840307ca2e3410244578a3e127425843e583b622021d4c06d02b23aca11eccfd00f1089641f851f093a1222086d15f0dd1042e0ef8d9e804b01f41ff83f91cd20ddc03c818b024e01b408680251baa08f472c86ab0abe0ea42818ea701e6089421b8451110e3ac404d8389021636cc750410b80fa0ffc03680711d4603cc0c586ab188a3124234837700f2041402381df046a1c3408587d90362388424a422580da01c4751829d0196009c00c83db0172161c2ce825f1d42011c0ef8235040e1da43b691b10f22088c15f82e906c20c72012c10d00fa0fe41bb818b00f22e34012856d1cd238a4372806381b2032c4414025804e006461383ff00da0094023884a804b01b41ff8e5908a23ac41c4809b08ae10dc0388ea307f208f47348b8d07523a9c14e80f308d204140318025226a167475081df046a21f4388813b0ee2088a012c09b00da08f41d48ea701e6157438384950dba1f6c6d98024821b01f41bb8079020a062c020858f10da13846ea84bb07f201b40138019047a1aac11283db0b360432112c0a507f238a422f410d8b0e02541ff83f91cd201c40368dd51d4616740868ea11d4e077c14e823504d6081c3b491b10e1a0f94112458f814a21b41fc8dfd004e00641ec9107106d0dde03c818b00da05fc1bb858f014a1cd22c7c18b06ee163c036807102fe3a8a2c7c07d00f2062c1bb858f10da21bc03b817f02ae139c43ec3f91bfa11a4734810500da3ac472c809b0abe256475380f3053a310c0d78eaa90f7316c2b1486f82fe01b4759486d804e03748d1484b9c8a3a8213ec65901b7195426f402580e201b40318711004a036c0f281e11d71036e038806d1d8a077c75d402581b6009413e8256901f08342cf473593f638b22eac6a5224632522c7c377031605fc66f437780fa01e40c5817f02ae163c102c3f907fa0ffc102803b020a01cc0388e7720560ddc7a48e450baa40821bbc3771c8a40821bbc071205600ec004806303be3a7422b845112b2413c819809b0712313c1bb45d583be08dc04a80e9256e1c8c3a291b10e1a485c1f280c30449163e03c807d03160ffc1fe803b02fe055c08283f900e601c40318027003239dc81584bb0abe203c1ec8f492042113c04a80e9256e077c663904e89131f8c25842059cd2389a0edc5290ac5062e03c818b00da01f403781db1d1a0ffc6ec41db80f2062c0ac8c37031601e40938deb02ae036406581d1040a0d84036818b00f205641fc80c702ae049c6f58c5d1dd2076c75f807d08d201c47638b8d0ada15a47758489036239842c7837519ca3b6411a8c3a8b1f13846fe42058316055c03c81271baa37aa0edc18b00f2049c1fc880f03b6138471241db80320fe4013859d07b6203c25d80251b9e01b40c5807902b231740938deb02ae031c6ea8019004a332410a418b80fa01e41fc806f00da006401282051d1a041477483fb08d23b8c0c581b10baa3b640ed8041008e398471f8ebe83b7076c425806d040a0fe403c806f1d1a0414774807d08d20fec771818b03621cd43a3858f00e23b1c031886d101e3afc0ef871107123b9c2288e6101da3864621486d81b2032c27084e703a5076e036820507f201e40378e8d020a3ba403e846907f63b8c0c581b10baa3b642c78c5d018e0364065802700320f641ed84bb0b360dd40ed886789ee0742425c20500da01f477483fb1dc602544378e61086e3a722eac06d00de3a340388ec7004e006414e80f318863874437843707b1062e2c7820500da01f4774807100de3bac2b485d5031601b40378e8d00e23b1c1788ee08e6b0814036807900de3a3408280711d8e272c770458f9bce081610280ef00fa0ffc84a820501d201f41ff806d018e0fe40658073003239446ff8f670abe18ec31e884b0db9157e013801908aa3702102c07d07fe01cc03882051ca2421495b8e4520e50816391874500fa0ffc03c807100de3f9484281051396429a0f4c105242d020e0d8921680fb01f42af807900de01cc7f18159020a07a485780f1010615a4102408380fa) (ReplayFast.packedGroup 6 0x249206dc0db114a449c20c87e11b5d214626f814d0a051f860eb827908c61ae41a28bc904861f8433d88508fc30e9c6fe87e11c8a0b946c681850e1e046c5bf8e199d46137a3f0caf115f62c4424e85130fc212c26d7c1950c7a1ae41a28e888383247437e8e8a81b71ae41a28bc904a6449c05184190c7e1bf438380db08c609ec05980350382167c335865f05ca363408d84de92cb2bc457d8b11158e14f44b28eb4987712ac0a88b8491b32bc457d8b0316222b1c29e83b52091070617281c11b19218e335815102491fb60a882fb895604920e0c0a5048606143f640db88a2236414b805f0425009e45280a32346009c1d1839501b636bc13c82d104ea2d14521859f1c321b3443191a30742009c1298251224e090c05184191b1a364c16b86630dea3ab40e0813905f5218e8d183a31bce0e5413a859f04a6094412184191bfa218c676825304a2090c6c68d9305ae19dc2e88db7129719dc4f28aed160e2c04543849d0aee1a1c30a894a90c710641218dfd15e22ad457d8b11093a14f42898d930f562a2c4318c3a9c33468c1ca827908c536be06d91a3072a0e8c6d7859f04f6118c3668e191bb136be12991a30042084c6d74ead84a23ab40724e198dea198c6c64daf8832449c45291a3004e0e8401080db0d720d141298daf052e114c0518251016238640724eaf8c2a414a750caf1156a2bec5458ea116213a2674486dc9c333864756c1b71e5e363270cce1903813a9607981629c33094c1a282510d72090c09c8d8d1b263a4c16b82fb9c8a38645948db7160e2c1417d8a869c332ad45878a8b16220bee1aa82fa9b5f2f242298daf052d036e8d18031072a0e8c45286b90486061419b8195036a036c13c82751486167c70c8ea48f631ec41b34ea5872a0e8c1d084191c8a118c36986710cfe1a547528ea316fd3a965728af11d2e2c3a70cd1a307460e8433c8e1881b7468c19b839507460e8412983450d72036c14b8ea50cf619c434a8dd988c61b346ec4eaba28e4562752ce9d23453a8e6db869d15da2c1c57b8a871d4314f41aa9040979319e45e44e9f8256493274ec02104252dfe69a8b7f1555036e8d18031032a06ec0c28021072a0e8c1d083450d72449c20c80a504f6114c61580da9d331c1c2b74e9796462c6a749c6fd0dea3a2e32a86dc81b7090c06d86fd0e0e1c0c3f6ce450fd92dfe5568ab1163615d45bf87f28fdb3a2c6fe8db715da2c1c3f68af69d172b945788afb16221fb624e853d0fd9036e06d86dc9d0f36dc57b48a5868a1c241678e85234600c40108e87114a0a5c38482cf04a6363433186f51bb2084a452c6b908a62294744c65b1b193a1e0ca81b506f93a1623f86e49d03037c0ec4e7da2621aa273dcc0d0be939b631f82770db939ae2bb86150bed39a60f6859e8f632c843d849a5934a434a72cc3d31cab082c2cf4e519f463eb43738faa9c8b19cc33b8ae69c7f06d40e84e2d836a0392714c2cf0dc9389630a85cf15f12e063588b809c4320fc18a4d598d7e1cfc3d087a51ab1387634090e29c331a3c3384e118d9e18f446cc59d052d009601288d89bfb2b845728df18cea36da594cd35165137ae0f982b504b9379e34686f49bbf045409a4dd98c7e0adc2e7862e9bab06d40eb4da795ee34b46d38afa9b9f0adc31f4dc195c22b946968da78cea369a6dbc6b11b4f17ec6d34db395422c443e68a8a9b4f15d45c04d9f8d5e361634086a29acf1a043428a8e9ab317d43278575066a2a726a1caa1174a2c4269ecb050bf62c3a69acab51a5f17ec5584d2d8d6a1ac45504d21862a434c5474d1f8376137a676c6af19d31ac45884b29956e2ad45588ab9062a15d459485f48fdb148c3f647d188e61f420c8c1ab0321338623f91a299bf1b446744cc781e2369a224c3b3089132e607982c498f701a463d435f854a0d7a10bc2a9042d043e078810e90ff19b443f43e780860f9a643c1ad1ab124962fd892498b719f46704c4f88ee321a5b3c51d16cd1fd615287f4872311bc1c8473580be1cd22c7c17d0b1d16260de8588989306f40ca4c458e1232e261dc3550f911f3e07487ce986f0d0c19d4c278012443a49ac097013634bc8938d2d013234849408d1f251234d4332865d12692e3635c8199006246140708f2896a31c046ae476d837a1db2244c5b90911225630288948d271bf43494a01809a34f24fdc1bd0e1d1d4637d875092bb0e5426047198b561c624acc485056e039249ac5ab0b9a23c2486c663067122c60f5822a91570b7418348918406180c60f488b856208c2444c02f003a084a442c6951075220e0178881832a0d0243fc33b06820d1438b487d83d608ba437c84722b1212e59486a0906f03bc38cc95d0e311e360f28d428ee3016c09a476d8246458a3b4c0f514011cd613a859d03da0842053c0ed08da029a38ac52322ad160e2c18034821b1a0408646e58e1218fa2d6c5bd1aed16960f987148b37327c12e458f81f636aa2c4c47d0ab5157e30582d48a8f008409644898cbe195c332866b22c2100e158822c87cb016405a43a9812e04240d4919e86ef0e1423489bf0e6608968f683e8840b014c20a808c8317074c66481d080fb03f46d540798c021622036c6830ae633b435040638b563612012c06f00da00940c5807d01b2032c03180791ba23a1203cc3ff00de03640658dd11fa9))) (q (ReplayFast.packedGroup 6 0x1ef46868ab90c2a2acc2e98925154d224668e873d0f7a22442e986771d7224947e4820313b53f2651a85db144922467e388910c2a2c2c2ed892515892246586889113d93f1e8de8a369f8b1cf43de8fc50ba6367c4928aca9f8b19dc29685fb0e7a495c6cf87f29f8719dc6cf4fbd8d1a1bc2351c68b0cea1a8a7ddc6b116022c142bb873f0d1a1e9437886130bdd3b962968ee49f6f1ac479a8ae31c8a3e8a7d8c6130c7d3ebe35888989f5b19cc6c24fab920e174c55e4fa38e7e1e947cf4f9781a23e5a52dc5fb14b5203e0198021101d3e8607180d11f013e7e2bb86150bdd3cd62ff85fd144d01e62ba8f590d6219dc39e87bd1e6a0ee403c4f3595b62b642e88f349f333e7c7ac86b11f313e7e1dc85750d6219dc39e87bd00f13e6633b8adb1e6a1cf43de85d3124a2aea772c52f15992fd66db8ee50ba22c12537c34305ba0cea52eca6f0c06180452e4a6f94de18145fa4a5b8bfe17f452d4f978e06038c7c0c2d51e4d3dee33b8a3316062b5c30283b901521d0c3d3844a901f0e8c1ca880e9eeb167c2ec83d897bb14b4294852f17b9233630988cc9edf015c05b4f6b8a5e2f827b4c83f231217bc7afc6130ded3d662fe85fb15a53d5e06780e3059210bc1498021016d3d5630a8ab29e8f0d1419c4f4580f2438418a4f3d8f5212da5d3cba71c413cd65698ad51e5f185468e4f2b885e3c9e23f863e9dfb17f433b80db0b9e2c845854efb8b9e2b52224c48d089130de3318c3680db18040364ee78d2e1bd2772cad31606036c5804ecf8d563de206dc5fd01b52ebe5d784b690f7123443d4c2f8d720b746174e879d0e2c42766cb051be22c3a765c47f0c5d243648686f49d9317ec3a04d1f830a145a3efcadd15c22aac5408adf15ce2b94574853d0bf60d543ef40279d92009c1a280e123460e848938339067a198c68f4ec9868a009c19e8345004e3b160ca8ec385ca0ce269ecaf31a7a14f445a4ea3868a1ae438482cf051e0a4c2298ea305153ae635885750bf63ad6888858a9d6705fc1854ead8bf6367a751c65b0671347635885750bf6347247ac8f51be223aa750c57b0d3219c2594c0cd16512d0e35c8b429c331adc70c4b218ce61ac45c0873d0c8a2c826ecc253014621b474b90d10a6a376271bc6af10f50f2612980a310da3a5c86883c892bb028c01a812d12b90f261e4853504a63a5c6ecc86d09ce376471b4e978a6a0f4405984629c6f04b405184c1072a00d46ecc2e51b192da65b485608793094c43680a31bb243441e44e198d2a19c21e4c8a51bb20cdc29a867d0d720d1436e825310da090c3838e6d079206d40eb8b29832a034401891a2879314d433e86dd0e0e2f247498dd9079238dc20c8dd910da449c29a80a309820e5401a811b09f238645944e6d84a614d405183cf0982045401a83a30b3e09ee13d8462879314d433e86dd0e0e3a4c6ec83c9098238de08a8e1189ce04b21e4cdd9079221b489380a3072a468c01a80d102362594750808d03022e0a6ecc01d004237060ca80e1234536ce40f87bd124513e6339867516090f2629a83c909f204542604da78dfa2cf26accaa11516350e1a589a493df0d544d244f98a6a0f2426084f90259236607081548fef00c401081328fe7456458647f1830a2c6a3f0c3231ae11d9e34483550dd517de1d191a28a331a642e641fb8d6215dc3418e3683831a5c37c4027804e07ec0e043339a2a14620fdc33303f6038c15791a307460e542cf827b1bb107ee2ec867b1bd6449c21b825f04ba007c017803303f607b409a91a30b3e034423f844f08a2023c708863f04ee1b7424385a30bda47a44f78429087a05c402080a686670ccc12e82b716310cce37e86b70cf600cc0fd81ed2346167c23f844f1cd907066f582430832370433b81c111b21fc43b38db7153a2bb4583818d16361fcc3fb87a50f4239ac19983350f9a2c041a7864f05ae2a1c34d8ab10bee0c1c18786e7062227e40988d071edd1d9e5508af10fc206343fb87670f42350c6d98d35068e1c2416783790622067c095899691b319dc696884f22921f846db8d59153a063457647e195421f8457847f18cee34b437e869311b236dc54e8b0515da2c040c6849d0aee1a0c58d87f10fe61efc3d282d90bee2a1c3098d5c91b32a845878af1161206343418e968fc3063458d41c18e0607041578dce83831c0c6fe84190486370433b825d003e00cc8d180d101c211fc31f85d10bb609e416783dd21f607046d381d711b236dc3f08a9d15da2c041a7853d0c2a43026fec6fb1bcd208e24e86b10aee1a1c735881f10461efc3d582d71bfa2c6a744c1bb02360652743c35515153a0e92b86a89cf735348d14dfd830a3632637c4f3026121460408e828fc32c1c57487e1159503766378e7481b715dc5c04027a24e090c20c802701c210ac23f80db0d9a1b4c2998453089e18fc13a80dd1b5e3a246fe859f0bb219ac336865f10a206546c64dfd9c8a37f47438db715da2c1c73d8b048a2712742894e8995ca2bc457d8b0f162239ee24e851316471a045914daf8d2a247206ec27501a2037412980a30ba2176c2eb85850d721a3c27981310126018401a82e516ff12ac33841c1955a2ad45588aaf154e2ae4559853d076a185486340db88fe10ac07080d101ba22941a286b90382036c74c84ed03a11f862fd85751cf6) (q (ReplayFast.packedGroup 6 0x456441f91890bde184c58c47ab8f321c1c03c87ab15c2181c5fa8b228f5701e45738ae90f321c1c56e87ab0c1214cc74c8c0b0fe2148c7bd4c0b8c1201e45558f270576243693a83148f5715d403c8ae915ce391456e8419159a14847978ae30ba62af41d98f448f3301e457384190f321bf43498ae30f561f7e69a8ae08f5715dc2fd8f6922b11e6603c8add15be147420c8ae90a7a1e6430387df004e28a42ff87aa8fbf106456685fd0f57173c2258ae28f3301e456f8add15d214f428e8e450d62106457085fb1b6e1f7c3a1824305ba1eac68f834088973e7c8c5879880f301e437e88911a6a01e437e8de700f23bf4304890d089614cc74c87f108fe2c62225c0790d261bf4773844b1dfa24346058e929f03180c3a04e9395e22c0c5198b0f16122a2c35986030d45112e03c8891089534d65918345121a26e421980e1123a00c433181950675224637e88910dee243469a444b889601e474986090a66243474c8f810fe13e661da88ed9246204647688109d2701e44dc847f100e112a591c6071645112e03c844b1f32181c33d88a10a363a4a7ccc44b0c0e01e437e8efd121a2c8a749c6070dfa224437b80271a6b11fc4dc444b80f21bf46f3844a921b182435c83451a423a4a225c0791dfa112c7bd8d3511231bf41a186f7121a11fc3168891234534d603c8efd08963dec37e8ee70d26106469a4f818c121bf47d04f7b8c12009a77ec0791b5e26e277dd111124501e603c86d90c1618244dc843301c600cc12b80e100623612224c5db08913aae11585cc88932c0c57d8ad7161211245634e698afe39a2605c51f0a4a302a690c51b004d2fd633d8707068a2d0c29989b908660384793803107460e546c282750b3d259602f83dc8f33185434386e8896b080c871444b8a3e14945754079883201e422584b5101e10cc2e785d70f321c845888af1161e2bec5848eab0a251e662eb8b110a5a19dc5198ab51fb62c3a25ac44b00f21e6425a48918066095a3ccc52d0cee10645788ced16222c0c5198f7b0c061c844278afb2292144a25ac079089614b433b841915e233b45888b0314663dec301884f2292144c57d85331d3222447e18b0e889701e42969127068a009c4dc843301a2038423f803107460e547148d85089617642cf841f04ea3c9c38381d712c9112e20c80790a5a009c58886af0a5a19dc5788ad71606127430083b90e7a213c39f87e522921e6425a8b1b033a112a591c80f1f42468a390c3430e12028c29987211142038c070865b22860ce40ca894b805e095a448cf970fe3468c3f88a4290471b3c7c047bd8256266a390d1a3004214cc5218d2b016901e6296872100f2009c41187bd0d6219dc20c88908f7b1c8403c852d004e208c358867708321cf442787e522921dfc77e85d70f79208e2ff8fd71d991fc60108d508f7b173c5898f9f161501e605189b90866038c070847f0062065403c83431c52450a03cc9b9086600c4070852d0cee106441187bd0b0e01e23dec9b908661fc43588419109e1ef43bf8efa8fe3203c7cb8b048f7b10cc01889b901c210641a28d8504862fd406d8fd88e4314b420c8d2106c20d0c4a5802716463e642ba86b10cee36dc7e4873d109e090c3de9149124a1c843408fc50ba63f4455f87f122393f1633b86b10e7a495c7e547218cee213c8a48af5151e127458d86850e42061416b911c9f3334844a5852d004e2c8c358867708321cf442792570fca452477e85cf0fe70c543f94b23883217fc7668a370cf622842998b231f8d252e1a186b10a5a449c20c89b90866038c070847f006600c41d18e2904ae065479a880f1a1a447411582d70cc617347cc894a9a431ac429686771a4217ec7e24fd18cee0b5c3df849d0ba62afa7e3ca2b0a2628b27dbc5d3159536160ca833c9a431ac42968677083234840138d850e7a213c3f291490efe3bf440791a31f42173c3838fb71f3e2bbc2898af89f6f203c8d18fa10e0e1a7c7e84efd8a5a2bb4583849d0a262bdc2768d07096536162ff8ecd146e28ac40791a301a2038423f8fa10b9e1c1c7e38a2d03ae14f48294d218d6214b433b8419137210cc070803110463484407884f0e7e2bb45838ad3145e45243cc80a90a26112c57b83b109d22b0a690c41913720384219803110460654296869f0d6219dc20c873d109e495c3bf8efb1b0a348420c82dd067e090c77e4d858d6219dc6c28b069df72b6c5698f9f1df5208e0ca86770bfa3d6479a8adb159e173c1a28ad51046090c19e4fab8aea19d4566852f0d3e3edc39e87bd1f553d7e7af8d1c9f77184c7dd4f7b8a5a33b47bd4f3d9e7a2042393c01f0e4d3eee68e8fba9d9b17ec2ff8a2e9a6b1ac429686771d9a2adc69a8ab30e8220fc8ac4ecd8a5a3f7c33b86b10a5a17fc39e87bd0e8220fc3d78ecc9fc31a0c5444ecd8a5a1aa45828b0b1d9a307c13083669fbf1ac451a8a2f1462287c2fd86a28fd73a6438388dd0fd62aaa7e8caff162614947e84fdb9b3e0c542ff884913d21ed49394fd98bae173c5854fd78bae28d27eac5d716253f466768677146e2c442ff873d24ae45642e78b0c99b31a7466c495b81fe256c16a4cb78cee32da3f5c343114234ac32d81c7227e03947e886e48ea71fac3a9815c9fa30adc19c4fcba2b2434c5444f559eaa2ae27e4c5fb0cee36dc68e873d0486) (ReplayFast.packedGroup 6 0x130225ac5750bf612d277dc60908c53ae607984929d5f1bf43794ea38dfa35726d9cdb31cd1175614d85d49d2f1bf48a64e9381464a82743c89d13d11ffe3ff85609cdb18245e44e698aea17c2409c6b11df51e2e3c588129c53080c4be4cdb8e7e15d466d4dd9843a16c252ec0fb0125296e52d8a5c9b8319d475c47178d721c5a6d7c2b7110936163398d9e9afb11f44dc4d3d895219c266cc419074e116265fc6b30d622fa2374c74110c21ba261bc47d085d30be0f68822985314e437a4be18d2a33ca5b2c68514c72d9422b4a5594aa18142fe8a6294ab2f842ff8a5494eb3cd453a8a32982312743e14bfd829e20121ecc01f00660f62323c647196d29ae33d8cd894b3127465f486f90de17f42ff8a5890df2fc43028a6a8f531ea44374b818d062c32591c8d906712c864dc847d08fe036a545c6b30d622bc253ac60515ad29ce04f80a1067925762518e1891b30b8c1728034901f0cf419d80a10cc6203a436d1271372236426f4867986e33ca411c2af04ad203e3809143067a1fc615b86f28e2f0ce438b86708f571eac2fe85ff14c11eae53a860517fd1bb62bb861518511a8e35185fd0bfe297a351ca730c0a2ff2253c69d1155112e2bf857b1af911260f8820c87931d043d7836683830e5421940db8df63ef2013c02710da1fc406d841907922bc457d851d0896112406d83c915ae112c5818601137211fc3d58c0b15f62bc428e86b308660e8c01384a716221a4c0e08b090d462a2a253c673156a1a0429e86df0a3a1ae43768e691d0d112e3d5860b01b60f2456b8afb15e210cc1ca83a31372034489385d90b3e112c563841f094e2c423d5c0db15f62bc428e83c90866106403c87ab08932c3c2e884488f57036c1e4843300f200cc4dc80e315f60e8c23f9127004e1a7c578851d10961eac74944a7891a14f486290c907fa3c0a225c3950c160e8c2cf80e10dfa2474793866304ea112a1e4c0db004e19f430485351b82203c2538af1161e2ad457d8b0309f214744338a33068a2d0c1e486fd10462c42433c51d0d66180c3a0883f22b2367c58486931621208e61189ef1515129e30480270a6a0f3c436867d12ba0d1474b8b430c7a129c41184c110ce0a3a253c86d0146129c12990d092bb3704714493b8c162d0a425c6b91cd1203e436867d0c1214d440791a3006600c401083a109f62572407c70311422d0c7cb40db804e1394013886d01b61fc629884f70fe210cc019803100420e844ae47f19b821fc206dc84b137236bc06d444b8062181c4078195067d036e425843307460e8401989b908fe038c06d9127004e19f420c8af315b22bf458985fd0a7a112c6178b0a9097036c013867d0832182429a8dc115e62bf428e884b0dfa2d0c59184f91ebe2c12425c0db15e62bf428e80270c1224ec1e486090a6a2bcc589853d0a3a129c42584c108c6049c05285611822069249dc0db15fa1ac40138dc115e62c4c28e8e2909f234f2433c2091276468c0188e1090970f3c75148238c12009c74b886d1cda376206dcf2f137236bc79780db1372038c219847f18160d0c01880e1014606548a140db9e5e26e401388671e5e208c06d85750bf60d1421980311372038433984191d5a2e02390c08102b9036e79789b908fe10cc018882310960d1407080d10ce636140eb824301b61c842fe8f59159e2b442e7853d1d5e2b52390c24308322c8206dc4190e422b6c2e780db1619212e20c86bd17e63d1434085cf1ed2212c7cf482390463cbe7ab802f0066468c0708f2f068a094c6c24f6995f214745774f57804e028c43686091e5e3a5c8688535068a37043f88ead079224ec8d1803109ce25727a2caed0a3a2bda797c0271b821fc43588e291d9a3bf67568ec38ce62302756c5290a462baa6e0c67d0c1214d445047f18a6a182433e87f0970336141218b808fe31c1c5a187f0894f19bc25284a71b820d02433c0e10a62219a617cc2f0f55208e21980331372038c12b803101c203446c286d910453a8e1a28609072a11448d1829501c222246c24e6985ba316a3f8c5350c123a643f880e110cd38a629a860916460f3c40786cf08c6468c07180d101c2348405a801d1b0937c637e86f49bcf1a043418bfa90cf03444338e989b6f14a457e4d1f868a308a5f7c52917dd2e56294852f17292fbe2978bee97e714a42978bf2963314a42978ad0912314bc569479980be016c26047219eb213e421683450c161ac420c8adb16262c1c2978d1d1be2184c1218f571e8e198c33682e305ba3aac54786a3161901e6303880e804f01e457280270bae009c2e88079004e1c0c56e852315c217ec33a869f08322b8c3908fbb16311c8633a84191e5e2ba2013c07908321e6444880270cf6181c45088a50e4214cc2e78d1e9a4339a412b4d1f95ba2ba45148adf15c617fc69a48a58c0e26e4219847f1c52203a3f5c5ff0e811c8630488a51d45009e68f86090f32224403c8add1c8a2b9c5748ae1004e1c8456f851d1d59009e03c8add0c121c241b080a3059e348479380270fd6147456f4d1f8f32224403c8419137211fc68f4d358a7a112a68fcc0b0d622b9c5748ae11eb23eaa605c60b1c51300e291852918052fd616e83409277028c2158ec300691f7e2fd893b12451eae34c8eaa8f3301e457387990e0e1eac3ef80790d262b8c2bb84190bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106e35b841a96f7148c2948b7a974714a42918ba29cab183c1ea8e54a26f0a54899c0f9016d44c62bf820916f91bae1a786eb1fb144862948740a23f2f5c3e7511d87fe35ea88dc65b0daa1b44050809d204e0a4c0d151199a12340c67f80f11405444e32d86d50056028400d809d204e337c0d1510f81e203bc6f2510988a2291a883cb0513d6080c51a510593c62bdc1018a2c9063017c41883dc871f0e3c464510181620a5a87fc45107bd43de0d781e899c715cc67150f581e23e02409c5fb102543ce59f88069a2b155c48e480d8cf619f44064cb981e632e22f9c69b061d0cce68a841d0be619341994d158bfa10742908d149bb31a2c6ec50f1836a4b3a433c1b9036a219a876c33713f61c5a1d0c3a1234543ae64f8256a1d3015405e50e781f6074a3abc757006941662429058a1b71a542ac86f4974f0ec42958601174d0be610e82f8a06703c4819487383d629023c1c7831aba022c0e48b3e817314f4439404d809a02e25d6cf29072a01da197c35705b20cba5afd0db1e7d2cbe5d68b5f06ae2cba38cc4770e3143960748086a1c30adc12e50758d16087483a50018cee14b43a04f43a00206747a150db833a3ff286cca870406287a86ac051089143462f5893ca19f00f404250cd94ca04b2864c231045a0c0c8b04255993e0952863c1f306590afe93e82bea18b16e433850c1971a10ea858c2a90f7542a601c8084a13f0b64198421580be00d41e3821499730a848be8cb89ed300cc0188f68a13b026414d826122fd1dae3b58736a12f07cc15a822aa12323e4118811f01be0552847c00f002a0b0a846c4891946167a845c395186d0ca63058328a0f70ae41184ded81de37b4043506988ce124a10ac05f0429367e29684b7825612da657c675195e19143218eb48ea71d4c25b47838386022a352c5230e810c9e339852f1b3d079e19381e70f061a92801c5750f0a1e94834858a9fd30d1c7f44cfd8ce614bc4604cdb80be400a624c67519b5240630588a0906f0a7441b416580ca059247cd161045d23be2e2885e91cb06c40f448c988de0e241f4486b823631220b4c1b702d2074a3fdc1b1028d19fe0778086844308842d8449f88ee077c3fd42f985b20be209dc49f027515069319158893f138c012421f8a4a2da209dc68f11f21a5434c869d0cfe232448088ef0d42009441f884709e21f8c38e87b900460064099887711ca2374292886b01b2032c03881d319fa12cc25b915d093e15042b1815b02ba3dcc01f80f10442087c09d507585b20d2c17c506b8bf6202c8c48c1f20d339a40ff8243051d419e336830e937326e43048a428b9317247e24cc788d2331a65cc2a119710d7e0d5835e9e6b1bf479a45ef8bf617ba734c5fb1cd1300e2968c029cb3184472c49238bf6248a5bec60d16f90f9e07583e6a05b1abc816413b80ce04ea441c6b304c90b8e17188829d2b019c8e4445d80ce3a5222dc45d0dae116a3fdc5ab0ff6018a7c0c401007e02125d7c6751f010b3633b8bae858f0b3416380e4a0c71bfc2a7856ea0c3148439e505fa25e04ba82ec04f01191fc637982b70fe20cf40908194967f18ac59f505b8a46127409584b322961c5282cc2b318e51f2629e87c896ff014c048430b82a20c2a3abcfc716fd0c363378b8281eb0c343ab40b981ea02e282ac34f1525414e04880c6a08f18a412e4e81819e3a025d8c6070cf6411c31e8b42971f2e3c5d8504da0fa08dc77050498afe3fea823c607052a0a5c2cf82c90afe097269ec69d1a79410e7dd863ea0830a5414b82c904b9378e6f18ea8a07f13b41915031879e118a816c6b5154940ae1e384a50981409e04f80a122393fee3038ffa99574244655905ca007028c8014a3986aa0d3c51c50238a4a158a810c0c901aa0b5280fc30717fa0c8a80dc34b151d40561578258a02701e4217501181c64042421cfbb1085404606882d4a01b01e48d1500b94de0c7a804c1bb02360552532c02f14c9400e1ca80349fff10cc2be83950b3d3fee00f80331ee93fce16782969fdf3c9c8d14feb9f761b927f4c70925653f9e7eb8a34849317ac1244fe3874210ba7efc30702de0c3a7edc48107ed306e60d8a76971f2e3c1a58b589fb30d3c1b24edf9dbe42741fe909e9db33c9c4dc4dbf940e28542468a0c96671a6c7e38670964b2c9459947d18bd61f4243dc52710f5284e76c8ebf1b7e415a507ca0f08ae284a7ebcaa3048a2c3a60dcc1b048a2e3a5bfc69d16fd3f1e16f8fc69fa30bfc3384fc989a6131c3384fbb819e034431741fb8ce607ea76ccfbb1db13f1e17080349f8b0ae4116400380d2000a7e1c323018d2d8e2938fbc96672d8c1ab8b329f7b12342b14f559eaa2ad27ddc23b046a3b1a7d5c69d09560b843384fa18d3a456a7cfc14f06093e5e34e866f060d2e265c485029ef70d3c1974ed9a0f236fc76c4f6985ce0e5a7afc05d02652c961aa834f16492e160a98b848233045c08c86709eb312a41d24c13942a0874609442ba20e290c215910c9eaf0ed44094e8f9fde3a3c1ff8fea9e8b2a9c2ba89068bdf15d42f74c0587723d12432c54f0d251e2e3c582728dd721943754beb97d6147c2908be297d730142958bea9e8b0ed45de489d8766227279ac62d0de51fc63f883389e5f15dc2f8486d9afa21b268ac5ef1a2a145a2c1c6990ce216042c14f038786) (ReplayFast.packedGroup 6 0x10041ff846d1af235ec51d83d70b8a10dc22f8d650f9e11ec155872f16e6069c3dd420785061df41d6820707f210044068d78840f0eb43be8207050609e43ed80b300b235e431b8d691b1610b42368d7f070f0e1c5c447db875a01cc3be8207050609e46b4809902920194369867b0cfa0b44164860b016e10dc31b88191b16116423682a708f6058c0d38b14875b18dc3be82831af60ffc234820704f235a41688d8b075a229c6bf85eb0712291c21b87db0925229e02c867b0cfa229a1d6c28304f235a46c582a70efa35ec1ff8469040e026404e81490cf20b4416482cf1af200fc1c28b891afe0eb403880d91aca16ac79d8a02875b0eb423e8c72971310e438685eb0fb71f6c5bb8424875b361c6ba80650cf206cc3dd872307591df61418d82840f0a0c0788d8282930b24167814901d234dc93d8c8a829319ec33c860b040e05241fc86370bba1df41418d791b06203488e477d9a6e085e1fc86d304be09d47fb8e2708c6370c71783ff054e387c7b885c5085a1cbc6d08e230efa079412441499ab6081c10b8d371a9e09d466f867b0cf219f4167825f00be0f7c21b8c8b029232ea4e5c05d0269085e103867b0cfa0a0c6bc8059042e229e1ca90fe842f081c1418d7900b20b3c10b81250cfa35fc4538085007604d466048a788ce19ec33e872d0ede124c21b87d188220f5a103c2c9059e097c10342178cf2085a3a4c05502691c3621c9068827f10b409f8e40875b021410bc1570fc1081e01f86791a6e356c93d8401191626fc399921b010a05260ab8f38827f0e1c22187d0824b19e41678125027e05e4191413f824a19f409f814382ae04c209fc12502260454692867b111235c40a1802f059233e432a865b061237bc1158d97046e077c10b4125805e195432d867905920b3c0928323027e052467c83091bde08ac4c182f11b2d052633c82cf024a0c8c6a281b7059e049416881d0827f050c1678679024a0c8c0a582d102b233e44848d44824b0b24017813f0cb619640a481250caa0b3c33c814300ea06d40c1831b061e08b40de86d30d9219f42b785c517120b24017813f0cb619640a481250caa0b3c33c814300ea06d40c1831b061e174c116413f829a040c33d88890286008c0148b45134611940ab8031003a19f409f8d83198233ac01d820707f20214391872d0e8a1dbc04184931b0e10dc23e83df1afe10e46bc420788ca19ec32a867d0cb20f746bc84011f021cb43b78493087235fc23e847b09bd04fe081867b02860b240118029168a268c0ab8031003a00bc33e870d040e0f74232867b0cf218dc2ee83ad027e1c8c86792b71f020ffc6d085c51c3d04fe33c867b0bba168423287450f6e1d2445383f50b42195c32a8eab05d204fc06181b1035e188c42e89cb07fe3c1a4e5c6791591229e2d08e2f1b6a280c2e28e3c8e9346c43a282371396362470d43ad8b42343c67f91191f0217143918cef236208dc6c44207828600f4232810300620074017867b0cfa0b2412f83f90816021439187250e5a1d148d8876f092610dc1ef86370ba608b41038d0f1a0633bc2d59118840f081c6d08083087236c423e8da8840f1d2401e80650cfa08dc0ef8207190a387c1dc83ad114e1c42642c08300c638bc729843908fa391a386c143007a040c164802300522d144d18157006200740178d0922b61c8c3a28c85081638d40418e4b08fa174c720822d01360e243868dac990b1194032867b0cf219f41ee8e270c6e177472785a1140638d423d84810b8a39047258dad03620aac642515b828600c400e867b0cf219f486792b707f236b41ee85dd0b8a389c759c3fd1c69268e0788d5b02fe37fa0a5c6790646332a0a1c01d05a2268c638801d006219ec33e814308220f720a1d165188e0b3c16882c918ca00748ad915f029600bc32a865b0c6e31e423681430ba608b47594143803a456c8af814b187e0ba40ab81030cf619e42ee85a122ce31a41c283eb0f8a44540a151678296195432d85c5061d459662382cf05a200748ad915f029600c433d86550cb619e433e83f907ba177463283fb18d21714759515f8cf20c6c62e515ba35e40128abd2830925355e21f8d56a2a719ec36a867d052a337c4b2514d994e328c14a502786462e0a802c6790646317266fc0330042337a406c05910193fde369867b0cfa0f5c02f845f072a0f727b8c4631942387c21687cf087e388a79dc15703a23ce61918d4498af0a9c62b4f3398861174768c01307d13af60de91849d771a1c3754d2381fa2f7e029808e92ab03f4049444f889e422a4a8c52d0a5e2f7a4a2c0d301920dcc0eb488d911a348c4574929893a04ac25948e3848a028c04e80a1013e02a47ad8f33083a063449448db91c6236c47b841d12892506296852f0a5225044548950928b028c04e809f048f091c802494392aa251428e894292ab14842938954879319cc1e44e5f854a3a5272ec26704c63e2272dc343204d347633a8d1c889b02a42264d119e723fdc0ce8f7092c31ccc8f688c8867f028404f82dd067d253e0ce8f3a9227244c7bf492f9cba24bc72d82611cbd24be13182671d7923164978961129e3444462433d8142027c1a1833c9cbb397475d826b1da1452e019803105cd2f263058bc896b714d41e78b5b16f9451e35885fd0a5e1d025bcc5290a5a2de289cc5291735)) (q (ReplayFast.packedGroup 6 0x6bc5d58f11056a3c4c64a87550c461b9c5c54bab835e019c178877523e64714913801104511dd6005800d0ee92e3e23b84791e3a2e2e2648f2285830a6c13082c08e3f3c84234846b0e3e3c720fbc1f503ee320c63f84d88863320c63f846908d63c742188f229713026415291f296bf08dc78b83011e210e5e1cb8c3496bb06bc5a9cf1706023c225a7c6371e49242614c829b053a0a847898f11218e3c92029c3fb1e36014c1fc8909012109b611a81df053a03cc242847f1e463c7c786809b08d201ac48e88c90f8e47b48c791f3044606c40d682e91e1209b47854b2d923a3c54079823b007a021c39191a9165a3c444358b4e965b247478a80f3047600f4043872b0f261c8c8d48b2d0b422cbc5a7cf2508fe232478f4b2f9e2a08ec07982a1194e0b041308f12965b47dc78f847f0e4e3c92592c0fb18c6395c48e823b007a286258fc01d186128660788086923b0ffc1fd8e570d5a3c6a414ca3d1e2207ac079882923da1d5423b806b0e4e16846538f13192a3c640d78f09045e1d261808f168e4f0ffc23b83ec8cc31c9c04743a1854e34e20cdc2af05aa19bc13a8b1f1bd63c44787866b0cc209741d0847f08f611f47928f1d0b9a3c8c48e85ab1e321b9c3a48a191f2e0c3c11b819b1cad2c7e013847d0741298604c8efe949308d47878f21147b21ac72b85bb1e2d24260c08f1690d703cc15582390e330ffc38c47b788d23c8238fc4db1e450006000800d0e3d125e78c81ab035e3c2c4358f0887d711a424b88290f6e47b43ec83eb1d720e0c21b8c36892f0a8407984690c461b7c51e83eb23da1f7424b855d0b12242251ec383221928e651c8f16947705bc78b4a399e1a0dfc4d1c11b12133c2c0d58f18909b2134786482582da3c5a40cc5ab070a11dc1f745bb830244a22dac5bb0b69101e20385ac901b1bf459f863e8fc3180c3008a608fa32d7c7bc4749965e2e2c1a58b528e6f2d3c5d5834b170d1cbe3978b2d06ae2d72397c355069e2c7a26cc4cf098a19c226aca39147a0d2c524443189aa13648b043ad964a2e3a1accfc717050b264bf812b1451085e37e90da840f31ac7da416b82d63efc2218f2082d7111c21c8f1e829703c4412870c829300cc0fb8ffb07bd0496167812502924014623817f024a31740a4c2cf0292163c6a241498cf20604191413f80420fda092c14b024a19e4167832302de339c0bc8cbd020a352c0d7814906360ba40ab86371ab6268c6b0846d027d05260a5814904f234fa0a5c2cf0cf20d64092413f8132397a092c149027e049433e82d1059e35143a4816b0296242467c81d502b237fc078820682d735140b5867d024a05246a2874904f236f409f82d1059e332c67c81e10132055c032825f1bfe268c10381d71baa069c0dc8d251c0637bc23582a524121fd2103c55d0ad2380c23582170e461f647a88206842f380c0d8874503d1081e33d867d219e3e041fc83d71be505261678149193a1f840bf8c8a8293081c0788149027e00f410b80850e4a1cc412f8cbb137e10dc1d682cf05a2085c0a4825f040e03c409f803d010a1c9439889bf19760b2421b817f1aae07046a743ad8cf619f43e88df2859319e433e83230262052c0ce8d451c7e349210bc2d1059e19e40ab83230cfa3cec098814b02b235140db8cf8840f19e41678206829319e41678149040f37fc191817f1ab5052633c867b07f2177431b813f024a19f416780f108020ffc0a48207042e055c191872f1bee3d7c0a584d102b233e210bc6790cf6177495b82170b8a37dc191817f1aa5085e33c8d97064605fc69d420787fe10041fc867b0cfa097c39287310f9e10dc21f83d71c4610b470f41498b421f8465a8ca502ae17146498237256e464c6c4413f8cf619e43058207075a04fc0a483f9080218dc10b85dc829304fc0788207075a09d466f867b19a6052416482cf08621f840ab8737101a32847c0872d0ede124c232846b08d232c451d8c72901b081c1d6827519be04fc21882cf0fc21cdc0ab80f10cf619f402f821303d6324c31b8cb508da20642498ca50fba16ac8f6921b1b461f4a39bc67b0cfa10dc39b87db80be0f7a39bc43702ae03c465084391f0232a43918637235232d4216846d106a3292218c13f040e0eb413a8cdf0cf6334c0a481250da60b4416482cf0c16097c3ed8463086210fc22384331c451cbe33c872e886303c433c867d19761f3c0ab87370646317c21847db81e219ec33c867d00be0f7c21b8cbb0f9e055c39b83231ebe10c60a5876f02b2124c67c8465086104fe10383ad04ea337c33d867d059e182c12f880d027e454c02f83f907be10dc65680e9197504fe3ed83ad04ea081c369867b0cf2182c1fc85dd0c6e168410b8cad1b96118c72783fd054e04fc71a47db840e32b4167880d04be03a43ed8cba901b19e40ab83231bfd1f6e10387db19591f8633c832319391f6e21b8207075a09d466f84331c82110c713472f864637ca1d6cd83040e323c01c83ad01d20b3c3be8157010a1cb43b7825f197610dc0a4867b0cfa0b4421f84471afe35e41ca872f07be35ec02e84691982125c0ce855d1baa346a3bec6790fc11cbe20383ad040e323c074867b0cfa097c1eb8637086e362c3e7846d22ad0eb61038c8f01d2025430586d5052a0194369867b0cf219f4168825f07f2177431b8d831b16) (q (ReplayFast.packedGroup 6 0x471404b87751e163c4409085c6800b00140434341847219fc002c00504450bee158802f19390bce1968103005e47140a6c2e9045d047e17082fa80c70cb4081803102363c2c04b814d1346018c79282b3056e0ae478a8f191e263c445a9832b00d2047c78e84db1e46338478f8c8708e246820b6c1d91e19047e0a680631e4a0ae478882b71e260794196801d019e0acc78a82f300d2046c7858f1906562d4c08e83411346025c08f8103005e320c63f85c902da064c3ad8759224616343fa847504be3c8c10884dd106505b60a680631e4a0ae478882b31e2a0cb40348b531346046c785809702da1edc946416d829a018c79282b3023a046c15b83411e163c64789832b003a033c78a82b91e220bcc2e48f1703ca0cb40b68e5701c600c401791fd0e961fd4126825f0422468c2c3859d1e3e3c6c1c4841d07fa00fc1de416d82da46ba179c239104a395a031c14d00c63c541588f1100d2268c08d8f0b012e0cb41798d3907164a32179c11b1e1605340318f151e320abc789832b05623c440f280e3065a00c48fe824d0bd60bae8d18f1e80c7018c7888f17023a047c017830119f208ba031c14d019e007403182391492395c2138f1c80c72d4c2668f2308f227144d1806902363c2c04b832d23e647b492a918f05d63c742d58dbb00c50bae4d1811b1e16025c196814d01c6047c08e8031190631fc17583f90b810bae96b81650b4200fc681414d829a3c62114c47d1e3d06462668f22829b046c785811d020600bc0a686990eb20644242847f04523c8a0c8c14d023e04746418c7f0b6a00c44dd8191221a3c7a0c8c031029a26ec1c5811b1e16025c19681ab0b963c44034811d023e0e3492a91230d324a9c3ac8103005e320c63e8c7f19be18bc78986df0dde0794195835f0fea19c40c8819305e60bac2b885ff110526ee08d8f0b0062047434c8759020600bc79191a304533c7c643832b04510e361c68f2308e220666708f1e8e3f1edc78e46998716046c78581ab0b963c440348097065a1c7c2c6438d9e4211a426d8f1c829b05341c5cd1b1e4108a666f8f12829b3c9408d8f0b0356172c7888069012e0cb463e8c810d3234e492a91f3231e47b40a684d11e3a16ac40c8c4f07de3c6c1fc8015071a0e2c161822905e60bac5bf8f170e26395c41e80810d421aac4dd46998d321684792811b1e1606ac2e58f1100d2047c08e832d006200740178c8318fe19c42bd8cdf1e260d040f2832b1a1e1fd4126825f0bd63c7c69c8a6104223c3c88682031e461be43738b869a73047408d847908ee3c8c8968f1c9a1f025c19691fd171e4a3266fc25d1b1a095a2e5c74919bd171e2e385cb0ce133e663f8c830d32431266fc02f04550cb61968cdf1e49014e1ff80531cad0cb66878299005e0cb2647cd8d0b4a0d02645c46d055a47ca426cf19035e2134784467f847219fa30dc61b190b06cc78c461b87fe346c23b806b054e02642c687bb05ea44543919299190a186c2d58f111946222c78782e9007a021c6458f091da21fea30dc099054e11dc0358d1b0c3532160358d1b05ea4a64647445d87f647c21f6cca7045a3c4c0ee8249854e0922154c45d07d101fe4e282a907f23c8468d83ed1e3a01fc78880e108023c6c42f84c90b4216f42688f231e4a3c2464282ab17550aa679082a908d63c8c1f68cb589923c72154c2a91e192eae5d58f1885533c8468d8cf900fe3c440d3858f036a395c7858f19012e0aa496b8239196a2d3c78a4d1b81e2271267cc5a107da3c74790807f1e2201a40d380e11a3633e41fb8c0f07263c7c04d8c6b02c5346e03f8d0f9e220aa478c4d0390be3c6a67cc3ed1977102c78e43ed99760fb2669c3fb106932ee7868f2108d201fc788858f036a395c7858f1901e20622642c4751e3a11e42388f251e3e0e6c2d64c5389a23c225a9c0ef138b3c342c78e5680ff10c403f41f58b8a08b203fc07f1e4a32d472b407f99a607ac0f98f1303ea01fc78681b51e160d0478c832b0c6e17267898f0f1e2a0a3413089c480ff033406f85c91e12314c03f8b530456007c412c825235d2d4e2e48b5298a7172478480cd01be055c6298e57235e007c3a4822a98a7172478480df196a3c9478b8c85060222c22e4c0df19f20ba42188e5700fe32d40408f251e1a32140da81b903d632446298f230b92168478e87fb08ea32ea67cc0cd01be08ac00f81eb19f2055c8d78e57196a32147924cf980fe10c62c78f0c80ff069c06f8e5700fe32441168ca704623c3c6428f1305d22d7c7928099054e3c247908f0d086203c40da8c531d2901fe03f83ed9e1206dc786407f8b7e3c942e28f1d08ee395c03f80df045607ac7878f1707da174418d43ed9cae3c5c11d8f15028b0dbc786407f9e3a3c942d081a705d205143a7929907da0fbc03f800f00263a5466fc2ad1e31334e06f832c990b3c3c11d8c8499771d3c94c83ec996b3c345c781b7036a3c247858f19196a3c4465d81889997134478e4cb59e1a019c65a8cbb81e23c8265acf19055a06e479186e708f206d47858097034e037c2c682f5254e1ddc31185a10462329c174835f1e2532c61ff8f20994b003c78983ef0b42329a650d09701323c4a64ec2e90455324e0788164991f168495e4c8b8562328c1188b5f1e1d321631b8f14986b3c9423680f30b420a642688f0900ce) (ReplayFast.packedGroup 6 0xa8c2188e571e42346c78a8063002e0194232848108f6120c7918f1f1e4a32142f5809904e105162188e5702da3c5c11b8f0f1e2a05140cd416d9e42346c78a806300e6005c03f81f716e605b4232848108f6120c7878f231e3e3c940ef809b0556321416141f79e2e3c8468d8f1500c601cc00b84311cae019403f8f1301320a8c77a9227231e09240fb80e508ca120492a8c851e4507de78980a3115a07dc78f42499e26026468d84311cae01941598f251e32213464541f78b7a3c942f588ae82db3c8478a806300e610c472b807f16e61cd423d8f1b1e3e052e01f84010295018e0318f1d002e10c472b807f1e42346c1ff846902da3c7c8fb91ed0fba07dc78980a1103a3c4431b84931e4a31ac15583870e6a08dc787422985d228e478441f782da3c7c78e84311cae3c841ff806300fe08a478882b119f607dc40e85d321a23c92114c0170862395c151810f109a3c5a0b6c06300fe028c40e8f111e423c742188e570c6e3c941558387046e3c3c0b682cf104e44fa0b6c4311cae18dc7928f2105560e1c11b8f0f0c7618f46418c7f03363c4c30d8f2302da1b74140820f22d616742318c3682db10c472b82ab070e08dc787819b1e26186c79184691a36005c03f844f1e36280c0ab856502d9066e1578dcc80c73c7400b84311cae320c63f846504921b5c36d827705aa18dc7928f2104523c44244914d054e170c2e985cf07163c7c23e8f230c363c4c0cd80630ce10e2e2188e5707fe346c8fb91ed0fba1c342498f1b086e12ec1eb422984be11942188e5705560e1c11b8f0f04ea3c4c30d81e504510e1e2188e571a361c6216ac2cf04ed0a9e84b8841052909de80881451e2d092678e8c8318fe09dc808863b049109de31d825f002e11942188e57190631fc31b8f251e4218f436e827705023c4c78781e10c3608a61d08f230bd608a2124c3711e2d01ee1ff8a18802f3c8403d86371e4a005c78885ab1e3a16842058c0f1e3e11cc04d8073055610c472b806500fe320c63f8d1b04920abc5b9855f05aa120413a82770c7a3c8c78786dd046e00f415391b702ae257c78642a783623c34784856b1ad5092668d807b0c6e3c9400b8f110b563c742d0840b181e3c7c239809b055610c472b8f1303ca077478d839310be3f6c8088f2304be09248918d5518a507762398401070d01ee00b8f110b4218dc16582cf1e4a3c8415585ab1e3a102c68d807f171e0d842188e5700ca01ec60784811e3e3c8c04d8f190dce06cc2c682f5254e1ddc1ad8c57064a4054789418f871e021a03dc07301ca00b41fb40179e4216846538f1300fe18dc79282a701320ac467d82f31e3a10c472b8ca31e1e00f411681dd08ca01940148d1b0c363c8c23e863b1e3e0e242f5838b2022097c8a683ed068a1e043c391fd22c6005c03d928d1e16063c1c8438b8862395c6518f0f007a0ac411681dd1116329c0328c8318fe34344f48b5f1e123c5c1d490c90eda3c2a179c2b1020509b68b0822c80a711a41fd881a800b3c7478880051e1e09b4792886b1389001614e806b1a36119451e8f2508fe121478f8f2301360e2402991a5005201fc0d88f0d1e12163c72b88c90f8e4a648c7872d011200140ab82f284db0aec1368e57165a3c321afcf2508fe3c7c2428f2300a60e2404d806b1a3611940f98f13053632148d2432d9a360ad415c8f191e263c940d7809919150bce174815485d705bc0aa84c709a63f420fbc2b90b7e33ea08fc393080d040e2e281f70459018e17e8f16805300c41af8f1d0052119423782ea80533c84786835f1e3a24741798f2502063c8c014858f1cae018c784832d00ce0e2c2138497105900a61798f25023e3c440818f23004600a4786858f20b2395c11c8f1485e7018c784811f1e220e2c196835f1e3a16ac5d5411f85e6047c7858123024233e2179c38d05623c545a980631e123c640d782b51e260264179438d823e3c2c0918031003a008c014802f190631fc115822d0b722cca0c2c55d0921040e78c835f1e3a040c0318f09071a1fec3a79299239a061478881b100ce0cb41c591c5171232921c6c1851e220ba4031835f0a72047c7858123005e216c117418580c63c241c6835f1e3a061479285ab00c63c240d8832d02060e2c3ba91c4830b018c78481b1065a040c1c58185084f00c404d8818830b0e348e2414d962e423c1f7411f9e32053408f8f14829b05347928023005201fc159838b030a039417dc0ff1e1906160a68f2500c63c240d4809706be3c74033832d08ca11fc17a8f1f1e424a641c4805307d1047e5a9811f1e22018c784818906be1c7a0a6c38b00c63c2408f8f11071a0d7c26d8f1c823f00bc17d811f16a6100c78a411f830a0bec08f802f029a109a08fc35f1e3a018c01784771e4a0ae408f823285f70e2c2d085bf05f60d7c78e8f2509b711dc213c0631e12025c0d48103065a471217dc35f1e3a3c9423b80631e1206a404b8067065a00c401782e905f63c545a9822b05ea038c94c91a31e3e0e241f7435f86be018c78484270b8a136a26ecf2108d63c8a26dc03109b6102c1fb44db86be0ba40318f09005e038c11984279e220e361788f1886bf018c784832d02060d7c232848108f63c8c78f8f210362026c68d91c486bf3c845c58d1b0062102c1fb85a10956018c784832d0206320c63f81b108d6)))) (q (q (ReplayFast.packedGroup 6 0x8ae35a889884530e8c21942258a6a39b2111c6090e0e437a108c707183907de2fd8c48823729bc686811b194e0c3a0fac3d10479077632490e283b32bac0b6c1d9100e05b40ecc68115e905b6312816c8337184414682970db60d14905845e8323118c22f8189872a468a0b6c68310b230220a2c0310a8d043e0958adc80ff1b2c36c837880e73f947d481591dd1018e0da90e680a70b2c1164037859e0de2014c60f0b3d005e122832e802b19b432f8306802311ac0d987ba801b015c6a8400b88a20702003c11503290016027890480033c34002800101fe242478a4005800200143db8f1d0016001c631400b8862002c0808000801700145c78b4e800f11ac5c54005800201cc00384311cae001411d8239002e3c3c0f58f10800b000407384311cae01940028f091e3206bc00591f3244e47340068f1105e2014c0088d40801b001c0028f091e3206bc2188e5700ca0004073800b0f761c8c00a8f1b019e3c3445880371e1d002e0038f19000a3c2400080cf019600a404c809b001a3c4c78f800b1e1e07b466d8f1b002e005439191b100a622c4788405385e2088a00bc001019e10c472b823904563c4200ac0010862395c0a280628017001c0028f091e3210c472b823b00163c44178889680173284003cf19000e3c4400b80531e3600a404c8f1303e6026c78f80010196336c787800b05d200147848431002a3c5408080370e461d146a040378002034401b40538002014c039c2fb1e29014e00b809b1e3e0264789800100a6018e6318f0c80a7018c8d481f30002033c65381f500a5018e2188e57080200040688c8318fe1f646538f170b721a6c17e86711d7210dc7f14017800a3c240d7800101ce033c2188e5700ca1eec8f9872323da3c8400a80171e2a3c6c0a2823b1e1e35bc64880539e3a16840294017800a3c240d784311cae019400080e70f761c8c06880cb019200a46418c7f002a3c540808f1705fa0c0c00b8f0f006f2c944778f1c802f07ac1cb401585f60002003c001000a3c2410c8f1901ce00a403f869d03120c3c78582dd22c5001600082fb1996001c39191a9002e3c540028f11053a10c472b8001047246c40148f21020211a41f4801504460ba41bf8f16802f10c46588e56800f00a403f800714760552003cf15000a3c441748191053a10c472b8239000211d47868c63123a01ec1a08007125a1de2002c02900fe28ec3a48154800300040028f1d021e001466540019e42018c0028f1d002e00dc788829d0862395c11c8b53005201fc0398f1b007e10040a2816500021c8c04d800d0b4246c478f8c0f04460ba478c82f11e1213c40aa407383363c4c0508f2100c6001478e8073002e00dc788829d0862395c5a9806500fe0e4c0b691f301363c7c23d80e51e320adc61a80051e3a026c78f847b10bd05b60cd8f1301423c840028f1d00e6005c03f816d03b20fdc0728f19056e30d20ecc017006e3c4414e8b530862395c0328063000a3c7423d8f1f013608e4901825f01c6066c7898c8318fe131426790ea83373c8403180051e3a005c01b8f11053a10c472b823916a6019404c81e514c232548f985a122461d5490d81451e360e4c0b68c0f1aee3c7c79285eb19720934310834f1e3105b62188e57002e00dc78882391e42486c0a28f1b000a101478e4145807e100450c410f89923c240d88f2280c7137465a80059e420f8c00b80371e220a742188e5704722d4c03f886b000a0ffc2348f2500c63c4c05082b701ca01bc784810f10d2040a087c1af1e31018e0318f18820701944164063806e3c440f2809908d210c472b83ff002e0a7411c8b5300ca20b423484311cae0ffc00b80371e220a7411c806304461de48d887230cfe001c4964063835e08a201bc01716a610c472b806500c60a6415c82b51e4a3c4c78c80991e4211b40818f1d07fe066c78781eb105200dc2d086230c3e1b9c2f58f231e3e31041f5845d1e3500de00b806305720aec01b807f1e1a3c5c355817f0bba181c372863f0ada0762081c0371e42018c15a8f1305723c94071801716a610c472b88ef0b8a3c6c60781dd1e3d00de03182b91e4a005c79082b51e26026478c829901aa2d4c2188e5707f2066c787810f19760fe42368b530862395c0a285a110fa040c0f580710862395c0148037007e00d478d83c1042505160a2816c821f005c2058f1d021e3c6c2188e57002e3c5c5a9806305723c9415a8f1307f2066c7878f2108da01941c281f710fa0c047848225065907de2188e5700ca00a403f8c8318fe16842dc87d305d647b41968f08833700f411d80870e561e4c160410f8862395c11d8f0f03d63102081cb5d02c9018e79080170862395c03f81031e3a11a403185a10b7e3c94150814502da08ec7878f17105222c418086231e323c2437381af1e46043c78f847d1d2505b65a984311cae01ec01b8007007e00f43e98f1b1e1e1f1c2ce81eb0f2633c410841458862395c39191a90e4d018e0818f1d002e0aec2188e5700fe3244787803d047601ec3958793165e08b41af8cfa802f3c54031801705e63c4200bcf211e2a018c039807f02da005c23684671e4a3c7c15980a301c9005e78a8017028a3c4c1518f211a3610c472b8065033602648f992270f1a0ba478b802900fe3c641788f0902de05520cdcf17109a3c520b6c1451e26) (q (ReplayFast.packedGroup 6 0x2bda44bc67310250c7627381d509c6009425184c12056221c1ea831d11b6225a18ec4e703aa138c5428a7d14fe0c74246903c912f128c7e38c5b14d62d2442d918501c206f41fb8b848f6f14f43db48838d52211c3dc86cf0c3d1f361d18623868a20a45bd8a9b14f22a6434e83450c462a7c71d85390a7a1a4c5524623868a1b3c3418b690a7214f437a8aa487470d1c1a283a315220ba441486cf1536434c4d289ef108e188c41245e38aee37621d1c829068e350c3e68ba3155a063424e82d90d6a1a1433988990d4220fc3ce83a3066a178c0af47cd90520d1c6a183450d9e049c55586850d4220fc3ce82e90d3e139c27181d5063a220c3e68ffd03324614744801d019a436c0468de3134d220e0c68aac90d7175c5764869831a2bca431c71515e51ef63de8ae890bb1384098485b8cda218a414c4ed10510d6606a835890af44bc4e5484d81d233da420c10f131d20b64c2812b152d20a6420882d09d613841a28829130a0e5c4cc4829909a215c55188291531215e82d839715e521365738397152d210627083450d9e21344208ae8909b21344208aa4909b210457a905b133520b627084eb068e20b43678ab910831a5442b48338bca057a416c347155a2aac55b8987105304ac9274827933204ac5734825a0362a9240ec80122b90d2e1a5909e903714a47614819a00220047de480f8cda0c222e0c52d22710e761ce85c08fff17ec58247fb9b022dfc23147f78d3e17723facb9d0c2a2e7a375c15f15462adc5898b0b0d0e185437545c78daa1b1c2e3830e8e6f1cdc54e47d38bf6057a3e3c0911bc51ede1a7885c8f17102c26f47378f162c1a397c72f0e6d1e362fe815e8f170e5c55847898cc6196c334866f0b351e1e2ab8c668f0304840cc477794e6450a3bac51f125110c6343843082370b8408d476d88da3ae23adc5290341108e23784228cc311a4669416d8aba05b20bbc0fd0cc100160bb80048eb314d4781475581de40ca3a7c0e921510ca616783288e9300e487247198c161c6239ac6951a290dde1fd83768e4f182c82045258a4a3e6238fc6071ee90b8e2fd88ec83e707cc1714719868e3fca377c5fb1b651a6e1a1880e889715f422546998a3e2962323c6091d0918e607b8a468c6719cc579461b80b645521edc059072a11441ed45e9856e2caa2c5c1b30dce17a22a3ca3f215d057e2a38b110d2a1bf426e8b0f02be2bec38d86f5161214e42c5454782be2bec30d84dd0a8e2c3a2dac5250c8e226226ec4dd09e627a44cb815f15f614a42da42f98d160be2311c7b90d2a1886614915c8c3f30a42b0461b8a7a2bc22f5c40b0b5916d62ed84e5158e2b9404085b48abf18945a845478abe057c2a38afa8b97182c167838d1fe51726294873c8b87329c19c45b5876a04ac3a9458d899a0c3a029c0531f3d162e2a0855f82be14a457d4547a4c60c5225bc533083512062bd8b7c88e718445a144658cf637d20afc47302be13ac587415f82be2b5c29584e9158e0ec4276899708ca12043498b090d061a8441f87e3096d12062a38481161d151e0af8ad70a5e33b42748ac70bae174458184db161113762eb8b0289b719d42b986012222241a0afc4eb161e12042758b0f02be1c1c2328ab50dea195434b8d59092e14cc30487071276009c493845f098f01646a8448196221a0427084ed15ca265c74f8af082bf13a4563848119da2c440af851b0a6214cc5728ad715e20ec45d3849d160632dc45284c714e9057e240815f1621120624088f711e6119427484db15ae2b1c3498b090d0614c45728af10762298a240c8f711e612042328e988903073c24044db8e0e14cc24b8d2b0903071c879415f890219cc23286af062a20fc92b87e302be136c56b8497039a13844cb8ae5025614b46828af089b710dc297873d14ea1804664867b160512062748ac70c0e18243058b0315ae28cc1d984db090220fc4058e8689b7181c581860915ae13a456384650d262c242b989070f0a21148ac42118cfa0842263c60b16220c5441f87e3098e2b5c2998459074e136a263c4c709b7115c578415f8d722e340af8aa1031a2bc2263c3b107722b1c2ec8b02892f1c1c299856e89030c5458844658a9a15444f484eb161e1c1c240849708ca21243da863f11e623dc89f8b45156a49cc51944978c2613ac58785390a9e0434588448994ea2262241c0b1085512062a78b110c0e2c0c3048ad709d22b1c2758b0f09c22e9c572447389c22b92232c3150a9e2c4222ec347089f1c2401b44318aee18542d84273815214bc3c48272884f19d433b8bc0880f0a5c146834521c1101625f830287db452c1ce43eb80ba12fc82f43e388da3a921e8c4bd02610f060c6834b0e2a2cc484f43a985ba2dba1a0c34119e50e8e35a82d924650e862348492872f0c5442487b51fb10e4630a8f2e871b083c109860b0d4d0e2e31c8632870f17ec7ab437f842e2cfa1afc5bf20f50d06380837b06f24164379418988fa0622197cef9087e3bda196c90b1fd90c0e02e87f707b90bee052826319550bce571812b13290bae07b80ba85ab468c22d42c380f611a470042c196da1c5215ac115036a0652159c0f7055f015405b42a7854e139458942a7962214d456d8ced0bfa19cc28d88c084ef1a5475742718a7a1ffa126c51d0a7a326c28a424980a2024211ec78b0b15) (ReplayFast.packedGroup 6 0x28e606d829490ef28e443b8bcc8ecb0a3c3b2829294773b340af4a3990ee17f45dc4a3382a204b2501c91f090a2d424f4c1ed1a1909ce302827293971abc8b449c58d5e1ac460c49bb8a6a1162430c8db0ce11f26296852f17650cc61ab87c90a7a06341988860934f109c56549a38bf6400a4cbc2430651256629e8e0892231c2c4884933993e096a496c2dd037e06f4647830e8ec33a241874427884e13943b0492986861a5c48f8b5121da3432241c5530905249e1228e68901320243bf8e688b07128c2c1491d8a4614bc5da490b8a522b02484c52f0a522eda483c0cf21f124162ab80e48fcb1f9447bc8f7087e10e47b048f7a156111c7b240cb819630e421c84471ccd1f967b390b5088642b2349c69b037a1a4a3b0c71b0bb91c5e37986630e291a4e4fd819505ca1c5a213c4271579137607c80ba884f1a4c2138ac30ec217ec26e47618a5a2a2c39e87e5157e132c2798896803300643b047cd80321f321a0c01906811d5e00c87568c37006430d435980320d622c1c0190b050dfe00c837e91e7006466d480d80322032477c01916911e0e00c8782842b006410a48ed80322c8a163c019058d237e00c8b3e91bb006482c48db80323f1a46cc01911b1233e00c8c72918300645a248b180322c52457c019227d039600c80e4806b006401a4693959221642138ac30a5a1f4c545873d0e82495c40090d322b21a4c29c915d0e362f2a349c6fd0d263b9c59a48ad902e376244bc12b131121de30085fb1775120e00c88a90c121bf42aa8b450c7e120c59f449fa1c21bca19bc68311310cbe06d86dc827b0f5469984c082772f0c6028bce81b3182487d40cb865e398a00cc13d003101c61c283ba80df0e1424f40258c121cda00cc0190049008e2fe8d0a803313c443b801909d204ec0ab831f09c6008c46788dd20b6237a011c07100de371a00cc4e901b2032c0118019066e055c2718e1686bb08d4628417b82f60d72441cf931ce608dc7c4486387fa412a41cc46907d11f7e3ef815e906f1acc83048338c220a5a416c0bf01090cde278887684ab19c419b825486830d0c53983409053411c2ee481d994e22aa1bfc37f04ed204e21f87ce900730342f747ff9e9206747c147cd813e38b23e1c0a9000109861308f4a8f67036c14b42a980a21ecc04780cf192207ac957400f9e66003c15447b79102458a23bc38508ed1d5e69e875688ef01ac23b91ee8f6701440f585d904250cb6485832d1e5a111c7fa479b80a2084a3c7c7711396167a3c3c455148d1d9602b8212885f11fc2174761814225623aec3ff106d1cde33e88388e2b0d0c19c468f93da19461018a368bcb1abc26d45c79cba00021f2c099053647ca11ec603057a080c11e431d88be0f9422c424d8ae6241a087c3a310b5036e12684e5068a20a475680db152e176c54986770bae2a741c3815e81b7093427280db031a2b74279824d01b60634414898f068e0754256812b02623b3a06dc24d0e2a20a41a28347063a13cc29c84e50d1e176c09180db02be075468985db13123ab4098898d1eda0e1c2eb8d0681b71a3c2ed8539024617940ea84e502623db4179810f0a7a07540988f6d021e176c756882d0256171c57480db02be19442eb8ae08ca3184c68b8d1309b634744098acd08320e9c52545e595362bac279899109ca416c56f4123833246147448123006203841fb84de863b09341a288290bb63ab40af831d15821794320c5d715ed179633a838709ca2b7a18ec15f1a5a0c742eb8aed0cea17ec45a431d863a325a1a5c67510250c763ce87ef18221f0c28b86410ca21d042f2833509ca2a5a126c8291d5a09341a283470db61b1c57e8ab715e62a8c0c6873702be1d743af879d0fde218c1a58c110f86049c5738641063a1ffc499475d849a20a439b881d15f9064636d86d903211cde41485390d9e09345798afd0a7a2cf45894715849a20a42e88afd15e61c5429c853d0d262c4a38ac24d0ba20d145518af3031a0d1c55b882915fa1c5462583318f3a1fbc19886510f851c565518ab7069e1c6c5894623893a1ad45b045c7957a416c4c443938d2a0e4c3c383f68a2b0f9c3c791f48783066c31f42c18dea1ee429c915c849b20a41a286cf049a2a6c54c82c1100645745d48539167a2a92160c24d24ae434c311424d90523ab41a3824d0ce61b3c35a85c7155e2bac1e0818d0e2a0b04542875d0eca1a748a4879b0f663f6457f86f50a72145428b865110660cd22e3c8291d5a0d1c12685c7155a0e5c44b8af48d331a0c57745c78e2a3a0c3b0444181f6107a1d1c199024600c42e3424d90521cdc126869d1d5a1f341a3869908822b7c44183a28d333ab45568aeb072e220c57a444190523ab43e686b50db61b640c686991d861aa441f87e30fde115c58d83a70882106422c8ad08d331f340c688291d5a1ad436d86d90f6e3b0c354883f0ebe1f8c3f7845716361a641d3844108322b6c3ad80a508c11ede126869d0d9e1aa441f87ef185230421d1cadd15561edc574424d87461cdc5408a8310522a143e6818d093a093454786951d5a220a39bc8291d5a1f341d183470e6e2a145418a7b0f6e2a3c44bc69511051cde36386db068e0d14414869f024e0e8c18e87368b8f1a743c091851d1203840de8b850b8e0fda39bc4a30db6130434e83a71d5a057c44b87371106))) (q (ReplayFast.packedGroup 6 0x2bdc580836506ce087c2bb8dd9044216bc1a992368403139c60182008f831ac445185fb15c1170645e8b068a27041c27687c1020e139c35886850b82223c55c86a1113220fc41e87ef21ae1fd428985cf1125144e2ef8aaf0a262ab23facb9917361fd405c488f89ce1a142e7888f0d42224e42287a31566178c4ec488f8dfa1a542e086130de214e455586b10d0a1a8444c883f0bbe1fbc48b8aac8feb2e842e787f48f83041c27686ff0b821ac43428d2f11311d662bb86151bb1172608384ed0b91179e30585e68e4313b408345c98d0a172486988470f7221243da86b10dfe2f7444c85fd15a2457445e85391b4e2b6a37fc4e7020d17265ca86b10d0a22642fe8aa88adb198c24f448b8bfa33f2197ca0113a60a5a17bc6b10dfd08ae35886731d9108063428fae82bb17644c94127917a2ba2083c15f020e260c1008107024e057435488490f6a49cc50f415d8d5220fc35889c30bfe122c270815c824f041c34f83210c16049c098822b0cf62a040958f79199e07542b5856d065d08ae354883f0d622a1c3ac8a8082bb40044f941278d3e0c84093860b0455049e2e481070d52211c38e86b10d3e0c840ea815d1d8617f42ec89d514fe29f444381270e41057633e860b04be2c0c89883cf0bb2173c17b822f024e036c81287c102b9172633e8107040217243838531127629e41cb8a8f0e361a7c27a85dc8b93041c2e487758bf62a1a2e4c6a924ae1ac433985c88917206c4fa420194f6041e10086850d4220fc358869f064219cc48281070eea223c449897f0bfe451c800898b09162632449c6850d4220fc44988490f6a211c38e8673228e49cc5138a2501020574164848b8c0e122c1a4913500f2009e886802691271ac44e085ff1146148c4f0488f8eea041c34286a1107e1ac451185ff09c240045554775820e1a7c19087750cf61a14350883f0ce6451c6a189ef10b22a9456d853316751dd634286a1107e1f8c4c3888f15561dd4556488f8c0e08ae06d848a820f1a1435088490f6a21143d1883f020e08ac447927313de173c5188a370aee2d146ec488f8d6219cc4e086ff13c508ae3588aaf144617fc40d410783aa181c33d86850d4221243da88470f721a7c190825f020e09241158ea90b9e140c43e80db204a1f04443888f04720d9a447c9e313b62d8c4ee422b820e092434f832113b207544c38dc5154d041e34f850303aa181c34286a110921ed434f83210456041c06d8367203a0aec11a828f212e4092083c25f0d0a1a8442487b5108e1ee44f18893111e34c4083836684571a7c190868501b627640ea8a49155e2a44294822b0bfa35244dd8aa894931a7c19086850d42036c4ec88470f721ae44dd8aaf154e2d8c55449bb8b9e2d6c0129131198a18f41178a12920b176410048d5911641ec31f48398c6e09da3e0cd49097a12fc36e90370c7a40f401f902f0802128611c8b14891714c410884a109150ebe30580cf05a21e2414742018d0a1a8441f87e304020ebc3e08d0715c2132c57647c18d0a1a8442487b5107e19cc33e89e5120a14d46a18a9d24e627bc5a18a2e8943104c06343af84021a14350883f0d6217ec59c90011491080634286a1107e46243f1880b0d3e0c845588b1d1cf2248c02589bb026227644c388d51556080409589250a5a0ebc2598aa70942102c3888fa91f4e1f0441c49bb8d0a1a8441f880b169a2ac449183a70bf6182c2708aaf1c7614a429c822b09c62a445a7802713752d3e7a28aa8969b2ac473c8b4993b2080c511448b8422199c06384c109ea3312083c29f22ba14a408381b309151f9e68c87e6968b184c13b4b43960e2cfe37e893a94931ac434286a1107e19cc89089ef14912ce635885fb114613847564a4995d2216456f4905a28e2b4a3f8c55912091d662fd90008b93172454246ff8bfe4482110c5770c32088235dc3110d75190e383863e83bb190c0ee414983d60522252c6ff14910f46252875882e705cc1e841118d8e1b0c14b811105291e0e3588b3884e3147413843e385420f8a35dc7090f050cce06f87f085870ffc16141f78d6207da0eec6bb03b90bee15d82fa8293007c0a442a58a420cca0f3c2a503cd14962fd852491db29cc4764b3b8e0e24ea59ac523159d2cce3058210966301dc893818909bd2cbe8168ec2965b14a42978bf0964b1b2c367828e85070a0c6124b238a462f6a58bc52d1ed52c5614e8dec8def156437b4b118d0a1a0c5a64a63868e182c5318328961f085c0ca494f9ee6253c7fc49fd8d6a1ac44fe4b098d0a3f82581c5290a5e2cea57dc52d0a5e2f92504c52f0a5228222c5c4790b152bc62ff8c1894a303dc1494a4d95e229342fe8a5095e317fc3028bba95cb184439b448b8ac6123c24592028b0719f42c14ae389ce0c7a56bc41d048a02a47ad44b78cf6183425b4ac782620002535ca63051d04be6538a6a823304640974ab58c5a3a8a550c60f19912a5e44c8d85170129ae11682b1051d298e7b7829294c3236c62d4a59856243220ebc0d101c2075a524c6970aaa1bd248ac5fd083a3e8a0d2d13b1f55041e35088490f6a211c3dc883f0ebe495c339852922ba158c3d8836508d603cc0d9829f2406058c9468605015224548d6822b106e06940838192947f0b742e18bfc947b329c648828e861b19cc45a426d861a09b22e5c3470b95) (q (ReplayFast.packedGroup 6 0x1c2c511867b19da229442b869d074e0c445bf807709360bf416e87810fea2c3434186a1107e1f8c591856b15f70dac5f6449b99da19c424d87f515f62c3434186a1107e1f8c2588ae896471d9c50747f58d020c5441f87e30fe9201616e8a6f1d12201212ccdaf04b10cd616c8334960713b44c54a8f9606173c5479049045e012434f8a7502be0b3c38c85fd0ed227745098b17863e2c560bf8fe896072a3c571cee515212a3e2ec8a8e956703f414b4a8f95660124547869f0e320ca41678a01212e2b8c5094ab389c2278c4ed820113b92a465458ec2951f19cc2708a750d5220fc58c8a8b0e812a2654588988cef071c33b4a838c1e0a5a53dc2c1113129e68a3883e8a4732fc291874094d319cc3a08d850d622ffa426d11f1099298685190a707fe3b82053c2ab014d242654589091d85295e2c78a12855f02a456d425d91a60abc067825c8ec31d846c64a5593f20c3a524c9d320862f7a522ca570bfe2fa2511c0bb1f7625423fac2db0fea295422b8a570bfa299a505c7ab1d8521ee5f9887a9393180430189c8939f273c3028a0a91374134836488d911a226a4fac73908b527ce3548ec3108e38cc43749d9882627624ddc6371375276636d86d90e72118a4e8c8951d8526de4db841d1365273650680a913a1270e35b8e969377040446f4809901239e2482c33b120a1c3a141c05705050a960c682a4934b1adc64f849e92d307243f848c78406231a456c57520d622b24a8c4dd0c7d1fd652a86050bfe115c5f445639dbe1fd42b148bb85520c1a119c0c9011904ee45d813a825304a41194435886a1bca4a7cf771d4e05647e6493d88c6015405a845901a217da49cc2db0d06254216dc67311321a8458b852d05b620fa03dc03d00f524de2e38f86924702d407c892a90f719cc6c288990d06379c5e9887b18291f863f08922821f3eac271810e92573eec321492397f2181453849198cea338a48bccdd10c739dc2008862920b037c12b833891d32f545de841d178d0cb60b580cb02b20cb2471c62f0c7d12be75488e3206d0e9633783a4859b1cfc1668cb70f0a12ba374c6af0dd1234e89b828e917723a44828c06912b234c44a88ba920b0ec41da8bf691d30ecc1da8be29187230c122892a91c70ff481c45238a4614a45f348c78cea3ad21d5c3ab1d5122f6303859e9127028c04e87e5126d223e2ce85dc90db21b40188432904b15442a688ae8ecf1d9c71844d589aa286a39bc8250e6e0ff420090be904b42f477783ff21751f064898e3107fa3d0c3e048039c263ed41fe8fb88feb10041ff9098840f383473f416b82d6081c7d947c19efa0ff47bf42359cde08d4738479580620f723bad2210a091dce303857f0b3d1d9e6888237129d1cde77883fb1de51c5638a8ec68a973a3c2a589691d211c86649816501d23d9a38ad08107fe421237fc2cb04ae1c5233bc1cf11bd188e1eb83b68c3f41c41ff90728bdf24f449b89191172238c49c43ab875640f22e4c0cf01be074a13ac275185d170633b86228b67200c73c4579807600e400045639db60fec76e454b88020ff47f845478b4614341fd8544876f151c1db8e4d1dd1144e3068736874b19b41d244d5941a107450844b38a5a04ac1da8f3d1249123e308818a876f38141fd8ee28757100481b43878cea0e1a1a8c8ef14c10b6e8a38b22858314bc59a42218a5a148c56e421f901646244918cd90bdd086e34b8df0840339f45b1404982be1c8402441fb8bb22802094c2b90de5012609480490a522a12094c049150a1ac40948ec3009217fc50f412984be1bfc0fd80490d5220fc422884710921f8c3d187b90f6a29ec46388cb150245742ec90231a620d9c2358a7d091e0a7c0d99203040212c425983b707560fec09485cf233e2a242bc821b0d0616ca100c49d150507ee02486b10eea3b0a024c04902bd041e35a88a28093144c083821f09ce012410084ed044207ec26a89a483f71a14350883d0f2a1a542e786fd03f6291453490751399088634286a1107e1e7435885ff1e6e2de445142018b92144c10f804904021a1435088490f6a0d9445e88248403036c34a84b70b9e1bf434286a1107a1e540fd8a9b15f241d44f141fb8d0a1a84093c2c1108d01262898107009213b409382010bfe27bc51b412789ce1a1435088470f721ac434a86fd180622642ff8621145901262e4821f0d7219ec34285130d4220f486b80db044601240938aff1c4a1d9a093c67b0d72036c11186090d0a1a8442287a30b9e1bf439a821713c62be4473857711823ec46ec4049820e1724289821f024e088435e86850d4221243da88470f7220fc3f1875f0bb21704593915d06ca0d9c45e856303660d4447f8acb01e611ac17a87730a962d9424e84cb00920eac09485cf233e2c3416d81fa8b831a1435088470f721a5437e862086a7036c30483530b5f028404e8294824f19ec35c80db0446139c0938ade86a7036c30486950e6a085c79a88c122020392093c2210d7a139c34286a110921ed409386850d42211c3dc86950dfa187a110c67b0d72036c1118200843f041c10f84ed0d0a1ac42738c031476226210fc10709da041c2e485130d0a1a8442487b509ce300c3e082010bf6170406d85e704be182434286a110921ed442287a30d2a1bf439a82171e6a2304072863f01ce184c31288e911d6) (ReplayFast.packedGroup 6 0x1f8458c8a908fc313843f047fd8d6217ec40d47e18fc21af457147e182be17ec54847a98c021e366c28ce91d851e062d085dc8ebb1e34569467780fe1b922b6c1f90ad9077611c81dc8ca31ac448a46218a56206212ad24504a9162e156858a866f0b3c53141dd88d21d72083c10703ba1c6419b891f14062ad43c08fe889ff19f44ae433786f6077408383290e321a7c19b82cf09fe182c1a386210c2618940af89a3108a3f2a310cc0b020d13fe58c8251153a2b4c54386b50d0a1e3444c433786e6302c3128677188a0c7c27f85dc84a309447f48867116218ac605410783ba0dec3fe81070ca2157c52d86210f5228244fe833713cd1ea652d855f163234b440e8337146118862af891f0d2e29bc496811b0329041e0ee837b0ca21f8458c87a90c42275c08389d48f5319440ee8b190ffa1f843d48805103b080c6574805943e1a1444c8caf0d6a080c51047fd83ba0dec32887fd0abe2fbc52d8a890d062c023fec65103ba1f841bd8bef145e2b4c5438a9d0c0a041a3f0c69f067a0d0c38086950e6a0dfc10b8341115e0c7c0e4837c8ca30774432837b0d3e13a42ee41dd8ca20dec58381dd068e1aa442287e102bd1fd66058613134519460ee87f50ca102e67d880b88feb0c54422815f068e1f8630587ad8e120b3c7d889a28f57184c3d6465186f62b4c193c78d064d07761bd87f50f5627b432881dd15b628dc3f086730a5e444460f889d1f6e2c323d5c7f50f56201427087fc8f57289c30087aa8ffb1ff43fac37b160e0dec51786810d5e1fd44488898900b0c5441f86af16322eba3fec7a91dca36123fac60515a51eae6c2852f144d1ea63018601144d18864e489ce8bf3452c6a645239b0a2c1a1ecc3b711250dee2e7802884bb0544184410f80aa0972014c02907b213841bd84e7021e19cc3548523107d043e33986a914f2075434f8b2d1d860c8c6a3402987b2139c1bd8029151e1a5c1ec84e10d521bf442387b90bf2128c33d869f021e036c191849b10722694147410f8c4221ba014c3d90bb2181c1bd8a8f0d3e1384014857f09ce1aa441f88470f72043c3d480db06461ff23d4cbf30f56242443d8a690d622d8c60b410f951e0f6427380290afe181c1bd810f01b604bc34f83230029043e18a883f07b21384339810f0f521af429147a9821e1abc6c289f310de14f4522410f8d5e14bc6c289f310de17f4302853d14cd00a654783d90bb21384303837b0d3e167c42583d5078e1ea462d82df11b6250c27383230052043a3d4c6c11492139c7e1449b8d2e0d1440e8c22891319942cf43d987b2036c30790490f5204bc34f837b06462a3c3fa802981b6183c393809d0ed2031c40280290912126a402c0db0ffb04bc00a47f5951e1f0634e876185ba1d823d4c3d9151e412406d860f0bdf04bc5fe8a3f0cda0ebc3938a470051126e33d802900b21d5a244c3af148d0f6653a8ae2874737ac3c487fc86f71764029413d87aa0f1c1a8408b914a01da029c5cf01160b3c0458a8f07b217bc04582d30126181c547867b091204f4087851b018e0dd4029410f94ea2cba029c5ef01162a3c0298709091204f416980930596137433d849b06f60f541e386c707d60e8c087835100562234116876689131c24303867b06d2229467680770dba146c244868114150ea618883a88bdf139c029413d9a1a29bc2d28e890609014e04582cf151e022c029813d0c0e4124165859f045a005224dc37b0db2167c8468014827b04f40298a8f117a197c04586650cf619ac52c866d061e27e42be857f062204c41b784dd05a6024c26881510bdd014e34f849b00a6140a1ecc63716a1014e3d483d90116014c54747a989362a3c34f87c08937126c04580ff06da1c2c5ef81c10a9215ac5f6449b89360f640458a8f059608b43d486db060a133474c47a98e160dea24dd12f07b2215c1d3813d01162a3c1888b7f09ba0b2c0cc8d2d045a1fd442c8b0d0f522c8a09ec08b151e343441183d90ee5022e2e7849b151e022c3078347051e0a5c09e870116a2247c501837d056e1e060dc88b0827b138422e83110c1e1c2444a8fe88117126c547813d0f02201448f808b09c217242668b83060a0b7c1164805827a1c243c088050c0e2254045478189ce126a09eca8f0622126c33d86070e121e0440288c512821adc55a8697123e238c36d8d2d151e19ec25190c9099a0c3c33688bd027a0f1c46d894313a1238e48f8697156a1adc33d87090946432447184cd20ce22f24a0c607100a19ec5478311118a40b4494ca7516323b0a484ca4d1211238e25d807717d92316384834314de0df449488958b92445c471480589c2126a3c0c6071e4e404a24dc69f151e126c40285032092181c3c08f9e900b1a7c24d8a8f0f830c44281449b8c0e126c3858a8f0b3e19b42bf88050f820d1c147885ba1c218fa3e0ca8f0936167c336865f10b60c240a8849b0b3e197c547866d10b60c240a788948bdf018401a87c10bdd216e24d8a8f0b3e19b440283110262225432f885b230a1544091489589362a3c2cf866d100a1c2c42c81310b3e15f42bf8a231256024c0308035128222546c288c492230c4448848058686170c402449b8c0e21644958a470e32165442c860719da0f641d3849b0fea13b45bf8b0d0d061a8441f87e3141e284c3c0cfc50dc9126e54788590c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x41fc2688417225201f48408d8120ae41e47a9826b06ed045e39c8f52815747b441a400fa04a034406680cf116203fc7a99079022e3e54007825500730674807400f801e1ccc06680cf01a222c47a980fb1d8e00e484280e7137e204c055907f210610dc6b1400f822e3e5406680cf01a222c47a980fb1d8e003c0f2921b0e9e05647ee84d10a4a420208bc0cd019e03444588f5301f63b1c01c800f210e0e74331866f03ca42140648d971b36045c15a900f035a0a5415081ef0c360e0c109820d0b0e167412f907f088e26fc3b583bc8543033406780d111623d4c04a80fb1d8e00e407f9079210a003c843846b03ca039c50990570e921c84135872505421cc48448813015610bc841429581fe41e406680cf01a222c47a980fb1d8e0794842805b00ba284c82b907f0e9209ac5eb89be84ab0e7433686630cde033c6cb825f04c60952007c00f20fe4214264908101a20334067902511623d4c22383a0801f4214007846d08d20a54844425584aa41da007d07d019203440679025119e41e414f858b1ea603ec763803900ca02541ce81e501ce132426690811fba06bc00782f502ca056494c8a131f2a23240f7811711e6420a1cec3cb0b163d4c84284c521020e740f280d1019a033c06490250ad2233c2a4856d074241fc208859d084e156a1d0d08501ce0e843ee91ed0cc115b683c905700f62f5c1f34549886e0e742c58f53210a10fc8418447211641fa262c4c9073b03446cb8d9b0a4a420420584cf098a0e72292c0cd019e0344843902511623d4c2b690830a4a033406780d1204a22c47a980ff20f2152406680cf01a2421481288b11ea603ec763846b03ca039c8ab87ce8adb421481280ff20f2033406780d111623d4c07d8ec703ca15b44b088128adb033c2a4c25f04d6098c82b8b2b20ed149684280d1086e111c6b1907e885f10dc223842f072a41fa03dcec7142601ec82b449f802241f20f2c49f01a214942de83cb03c9149624f80d10a4a152483f885f0b4213447ee856d1ea6162e07b90248adb4224843806701ce02542c5907c8a93421420083cb1d8d1496264849f8e2a0f2e07d9024852b047c840427b8bd241da0fdc4cd1fb9079676390850e2a100442f907e832f2ad407240a7984e1522021c8971579002e362860f032e002c2ce827a80171ae40cb8deb0d8e19a4332865d0cce10dc307825f15220f2c1e2832f218213f42828069001610f42a480432416309c2d185ed035a029a0cbc6651cb21b1c3078197052a30ac005c00b00ed065e362860f0b3a118c93b860f0d8a167412f8459093e065c0fd912723d2106486085070a12168c37191bf0a0a11a40f28429065606ac2ea449f8c1e127a0cbc197055217b224fd2771f6110d624e8524837f1c246f58ab50ada280c48f849f086a0c3c0df81ed1fd222c438c4a918cf6167c36186709513341c40d8826950b175c2134a698d161a1c5ac49378ce617642e78a69149a49aa2e3c5c7126d29c685c8eed07fe42ca347c68f160d0d5e5788a70820f07fc08342f986ae0be253cc675158508ce00d8232864f29642eb85d915922b2c1938aba94d31a8418a868317a5299e82a8aa694c7082c104803494b71abc3de8ccc8af315e404242af855e28da52ccd7d1b4d29467f483471301292607b8f6e948f2f445ec861517a929162e785d9181d28fe94183a0944f2d24558413f827e024231ac63522791a4634889da8ca3189c2e645218a421942449c7070a661824449863e941f19ec50747e988ce10e43f443a187f60e82510c60b14411e5600e879494431ce45598092941f183486f4a0ba0f61d42504ce310ffe0ffc48949fd9d3640641ff901693f33d8c73083ff1ecd27ce170914080532d6c01449d78d9a32ca4e8d08108ea421a4e7cfa91f4a0fec7d348c3918625da139ca53057a09ca3ffc7ff200d27263078ca7045a42340678a6a80c301842cf49b38cf60f141e9859511b600d43ab8b8d0fd9097634e88db04ba00d21acc15106160d6411649a38c1e15fc104859e93032944535495d97524544265430b8d3a0c2a4a1c6970d6e12e633d85950971250616e87568293181c846814904591fb617087ec922b181c33d808b06e90a965798a3515b22a8c0af8fd7054922ae45583488f8726044d98131104e02ec3e1486194ca49fa408c5770f05018603088ee90070f141e988da89730f5425c83c710c1126e38d849a8d23080c512430581620402166c675076a0b32136c6910cf209b418245c78002171c1358f9a8c9738a44bf41dd9f1239bc7c78f9103ba3e12185c2e10615081e401820687a305141e843818d961b641c04649876a2b322c8c8b105250b3616686490c9620442c848ab8d2e22aa484c60901ca191c18e434b8696057a06fc0df01c218ba471cdc102bd231e18f83b6918b0c7c22e48a58cba3a2a451c0331d3922761078106912b180c463481d81b62b9240dc81d02be17ec35888950d0a206a44ac15f103a17ec358888d9d5a226240ec4e11039094619482510e3120760af86b10bf622340af85fb0d62207411088989127184c10f488d9806228c40dc81b150921ee43288450d4121be696874090cb0d1c30887ac90af20fc40588239cf2057a40ec8591acd1f8640c837b0fc22b4a40cc7e106f61d740af86b119f9201606d8348821f043c82047e18fa6) (q (ReplayFast.packedGroup 6 0x90c68f40bf8bae264a04ac66b0b321302042c34f0f95020e167860b068e280c48f8697156a3fa40dc81bf0b2101ee29987e080c73e2c7ce823b1ce9011e413816b0b8e297a020c0db150500e63418a6880271f94506821d1681003e01c9087002641fc0078ec7000a01ec02091150e5243d4842403989920012009c00f1d8e019400280132106026c08f9089210a03c426484d1210e3f7402081b1239a322c83e400f800a02548124005801e42048128013210600147ca807b210a00e48818ec70e2a00ec07880be80734214812800f0aba00e40b381ac807342140099083210211bc7638715204a004c84180051f2a01ec01d80f10182021483f872d0ede124421b843f0c723d4a007c06300723f7400990832102030c46480830e8e2ddc211800f210e143c8079025036a0fe458f8194801f42040099083071211bc7ee803901860fbc041874716ee10942bb84230e9a0504812800f0372011c00c907701d241f4062900f032a3af400e8031068623b2062c3610c26004c8418d951b32144439d868b05da194a023d0810026420c1c4846f1fba00e406183ef01061d1c5bb84250aee108c3a6814111920fe403180051f2a0414035809b001e36546cc90890c32169c2ef8615083e415c023871103c60314132900e81d340940dc800f1abd031681281b9001e41f40d78d5f06c20d6c192918481073f740028f9500f6020a061c0051f2a01ec3e29115010743dc83e40639fba42040099083000a3e5403d8ec700761c5446487c525324454396882d03d100e684284370026420c812843f08723d4c31c907e80274094842801320fe01ec031872321ea3b1c0be803880c7004c83f91a90e8a198404190808073045c009907f000a3e5401c817d0186420484280ed088e198423483fb033a47b480787dd030a018a061c039012b003c0614039814a02540028f9500f6003c76380e9033a403c01c847b0736132426887cd210e3f7414c81050362310c23c85eb211100e6763801320fe00147ca807b210222dc2bc872323521d1441a80c513a207a40fd40138072004c7a940bf871e0212041c4c9210e01060028f9500f613440894039801e4422009c0051f2a01ec00980bf099213448438fdd036207a488a87290e9e00e2009d085002600e60a18ec6802700147ca8039072a42040b080ed00f600147ca8041010a1cb43b784690e4646a41f4801301063f740dd84cd210e01ac04a80a3001e05cc23f80e50532127a0b9d08100f600147ca804101da0214391806b012a422483e82ad0021020e03d8cc7222a11a4041908721de30da0b0c71502871ab481240bf8992421c0a1842d07f211ec0078451210a3d4c076846b02c23f745ef80be82c302540028f9500f6003c08281b118860a643e69024828700147ca900f085a11440ce8f52822723947ee40c3881a05f404940c1a1ea47643f44005800a13b442e40bf89a21c52038c48501c9001603884f1000a04c2038c071000a31ba038c00521fa4092002c4e3210a001427380be800b139c84284bf20fe0014256807b001e26b482e8ec7007e43d439187250e8a1d2c03883bb077e42040098587084e13244d884d1210e150c90b8fdc800b003c1fd84012102001476340bf897e41fc03d84471ea636047638401131102ae135884c80f742140ab811300f61ce4763407b80f640940ab800f015615ac0e940ab80f6044c81281571b3606dc1138fdd03aa056406089751f2901ee0a1908108d2044c8128157001e365c6cd81730aba089c0e881e502c21c5405f80ab02ae003c8128173044e07440b080bf01861c2c1b08d9b1b2e044c0f281432102097c0c5828b050e41e450982bf00f5089e08981570e7240940db8fdd02ae3b1c0ac885d1f2905860b9855d028642042348113204a055c0078d971b36071c0f28ec70e2a03c40b080ab85d6354421b8059092241fc05587dc82c3366c6cb800f02ae40940898173038e079476380f10e160d840a1908108d201ac145818b20ae09fc143816083cb1da4247923482e7044c0ab8739204a003c0ab81d3036e3f740ea81131d8e05647ca845d229d058683c8a13213a41da0a1c11302ae1ce4089902502ae3b1c0a181731f2a449c8a7805505660584113417382e63b1a0a1c1431f2a05ce0ac84d11fb9044e0f281731fba044c83f8ec702b23e540a1c4bf02850796089907f02ae003c10241739ea640940db815702e60a447ca9009007105ce7a981731f2a0c2c81284a7138e00e20b9c11320fe017489290248227055c007811307f210040498ec682273d4c22383a7204a055c12a811302e6034c131895e82e740940f2844701da05cc12f9157137d05ce0ab902520fa07947638065088e03b44ad84930fb21dbc0b9836d03ca03b404a8d971b3609ec84482ad0f7606bc0d58fdd1d12403a13dc56b071505ce812815712b60db46cb907d1d8e019404a8d9b259e43c40d3900f05ea06741568f95211205cc1c54263a0fa027c05080a3067a403c83b845b0656246a089c2551d8e41e47a98113088e1ccc3ee87cf07ce1db412f826320ae09ec8444113a0f23b1c223809502ae47b490d874914260a547ca805b025a3e540328031022604547ee900f03520f8c84485eb0cc2420214ac1591fba1984268908084ab055c0078daa83cb11b4235908911ba421a0d6c00f040a) (ReplayFast.packedGroup 6 0xac00280150a72181c2a780530b9e022c412892b0176029c1bd8a65021a165c270878f09da1ef41578000814f00ac0458825014e003438386db06f9029e00a8539000a175c0158053011619ec30388a10549022e002854f0056014c2e785d7014e210c04580c90bb21324276832314e22b22064c5d909da2552053c6070b9e153c2ec892b014e13b404940a789c2175c2a780150b9e029c1bd8062814f153c2a680150056014c2e787070c0e175c51185d919da154400681ff09c229948b5877102e206541fb8a0880a7153c2a685510c0e230402985cf1255014e2a685511182036c00a86070e0e03946e78a6a805700546be86070cf61c1c01580db00ee0522015c0150bae006c015820d06f623f2016c0c901420cdc00d802b041a014c47e4005800a184c30387070c7e173c2eb85d90a9e032400d808f005a00ac29c80150c0e19ec38380a702820dec4d0902101b605262b286dc828325cc4bd861512ed001630981410116175c0ce85cf161600340a484c9000a16ac81c41498b9e005415884e1029106760ce85d7207d06b61588148833b20940a0408b8bb200546be8077011615442a688c0811700541bd86e1050606742e7859d22d63f6c40380150d3e35f481f808a833b173c00a837b22d63f6c0ce8d7d0aca00541bd859d0cf6181c370828306e2022a0cec5530aaa22ba0c6c2c114ea36120c4c15f0c2a2c4a0a0c7070c26181c31f40ed85ba407a00ac00d0a66418c00a40d980f2443200ac00d092e14cc303867b0e0e00542e780d90dba229433386650cd2002c54881890369036600684970b9e1c1c29980db036a181c06c81ad08fa02d401091a281b3003424b86070855005600a859d01b1005600a8533051206fa00ac5330c0e19ec38380ed0db90036303867b0e0e00542ce800d0a66036440a86dd096e03b600581be801b15ac42c800c81171f940c6400d801a00542ec8441039e3dbc045814101da1c1c303891522d63cac5f6836b0b3a18fc3f285ad031b0edc526891d1b0a2efa076c5d7001a176448a8607002a11042ce870722d618fc2d68ac9076e151c57d400d802a173c303867b0e0e03b431f800d12760824870818d1256036c535418d801a19ec30380db0835003600a87070c0e03b431f84090bb211042ce85d70cf60034315841b22d6404c40a85ad031a0c8c12287e5177a22ac024418d839607140c688df1516227c5268931117224fc3eb82bd07910036383860701da18fc00a85d9088216742e785d703fe098c006916b0b5a063454584f702e106360bf83b682e317640b8825481db00542ec84410b3a173c30387070aba09d431b908d050603b45f6828109da256a0b8c7c9126d03b603b8cd70a1a168c2148507087a14146be84470c2e05c404c80ed00d23d3200ac5d70029049e5238bd917263aec5b540639c8a018c585401589da005203dc34917d9018e56c8b13024e2bca00ac06325160054031895b01b6018c33d870701fe181c2ec809300f5035e4fc89fd033a392200ac01500c603fc102836d0c0e19ec383807b818e15ac36e401580c60db433d8607059e03fc2e787070b3e4234332865f0afa18dc00a8a0f0422159c37c843312a22a3c098882702d6394460040638c0e07440e381cf01ae018c1bd807b115211740c68909063a167c07185f6831b074406b870700c60dec03d88a9039e071c1bc845d1212131c071819081af181c383836b0ad62fb433280770b3e07042288f271485018e30387070c7e07442ec81cf0126018c15c81fa80c707442e788590c0e17642b5862f0e0e3c9c0e78093018e05040da80bb09c22174413818d00c6273206ac0d501ae18ba132c6070c850746383860703a218fa0fdca1313d507462e7870704c61adc316862b03a20dec0248a0f094a22c40c841d18b9e098c316860703a203dc07d832303f6167c3b980d91a5208b43f28a13141907ee30385cf04c61adc383867b03a215ac36e80f70c5606442e785d91042074407d83230bb20fac270882703f507462e782630e0e436c0e842638c0e24ac06f81d084ab281c5458bbd14a62e4c05482bd193209ca122c59d06460eda113c01d0062299438f41fb9c922b220f4c69d203d079646c833a83c719ec75041bf8c1216742e78efb00ae248a0ddd0d913a906de3258992836b182422f831d035b03e482141a583fe20220c6c827158d062e0958a8082e706348ae875b163614ec29f836506ce0d341378a04828319ec55041278a42057a08bc1270d51044e35b8113022e057c0b086130c4a050433c85db1312175c4c98217034a05cc73680db12fe192c4048243048a26140c2c2dd110105ce29a853302cf26344c784351321050608981610c4a26544cc86830281058637e81438c1218fa0a0c117156a044c3048879042e20344cc81410d4220fc42c89910ce6057c17b897f01b602c4149832309360e8a0a0c859022e26442af8995123e14e47568540822f044c08b89991036264c2e78141132a260c4be831f043a003c83d86768283045c0248998822f260c30485d1132a1a2c08985db1312175c4be8a0b132608742b9800f0632045c30985b102be205c405821f124a14d44c641178c121b92089c6370ea203a44c189991036264c2e7897d11160c7c4ca821d001d03a631b8ea2818b057c25a897c818702142f889850183))) (q (ReplayFast.packedGroup 6 0xd1c289802395d62b440af8577004504662e780bb15fa010c2af8aff062a211405382cf0c160d1c57b87f502bd044e053804313222c5422e40dd8492288205fc12b15bd010e05f8afd02be010c57c85cf15ee17ec3588efc817f02fc021c0bb15fa01242d080bb00862bf43f988450f462bfc55780a702be1854218808504321f0454d40bb8bb6175c57b815f09ca2b04601838715bd010e02180bb0086190402186b701ba029c06d82251d5a2b7c1da8aeb093a0b8c0af40dd8086175c0af804315ee037405d8adf09e612cc00a40dd95ee010c4f18ad10bb613ec560801503aa0ecc040815f15a22bac590841d208a104c758404395fa19cc34180dd18061a8441f804315a2057c35885fd0e81041e2fe8d008087239c57e80dd18061a0c350883f00862bdc33d80a70c161adc024810702c2036c10b880d0162010414982090416165c4a090e0820f029c47382d106fd03b60af86b11d91037657e867322b220fc06e8ad1228e057a06ec0a7018b1bf435b881c8187187c75f40bf8ba22be205dc5db1581029e05d80a70bae2bf205dc15f15ee44147568dc0814f029c57c8683145a057c35885ff1119029e38d85cf13c628b457b8aff0d0212d40af406d95a22bf40af806d16a2184c40c81ff0b661074575406d95a2057c2ba860115fa2bfc0838e1c80bb1b3c36686cb00ba01545d8829680c719ec6fc405380b21c9a023cb7d06f500560028113001b262c0298993002a266400689910a4e176c023898880a7262c00089910bae26642ec8201131100ae3808dc8800b001401580531326000405d80bf00a700544cc80a7002a13ac4cc402b800a266c4c5802b0bae018c0298994805700144cd806d1312030c0af40058056262c0368004805713944cc80151326000405d4005800a266c4c484370056264c06285d71331031634f8999131200544c9800113220c5442387b916c602ec4c540c3933200544c98001131a264435780bb131617f431040a78bb6057c2eb80a7132502ee4c8815f0176264c061806d0a05030e089899b02be13942e78999132a1854086853d131d02ee036801513321394053c167131101b62ed8999002a0572015c98b0a4e161c357802b00c7264c00a85d11331014e4c980151332176c4c4898d0a56179200ac69f0029003600680531312176c02989891316266403683b909ea2632029c98b049a1e1442284eb22b22662023c3b3069500b629984728057136c4ca40158056266c00a89950c4a20ac01680438456057a016c529100e2642015c999002a26540af85fb0d621a043ef85d313120ed44c684e104d2264200ac15f0aea17ec4cc881b0056261c8ac883f231200b44cd80150c2a030a016c15f0aea17ec34190e303fe044c3f0402b93321a0c0af85750bf6206c871915903fe20fc8c4802b13362d4430985f1048634344c28927065225fa015c99922b220fc8c4815f0aea17ec34190e303fe005430a89970be100564cc8681018a25fa006c5d11329001627089908003057c00a800d09c2173c00086b1000a1ac454b85fd1bce2b3c5668e9f1605001635e89388003005400685cf00021a0c358848b15a9000600686a1108a49a441f87e30d6200541bd81ff000213842e785d9000a0b6c2fe821b13ba2b3c5668a7f08ae2b5410e8abb07fa08fa006c5d70b9e138400680150dbe018a006c5d7002a2b640af8fd50bae17f42e78b0b0aee0034270801517d62bcc573841d093a0ec440384b10c261f9a006c5d70bb22b22000c4e109da04c4006802d014e17642eb84ed09a2133c0218807002a13842e781ad181e011c000801d006244bc89983f701a200ac605822701da19b4948402b86460c2c02940018bb2175c276802d014e010c2708047002a0004141913309ba0dec02c8c0b104e0c8c06e8ac8800313842eb800d000a00b405387070bb213b42678043100e15bc28d85cf181e011c00a81ad0176302c169802b000204640a0859d06f62c2c56489cd031221420a0c00102d60abc0c68ad882331f0c1bd859d031a05ac4da40ed9bc61f0c1bd89890b3a03740c687bc8177303c19187d1032a066407080ed10be014a053c265008717642e78c0f09c2175c0238005002a003433d87070aba18dc41080c90b5a15bc26784d100420e7c36286db09da04640a0929b1d52029c05d8042814f378c1d580a68177413c3aa8fd30176052481440bb929e02ec84d41498362267411c8875000505060a0804308d6413a021cf012196430c7e0840100850506233847120a103262e7840920923f12016c4ed005902ee87a840110a900b62eb800d005a1a7418f9038805b13842eb85d90176001426f8f31002a011c00687070ade1b6c098802d06f6209c7bf402d8bae04c42e7859d005a3e9c1db8042805b181c255813109520c7c191891f005a298c51180c913d22412064c123122502ee42e84e10bae176402385450b9e001400a800d0c0e19ec38380c906f6050418f8323017630ec48f8fe9005a3f24511859500c105064138fa68193151433d85971f9240e405dc2ff063d029e4d589af083a26a2045c9b71379014e024801380262c2a023c4ed008d004e009800e808f17640028015001a181c3838d810bae2554049809104922dfc662856f1db218fc067801f06f614c42038257008d00ae164926f104e1ef42ff8d84800b) (q (ReplayFast.packedGroup 6 0x139434e8761208202b40e9810e823700dc251805303c6316c273806101b6183c2bf869d012b04bc1874061806e014c62d85d900ba15f425181e309ca0c8c030809506e6298a04ac69d0236048c3f6406180ba1394191805301b612f4384846480bb138c01b805318b615f42bf84a303c6183c272869d01b60c245b7815100ba14c429a8229012a097409e8a63025e03740308055089e03a2030c0db006e014c62d857f0946078c5b784e50afa1a74184815100ba14c429a809504ba0374531813d02a6183c01484d100c202b40e980f9895e2b2204ac60f003608cc2d7844b0b320f6202ec69d006e128c029830902a2316c30780db00ba130404a85af0279017602980db08ca1a7401b830902a22dbc096805b00b9014e3328e5509c6139c82980770016183c2198fff073607042dd8547064d00de27280f900a619b40c28e5509ce02440bd84e1006e0b8416e84a300f204b426082a71fd201e419181cf07562b220e7cb19205a1aa476188470f72010c0af85fd17522b3a0c2c5d901f3139427180f902f7014c17082df05ba05ea07cc4e700a6138401b82e105be0b7406d84a31632066407c81ff042609243cc86cd039e0b3c19183ab0309073e16f821300ae1f5494d87d0821f3fa419140f985ba014c16f80db094603e4260860b021d03e627382dd00a61f84564803705be036c36b90411b02073c13c80f907560cdc19141cf8d9a1b5c16f82dd01b6216c3b2418590ee2b0c6578ac882f705ec273812d05dd014e02982df05c2061404e80350cd204f445183c305ba036c1d780b6830b036c02982df05ba30f4393405385be0b7406d805f00a500de01b84e709c219b472a860b03aa0b3c0e7417b81b6128c30880b303ea016c820403789c205ec33480db030a2b9416f82dd006e182c27385c90f12084c46941cf85be0b74334869d01b6128c33e87650b92166a01bc1cf0cd2036c0c28ae505c20b74336860f027a167c524803706220dbc2e4824c806f036c0c28036839f251433480db030a19f429883e0830b19a406d86cb04221c240bdc4e703a904d633e863d097a1b7207dc8c1052d02366c08ab3011903a63f081d50646003c81b901d1d5240ec79f823708862832064c8271ef101ee0a882e1204d01e6057807904961bf435b807b01b611944a1853680f701e412580af0b3a0dec30386fd0d6e19ec074863f0bae16547d5813d019201ec35d84131ebe209c07d407b842e1adc33d80af0b2a3eac03c8ab50496167409e904904ae061403d40fb83f627aa03dc6fd0d6e14dc03d40af9d4618dc057807914b204d410d8ea30bb2092c55a85d701f6065c30382170dfa1adc33d85971f5607ac0ca8a6300ae014402d8d2113762fd40bd853717da0d240e4850282f734b458c85390dbe0ba427381d5099a0d840e785630e6e152c103829f020a06bc0bd8146839f00545268ac9065a0c345db41358afa3d6207dc6970c0e167c3368ab50b9e03642c6821a81b308b4648877281af060c06b40af8dfa02ba06bcde3002902be2648ee680f3092c0cb85cf0c0e1cd437e85d900f20e4c1fb8c0f006600842be845b0b3e02c410640798496175c0cb807901f2035c2ec80af0d76140a057c67b042e092c2e785d7032e01e407c8735156a22c437e86070c7e036405786b7100a2fb40e7845301f60e9446d40fb956a092c2e786fd0c0e085c0cb807901f218fc33d85d70e6a22c406c8805039e03ec34b901e81ff057c2ff8a2481f732443b98fc481b31a5c16e802b203e07cc7e240d78e6a139c89a83d1234501e612582170e6a1bf434b867b00f2230431b86f101b2116c2ca88030986386203cc0790496085c0cb87350bb21a5c35b867b04aa0f4c1e7859510063eac73d8135032a035c08081ad03021f4206bc0fb2216035a03cc5d70496065c39a85d9151601e407f8255074e0f3c2ce804115922af4011815f144a17fc2da40e79182010203cc24b042e1cd407382d508b60954460807881cf19ec1258217086e065c07387350d2e1adc1e983cf0b2a200c7d58e7b026a065448987ff08d2124c3ee91ed1192091a12ac607156a1a5c35b867b05aa118c22d86db1a9a01e416e824d8f120a4a125c24b0dfa1a5c08b80228497175c47e41eb8d6e19ec7d5869711b600d433881eb203e0c3c26b891e848b15cc44a41b9836e341c1648203038d01c60dc807083df07bc0f68f46847f0f5c1ee8059106501a603490b08317062c4c140b5816a02dc06d824a846b0b3c107422b9112317a113c347179108964458378824f049c585421985ba1bfa102c8df0de507ee4418235047608e47c240ab847602aa0e8c8711dd1073e22a89c2828b05141fb41978e6a085c0cb41cb8bf63eb20e3c12b13bd071668383b30c9106fe095895c836b197c40741ad882627d20b3c52f02cd06762778a84831b46bc35b8fbb0ba602420b8c415065d048e75e812282d7147c2e041678c0a11320aec2fd0b8505260008ac280171b04005411991120652089cc13169501b605380430176044c0ab88c5004702ec57e8043014e046457c868300462bdc036887b02bd008e2ec811915f2010c011861316a22bfc0a0c61502bd008e05d8afd02322be434186a1107e46240a080430e12029c0058022828302ec089815715fa046457c86830d4220fc8c4850302322be405380430e12) (ReplayFast.packedGroup 6 0x18ac34a900d0bb244d403084a3000201e431585cf0c0e19ec2eb81a30b3e0dec2be84e715920fdc66288c68347016c0fd4061800207cc315900d019201e489a84a30d2a1adc33d84e709ca068c175831f0fca01842cb81f114ca07d20d1c4a3098213942738001019201e40d1837f05a60c7c4eb41f38c0e07cc69086fd0e2e2d440d186070dfa1cd437b88af0dc907ee35b844883eb0b9c27f41f38c5a221201bc669006e35ca0f5c60d20610326380869506862f8434d83330ab206544a580c8812f28243b389da80d3025c03441e3812e11da081c0970205004604b801082cb025c0b2410b812e042a001c0970005073e04b8c7a82c7025c0b1419b812e1c420c8c09723e50616029850282f72d2c5ac8271168d014635583b6804b05ec37d802500a21bec34680cf04090146460860b01ca0c1431f80b103360644028838c804b230430586b7120e22c40c88025052e228c4b282d482f7120c6fe416d8dbe13942758add02c20ed4601834a82c32bd40b0816d084e176c579416d8bb22a145e34161957e05842ec816d15da206c34b8ab50abe073c1a382cf01061d843058a3c82db0004274842682c305ec0b08abf02da1764576416d95321ad45678601030a05b453d4185959e180458c88990ba61a620b0c17b030a109c3048aed1a5a174c577868322b220fc0af85fb1132146c10f8613107205820bdc17b030b176455f417b830a109c34f817b009106160c28aed10b2073e0628a2a830b17645278b910b9e2f1434187b1057a276a0bdc34518460b7434b85d3194e407a0b4c19b0fc1046e52e811a827b32ac17d826720c9048e045879a82371ce41a3895504920e0414b40c99d8a461205dc3230262075406440a995b202a451a409b82be2b645798aa315ae28d204cc5ff0721025e04b80bb02be2c74741881e812f02ec04b813d12f20c5441f875f12de00045938966812f04f405d8097103e495c18a86a112e21a0c0bd4097817604f40b488f1012e026c04c811b0b9e25c44a483150bfa20fc2fa87ef0c9a43744ab411b8176048c1b08049027a05a4478811b0ae2191432786a1107e1e743f785cf0246025c04d809912e23dec49089571636212c4a9411b817604f40b488f1013602642fa85ff0b9e25c445f8e21023618240918097013602643ce87ef174a24841a2895716362d9c4a9821112c505a605d809b01321a0c73586a112e220fc000875f164e25b209ec8eb0176048c1b08049026b000403c4123827a02ec0b4812311ae02ec18a89030abe04d209ec123027a02ea0bdc5cf11e105a640d8123121e1a1435080ba827b173c09ad15911e1048e46b8123107e46244758b1d02bd048e091883f0fde19ec303870919ca146c000806d012e026c47085170a7a14e45f08902824720fc0918001107e008c3af8b2682471e7404b809911960cd4468411b971a24d205dc0bb09d623ea08ac12b002902ee05d88fa822313cc00a40bb8176175c294809b013223d207dcb71172e3f645fd40c58c0603141018ead1d861acc4f040c58c063ab465740ad8b92372204ac67d0a0501863f08ad88037139402984a30d2a1adc06d801b00921c0457284e70cfa0c7c030402b8d2a036c3808be10ab2155c5398333058e1fc40e4802a8037139c029831f0d6e036c00d870115ca1a54251867d00c30d044d2860b059e2604622401b89c21a54271805309460c840ea801b201202540628b0f022a21b43e38060812b0074587401b812a02b400d805b00aa085c06d860b0e6a03ea056c095003613840ea80530642182c39a82171182203405687d0821f21a455140958cfa128c27080530d2a138c06d80950a6a270a04ac1d5064221b4030903b11d202446e284d481171a9c14b406186420754024808b2075004e18d801280bb182c1678a5080a7138c003c053000e017201bc8bb018d001e273800700a6139401b869d01b6128c33e806103e20254087801d09c21e6436b81e90ec2066416787651fd217246c9410f894619f403080530d3a20bc003409580c200dc2dc8c5a80c3139c00380530d3a128c33286c500c20254328811110e6130204ac00709461b14029809510e62eb42604095800e139c25186c500c2014c08780330cca1b0c35c869d01b6173431b90e114820a4c04a84c0821f128c0878f290223199434e80d1128e031c32883011661043e36286650d3a128c2608f2910e61942030c3f307ea3ca2003c4e709c6001c02984e501b6128c03086c30d8a13040878111052e274c7e14111821e36047e1410f8d860b3c14b809587b601da030c60b01b616bc030803718b616e4251867d0b6e13940468583012a1a74187830702a64b64087409581b600dc27084e50d3a0a5c6c08059016602b43f0830f060e05a448b8ac8811b1a740a8830e80c3014c02ec4e50bb9001e3058007003e036c02a8297022204d2003c05d00c2001c34e84a3006e19f462d805322c216e42c24007800e1a7401b830e80c300dc02e8c5b000e00cc2c0869d006e036c04a405d800e036c04684bf05d213f428684990096019c02e8383248224d421d87f902121d1c38881df03c21414940850680bb017434e84a309be449c03b405da21a01da003c15301b6001c519801f00aa363c8204053806e014c62d84e700c2183c06d85af023605442be835109c2017418081530afe)))) (q (q (ReplayFast.packedGroup 6 0x3da07fc0f7150a2b2a07dc0f70a5a139455e407f81ee175c4d3815f01f22b1430a857700fe2a9c3058a250dae1b0c36c8e6d15762b0c54589db0d2209142d98445047903e62e880f680ff03dc2e880f700fe276c36b86c3044e175c10786ab0db21b2c112863b14ae0e0203fc0f7062618ec03f40f7959203dc07c8a8b02be05242c381cb134d03e656480f715161af4354883f09c2400455e40f792162b2407b867315161aa441f80ff0e8103de07b800b158503de564867315161aa492b890b0fa61cf2073c13120de07147c54051826a0142011c8590d2a014401186fd022d02de6018ec2815f088443740a38ce621ba031c7e103fe1aa441f880b10461d72028c02b009100e601c81c90d2a0cf41a1870119e61bcc19980708073216401c801b019100e601c88670d2a03241a0853700c6028c12840398bae37f42ed84c9084e02bc52e803900a102be2ed84271bfa132418b84fb02fa188a026ccab027a09847ae403989ca0f5a015c03900f200aa01cc02b026a00e2014c88709ce21840144039805602dc05786950cf61cd401c9135044234b42e7883b1612184c35088450f4601340738ec2809b0884761804702be01342f18a1e81cf2704023c5ff02bd00a63068481008e14d401483cf127902ee35986a4816f00ac00080af1a5a24a2057c02b0d2a1c043798cf30cf60d0c34940979cfa1582015c0bb00561b7c04b83f902c21acc33980af0d52020c41f806d0a3a03da057c0e7015e1b7c04b83f902c2206c58880f910361a7c54486a1107e1f8c05b40f989c6025a07bca3b0e81039e2788096817713a404b40b789962b82057c5d3012d00ae0648be10aae0cf42ac82c706861c041be869506661fc407b888502d200ac1a0869f01470464805409d92ca08fa04bc71b0fed00e635b85f923450036006812b1599002e07385d700f200e42e780970146000403c85d7001617642e7805318063914375902d0fe620fc42487410f6a010c0af809d0bfa03ec56d8aa90c2a0212051c0390b2e0824105867b0d7204bc2eb803900f201242e78b0b00161674104834513920c6c0b9800e813b2a541008a92801702ec01c859d000202bc093800100f200e405d815d001616742cb82090416173c33d805318061e3405b80f905ae1d5c04e80a308b503e6354883f0f3a057c07c8f550c2a17847bd8a9e82bb02ec00580390b2e0824105867b025d049e05d800b0072165c104820b0cf6049c097c33f1281049e2e785d7161601e455b8aa301ce2c4c0c48eba81cf00e400080bb0b3a02ba05dc5d700f200e42e7809790fa010618d800f0092061201cc0bb06a6000403c85cf0bae02ec09380410092183c1a280e7134604bc18d800f161600e404688bd0cda025c6c68e891f9e40d41788b5516b218540bd41278082183c1a280e7117a197c2e789a3025e1d82073c60f017601041a285af078a0f3c1e988d901ce377c19d40e781760f3c2eb85d90002140c0008079017601043078345011a16bc1e983c511b2025c0b885950bae173c0738e8903060c6c4d9825302ba07f2073c0bb0082183c1a285af07a60f140f24097920e075c3e68d8c811b0b4488040418176002c2ec85d70b9e01e4000860f0cf6010404680e7038200bc2bf877303a2274c06d8a39229a07e40cc850309b21e3c04b8fa100920eb45308126812f05fc04b41d1852e0a3436786db049e18fc765845e8383023406d872681cf02ec3078535206102360e080e7017602cc04e88bd11de19b44d185cf0c1e036c097808c8383036c05d845501ce027440180790bae002c2e78bed0c7a2c9465381e881cf175c020807900920eb42ec8a010176002c2e7860f0cf6039c445863d050a390c36e845306364294853889b2142052c77040e78b9e183c0738ca7164a2352073c5d7008201e402480010636284c50e89f7142a27fc1988a1080831bf405d860f01b61a542d780410162436c10240418c1e036c2d787350dfa010407386370ded02ee0e0837b0bae173c03c80010c1e036c02980bb209217ba0e0c5d700f20c6c30785cf0bb207cc0e081d11a46280402041f3994e0d7c4458b250c7d07462ec800106f6175c2e7800f022627ac0078b0b043a2cdc5a0848d03a107062e789a3045e175c03c831b06f6003c0c2cb0b02e727ac10e8a8c81f30434036853d155a021454c40b78d5221243da88470f7220fc3f787e30ebe300c3c68af515d201b455c8aa511fe05cc22b407980f217642eb800108ba0c440c2408b94d6438400f80b7011503a658b845c814f05fc18f409b94021c6203cc45d0bae2c5a030c2b71e4e18ba026c15f146217fc026800102be1ac444c8fad161201e4586404d800214a405340258e6a0092009c061000201e402485d711fa1a5435b84a30cf6000403c85cf11f2176407c85d701361cd48098061009201342eb800109ce12fc00990e901d10136000807900c20c6c024809b0d2a1adc251867b0b9e23e42ec80f90e6a404c37e84e7002a004c0e080d71d0245140398a131b7d004e0268b7f0025070626686f481f3173c030800100f2012425187350d2a1adc33d81f114ca43548b5821507ee139c27281d5064203e20d1c0490025026e1e785350c0e1cd4806845880c3018425d8061079e07042eb8595079a173c44780470c0e0f5405e867b1142096404d406183e6) (q (ReplayFast.packedGroup 6 0xf7c3308d7880d719ec33c9107004601aa047c31b1bdd01ae086868e80b3000c1fc807500b2376c2508da080b301d4887800307f203cc2508da90e1a36b2001c00300d231a403f805918ca0fec638405981da19ec33e83d700060164035883100ea1b2405b85bf028501662d0867b0cfa01d462c80110d921b4402c88a70c7e31c41ee8c6d090a18a42df80c508ce228c6288c4d0216069c4588c4680d719f433d83d7086e000c4188c3300ea316436a86d1189a0a5c28a829d053631442d28c5480d3132400840038022132403f800300d601fc33d867d07ae03e2001c07f000601a4035c4011d6501a607c807e8007000c034867d1c6a03ec8858d5280d300442b48d52800701fc00883ff000615a46ad40038cfa19ec03f83ff086e004403a86790a0613340ab8de51a12000c7208395114e259465680ab1b05000e03f83ff00ea379436486d10c7e055c23780ed0b7e01a46d681a7000501a600884850c4a156a008c01118ba00440788c3f09a231a40358c7118ea11ac062867902de01a4632866123da0c7c180811918c101a600880f1187e05bc6388c7508d60314369867b0d9219e433e84110a060f5c3ca855d0ade10dc24a840f18c21f6462881b300d1004607880750d921b4431f867b0cf219f4032910f01fa023c08b812b07f20ffc20080ff07ae047c21b8e391bba140c235855d1c1e004424a412b80fe102c03f8075082204ac6fb8df31ba60e1401f82c3047608e46b88409001d04ae03a8679063e0c040958e1f1bb638ac7058da108d20a7c0d981038472040a095c075007e04ac71c8ddd1c1e369423581b3053e08e40b2412b807e019403a84690cc20e148f682c3024a04646f482391b61049603a8d9d0472375a08cc0750366073c0c8829f1b21045e03a910f0cf2392c6ff84d11c6a11d408b807f08220c7c7138301106a38546d691ed039d045e72584751bfe01d46f2910f0da619ec36486790cfa0fe41fe85031c4e15bc3ca840f1b5a385411c829d03661e040a6408f80ea1b24368863f01e203f427884d102de023a07fc4d101f103f632a86591a121e2c13e807f023e100467f40118fb20a7c00840f99c3e389c1ff8c6481e701d46f28c5902963782078c13900ea1b24368863f0cf6195433c86590f1609f42de85dc818b01d488780f318b102de05b80c5189a08e46b240c584760d7205bc07518b235b411b8d90811f03f403f406f98ca31a4626806f18a101f603e8c650096313203ec03f007a35e203ac08f0cae01d403e84d10c6e146203ec075016e023c32d85f280eb02dc062808f0b42196c2df85c500ea055c07c811900fa354c6b08ce71a96056415681af197a03fc1fc84111a9e356c07881e281ff19ec33e807f0606218a03ec15700fa311a07cc0b7018a19ec18080f9046a35c207cc0b7018a023c2df8b5103fe0b3c07c4075816e01d40a7801480eb02dc062867b00ea045c09280ff18b90496369867b0cf2274c20b82cf1402441c77d889c822f02dc0628015062213c46b886e118b901d632d80c5016e046403a8117002a0c440c18b571ae1045e32d80c5016e045c08cc36f1705045e05b80c50cf6351407fc311059e06da05bc0c50cf619e409282d3041e444c1bf80ff06de0c7c2768d370d1e19ec33c91070d5e19ec33e8a3b016d03fe04785d300fe18dc06291130cae19547038dff01fe17346fb817707fe317207fc0c50cf604941078d7105a60dfc34784c91c061b9c6f740f7875a206c39740c5818a049433c831b0cf6083c6b89107144e06ec011868f06aa37ba062c6550cb619e406282b1203d031609291450cf6083c15d86791a6e441c5138023121a1a3a047c08f0cf619e420b85dc812f441c660408f811e025c0628679024a19ec107877d0646441c32a865b060e0122062c1250cf6196c33c82d3041e0314015837f220e028472d88c31ad1031633c867b024a083c16580c5220e03da062c1250cf6083c16580c501ef35c46468d36818b0494047809701fe19ec3478117011e195432d80f7060e049417482cb011e195432d8c8d061e054c69d81250cf6227411b8119021a14e424b80c51381046611b803d05563d043bc91b125321c8c369867b0cf21b442ee8d2707f222bc6278a1907e238d207bc125059603da08bc125059603dc09282cb011e045c6468119046e34ea08cc67b13c9045e32a865b060d03fe33c867b041e0c7c62e8d71001e441c11b881b13c903ee07d807e81fb37fc07dc3ff1bed025e33d867909e21772047c125011e328c158867d046208b400f802f01da13c4099809701ef31746468c46812f13a4278812501ee008c31b80f90816025a07cc67b060213346b88e071bde380c373868e812f09f429c867d1806025c03640f7824a19ec33c9107002a1df46b88cc102b20dbc1808ce681db19ec33c85dc811f100c07e801f011e13c489540c1869e0e6203fc07f01f22b1203fc07f151603ec08c825f01fe1a1c0608361068e057c2bb8615157e045c5618a790bf607dc68e884f0dd2272c28589db0e2606cc16788ad03cd03060af80ed13b6205c06080ff0eb229f2076c0f70bae2b0c33a80fb01d9030607f8687023203ec07b85d7158629e42b9812f02be17ec3c180c1025504be0a080fe8257299c4e54127837e044208cc0f70bae03ec5458ac313b6091451241178bae) (ReplayFast.packedGroup 6 0x14406e80090fc20ca438c80ab1bd602cc3ba80188093182c07f802d009202bc54e40498e0e02bc0428ab0801307fc3838315108a49a4028869f1146012405580090bba090415d81430c4e3ca2024c315107e02bc4488063014500b607f8707062a495c057802d0092001207fc06d02060012028c10100a203fc4f64103862a211c3dc8ba881ff0c5442387b901fe2ea40024101815e279207fc06d015e00044f240fd8a6e019207dc51b00ea300a057c0fb015e1f8207dc1ff10ae1aa205cc611052e1b3c1e040858d5221243da8363119a0212057c6a9108a03ec308815f01fa1eb405780430ffa057a057c81b02be17ec07d8533017202ba07ec0db01f502be354883f0ce6014c05740fb8b0e28ec07cc6a9107e19cc05d800481ef118c91a83b681eb1abc45a40f38c2214cc03a40e78372039a078c1c712f9000e00183ec81df000c31a40ed800627ca075c0031f9103160018b3e8173000c59d40b7800624ca055c0030445029e0018f68812f000c848409580062402047c00311f1022600188a0810f000c70c407d80060dc203ac003199101be001916080d7000c1ba4069800607c2032c0030db901660018670807b007c0108584805717fc51b401180560044543402b8006206c543803d00562c1c18a883f0f3a016444e8a2f0c1214cc4508a9d002f005c0af40598e1200ac40d8b07062a495c54382cf000a012401681430f562a72024c67315a61d7441b403d8e1200ac5838315107a435c036803d059e182c05c8004807b00ac583806d0d5e1a1451d826880770edc03f4005800a00ec01e850115e50116166807e807f0ed403f403d800a011401f8221007a2ab40118af5000a1aa43c688490c0618043da8a2b159e1c1c0168fd9153100ee01d8014808b0004576403b807600fe2708004807700ec0ab80050aba00f44208aad15e608840ec80230d422bd441f8847072e27bc3af871d033e056c0d4810901ea064a002c00515e618cc756815f15161aa441f8741007e17ec0058aec807b057c01d8af300562bd40228a2b007a01b4340800115da12d44f0402d800600b2022c04500762bcc354883f00f20b3c57680491126057a024c03b15e600ac16087a9159d011601e806c807f057c2ff8a2a807b157401d8af300562bd434086af1d5a057c13481cb0bfe2bb403c8a2a807713ac002c4f309ca300c2ed807f000a2b7442085d715da0ed401d8752800b00f436f8004807b2bd40b6886a807702044f0401998160b3c0c6850880230ba4024400381da00640018011030200f4008800300ea19ec36a86790cfa1b441248d81052e209c01d8096807b004400180190302000c36986d104921fec3f0403b800619f40ba81308023004400cc4170005004600880030cf202540be8d448023000c36986c9082e00446fb85eb09920084618856e8023000c20b807f1bfe0fec6f986ad1a89000e00880ab0cb619e400181e9011d000e03a80111bae02ac6ce829d18c203bc092800307f219ec33e8361058a1e4490d867f133e022401d8d7502ae08ac66840118cb61b54055801100ea1954364803f04ee18b400c837d06f2163400880750cf20c7c88d8968803300fc01e8003003202ac03483f900ea196c33c81e922be0c6c8878dff1ba634940078df71bf6119c14f81ab020500fe32a80ab0022196c2c6865b00321b5419d80750d9219e4062837d014e0de201ec419002201d436486d10c7e12143098019015619ec32d86d50cf2008c8d1833b1146482c05b828f142e286c88385b28033006400881bd013e000c32a86c909d21624594820480330044055806900060fe429c80750d921b4402280f1003202dc03e863f221e184c043872d0ede016412f803f007a063c0358d7a807f0114001803f01e202ac00c80b700fa0fe403a910f010e1cb43b78059002206f436486d10c7e0adc24286131162097c008853900d634da00cc03f01e200440de928f002201d436486d10c7e006408080110006133403a86c90da218fc24286d3251e11840f686550156174c32d8679084243841878039034500f605580b700060fe403a8de11b5235fc654829d007a09ac6f64045807e02ac12180030ba6004403a86d30cf61b2433e86d1008a0e9c31f8613090a10840118065016e228c947845f0fb5019633d867914361bbc50b4045800619e403480ab0ba631b41fc80110da61b446328045016e01bc63c848508421164638802308722832022c06918d201d462c867b251e083c619825f01d601142218a3f18e100fe00881bd0cf6196c0768613007e0194008853900ea1b543688c4d051e01aa01fc03f01e31044001406591121eda01fc0650daa196c00180690156004407683390c2606f41fc8075007e443c07880f31b4a36846d68d9d1b5211a414f843902c606bc2668cee81e702ac00183f9002214e433d86550cb619e411c829d094219fc12f872b041e1e4c162836113d601ac0248fdf0ef903c60018069015600441fc80751bca37746ed8dd71b7237846c88469054610e40b181af099a33d201fc03b007e04dc66a40ed80ea1b24368863e818b19ec33c80f6815701a400183f9002214e403a867b0daa1b2433e86d10c7e174c20486131f8a2354653828f003e00cc0358c4d1b0635b46bd8c771ad235c4032846905360c046758d75035e0f940b191ed086e))) (q (ReplayFast.packedGroup 6 0x139c04680530022075405e8003013600b405d806d005e18140148e36813702ec01a806c80f73844273807a812b4144827850f200d02362ec8082810f0ea46868219015a095a041c4e109ca002427c80830c060044001806d005e03d429e800481071394029802c80f301e485a408189da1384275810c80ff3d9c84a826b20e501e685b850f203101d60ea8321097e035a009c013024500a60548c88804b01d4014802d0022000c000802f00121abc5d7802480eb01d43578003005d01d6014802d00da006c89080258f5e0092037c3fb00fd01961ff807e80bb100403f4059810201fa01bc65d006d010629a81ea807b1c1c0a140338262296a014c0030027004c0518011000e02bc017801b0d5e002c27c80c0804f076c8a88d9e804b49cc015401b82be17fc2fd805d0059004e0af86b1068a1ae4001800b005e002427c85fb0aea00443a0873f10021e940098243000a041c05d80ab175201b2009c003000e13e435880090bf6004439e8575015e00bc1a2833905ae0b74042868906aa1efc0028003005e0d1435c8959093a01b45998062802300442708102802314b403140038dfa2cf40138025000600a4355832109ce0042001c6950066006c01280031e6a1ddc37e86f30c62184c002871b10b200f433782e500de0104272801302be040c004834b1a3a0e9c20c841d149602ea020c6db004e009400d88590082175c2ed84f3033a083c42981d50262132403c89cf01ee039a020c0250e3600e2008c15f10b2300c00d8010807b009400186fd0de621fc35b84c300b100ce01380250e361bf435b89fb037a1a54019806f0bae0102014c027004a175c18d4027803600940648002804b1c6c09a80250dfa357400d81350bb6048c004815f004e1a5c38d86fd0d6e184c0778809048600a41a48ee717ea24b401940298bb6057c00d81350012048c3098809004e1adc07783430231009e00d81350a36009c2ed8064802300440044027826a1c6c012c21b099a177455a871b0d6e1aac136401b804a000c00d802706a5006e0128003018a216400d8536804b002c0148859004a00240af81031b8207fc7518637017202c401e402990b2182c37e86b700a6036c07e40258bb600a4041800b10b21adc02980db042e2f242f380250a6d00f606d85e7032d00ce0ca870f024201d2008c1231b81000e019868d0e361adc2ed8735000600442618da68007000c1fb401180661a3404a803d0e36176c03f85d70d6e1aac1db8091003e0074008403d8066176c046868d0bae1c6c35b80a70f2a0f7400f82e7007a021a04ac4f3006502362728032802300f40084079841e01fc20284131bc606dc0614075a2760162037c6b700de04a2019c71b0dfa00cc83d89f080671c6c0928075000e00ca03ac71b024a057c2bb8085014600b416c86951d5e184c087879e80831c6c0204033863600ca038c5cf00cb002409188e280bf10740024035891a01fa013c3450016179c44488a303de009c01a80b300be116a02ec00b001100e60928033825e003a00cc12b1021001e00c803301e6182c00382cf0e123fa422e8077039a3c9c4dc810d026216a424340338032001c01c80790c16045c1eb8fe908ba01742b58075030e143200cc0390032001c03c83470e12182c019811707ae143407e403380ca001c01c8347059e01e4384860b013a00cc01088a30eca172c04687870c7e02544144019868e01e430580190135019601c806500f20d1c1b982cf0e12182c03880b10c7e1774314862701ca070c1be40718e12182c16780790e32228c7f7845a80cb001c01c8502800f00e400380e880af01fc18f84bb076d00e60af807900120d1c16787090c1600e431f861300ae30b4032808c80af0b3c01c805701c2191c7f4845d00ee03cc6e84057859e1c24305863f0ba60dcc7f48057056e10840388be080af01e40048039068e0b3c30588650ec6138c194829300ae228c05288ed1e5203ec08781a0807300e4605408b82560492032c243034900e62e98fe908ba01940e48fbb0072020c18f406588ba3fa4384860b059e174c1a3808b01c23c9c03b80650ad63742045cfe9059e182c1a3808b14d600e42104031808603b4198803080130024582412f801205ca054c0090151043e004810e82270024089412b80120622092c0091615048e0049106823f00246df411980123f9a08bc0090275043600488268217002460d410980121a8a081c0091b6d0406004894c81ff002447e40f9801225aa076c009168102ee0048ad8815f002455b40a380122a8a042c0091519018e0048ae680a300244594049801229b2023c00914ed010e0048c00806300245ba402f80122c4a016c009146900ae00489ea80531a5c10d892d0e360b7435b8d8d001627ec076819480332804370812280230b9c02c40098032002403c80050d5220fc33980bb002200240148a74804700bc00e803106b1004600c800900f21aa441f80111806008c33980ff02be33b43f58a36803303e400880090046002c002804302be040c01540118002002601680110012008c00c402d8022002451d8d84802314a400884e100d900663549257015e271433983570e7900460118011005a14b400c402d815e2b8200cc0af0a45004600480af008e28ba004c023001202bc5834009815e004406d802d01fe0124167891109d2) (q (ReplayFast.packedGroup 6 0x41fb400b80260094008800b049200ea005c013003a0094008800b001a06dc838906f00de007a006c0250022036c06e803a8017004c00880150076009400f80110016331400d80bf006a002c012800c802b004c01380250022002c30480151b02255466281ad0f6618fc00d8061009a0b2200ac0110075004e00380250826008c75440078022004c02c800680270094005802a800300140718000800f009400a4005801600940088019002e00ac001801305e6062c002821d001e00a4445887d000d004e015813100260052015c131004603c47bc40299b0218741548177009a0a3416440058f7a062c1aa8115000900061368000804f1c0c0004005800a2aaa012c4f30001007e00084f3003e0052011c00503a9007e0028157207a005c0ea401d8bae0002009c01300372dfc04980911f4a3ea4068802100de0fdc7d340198ba2000200bc4eb0001004e02c8e74800b0004275806d0bb6004c01a81110016300c27985d7000a27745668ad300b200fc0068752800b005c00c80050002000c08884eb0016300c27985db0036016400e8ae90f7a00fc3a9401d80021acc275806d0016300c382801d175220045d78a29059e1aac1bc401d800213ac093806c8037000400184eb00da044400589df037e27b200cc001002e175c0018013022213ac0058c0309e6176c06d89d900121744019801900b201744e089e70c06246200cc20f001604c473a81b91d7d005e000800b0bae000c08884eb00da2b8458381bf0009004e0008013000204442ed80590d563ba400084f30bb6002c39c8cc512aa092452e811b1ef201fc16440138016277c275806d0222176c2eb89e5007e009a008c5db000100263558000800f3b84836823b21250006005801d000e000460180091c8a000c00d8011021a00b401783110d5e021435f87a1002e007c0514011803a001c00d801f0146018c0b58004800313a4000801d000e002410781230102004430485330026330c03e803d0bba16f42df85a103ba06043fd401382f204c2008c001003a001c10781230102045c1eb8f8d21d202a47a7400980220074003801f0026006401281ff0046173c00440199c8a00740038003003600640924025803a001c00985d9041d00660af81190031004e0018013180600bc357801d000e0094015802d0012091409280290ba6008a012c02b000600bc357801300da03fc00e8007005a300c722801b0c0e173c09280250e861cf405187a70f2e0be404285d90d3a140c0a781b50612167c1d38803017600d40b34029803a001c09185cf024a000c01786af002600b46018e4500361cfc3d2802502be046404c4025803a001c00f40138006000400980811f1613b4098402380c6006c022401d803a02ba00fc003005e1abc005806300363914008873f0f0a007c01285d30b9e00240918022804b000c045401f803600440058e45000600bc357884f0efe1dec00f834302be009401581250dda0b742f18084804b00440384023807e164a00fc0af00160076722802480171394005800709ca139c270801d09c6007c19081d522523aa4011806500ba40e481b84d100e9002e005820f003b139c272801f063e139400e8007001600542718123203a297404a8ebe803b139400f832109c2075480e84e50016000c009400b89ce007c27284e30052138444386070b9e002c2ce801d20122dfc18f80c70b2a0f1c1ea800301d6134c266811d012e00140aa800f01a6038408988d91ac601e401a8030803b2dfc18f80c700ea035c25d85c900d608c4509802a8017173c30384e309ca000c014801f0946139c26086cd0016015c04989552085002e00f84e509c600a427088870016173c27384a309820074362831f000613242678a45011e003c0898005063e005401c8d810b1e25544eb81a28073035c610807305d614f447b8042803b00a425184c109ce138c272801f09a200740668dab00ad00760aa801d0122015a014c4e70052016c00590cc8053139c25f84e5003e0c7c3b985cf045e00e2011c32103aa40f200fc0830bae139c014808300a6005400f83cd079e0f1c5bf84e10082008c21980768083000c04f80a10b9e03e4080805101aa29bc092803500b20232011c0830d3a12e200fc0830c0e128c029869d0106007c02084e10b3e15ec09280490106128c029869d003e01042cf857b024a15fc336804f02be005401484e30982024409680030e1202245f68151004602dc015836906d6016418780d91f8a033c05a892f008e185475b404f8d861222020ca65041a04b403486c50981007e04185d909c2020c1ea801f00521a7402984a30e12173c0438125009e010402a80490981013e04185cf024a014c27084a30f32012629a800500060424153815f017601b402f8d3480830f5400f825b009222f433685cf024a181c0018021002a0104027807b0c6e023404ac059005502360af8f051dae1854085407b8e12000c3728f2b1f763f1406f81d314aa001418784cd0129013e001804e8093173c3038003002a010408f80590092013e4aa8feb012501260278ec11daa398c05d8267006a0122027c06f0152399405d842d019500a6041802909c2139c00a809b009e01540ea808d00f60104191811f00b23aa203dc1d500f5026e04184e709c2138c44381d5013601ee191903c8053020c03d888709c2) (ReplayFast.packedGroup 2 0x90006005c00c8007004a004400e801300161344264800d002a001406880010126031a002c00505d205141fb8021070602447718e8d1dd639d40258067036204140a387470336077c0f0800f194e3b4a00ac005006e3afc000813e801b00140ff88a3006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41162 : (runProg 6 (evenMask 217) (s41162,get4 s41162 0) p41162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h95 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41162 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7299 u16 16),(R u1 Z4 1)⟩,⟨Z868,(R Z5114 u84 84),Z868,Z868⟩,⟨Z1831,Z5752,Z1831,Z1831⟩,⟨(R u62 Z2789 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z161,Z4022,(R Z7590 u28 28),Z161⟩,⟨Z1113,(R (R Z5317 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6031,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z6745,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4310 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1375,(R (R Z5403 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u108 Z2287 108),Z6204,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3294 126),Z6871,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4782,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1658,(R (R Z5562 u109 109) u117 117),Z1658,Z1658⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R Z7076 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,(R (R Z7406 u16 16) u104 104),(R u65 Z23 65)⟩,⟨Z935,(R (R Z5194 u26 26) u90 90),Z935,Z935⟩,⟨Z1888,Z5898,Z1888,Z1888⟩,⟨(R Z2849 u56 56),Z6604,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4146 u84 84),(R (R Z7733 u28 28) u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z6070,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6779 u16 16),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4399,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1445 u84 84),Z5426,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2356 62),Z6248,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6896 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4822 u117 117),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1703 65),Z5616,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6418,Z2613,Z2613⟩,⟨Z3596,(R Z7123 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R Z7458 u16 16) u95 95),(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5224,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1930,Z5964,Z1930,Z1930⟩,⟨(R u57 Z2936 57),(R Z6654 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4240 u117 117),(R Z7795 u95 95),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R (R Z5356 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u126 Z3195 126),Z6798,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4516,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u95 95),Z5462,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2409,(R Z6304 u16 16),Z2409,Z2409⟩,⟨Z3388,(R (R Z6937 u16 16) u95 95),Z3388,Z3388⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1741,Z5666,Z1741,Z1741⟩,⟨(R u116 Z2647 116),(R Z6460 u95 95),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3644,Z7160,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z7506,Z87⟩,⟨Z1077,Z5267,Z1077,Z1077⟩,⟨Z1975,(R Z5994 u95 95),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z6721 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5376 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6152 u104 104),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3228,(R (R Z6839 u28 28) u95 95),Z3228,Z3228⟩⟩,⟨⟨Z574,(R Z4648 u109 109),Z574,Z574⟩,⟨Z1606,(R Z5517 u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6346 u16 16),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3454,(R Z6993 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5713 u117 117),Z1764,Z1764⟩,⟨Z2723,Z6510,Z2723,Z2723⟩,⟨Z3707,Z7241,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,Z7308,(R u1 Z10 1)⟩,⟨Z897,(R Z5141 u84 84),Z897,Z897⟩,⟨Z1848,(R Z5818 u109 109),Z1848,Z1848⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6568 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z166,Z4042,(R Z7596 u28 28),Z166⟩,⟨Z1119,(R (R Z5322 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2031,(R Z6041 u16 16),Z2031,Z2031⟩,⟨(R u57 Z3031 57),Z6751,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u95 95),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2304,(R Z6214 u104 104),Z2304,Z2304⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6884,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4787 u26 26) u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1672 1),(R Z5577 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),Z6392,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3531,Z7084,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R Z7417 u16 16),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5198 u26 26) u90 90),Z943,Z943⟩,⟨Z1897,Z5922,Z1897,Z1897⟩,⟨(R u120 Z2858 120),(R Z6612 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4160 u84 84) u109 109),(R Z7741 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1146 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6078,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6783 u16 16) u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4408 u117 117),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1459,Z5432,Z1459,Z1459⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6260 u95 95),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3355,Z6909,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4838,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1713,(R Z5631 u109 109),Z1713,Z1713⟩,⟨Z2631,Z6426,Z2631,Z2631⟩,⟨Z3611,(R (R Z7132 u28 28) u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7465 u16 16),(R u1 Z44 1)⟩,⟨Z1046,Z5234,Z1046,Z1046⟩,⟨Z1945,(R Z5971 u16 16),Z1945,Z1945⟩,⟨(R u57 Z2942 57),Z6672,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4254 u26 26) u90 90),(R Z7824 u104 104),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R (R Z5361 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6128,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3200 126),Z6810,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z520,Z4531,Z520,Z520⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5487 u109 109),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2425,(R (R Z6312 u16 16) u28 28),Z2425,Z2425⟩,⟨Z3425,(R (R Z6941 u16 16) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z801,(R Z5062 u84 84),Z801,Z801⟩,⟨Z1749,(R Z5686 u109 109),Z1749,Z1749⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3651,Z7176,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),Z7515,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,Z5293,Z1086,Z1086⟩,⟨(R u7 Z1984 7),Z6002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),(R Z6726 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4289 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5381 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6176 u16 16),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3232 u64 64),(R (R Z6843 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z578,Z4666,Z578,Z578⟩,⟨Z1643,(R Z5528 u117 117),Z1643,Z1643⟩,⟨(R u108 Z2487 108),Z6354,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3488,Z7046,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1787 u43 43),(R (R Z5728 u109 109) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2732,Z6522,Z2732,Z2732⟩,⟨Z3713,(R Z7258 u95 95),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7332,(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z5170 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5834 u109 109) u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 Z2818 126),(R Z6576 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7633 u28 28),(R Z191 u84 84)⟩,⟨Z1125,(R (R Z5327 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2052,Z6048,Z2052,Z2052⟩,⟨(R u121 Z3048 121),Z6757,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4348,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1426,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1426,Z1426⟩,⟨Z2313,Z6232,Z2313,Z2313⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z615,(R (R Z4792 u26 26) u90 90),Z615,Z615⟩,⟨(R u1 Z1678 1),(R Z5590 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2585,Z6406,Z2585,Z2585⟩,⟨Z3547,(R Z7090 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7437 u16 16),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5203 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5942,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6628,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z289,(R Z4182 u84 84),(R Z7751 u28 28),Z289⟩,⟨(R u71 Z1161 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u44 44),Z6090,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6787 u16 16),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4424,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5439 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2386 126),(R Z6276 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z6918,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4848,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5652,Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z6438,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3616,Z7145,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R (R Z7480 u16 16) u104 104),(R u65 Z64 65)⟩,⟨Z1051,(R Z5254 u117 117),Z1051,Z1051⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6688 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4259 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R (R Z5366 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6134 u95 95),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3204 126),Z6818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4564,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1558,(R Z5499 u117 117),Z1558,Z1558⟩,⟨(R u107 Z2434 107),(R Z6320 u16 16),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3437,Z6959,Z3437,Z3437⟩⟩,⟨⟨(R Z805 u78 78),(R Z5071 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1756,Z5700,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6492,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3668,(R Z7195 u16 16),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),Z5302,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6010 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6735,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4295 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6184,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3258,(R Z6849 u95 95),Z3258,Z3258⟩⟩,⟨⟨Z584,Z4691,Z584,Z584⟩,⟨Z1650,Z5537,Z1650,Z1650⟩,⟨Z2507,(R Z6362 u28 28),Z2507,Z2507⟩,⟨Z3500,(R Z7068 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R Z5091 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1796 107),(R Z5734 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2741,(R (R Z6536 u28 28) u95 95),Z2741,Z2741⟩,⟨Z3737,(R Z7273 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R (R Z7357 u28 28) u104 104),(R u65 Z19 65)⟩,⟨Z917,(R Z5186 u84 84),Z917,Z917⟩,⟨Z1871,(R Z5859 u117 117),Z1871,Z1871⟩,⟨Z2838,(R Z6592 u95 95),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4132 u84 84),Z7705,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1129,Z1129⟩,⟨(R Z2056 u56 56),Z6057,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6767,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4376,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5420,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2320,(R Z6236 u16 16),Z2320,Z2320⟩,⟨Z3326,(R Z6892 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4797 u26 26) u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5609 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z6411 u28 28),Z2596,Z2596⟩,⟨Z3579,(R Z7102 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R (R Z7446 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z976,Z5208,Z976,Z976⟩,⟨Z1925,Z5958,Z1925,Z1925⟩,⟨(R u120 Z2913 120),Z6642,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z296,Z4208,(R (R Z7762 u28 28) u104 104),Z296⟩,⟨(R u71 Z1174 71),(R (R Z5351 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),Z6104,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6793,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4484 u109 109),Z493,Z493⟩,⟨(R Z1495 u95 95),(R Z5456 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2401,(R Z6296 u16 16),Z2401,Z2401⟩,⟨Z3382,(R Z6932 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R Z4882 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨(R u116 Z2643 116),Z6450,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3632,(R Z7153 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7494,(R u65 Z68 65)⟩,⟨(R Z1073 u117 117),Z5261,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1971 u104 104),Z5986,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6716 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4266 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R (R Z5371 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2232 107),Z6144,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3208 126),(R Z6829 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,(R Z4630 u109 109),Z548,Z548⟩,⟨Z1574,Z5508,Z1574,Z1574⟩,⟨(R u107 Z2446 107),(R Z6328 u16 16),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3446,(R Z6973 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z809,(R (R (R Z5075 u26 26) u84 84) u90 90),Z809,Z809⟩,⟨Z1760,Z5707,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6500 u95 95),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3689,(R Z7205 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3988 u26 26) u90 90),(R Z7578 u28 28),Z156⟩,⟨Z1105,(R (R Z5313 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6740,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4306 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5398 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2283 108),(R Z6194 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3263 u95 95),(R Z6858 u104 104),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4719 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1654 u95 95),Z5544,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z2525 57),Z6370,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3506,(R (R Z7072 u16 16) u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R Z5101 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨Z2772,(R Z6544 u28 28),Z2772,Z2772⟩,⟨Z3754,(R Z7294 u16 16),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7300 u16 16),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5119 u84 84) u109 109),Z877,Z877⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5761 u109 109),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 Z2790 62),(R Z6558 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z162,Z4026,(R Z7591 u28 28),Z162⟩,⟨Z1114,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6032,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6747,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R (R Z4311 u26 26) u90 90),Z387,Z387⟩,⟨Z1376,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨(R u108 Z2294 108),Z6206,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6875 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z593,(R (R Z4784 u26 26) u90 90),Z593,Z593⟩,⟨Z1659,(R Z5564 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6382 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R (R Z7077 u16 16) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,(R Z7411 u16 16),(R u65 Z25 65)⟩,⟨Z938,(R (R Z5195 u26 26) u90 90),Z938,Z938⟩,⟨Z1893,Z5906,Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6606,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R (R Z7734 u28 28) u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6072,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6780 u16 16),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4400,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5427 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6252,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4825,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1704 65),(R Z5625 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z6420,Z2626,Z2626⟩,⟨Z3608,(R (R Z7128 u28 28) u95 95),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7461 u16 16),(R u1 Z41 1)⟩,⟨Z1023,(R Z5227 u109 109),Z1023,Z1023⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z6656 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4248,Z7805,(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R (R Z5357 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6116,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3197 126),(R Z6801 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4524 u109 109),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1530 126),Z5463,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2411,(R Z6308 u16 16),Z2411,Z2411⟩,⟨Z3390,(R Z6938 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z790,(R Z5058 u84 84),Z790,Z790⟩,⟨Z1743,Z5670,Z1743,Z1743⟩,⟨(R u116 Z2648 116),Z6462,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3645,(R Z7164 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7511,Z88⟩,⟨Z1079,(R Z5273 u117 117),Z1079,Z1079⟩,⟨(R Z1976 u104 104),(R Z5996 u95 95),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z6723,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R Z5377 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6168,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3229,(R Z6840 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z575,Z4651,Z575,Z575⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6348 u16 16),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3455,(R Z6994 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨Z2726,Z6512,Z2726,Z2726⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7309,(R u1 Z12 1)⟩,⟨Z909,(R Z5142 u84 84),Z909,Z909⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5819 u109 109) u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6570 u95 95),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z4046,(R Z7598 u95 95),(R Z188 u84 84)⟩,⟨Z1121,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨Z2035,(R Z6042 u16 16),Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z6753,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4340 u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1391,(R (R Z5410 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2306,(R Z6216 u104 104),Z2306,Z2306⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4788 u26 26) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1674 1),Z5580,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2582 u52 52),Z6398,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3534,(R Z7085 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R (R Z7418 u16 16) u104 104),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1898,Z5926,Z1898,Z1898⟩,⟨(R u120 Z2859 120),Z6618,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z270,(R Z4162 u84 84),(R Z7742 u28 28),Z270⟩,⟨(R u7 Z1148 7),(R (R Z5342 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6080,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z6784 u16 16) u95 95),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u14 Z453 14),Z4416,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1461,(R Z5435 u109 109),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z6264,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,Z5642,Z1714,Z1714⟩,⟨Z2632,Z6428,Z2632,Z2632⟩,⟨Z3613,(R Z7134 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7469 u16 16) u104 104),(R u1 Z45 1)⟩,⟨Z1047,(R Z5243 u117 117),Z1047,Z1047⟩,⟨Z1949,(R Z5972 u16 16),Z1949,Z1949⟩,⟨(R u57 Z2943 57),(R Z6678 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4255 u26 26) u90 90),(R Z7834 u104 104),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R (R Z5362 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3201 126),Z6811,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z522,(R Z4540 u117 117),Z522,Z522⟩,⟨Z1554,Z5492,Z1554,Z1554⟩,⟨(R Z2427 u43 43),(R (R Z6314 u16 16) u95 95),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3427,(R Z6949 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z802,(R (R Z5065 u84 84) u109 109),Z802,Z802⟩,⟨Z1750,Z5688,Z1750,Z1750⟩,⟨Z2659,(R Z6474 u104 104),Z2659,Z2659⟩,⟨Z3656,(R Z7178 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3911 u26 26) u90 90),(R Z7517 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5294 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4291 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6178,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3233 u64 64),(R Z6845 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4668,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1644,Z5530,Z1644,Z1644⟩,⟨(R u108 Z2493 108),Z6356,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3489,(R Z7048 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5730 u109 109),Z1788,Z1788⟩,⟨Z2735,Z6524,Z2735,Z2735⟩,⟨Z3715,Z7265,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z7333 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5171 u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),Z5845,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2825,(R Z6580 u95 95),Z2825,Z2825⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z7688 u28 28) u95 95),(R Z192 u84 84)⟩,⟨Z1126,(R (R Z5328 u26 26) u90 90),Z1126,Z1126⟩,⟨(R Z2053 u56 56),Z6050,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3055 121),(R Z6759 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,(R (R Z5417 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2316,(R Z6233 u16 16),Z2316,Z2316⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨Z625,(R (R Z4793 u26 26) u90 90),Z625,Z625⟩,⟨(R u65 Z1689 65),Z5596,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z6408,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,Z7096,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R (R Z7439 u16 16) u104 104),(R u65 Z33 65)⟩,⟨Z969,(R (R (R Z5204 u26 26) u90 90) u117 117),Z969,Z969⟩,⟨(R (R Z1922 u109 109) u117 117),Z5954,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u120 Z2908 120),Z6632,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z292,(R Z4184 u84 84),(R Z7753 u28 28),Z292⟩,⟨(R u71 Z1165 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u44 44),Z6092,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6788 u16 16) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4440 u109 109),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1471 u30 30),Z5441,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2388 126),Z6284,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4857,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5653,Z1724,Z1724⟩,⟨(R Z2637 u52 52),Z6440,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3618,Z7146,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7487 u16 16),(R u65 Z65 65)⟩,⟨Z1054,Z5256,Z1054,Z1054⟩,⟨Z1959,Z5980,Z1959,Z1959⟩,⟨(R u57 Z2948 57),Z6706,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4260 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R (R Z5367 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6136 u95 95),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6819 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4567,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1559,Z5502,Z1559,Z1559⟩,⟨Z2435,(R Z6322 u16 16),Z2435,Z2435⟩,⟨Z3439,(R Z6961 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z806 u78 78),(R Z5072 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1757,Z5701,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6494 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3670,(R Z7196 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3978 u84 84),(R (R Z7526 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5308 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6012 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6737,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6188,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3259 u95 95),(R (R Z6851 u95 95) u104 104),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u108 Z585 108),Z4704,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1651,(R Z5538 u117 117),Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R Z6364 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7069 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R Z5092 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z5737,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2743,(R Z6538 u28 28),Z2743,Z2743⟩,⟨Z3738,Z7275,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z7399 u16 16),(R u65 Z20 65)⟩,⟨Z921,(R (R Z5188 u84 84) u117 117),Z921,Z921⟩,⟨Z1876,(R Z5871 u117 117),Z1876,Z1876⟩,⟨Z2839,(R Z6598 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4136 u84 84),Z7706,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6769 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5423 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2348,Z6238,Z2348,Z2348⟩,⟨Z3328,Z6893,Z3328,Z3328⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4798 u26 26) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1698 65),Z5610,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),(R Z6412 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3589,Z7107,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7447 u16 16) u28 28),(R u1 Z37 1)⟩,⟨Z982,(R Z5214 u109 109),Z982,Z982⟩,⟨Z1926,Z5959,Z1926,Z1926⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6644,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4212,(R Z7769 u95 95),(R Z297 u78 78)⟩,⟨Z1182,(R (R Z5352 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u108 Z2173 108),Z6108,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3181 62),Z6794,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z496,Z4490,Z496,Z496⟩,⟨(R Z1496 u95 95),Z5457,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2403,(R Z6298 u16 16),Z2403,Z2403⟩,⟨Z3384,(R Z6933 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4896,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5659 u117 117),Z1734,Z1734⟩,⟨(R u116 Z2644 116),Z6452,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3633,Z7155,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7501,(R u65 Z69 65)⟩,⟨(R Z1074 u117 117),Z5262,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1972 u104 104),Z5988,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2953 121),Z6717,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4272 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),(R (R Z5372 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2233 107),Z6148,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3209 126),Z6831,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4632 u109 109),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1577,(R Z5513 u109 109),Z1577,Z1577⟩,⟨(R Z2451 u109 109),(R (R Z6330 u16 16) u104 104),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3447,Z6976,Z3447,Z3447⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1761,(R Z5709 u109 109),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6502,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3690,Z7208,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z158,Z4002,Z7581,Z158⟩,⟨Z1108,(R (R Z5314 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6028,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6741,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4307 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2284 108),(R Z6196 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3291 126),(R Z6864 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z589,Z4732,Z589,Z589⟩,⟨(R Z1655 u95 95),(R Z5559 u109 109),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u121 Z2535 121),Z6374,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R (R Z7073 u16 16) u95 95),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5107 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5746,Z1819,Z1819⟩,⟨(R u62 Z2777 62),(R Z6546 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3756,(R Z7295 u16 16),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7301 u16 16),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),(R (R Z5130 u84 84) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 Z1846 108),(R Z5766 u109 109),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2792 62),(R Z6560 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z163,Z4030,(R (R Z7592 u28 28) u104 104),Z163⟩,⟨Z1116,(R (R Z5320 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z6036,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6749 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4313,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u95 95),(R (R Z5406 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2297,Z6208,Z2297,Z2297⟩,⟨(R u126 Z3303 126),(R Z6877 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R (R Z4785 u26 26) u90 90),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5565 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R Z6384 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3524,Z7082,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R (R Z7413 u16 16) u28 28),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5196 u26 26) u90 90),Z940,Z940⟩,⟨Z1894,Z5910,Z1894,Z1894⟩,⟨(R u120 Z2856 120),Z6608,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z247,(R Z4150 u84 84),(R (R Z7735 u28 28) u95 95),Z247⟩,⟨(R u7 Z1143 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6074,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6781 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z436,Z4404,Z436,Z436⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R Z6254 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z4834 u117 117),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1706,(R Z5627 u109 109),Z1706,Z1706⟩,⟨Z2629,Z6422,Z2629,Z2629⟩,⟨Z3609,(R Z7129 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7462 u16 16),(R u1 Z42 1)⟩,⟨Z1032,Z5228,Z1032,Z1032⟩,⟨Z1933,(R Z5969 u16 16),Z1933,Z1933⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4252,(R Z7809 u104 104),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R (R Z5358 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6120,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3198 126),Z6806,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4528,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1535 126),(R Z5483 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,(R (R Z6310 u16 16) u28 28),Z2415,Z2415⟩,⟨Z3422,(R Z6939 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z791,(R Z5059 u84 84),Z791,Z791⟩,⟨Z1744,(R Z5682 u109 109),Z1744,Z1744⟩,⟨(R u116 Z2649 116),Z6464,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3647,(R Z7166 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R Z7512 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,(R Z5287 u109 109),Z1080,Z1080⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6724,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4286 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6172,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3230,(R Z6841 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u108 Z576 108),Z4654,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5524 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2481 108),Z6350,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3456,(R Z6995 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z5716,Z1768,Z1768⟩,⟨Z2729,(R Z6514 u104 104),Z2729,Z2729⟩,⟨Z3710,(R (R Z7252 u28 28) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7320,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5146 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1853 108),(R (R Z5828 u109 109) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2815 126),(R Z6572 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z189,(R Z4124 u84 84),Z7612,Z189⟩,⟨Z1123,(R (R Z5325 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2041,(R Z6044 u16 16),Z2041,Z2041⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4342,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1392 u95 95),(R (R Z5411 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2308,Z6224,Z2308,Z2308⟩,⟨Z3317,(R Z6886 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4789 u26 26) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1675 1),(R Z5583 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2583 u52 52),Z6400,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3545,Z7087,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z7427 u16 16),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5201 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u109 109),Z5930,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2860 120),Z6620,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z285,(R Z4172 u84 84),(R (R Z7743 u28 28) u104 104),Z285⟩,⟨(R u7 Z1149 7),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6082 u104 104),Z2136,Z2136⟩,⟨Z3124,(R Z6785 u16 16),Z3124,Z3124⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4418,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1464,Z5437,Z1464,Z1464⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6268,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4842,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5646,Z1718,Z1718⟩,⟨Z2633,(R Z6430 u104 104),Z2633,Z2633⟩,⟨Z3614,(R Z7136 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7471 u16 16),(R u65 Z62 65)⟩,⟨Z1049,Z5247,Z1049,Z1049⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨(R u57 Z2945 57),(R Z6680 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4256 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5363 u26 26) u90 90),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6131 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6813 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4548,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1555,Z5494,Z1555,Z1555⟩,⟨(R u107 Z2432 107),(R (R Z6316 u16 16) u95 95),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3428,(R Z6950 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z803,(R Z5066 u84 84),Z803,Z803⟩,⟨Z1752,(R Z5694 u117 117),Z1752,Z1752⟩,⟨Z2665,(R Z6476 u104 104),Z2665,Z2665⟩,⟨Z3663,(R Z7191 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R (R Z7522 u28 28) u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,Z5296,Z1089,Z1089⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z6733 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4292 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1353,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1353,Z1353⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6180,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3234 u64 64),(R Z6847 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z580,Z4671,Z580,Z580⟩,⟨Z1646,Z5531,Z1646,Z1646⟩,⟨(R u108 Z2499 108),Z6358,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3491,(R Z7053 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),(R Z5731 u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2738,Z6532,Z2738,Z2738⟩,⟨Z3733,Z7266,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7334 u95 95),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5176 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1860 116),Z5846,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2836,(R (R Z6582 u95 95) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R Z5329 u26 26) u90 90),Z1127,Z1127⟩,⟨(R Z2054 u56 56),Z6052,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6761,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4356 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,Z5418,Z1430,Z1430⟩,⟨Z2318,(R Z6234 u16 16),Z2318,Z2318⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4794 u26 26) u90 90),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),(R Z6409 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R (R (R Z7444 u16 16) u28 28) u95 95),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5206 u26 26) u90 90),Z971,Z971⟩,⟨(R (R Z1923 u109 109) u117 117),Z5956,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6634 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4192 u26 26) u90 90),(R (R Z7754 u28 28) u104 104),(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z6098,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6790 u16 16),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4470,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z5449,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z6921,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),Z4858,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,(R Z5655 u109 109),Z1726,Z1726⟩,⟨(R u116 Z2640 116),Z6446,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3619,(R Z7147 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7489,(R u65 Z66 65)⟩,⟨Z1070,Z5258,Z1070,Z1070⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R u121 Z2949 121),Z6708,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4261 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R (R Z5368 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2226 107),Z6138,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),Z6821,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z540,(R Z4624 u109 109),Z540,Z540⟩,⟨Z1560,(R Z5504 u117 117),Z1560,Z1560⟩,⟨Z2437,(R Z6324 u16 16),Z2437,Z2437⟩,⟨Z3443,Z6964,Z3443,Z3443⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1758,(R Z5703 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2700 116),(R Z6496 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3675,(R (R Z7197 u16 16) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z3979 u84 84),Z7567,Z141⟩,⟨Z1103,(R Z5309 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1360,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1360,Z1360⟩,⟨(R u108 Z2279 108),Z6190,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3260 u95 95),(R Z6853 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z586,Z4707,Z586,Z586⟩,⟨Z1652,Z5540,Z1652,Z1652⟩,⟨(R u57 Z2512 57),(R Z6366 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z7070 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z5095 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R Z5739 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2744,(R Z6540 u28 28),Z2744,Z2744⟩,⟨Z3739,(R Z7278 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R (R Z7401 u16 16) u28 28),(R u65 Z21 65)⟩,⟨Z926,(R Z5192 u84 84),Z926,Z926⟩,⟨Z1879,Z5878,Z1879,Z1879⟩,⟨Z2842,(R Z6600 u95 95),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4142 u84 84),(R Z7707 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6771,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4390 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1443 u90 90),Z5424,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2351 62),Z6240,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z6894,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z657 14),Z4799,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),Z5612,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),(R Z6414 u95 95),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,(R Z7118 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R (R Z7448 u16 16) u28 28) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5221,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1927,Z5960,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6650,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4224 u109 109),(R (R Z7771 u95 95) u104 104),(R Z298 u78 78)⟩,⟨Z1193,(R (R Z5353 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u108 Z2175 108),(R Z6110 u16 16),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3191 62),Z6795,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z499,(R Z4500 u117 117),Z499,Z499⟩,⟨(R Z1497 u95 95),Z5459,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2404,(R Z6300 u16 16),Z2404,Z2404⟩,⟨Z3385,(R Z6934 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4899 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R u116 Z2645 116),(R Z6454 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3641,Z7157,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨(R Z1075 u117 117),(R Z5264 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1973 u104 104),(R Z5990 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),Z6719,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4274 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2234 107),(R Z6149 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3210 126),Z6832,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4636 u109 109) u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1578,Z5515,Z1578,Z1578⟩,⟨Z2454,(R (R Z6332 u16 16) u104 104),Z2454,Z2454⟩,⟨Z3451,(R Z6982 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z811,(R (R (R Z5077 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1762,Z5710,Z1762,Z1762⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6506,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3691,(R Z7217 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z159,Z4006,(R (R Z7588 u28 28) u95 95),Z159⟩,⟨Z1110,(R (R Z5315 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6029,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6742,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4308 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R (R Z5401 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u108 Z2285 108),(R Z6200 u95 95),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6866,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u108 Z590 108),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1656 u95 95),(R Z5560 u109 109),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u121 Z2541 121),Z6376,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7074 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z859,(R (R Z5111 u84 84) u117 117),Z859,Z859⟩,⟨Z1822,(R Z5748 u117 117),Z1822,Z1822⟩,⟨(R u62 Z2780 62),(R Z6548 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3757,(R (R Z7297 u16 16) u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R (R Z7302 u16 16) u104 104),(R u1 Z7 1)⟩,⟨Z887,(R Z5136 u84 84),Z887,Z887⟩,⟨(R u116 Z1847 116),Z5777,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6566 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z164,(R Z4034 u117 117),(R Z7594 u28 28),Z164⟩,⟨Z1118,(R (R Z5321 u26 26) u90 90),Z1118,Z1118⟩,⟨(R Z2024 u104 104),Z6040,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3029 57),Z6750,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4316,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u95 95),(R (R Z5407 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2299,Z6212,Z2299,Z2299⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6882,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4786 u26 26) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1666 1),Z5576,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6390,Z2560,Z2560⟩,⟨Z3525,Z7083,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,(R Z7416 u16 16),(R u65 Z27 65)⟩,⟨Z942,(R (R Z5197 u26 26) u90 90),Z942,Z942⟩,⟨Z1895,(R Z5918 u95 95),Z1895,Z1895⟩,⟨(R u120 Z2857 120),(R Z6610 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z259,(R Z4151 u84 84),(R (R (R Z7736 u28 28) u95 95) u104 104),Z259⟩,⟨(R u7 Z1145 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6076,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),(R Z6782 u16 16),(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩⟩,⟨⟨Z440,(R Z4405 u117 117),Z440,Z440⟩,⟨Z1458,Z5430,Z1458,Z1458⟩,⟨(R u62 Z2362 62),(R Z6256 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4837,Z705,Z705⟩,⟨Z1712,(R (R Z5628 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2630,Z6424,Z2630,Z2630⟩,⟨Z3610,(R Z7130 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R (R Z7463 u16 16) u104 104),(R u1 Z43 1)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨Z1937,(R Z5970 u16 16),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z6670,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4253 u26 26) u90 90),Z7816,(R u7 Z317 7)⟩,⟨Z1210,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6124,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3199 126),(R Z6808 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4530,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5486 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u43 43),(R (R Z6311 u16 16) u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3424,(R Z6940 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z794,(R Z5060 u84 84),Z794,Z794⟩,⟨Z1746,(R Z5685 u109 109),Z1746,Z1746⟩,⟨Z2655,Z6468,Z2655,Z2655⟩,⟨Z3649,(R Z7173 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R Z7513 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5288 u109 109) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6000,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6725,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R (R Z4288 u26 26) u90 90),Z334,Z334⟩,⟨(R Z1282 u90 90),(R (R Z5380 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6174 u16 16),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3231,(R Z6842 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z577,(R Z4659 u117 117),Z577,Z577⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5525,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2484,Z6352,Z2484,Z2484⟩,⟨Z3458,(R (R Z6996 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1771,(R Z5725 u109 109),Z1771,Z1771⟩,⟨Z2731,(R Z6516 u104 104),Z2731,Z2731⟩,⟨Z3712,(R Z7254 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5156 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),(R Z5831 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2816 126),(R Z6574 u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4125 u26 26) u84 84) u90 90),(R Z7613 u104 104),(R Z190 u84 84)⟩,⟨Z1124,(R (R Z5326 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6756,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4347,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1393 u95 95),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2310,Z6230,Z2310,Z2310⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨Z612,(R (R (R Z4791 u26 26) u90 90) u109 109),Z612,Z612⟩,⟨(R u1 Z1677 1),Z5586,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2584 u52 52),Z6404,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3546,Z7088,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R (R Z7434 u16 16) u28 28),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5202 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5934 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2877 u117 117),Z6626,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z286,(R (R Z4176 u84 84) u117 117),(R (R Z7749 u28 28) u104 104),Z286⟩,⟨(R u71 Z1158 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z6084 u104 104),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6786 u16 16),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4420,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1469 u30 30),Z5438,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6272,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3372,(R Z6912 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4845 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R Z5649 u117 117),Z1720,Z1720⟩,⟨(R Z2634 u52 52),(R Z6432 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3615,(R Z7138 u95 95),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R (R Z7474 u16 16) u104 104),(R u65 Z63 65)⟩,⟨Z1050,(R Z5250 u109 109),Z1050,Z1050⟩,⟨Z1955,Z5976,Z1955,Z1955⟩,⟨(R u57 Z2946 57),(R Z6686 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4258 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3203 126),Z6815,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4552,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1557,Z5498,Z1557,Z1557⟩,⟨(R u107 Z2433 107),(R Z6318 u16 16),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3430,Z6951,Z3430,Z3430⟩⟩,⟨⟨Z804,(R Z5067 u84 84),Z804,Z804⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6484,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3665,(R (R Z7192 u16 16) u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R Z7523 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,(R Z5299 u117 117),Z1092,Z1092⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6734,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4294 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6182,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3254,(R Z6848 u95 95),Z3254,Z3254⟩⟩,⟨⟨(R u108 Z582 108),(R Z4679 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1649,(R Z5534 u109 109),Z1649,Z1649⟩,⟨(R Z2504 u104 104),Z6360,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3498,Z7065,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R Z5088 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z5732,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2740,(R (R Z6534 u28 28) u95 95),Z2740,Z2740⟩,⟨Z3735,(R Z7267 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R Z7355 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5181 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5849 u117 117),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2837,(R (R Z6584 u95 95) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4131 u84 84),(R Z7698 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R Z5330 u26 26) u90 90),Z1128,Z1128⟩,⟨(R Z2055 u56 56),Z6056,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),(R Z6764 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4367,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1439,Z5419,Z1439,Z1439⟩,⟨Z2319,(R Z6235 u16 16),Z2319,Z2319⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4795 u26 26) u90 90) u117 117),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),(R Z6410 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3575,Z7100,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R (R Z7445 u16 16) u28 28),Z35⟩,⟨Z973,(R (R Z5207 u26 26) u90 90),Z973,Z973⟩,⟨Z1924,Z5957,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6636 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4200,(R (R Z7760 u28 28) u104 104),(R Z295 u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u44 44),Z6100,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6792 u16 16),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4472,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1490,Z5452,Z1490,Z1490⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z6294 u16 16),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3380,(R Z6922 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z4881 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1727,Z5656,Z1727,Z1727⟩,⟨(R u116 Z2642 116),Z6448,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3620,Z7152,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R Z7491 u28 28),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R Z5260 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1969,Z5984,Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z6713,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4263 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z6140,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3207 126),(R Z6824 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,(R Z4627 u109 109),Z546,Z546⟩,⟨Z1566,(R Z5505 u117 117),Z1566,Z1566⟩,⟨(R u107 Z2444 107),(R Z6326 u16 16),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1759,(R Z5704 u117 117),Z1759,Z1759⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6498 u95 95),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3677,Z7203,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3986 u26 26) u90 90),(R Z7568 u28 28),Z155⟩,⟨Z1104,Z5312,Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z6020,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6739 u95 95),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1361,(R (R Z5397 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u108 Z2281 108),Z6192,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3261 u95 95),Z6857,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4716 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1653 u95 95),Z5541,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u57 Z2518 57),(R Z6368 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z7071 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z5100 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5741,Z1814,Z1814⟩,⟨Z2745,(R Z6542 u28 28),Z2745,Z2745⟩,⟨Z3741,(R Z7293 u16 16),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R Z7404 u16 16),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5193 u26 26) u90 90),Z932,Z932⟩,⟨Z1885,Z5890,Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6602,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4144 u84 84),(R Z7713 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R Z6068 u95 95),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z6772,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4392 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5425,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6244,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,Z6895,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z4818 u109 109),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1701 65),(R Z5613 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6416 u95 95),Z2611,Z2611⟩,⟨Z3594,Z7121,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7454 u16 16) u95 95),(R u1 Z39 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5223,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1928,Z5962,Z1928,Z1928⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6652,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4231,(R (R Z7777 u95 95) u104 104),(R u7 Z304 7)⟩,⟨Z1203,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1203,Z1203⟩,⟨(R u108 Z2177 108),(R Z6112 u16 16),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6796 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z514,Z4508,Z514,Z514⟩,⟨Z1498,(R Z5460 u117 117),Z1498,Z1498⟩,⟨Z2405,(R Z6302 u16 16),Z2405,Z2405⟩,⟨Z3386,(R (R Z6936 u16 16) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R Z4900 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,Z5662,Z1738,Z1738⟩,⟨(R u116 Z2646 116),(R Z6456 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,(R Z7158 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7503 u95 95),(R u65 Z71 65)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨(R Z1974 u104 104),(R Z5992 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),Z6720,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R Z5375 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2241 107),(R Z6151 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z6834 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z573,(R Z4646 u109 109),Z573,Z573⟩,⟨Z1579,Z5516,Z1579,Z1579⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6340 u16 16),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3452,(R Z6983 u95 95),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5712,Z1763,Z1763⟩,⟨Z2722,Z6508,Z2722,Z2722⟩,⟨Z3696,Z7220,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z160,Z4010,(R Z7589 u28 28),Z160⟩,⟨Z1112,(R (R Z5316 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6030,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6743 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4309 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R (R Z5402 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u108 Z2286 108),Z6202,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3293 126),(R Z6869 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4768 u26 26) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1657 u95 95),(R Z5561 u109 109),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u121 Z2542 121),Z6378,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z7075 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z5113 u84 84),Z864,Z864⟩,⟨Z1825,(R Z5749 u117 117),Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3758,(R (R Z7298 u16 16) u95 95),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41162 ok41162)
