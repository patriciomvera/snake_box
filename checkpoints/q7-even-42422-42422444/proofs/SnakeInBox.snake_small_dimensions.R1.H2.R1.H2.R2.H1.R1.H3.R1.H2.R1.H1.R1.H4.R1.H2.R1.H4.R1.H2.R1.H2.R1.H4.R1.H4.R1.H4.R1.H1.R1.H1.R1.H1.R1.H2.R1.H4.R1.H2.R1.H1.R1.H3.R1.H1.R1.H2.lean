import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929064) (lf 909818389160312864) (lf 90117)) (node (lf 26940786663461) (lf 9150404810258172526636) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 6124985639985762959368) (lf 8121147495) (lf 8121147495))) (node (node (lf 684626317392527492) (lf 15704342539) (lf 855785095410728998) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 109964048269376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 134699301601288) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 101164197462024) (lf 3326217) (lf 3326217))) (node (node (lf 3422773267) (lf 1143997876691861528) (lf 111063023157322) (lf 3422773267)) (node (lf 140200686117039) (lf 7527172402059630149686) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612319) (lf 137999044444186) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473723) (lf 7453250294686092181516) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 15435874344) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 8634085138372831739968) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084363) (lf 16845832240) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 891794095985967124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335429) (lf 918828891312324652) (lf 107758045659168) (lf 1335429)) (node (lf 129204361715875) (lf 8633977040986658373676) (lf 129204361715875) (lf 129204361715875)) (node (lf 1843405) (lf 9150611997831264501844) (lf 1843405) (lf 1843405)) (node (lf 206716307161204) (lf 909801896485765128) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9887797105876965343236) (lf 954868683179196480) (lf 891803991590617126) (lf 9887797105876965343236)) (node (lf 11437260579116744491030) (lf 128656283091016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765570287955625001034) (lf 1130484879725854732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 6051198665889813790732) (lf 3211543) (lf 3211543))) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115624304824) (lf 8265096208204882935862) (lf 106115624304824) (lf 106115624304824)) (node (lf 6913040483) (lf 138001460477984) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7453376395475658784780) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225560) (lf 954873077803057192) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13490512009) (lf 8633995070778330677320) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 16443179096) (lf 7315742821) (lf 7315742821)) (node (lf 3187075) (lf 882795691481792534) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 7453250307880231714852) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 9371900847131911159852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728707) (lf 9372063002007264231514) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 74774172925960) (lf 2089087) (lf 2089087))) (node (node (lf 647199) (lf 1144024265575612488) (lf 891806190613872682) (lf 647199)) (node (lf 136902151184567) (lf 136353669906516) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 1130493676355878932) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 693631310576697356) (lf 3195173) (lf 3195173))) (node (node (lf 18143619751945) (lf 8265042148516679974936) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 9371972910223507357750) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 1103489671851704356) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490133) (lf 7453178241490100633620) (lf 3490133) (lf 3490133))) (node (node (lf 15235113123) (lf 1026940568519524392) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 8486511190180933402696) (lf 129207314784459) (lf 129207314784459)) (node (lf 958547) (lf 1130525565414785092) (lf 958547) (lf 958547)) (node (lf 83571943604235) (lf 12348751894) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1105927) (lf 14630469643) (lf 7453367401470543560740) (lf 1105927)) (node (lf 4228243499) (lf 9150620983040286703660) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 137999850315814) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 747672312316477448) (lf 3227907) (lf 3227907))) (node (node (lf 1695919) (lf 1026940570868416602) (lf 108859033698352) (lf 1695919)) (node (lf 172626681348122) (lf 139653278580836) (lf 172626681348122) (lf 172626681348122)) (node (lf 1826911) (lf 16844718102) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 6125057699778824273932) (lf 3326251) (lf 3326251))) (node (node (lf 10403094669) (lf 954857684640038952) (lf 10403094669) (lf 10403094669)) (node (lf 117111747322053) (lf 8633995066380284166208) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007367) (lf 1130514568285077542) (lf 15504007367) (lf 15504007367)) (node (lf 3375461) (lf 747678907909849108) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 8412670172889455689804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603)) (node (lf 981868290710913048) (lf 909811792090628122) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 155655) (lf 126452897726504) (lf 12348424224) (lf 155655)) (node (lf 1333091880732508196) (lf 7822284272944942678060) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695943) (lf 9371999943915899535436) (lf 1695943) (lf 1695943)) (node (lf 7986798647) (lf 7453151213295266594824) (lf 7986798647) (lf 7986798647))) (node (node (lf 900803498022609030) (lf 16644137080) (lf 101166210547750) (lf 900803498022609030)) (node (lf 3691405331) (lf 123158187999296) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 1103489669972656136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 855758701897170952) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 7527046284777389129752) (lf 882809986475393086) (lf 14161191059)) (node (lf 864796144030826654) (lf 8412616117599299239990) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 101164465389580) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 954863182198259752) (lf 4228112407) (lf 4228112407)) (node (lf 15503843527) (lf 8634103152771341254720) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 138001997414448) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359091) (lf 999880487445659668) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 981879286095626284) (lf 7382695968) (lf 1335431)) (node (lf 1053936882281627786) (lf 8043699245025388494892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101141137) (lf 9371999948313946046548) (lf 15101141137) (lf 15101141137)) (node (lf 136905708437688) (lf 693629111553441800) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13758505101) (lf 1144019867529101376) (lf 999890383050309670) (lf 13758505101)) (node (lf 105015777091763) (lf 119860458373196) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 1130496974353940492) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 828743704692031500) (lf 3326231) (lf 3326231))) (node (node (lf 84022336846697872777953286) (lf 136349643374616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953551032) (lf 9150539923744552026166) (lf 12953551032) (lf 12953551032)) (node (lf 6913024035) (lf 16442392608) (lf 6913024035) (lf 6913024035)) (node (lf 3490121) (lf 909804097925365772) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 981896874993221672) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 8265096218100487585864) (lf 13490495625) (lf 13490495625)) (node (lf 7315693613) (lf 1130511271360757822) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 101166210138134) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 12886040640) (lf 891802890870849572) (lf 4630618117)) (node (lf 103915460010125) (lf 8634058105779951190060) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 7231862342004387381256) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187975) (lf 981896878281670732) (lf 108863999754288) (lf 1187975)) (node (lf 136352328261814) (lf 126458467762266) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321741) (lf 138001058529300) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 7010456379322219577356) (lf 3260711) (lf 3260711))) (node (node (lf 10330573015638421438472) (lf 8412634115505134338072) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 1130525563267301412) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359067) (lf 909808493555613716) (lf 3359067) (lf 3359067))) (node (node (lf 55528357437477) (lf 1144034160575987752) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768067) (lf 8486529204579442917448) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091)) (node (lf 83565568262155) (lf 909834881834975254) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 581639) (lf 15033171979) (lf 909817290588504100) (lf 581639)) (node (lf 7449600047) (lf 9372062976718496792620) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 1130480481410842632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 122053173428272) (lf 2214731789)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 134703462531094) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 7453223273088327909388) (lf 3211569) (lf 3211569))) (node (node (lf 12684796045) (lf 1035922479140667432) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 137999850258470) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506533) (lf 7453250299084138692628) (lf 3506533) (lf 3506533))) (node (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980237) (lf 9371900864724097204300) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 6124949611188743929864) (lf 1859795) (lf 1859795)) (node (lf 1143997877296545816) (lf 7453367395972985421850) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 548875) (lf 136348770959400) (lf 104465953177632) (lf 548875)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 9150566961834990714964) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 693629111150755848) (lf 17114783975) (lf 17114783975))) (node (node (lf 352267) (lf 864791193073483830) (lf 7305766428382346068006) (lf 352267)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210304249880) (lf 1103492968507588616) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244303) (lf 882780301137838088) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 8191246189211708604484) (lf 1220629)) (node (lf 9371810785588483047582) (lf 7822338321638029361206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332555800609) (lf 137999044771866) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522881) (lf 855785093665898508) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 1116992771199516712) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 9150639008433912496192) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475754) (lf 16845045808) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3252619) (lf 3221487638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 1026915282100977708) (lf 828753601907441700) (lf 1597579)) (node (lf 26941055131661) (lf 9150503889449974857772) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 8634085152666482901082) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 747672307484590088) (lf 893021) (lf 893021))) (node (node (lf 7527046280383705464964) (lf 954873081225707592) (lf 909820588183650346) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 128656551526476) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 909804098395127820) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 7379562404179991855128) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 9371927874227233570870) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 81366008119316) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 981901273039798312) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 9150539933640156676168) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 134702925807678) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539325) (lf 91265370996758) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074084997) (lf 13690830859) (lf 855785095276511268) (lf 11074084997)) (node (lf 846771849111306380) (lf 8486511174787770613804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133264076869) (lf 9372063005305799114848) (lf 51133264076869) (lf 51133264076869)) (node (lf 140204511772894) (lf 738665113061720072) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1302667) (lf 1144026463994478603) (lf 891817184522125360) (lf 1302667)) (node (lf 136352328261784) (lf 125359358771296) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 1130514567077117972) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 8191048000041778364428) (lf 3424553) (lf 3424553))) (node (node (lf 12349284500) (lf 8412724187497681911832) (lf 12349284500) (lf 12349284500)) (node (lf 55530505183301) (lf 8412616123096857378880) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 137999849750566) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539291) (lf 7231862348601457147924) (lf 3539291) (lf 3539291))) (node (node (lf 10773348921001831055364) (lf 1117015860944044072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058123378647646346) (lf 8634112164368642523208) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023669) (lf 138001997742150) (lf 2023669) (lf 2023669)) (node (lf 10201653272) (lf 111056580591638) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1122313) (lf 15301640203) (lf 7231889380094826070054) (lf 1122313)) (node (lf 104465350082726) (lf 116560447045686) (lf 104465350082726) (lf 104465350082726)) (node (lf 135254830104774) (lf 1130488177992351752) (lf 135254830104774) (lf 135254830104774)) (node (lf 3514795) (lf 891787497708060680) (lf 3514795) (lf 3514795))) (node (node (lf 3288604689) (lf 1144039658134208523) (lf 104465953390654) (lf 3288604689)) (node (lf 69823350956087) (lf 7527136373262611120182) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 16442392598) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359031) (lf 7010510422517748121612) (lf 3359031) (lf 3359031))) (node (node (lf 120958896783508) (lf 12214255656) (lf 120958896783508) (lf 120958896783508)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040039) (lf 1130512369530224682) (lf 2040039) (lf 2040039)) (node (lf 3424615) (lf 81371242823700) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120685952352403462) (lf 136350985551916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 8634058123372137234508) (lf 13758931085) (lf 13758931085)) (node (lf 991349) (lf 7305541231908302716936) (lf 991349) (lf 991349)) (node (lf 94567328481320) (lf 882795691481792544) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 12348751904) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 7822320301741961707564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695945) (lf 9150593983432754987092) (lf 1695945) (lf 1695945)) (node (lf 16577781943) (lf 74770012094472) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400971) (lf 1116992772206690358) (lf 7453367402570055188518) (lf 1400971)) (node (lf 34638307680279) (lf 119860189937736) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398212635) (lf 1130525561388253192) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 999873891449683976) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235091) (lf 109961363914776) (lf 999907975236354118) (lf 117108257235091)) (node (lf 175926223028272) (lf 8633995060882726027318) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323098144) (lf 137999849668640) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162439) (lf 7305766414088694906892) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293657) (lf 981890277923356712) (lf 53330676293657) (lf 53330676293657)) (node (lf 1477229061188648968) (lf 8043699260418551283784) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 137454725906634) (lf 134703329247300) (lf 137454725906634) (lf 137454725906634)) (node (lf 3449251) (lf 5905842198) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 1053936879865249836) (lf 747687704002871332) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 8412670155297269645356) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 8634112174264247173210) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 891787497707929608) (lf 2007261) (lf 2007261))) (node (node (lf 253963) (lf 1008916274136809483) (lf 7453340383171314171946) (lf 253963)) (node (lf 1107989974287311026) (lf 123159530176596) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956933029609626) (lf 137998105427980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 765688905285681164) (lf 3211553) (lf 3211553))) (node (node (lf 48929945346069) (lf 8412580072309605793816) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 9371954895824997842998) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 137999715532836) (lf 15772442819) (lf 15772442819)) (node (lf 3375445) (lf 909808493555531796) (lf 3375445) (lf 3375445))) (node (node (lf 11476983971) (lf 1053958868151468072) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 8634058121173113978952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 1103490773510832196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441023) (lf 111055640854550) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 101166076510244) (lf 13221601413)) (node (lf 3288719399) (lf 8486529189186280128556) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 9371999958209550696550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 7231871349203642138632) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 909834881834975280) (lf 1433735)) (node (lf 3422904347) (lf 139653010145376) (lf 3422904347) (lf 3422904347)) (node (lf 1843421) (lf 16844587030) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 891789696731185164) (lf 3195179) (lf 3195179))) (node (node (lf 10404368998033136959498) (lf 11543085096) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853827) (lf 8043699256020504772672) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 828753600833699860) (lf 3408225) (lf 3408225))) (node (node (lf 125355869642914) (lf 1117021358502264872) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710789) (lf 9371999941716876279880) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007219) (lf 138002266177610) (lf 2007219) (lf 2007219)) (node (lf 864774700399067160) (lf 828753601236353050) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 79790579942186610048679940) (lf 15435874315) (lf 882796790993518630) (lf 79790579942186610048679940)) (node (lf 35737416605713) (lf 126456051843126) (lf 35737416605713) (lf 35737416605713)) (node (lf 16510599366) (lf 1130493675550572552) (lf 16510599366) (lf 16510599366)) (node (lf 3211529) (lf 855785093397463048) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 774702701744554008) (lf 999906881764573252) (lf 1204243)) (node (lf 8523341855) (lf 8486367065097252634678) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 137999044313114) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 747674509863337996) (lf 3522871) (lf 3522871))) (node (node (lf 1302559) (lf 14227767336) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 16711983305) (lf 134701583630378) (lf 16711983305) (lf 16711983305)) (node (lf 3391851) (lf 7305793440084505690132) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583015338118) (lf 7527091331768779194412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 8634085144969901506636) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 666607513118081032) (lf 2007269) (lf 2007269)) (node (lf 100064618266664) (lf 91262686642208) (lf 100064618266664) (lf 100064618266664)))))) (node (node (node (node (node (lf 155653) (lf 123151745089543) (lf 91265370996768) (lf 155653)) (node (lf 22542605918217) (lf 9371765739143089799212) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 9371972922318135263308) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 828743704423596040) (lf 8121147447) (lf 8121147447))) (node (node (lf 7379382255801213173892) (lf 15704612970) (lf 882806693175001126) (lf 7379382255801213173892)) (node (lf 11215908654132681310224) (lf 112163071557696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 137997836484616) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 7231979435594699227144) (lf 3178765) (lf 3178765))) (node (node (lf 5570256915) (lf 94568200896536) (lf 12348932184) (lf 5570256915)) (node (lf 140200686117023) (lf 7822320307239519846454) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 138001058578458) (lf 17114587343) (lf 17114587343)) (node (lf 3506491) (lf 765688908372852748) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 15704342568) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 9150593972437638709312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030211084331) (lf 138001460478000) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309935) (lf 8191246162823429537812) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597573) (lf 954857684640038923) (lf 909835981346619424) (lf 1597573)) (node (lf 783720904639398026) (lf 9150485875051465343020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101173905) (lf 9371972926716181774420) (lf 15101173905) (lf 15101173905)) (node (lf 1693419988264583256) (lf 74772696449032) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017446539126980612) (lf 981890277923356683) (lf 909818390100131878) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 136352864600136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287955625000986) (lf 137998104707084) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 6124985642184786214924) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 125354526933016) (lf 14295408773) (lf 14295408773)) (node (lf 106115624304824) (lf 8412670160794827784246) (lf 106115624304824) (lf 106115624304824)) (node (lf 7181475939) (lf 134703328296992) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 8191246158425383026700) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516225552) (lf 1026930672914726952) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512009) (lf 9150503904843137646664) (lf 13490512009) (lf 13490512009)) (node (lf 7315742797) (lf 16845832280) (lf 7315742797) (lf 7315742797)) (node (lf 3219847) (lf 909817289648668694) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 765702102512386084) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 8265123224305089069100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728659) (lf 8634103170363527299168) (lf 1728659) (lf 1728659)) (node (lf 69826975227967) (lf 6125057697579801018376) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 647215) (lf 1144024264971190283) (lf 909820589123387434) (lf 647215)) (node (lf 136901614297241) (lf 139652204838996) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869909) (lf 1130494775867523092) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 6125012663782550487052) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233365) (lf 8412616101106624823320) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161633475) (lf 9371981917422762115126) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 1103490771363348516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178841) (lf 765693303332274196) (lf 3178841) (lf 3178841))) (node (node (lf 8338730055520019054755) (lf 1035947767908483112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 8634085142770878251080) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 134703328641092) (lf 974947) (lf 974947)) (node (lf 9060024331) (lf 891817184522125334) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 73735) (lf 14630871130) (lf 882795692824231972) (lf 73735)) (node (lf 7449468971) (lf 9371981911925203976236) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364932) (lf 16845283376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3252619) (lf 828755799051681800) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 1026940571136852058) (lf 111056580591664) (lf 7600842271574581133446)) (node (lf 12953559213) (lf 128658296356966) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 16845832214) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 828752500785184780) (lf 3391789) (lf 3391789))) (node (node (lf 12684845205) (lf 981879282806915112) (lf 12684845205) (lf 12684845205)) (node (lf 125908377215173) (lf 9150503900445091135552) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 134701315194918) (lf 15504007335) (lf 15504007335)) (node (lf 3391845) (lf 747678909386244116) (lf 3391845) (lf 3391845))) (node (node (lf 30239321546787) (lf 112161729380396) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285601103884) (lf 8486457149184428113996) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2056419) (lf 630578716099051528) (lf 2056419) (lf 2056419)) (node (lf 1008889888475185176) (lf 909828290133966874) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548871) (lf 126450682626059) (lf 108856349163552) (lf 548871)) (node (lf 1333088032240467976) (lf 8043645201829859950636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1827023) (lf 8265123246295321624660) (lf 1827023) (lf 1827023)) (node (lf 17114800375) (lf 666607517547266056) (lf 17114800375) (lf 17114800375))) (node (node (lf 1138699) (lf 17046757502) (lf 999900283486847014) (lf 1138699)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (node (lf 53332287234073) (lf 1130511267736879112) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453))) (node (node (lf 12013756563) (lf 7822194189957278826520) (lf 891817185730150462) (lf 12013756563)) (node (lf 1144019871287656622) (lf 8633977046484216512566) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332690051161) (lf 1130512368456482842) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408193) (lf 891789696731316236) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 981884780365135912) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 9371972915721065496640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 111058526748720) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 891797393312530454) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 1008900880973791243) (lf 122053173428256) (lf 1597575)) (node (lf 1053937981793255562) (lf 8265060173910305767468) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1646737) (lf 9372062998708729348180) (lf 1646737) (lf 1646737)) (node (lf 2089211) (lf 828747002958528520) (lf 2089211) (lf 2089211))) (node (node (lf 11610988677) (lf 1144019866924613643) (lf 91266847801382) (lf 11610988677)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 137998104920076) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 7010429357724455305228) (lf 3424537) (lf 3424537))) (node (node (lf 10256524826167014998022) (lf 139648178307096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1597507) (lf 9371900852629469298742) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 16845045792) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 999876089399148556) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 1008918473160097832) (lf 2885984291) (lf 2885984291)) (node (lf 1646729) (lf 8412670170690432434248) (lf 1646729) (lf 1646729)) (node (lf 7315497005) (lf 1130512370872401982) (lf 7315497005) (lf 7315497005)) (node (lf 3441021) (lf 882796790993436694) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630683653) (lf 13422878792) (lf 909817289648767012) (lf 4630683653)) (node (lf 103365704237220) (lf 9150566939844758159404) (lf 103365704237220) (lf 103365704237220)) (node (lf 48933972369429) (lf 9371981940512506298464) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563640382) (lf 7305649318299359805448) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302673) (lf 1008918476045942860) (lf 111063023042608) (lf 1302673)) (node (lf 1116998273120780440) (lf 128657491050586) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241820749) (lf 1130507970007253012) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 8265096191712208519192) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734143692867) (lf 7822320312737077985344) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789637) (lf 137999716040740) (lf 15369789637) (lf 15369789637)) (node (lf 3391835) (lf 81369766297620) (lf 3391835) (lf 3391835))) (node (node (lf 55528357404677) (lf 1026943867054456872) (lf 55528357404677) (lf 55528357404677)) (node (lf 8043708269824413548682) (lf 8634103157169387765832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 134703462678598) (lf 811059) (lf 811059)) (node (lf 774702707851493400) (lf 107758045659158) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1122439) (lf 15033524320) (lf 999889283538681892) (lf 1122439)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269653250196) (lf 1130484879457419272) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 765686709349597192) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 882809992917844030) (lf 3288473613)) (node (lf 4362592311) (lf 139653681234026) (lf 4362592311) (lf 4362592311)) (node (lf 12913153249393756454942) (lf 138001997414422) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 738667310608580620) (lf 3244337) (lf 3244337))) (node (node (lf 14832279693) (lf 1053936877918584872) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311429) (lf 8412670166292385923136) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 138000118186026) (lf 1892581) (lf 1892581)) (node (lf 3539301) (lf 882786895388868628) (lf 3539301) (lf 3539301))) (node (node (lf 88858040197222780681601030) (lf 125355869110316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 8265123241897275113548) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 630578717843881992) (lf 1859763) (lf 1859763)) (node (lf 94560953106439) (lf 909811793030365210) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 286739) (lf 139646432772107) (lf 107764488110112) (lf 286739)) (node (lf 7181017131) (lf 8633941012189639344172) (lf 7181017131) (lf 7181017131)) (node (lf 15101190349) (lf 9371927890719907987540) (lf 15101190349) (lf 15101190349)) (node (lf 2089207) (lf 74768938352648) (lf 2089207) (lf 2089207))) (node (node (lf 614411) (lf 864791188308672523) (lf 7453340380972290916390) (lf 614411)) (node (lf 100067571941522) (lf 139650862661696) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 1130514566271811592) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 891787498916200456) (lf 3260687) (lf 3260687))) (node (node (lf 1243006692703223812) (lf 9371720692151699734552) (lf 909834882774548548) (lf 1243006692703223812)) (node (lf 1144019320927797406) (lf 8043699250522946633782) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457348696) (lf 1130525562596212762) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 1144014369366392872) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 9371999937318829768768) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164705535279146) (lf 138003608223792) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3375481) (lf 12348293142) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 7231871364596804927524) (lf 1335443)) (node (lf 59926672416811) (lf 9371864818334892130348) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 208914994790492) (lf 74770012176392) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 139271) (lf 954873077803057163) (lf 93464394334250) (lf 139271)) (node (lf 105015642841255) (lf 136353133035596) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1130514566540247052) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 666609716570521612) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 5570617411) (lf 8412724203990356328502) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 1130494776941264932) (lf 15772475619) (lf 15772475619)) (node (lf 3391821) (lf 747678904554274836) (lf 3391821) (lf 3391821))) (node (node (lf 11476967587) (lf 1008922871206674472) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 9371900862525073948744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 138001460691006) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359103) (lf 909820588183601174) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 13691347020) (lf 882806693040783396) (lf 13221568645)) (node (lf 103365704188044) (lf 8634085127377715462188) (lf 103365704188044) (lf 103365704188044)) (node (lf 51133264076821) (lf 9371981942711529554020) (lf 51133264076821) (lf 51133264076821)) (node (lf 140204511772862) (lf 747672308155727880) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 909831583300042800) (lf 1433739)) (node (lf 4228276267) (lf 126458870415456) (lf 4228276267) (lf 4228276267)) (node (lf 1810651) (lf 134700107235348) (lf 1810651) (lf 1810651)) (node (lf 3457321) (lf 693631315811188748) (lf 3457321) (lf 3457321))) (node (node (lf 12349284488) (lf 9150593950447406153752) (lf 12349284488) (lf 12349284488)) (node (lf 55531042054213) (lf 9150485886046581620800) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 134702523793446) (lf 1892455) (lf 1892455)) (node (lf 3211615) (lf 7453223277486374420500) (lf 3211615) (lf 3211615))) (node (node (lf 125905692565667) (lf 1144037459110920232) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 9150620998433449492552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 134703731114058) (lf 2056437) (lf 2056437)) (node (lf 10200743947) (lf 7382695958) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 40133852274697) (lf 15301959780) (lf 7453250308979743342630) (lf 40133852274697)) (node (lf 35737416622125) (lf 119858981978166) (lf 35737416622125) (lf 35737416622125)) (node (lf 14899888326) (lf 134699301470216) (lf 14899888326) (lf 14899888326)) (node (lf 3547567) (lf 909801896485978120) (lf 3547567) (lf 3547567))) (node (node (lf 9731940489) (lf 1117019160485757030) (lf 999903583229689918) (lf 9731940489)) (node (lf 69823350956063) (lf 7822284278442500816950) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321423) (lf 16845045782) (lf 15101321423) (lf 15101321423)) (node (lf 3408183) (lf 7231871351402665394188) (lf 3408183) (lf 3408183))) (node (node (lf 120958896783500) (lf 12885426216) (lf 120958896783500) (lf 120958896783500)) (node (lf 8412634141899923931268) (lf 9371900858127027437632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892553) (lf 909820591069544490) (lf 1892553) (lf 1892553)) (node (lf 3457383) (lf 909828289731313684) (lf 3457383) (lf 3457383))) (node (node (lf 127005338427555) (lf 139649520484396) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832738445) (lf 9150566957436944203852) (lf 14832738445) (lf 14832738445)) (node (lf 958565) (lf 7453115184498247565320) (lf 958565) (lf 958565)) (node (lf 1105960) (lf 891802890870751264) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1106053) (lf 819749699509993516) (lf 909831583300042784) (lf 1106053)) (node (lf 96218878664867) (lf 8043681230626878980140) (lf 96218878664867) (lf 96218878664867)) (node (lf 1843407) (lf 9371954912317672259668) (lf 1843407) (lf 1843407)) (node (lf 2023607) (lf 101164196741128) (lf 2023607) (lf 2023607))) (node (node (lf 1663115) (lf 1144014369970962486) (lf 882796792335859750) (lf 1663115)) (node (lf 30239992635415) (lf 123158724870216) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 134699302109192) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 666609712141336588) (lf 3195157) (lf 3195157))) (node (node (lf 14295408787) (lf 112160387203096) (lf 108859033845830) (lf 14295408787)) (node (lf 175926223028256) (lf 9150503894947532996662) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321437) (lf 138000118136864) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 7453340366678639755276) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293649) (lf 1008911876090232872) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512069) (lf 8265060189303468556360) (lf 13490512069) (lf 13490512069)) (node (lf 137454725906602) (lf 111063023394890) (lf 137454725906602) (lf 137454725906602)) (node (lf 3473785) (lf 122052099178518) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 1053936880133685292) (lf 747687705479266340) (lf 1089541)) (node (lf 59926672416805) (lf 8486457131592242069548) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 909801896485847048) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 1035937874518523976) (lf 855777393594843178) (lf 385035)) (node (lf 1107986675685277862) (lf 125358553464916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 137998641578004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 891789696731103244) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 8633941001194523066392) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 134702523777060) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 81369766215700) (lf 3391829) (lf 3391829))) (node (node (lf 12013854883) (lf 1117009263874179112) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538449985582) (lf 1103492972534120516) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473791) (lf 5905973270) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 14228217940) (lf 7453340379872779288612) (lf 11074183301)) (node (lf 4228259887) (lf 8634103141776224976940) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726246480931749908) (lf 9372063010803357253738) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3187075) (lf 7305658325498614562824) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 1144030862645379156) (lf 107758045659184) (lf 1695879)) (node (lf 172627486720042) (lf 126459138850916) (lf 172627486720042) (lf 172627486720042)) (node (lf 14832804045) (lf 137999715434518) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 909804095509102604) (lf 3244331) (lf 3244331))) (node (node (lf 14698143899) (lf 864785690750451752) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289283) (lf 8265060184905422045248) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 1130511269750145062) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440993) (lf 7231871355800711905300) (lf 3440993) (lf 3440993))) (node (node (lf 125355399856260) (lf 1144042956669141032) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 9372062992111659581512) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 16442572888) (lf 2056439) (lf 2056439)) (node (lf 900803497418096664) (lf 7453232287984164061210) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 79791760533807327459983364) (lf 15436177510) (lf 891803990382477350) (lf 79791760533807327459983364)) (node (lf 35737416572945) (lf 128655075131446) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254830104774) (lf 1103473177297993736) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 10200875032) (lf 107764488454212) (lf 1543675923)) (node (lf 106115691372719) (lf 8633941017687197483062) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587355) (lf 1130493676758532122) (lf 17114587355) (lf 17114587355)) (node (lf 3359035) (lf 8191102043237306908684) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 14630469672) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 9371927879724791709760) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 138000118513706) (lf 2040009) (lf 2040009)) (node (lf 3441003) (lf 7453367392674450538516) (lf 3441003) (lf 3441003))) (node (node (lf 1035927981061849222) (lf 8264961094718503436332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 5682263782215928414216) (lf 2007253) (lf 2007253)) (node (lf 100059182333963) (lf 101166210138144) (lf 100059182333963) (lf 100059182333963)))))) (node (node (node (node (node (lf 286725) (lf 123154362794024) (lf 891806189405683744) (lf 286725)) (node (lf 26940786663433) (lf 7379562415175108132908) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 9371981929517390020684) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7231790284410349322248) (lf 8523800679) (lf 8523800679))) (node (node (lf 900799099506311300) (lf 16644104312) (lf 891813892429758502) (lf 900799099506311300)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 138001058430984) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 7305766411889671651336) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 7084324427007554584600) (lf 7305793463174249873470) (lf 10403094675)) (node (lf 140200551833775) (lf 8043681236124437119030) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587295) (lf 1130507970409906202) (lf 17114587295) (lf 17114587295)) (node (lf 3522875) (lf 8191120057635816423436) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 16643981352) (lf 4228112411) (lf 4228112411)) (node (lf 15503794375) (lf 9371954901322555981888) (lf 15503794375) (lf 15503794375)) (node (lf 59930565173291) (lf 134703328297008) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342703) (lf 909808494495481876) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138823) (lf 954857688331354156) (lf 108857557303328) (lf 1138823)) (node (lf 8633859947400709554314) (lf 9371846803936382615596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679505) (lf 9371981933915436531796) (lf 1679505) (lf 1679505)) (node (lf 206716307144792) (lf 999873890375352328) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 9887797121270329483274) (lf 1008911876090232843) (lf 8191264187117543702566) (lf 9887797121270329483274)) (node (lf 11437512784544503578646) (lf 139651399532616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287955624935450) (lf 137998104789004) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 6272559594774731063308) (lf 3277079) (lf 3277079))) (node (node (lf 954846693886673028) (lf 126454038577176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953567420) (lf 8486457137089800208438) (lf 12953567420) (lf 12953567420)) (node (lf 7181492323) (lf 138001997414432) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 909804096448970764) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919787536) (lf 1053952271081603112) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646789) (lf 9371864833728054919240) (lf 1646789) (lf 1646789)) (node (lf 7315742765) (lf 138003608961118) (lf 7315742765) (lf 7315742765)) (node (lf 3375485) (lf 90165859352598) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 101166076002340) (lf 1409392645)) (node (lf 103915460059301) (lf 8412697176895033917484) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 9150612004428334268512) (lf 14698569923) (lf 14698569923)) (node (lf 69826975096895) (lf 738665108900970504) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 81605370723245044590002182) (lf 981896874993221639) (lf 104465953177648) (lf 81605370723245044590002182)) (node (lf 136902151184537) (lf 123159932829786) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241869901) (lf 1130496974890811412) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 6272586616372495335436) (lf 3211559) (lf 3211559))) (node (node (lf 48929945329673) (lf 9150485864056349065240) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 9371999931821271629878) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1130514568150859812) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227993) (lf 101165002129428) (lf 3227993) (lf 3227993))) (node (node (lf 1351717) (lf 1053962166686400552) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 9150593976835685220424) (lf 129206509461699) (lf 129206509461699)) (node (lf 974931) (lf 138001863524420) (lf 974931) (lf 974931)) (node (lf 112159246352395) (lf 909831583300042774) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 188423) (lf 15033171975) (lf 882795694300626980) (lf 188423)) (node (lf 4228243495) (lf 9150638997438796218412) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653364884) (lf 138003608412254) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260675) (lf 7231889363602151653384) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 1144034160575987723) (lf 122052099637296) (lf 1187857)) (node (lf 1581245) (lf 136354877866086) (lf 1581245) (lf 1581245)) (node (lf 69825498701903) (lf 138001460477974) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522861) (lf 7231862344203410636812) (lf 3522861) (lf 3522861))) (node (node (lf 12684845197) (lf 1008900880973791272) (lf 12684845197) (lf 12684845197)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 137999850078246) (lf 16577781959) (lf 16577781959)) (node (lf 3424613) (lf 765693303735009300) (lf 3424613) (lf 3424613))) (node (node (lf 30239724216359) (lf 116559775957036) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980293) (lf 8634031101774372962380) (lf 13758980293) (lf 13758980293)) (node (lf 2056403) (lf 630578716770140168) (lf 2056403) (lf 2056403)) (node (lf 1035911486239457304) (lf 101165405241370) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 155659) (lf 128652189450280) (lf 111055640854560) (lf 155659)) (node (lf 1333091880732508168) (lf 8265006130714777223212) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13893198023) (lf 8412697198885266473044) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 8191020976244990836744) (lf 2040055) (lf 2040055))) (node (node (lf 106507) (lf 17046683659) (lf 101166210727974) (lf 106507)) (node (lf 417811) (lf 126456722931776) (lf 417811) (lf 417811)) (node (lf 66526963769369) (lf 1103490769484300296) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 8264916047727113371672) (lf 909831584239665214) (lf 14161240211)) (node (lf 1144019871287656606) (lf 9150485880549023481910) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690051105) (lf 909811794976522266) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440961) (lf 909804095509233676) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 1026920777309929512) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 8634112159970596012096) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 138002265882672) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 909811792090447894) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 6272640672762163413028) (lf 1204363)) (node (lf 1417261) (lf 8412634126500250615852) (lf 1417261) (lf 1417261)) (node (lf 1843345) (lf 8412724223781565628506) (lf 1843345) (lf 1843345)) (node (lf 2056427) (lf 7453178234893030866952) (lf 2056427) (lf 2056427))) (node (node (lf 13758472325) (lf 918844284475113544) (lf 999890384124100646) (lf 13758472325)) (node (lf 105015777091751) (lf 125358016593996) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 1130507969470382092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 10256632912558071889926) (lf 7084369463003828371480) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 138003608223776) (lf 15772459235) (lf 15772459235)) (node (lf 3260747) (lf 76973196640268) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 1026932871938015272) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8486457146985404858440) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 909831586185822270) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473789) (lf 891803990382395414) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9463472261) (lf 13690830855) (lf 90165859450916) (lf 9463472261)) (node (lf 95119165653132) (lf 9371927868729675431980) (lf 95119165653132) (lf 95119165653132)) (node (lf 51132995625029) (lf 9150639026026098540640) (lf 51132995625029) (lf 51132995625029)) (node (lf 1720444884563509310) (lf 7453223270889304653832) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 1026932874555457612) (lf 12348751920) (lf 1433745)) (node (lf 136351858475160) (lf 136354072559706) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305051) (lf 1103489670777962516) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247))) (node (node (lf 101165338624136) (lf 8412670144302153367576) (lf 101165338624136) (lf 101165338624136)) (node (lf 55530236715075) (lf 8043681241621995257920) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789605) (lf 1130496976098770982) (lf 15369789605) (lf 15369789605)) (node (lf 3440987) (lf 999880487445200916) (lf 3440987) (lf 3440987))) (node (node (lf 10773096719422698307588) (lf 1035951066443415592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634004080183119200394) (lf 9150611991234194735176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 679987) (lf 1130525565549002822) (lf 679987) (lf 679987)) (node (lf 774702701744422923) (lf 108857557303318) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1368199) (lf 15301640199) (lf 90167336173604) (lf 1368199)) (node (lf 12819226795) (lf 109963377180726) (lf 12819226795) (lf 12819226795)) (node (lf 14967005383) (lf 134699301388296) (lf 14967005383) (lf 14967005383)) (node (lf 3416479) (lf 101164196954120) (lf 3416479) (lf 3416479))) (node (node (lf 2214731785) (lf 1144037459715145824) (lf 891817192172601406) (lf 2214731785)) (node (lf 4362592303) (lf 139654620758136) (lf 4362592303) (lf 4362592303)) (node (lf 15101321435) (lf 134703730999318) (lf 15101321435) (lf 15101321435)) (node (lf 3260721) (lf 747674507178983436) (lf 3260721) (lf 3260721))) (node (node (lf 103364428988556) (lf 1116987273641295912) (lf 103364428988556) (lf 103364428988556)) (node (lf 125908377182341) (lf 8486457142587358347328) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 138001058709546) (lf 16711999717) (lf 16711999717)) (node (lf 3359079) (lf 891794094777827348) (lf 3359079) (lf 3359079))) (node (node (lf 88859811084653856798556166) (lf 126455380754476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 8412697194487219961932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 828739306377019400) (lf 1728691) (lf 1728691)) (node (lf 94567060045864) (lf 747687700647411744) (lf 94567060045864) (lf 94567060045864))))) (node (node (node (node (lf 548883) (lf 11543830572) (lf 108863999754272) (lf 548883)) (node (lf 7181033515) (lf 9371810775139363586092) (lf 7181033515) (lf 7181033515)) (node (lf 1695949) (lf 8412724220483030745172) (lf 1695949) (lf 1695949)) (node (lf 17114783927) (lf 738665108095549448) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155211) (lf 954863185621057590) (lf 855775194571587622) (lf 1155211)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 134699301928968) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 909801897425715208) (lf 3293455) (lf 3293455))) (node (node (lf 10182981044251920580612) (lf 100065759117336) (lf 999906875724726340) (lf 10182981044251920580612)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517664) (lf 137999044952090) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178821) (lf 891813890684928012) (lf 3178821) (lf 3178821))) (node (node (lf 35736342749209) (lf 918839882200645672) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166948361) (lf 9372062987713613070400) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355929156955920744490) (lf 16845226032) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3408249) (lf 108856349032470) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 1026915282369413164) (lf 7305658340891777351716) (lf 1597587)) (node (lf 24741897609229) (lf 8043735273822407524396) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 9371954915616207143002) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 101164196823048) (lf 2056413) (lf 2056413))) (node (node (lf 253969) (lf 954873081494143048) (lf 909828291207708714) (lf 253969)) (node (lf 135802505322663) (lf 139651667968076) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 134699570364428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 8191020978444014092300) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768341) (lf 8043645190834743672856) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130496975964553252) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 765693303332192276) (lf 3457357) (lf 3457357))) (node (node (lf 12013838499) (lf 1026937269984591912) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 8265123239698251857992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 1130525565012131902) (lf 69826438291503) (lf 69826438291503)) (node (lf 3383707) (lf 12348424214) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 891813892295540772) (lf 10000375941)) (node (lf 1433647) (lf 9150593961442522431532) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 9150639028225121796196) (lf 48933972254741) (lf 48933972254741)) (node (lf 1148555360443547838) (lf 828753600028393480) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1695883) (lf 1026937272333533268) (lf 104459510726704) (lf 1695883)) (node (lf 4228276251) (lf 128657893703776) (lf 4228276251) (lf 4228276251)) (node (lf 15101305045) (lf 137998642298900) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 747674506507845644) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 9371981900930087698456) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 9371846814931498893376) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 6272640663966070390804) (lf 3277151) (lf 3277151))) (node (node (lf 125905692565637) (lf 1144039658134208552) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 9371981927318366765128) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 138002265997386) (lf 2007267) (lf 2007267)) (node (lf 10201686040) (lf 122053173428246) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 40134926016521) (lf 15435874311) (lf 765703202024013862) (lf 40134926016521)) (node (lf 35737416622121) (lf 123157516910646) (lf 35737416622121) (lf 35737416622121)) (node (lf 16510599378) (lf 137997836353544) (lf 16510599378) (lf 16510599378)) (node (lf 3383707) (lf 74772696662024) (lf 3383707) (lf 3383707))) (node (node (lf 1187981) (lf 1144042956669141003) (lf 909834889216999492) (lf 1187981)) (node (lf 4228309039) (lf 8043645207327418089526) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 138003608223766) (lf 17114603743) (lf 17114603743)) (node (lf 3424567) (lf 7305658327697637818380) (lf 3424567) (lf 3424567))) (node (node (lf 990895282450497676) (lf 13422362664) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8412670170696942895236) (lf 8265123235300205346880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040037) (lf 1103492970789290026) (lf 2040037) (lf 2040037)) (node (lf 3539303) (lf 101165002588180) (lf 3539303) (lf 3539303))) (node (node (lf 127005875298467) (lf 7084369473998944649260) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 9371927886321861476428) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 630578720528236552) (lf 958549) (lf 958549)) (node (lf 327691) (lf 909817289648668704) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1138821) (lf 900814492534374444) (lf 891820483057057824) (lf 1138821)) (node (lf 129204361732267) (lf 8265042159511796252716) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101173961) (lf 8486529211176512684116) (lf 15101173961) (lf 15101173961)) (node (lf 2039929) (lf 882780298318888968) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1144014369366392843) (lf 882796793812254758) (lf 1155085)) (node (lf 34638307581975) (lf 125357748158536) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 137997836992520) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925))) (node (node (lf 10268876933) (lf 116558433779736) (lf 999910174259609674) (lf 10268876933)) (node (lf 175926222913568) (lf 9371864823832450269238) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313244) (lf 16844718112) (lf 15101313244) (lf 15101313244)) (node (lf 3227975) (lf 7453367388276404027404) (lf 3227975) (lf 3227975))) (node (node (lf 10625612834976808763408) (lf 1026926274868150312) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512069) (lf 8412634141893413404744) (lf 13490512069) (lf 13490512069)) (node (lf 137454725709994) (lf 134703731900490) (lf 137454725709994) (lf 137454725709994)) (node (lf 3506553) (lf 747687700647411734) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 828755800930730020) (lf 872488965)) (node (lf 59926672416781) (lf 8634031084182186917932) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 9371981937213971415130) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 74772696530952) (lf 1810621) (lf 1810621))) (node (node (lf 647179) (lf 1053952273028038728) (lf 7305793452179133595690) (lf 647179)) (node (lf 1107989974220161190) (lf 126458065109076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956382669815962) (lf 1130488178797658132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 909804095509020684) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233367) (lf 9371810764144247308312) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 8634103147273783115830) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 138001058660388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424597) (lf 999880487445118996) (lf 3424597) (lf 3424597))) (node (node (lf 15235080355) (lf 1144030862041055272) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 9371927884122838220872) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503584176538181550126) (lf 1130514570298343492) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506559) (lf 107764488110102) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 14630469639) (lf 855774095059959844) (lf 13221666949)) (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 137997837049864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195139) (lf 7453232278088559411208) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 1144030862041055243) (lf 909835981346619440) (lf 1433759)) (node (lf 172627486720026) (lf 128658162139236) (lf 172627486720026) (lf 172627486720026)) (node (lf 1810645) (lf 137999849668630) (lf 1810645) (lf 1810645)) (node (lf 3260715) (lf 76971719786508) (lf 3260715) (lf 3260715))) (node (node (lf 14698111123) (lf 900814488306286632) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 8412634137495366893632) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 1103490771497566246) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490145) (lf 7305658332095684329492) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 8043735291414593568844) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023651) (lf 16845226072) (lf 2023651) (lf 2023651)) (node (lf 918817895927611416) (lf 7453250302382673575962) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 79791760605864921497911300) (lf 15704342535) (lf 909818389160394790) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 909828288926007304) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 864774695634141208) (lf 108863999901766) (lf 1812111379)) (node (lf 106115691372703) (lf 9150449851752004452406) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 1130494776270176282) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 828755799320117260) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 15033172008) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 8412724209487914467392) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136354878750920) (lf 1130525563669954602) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457387) (lf 882786896731209748) (lf 3457387) (lf 3457387))) (node (node (lf 1035927981531652230) (lf 8412535047308448284716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 8486529206778466173004) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 666607513789169672) (lf 2023543) (lf 2023543)) (node (lf 105562176487464) (lf 882796790993436704) (lf 105562176487464) (lf 105562176487464)))))) (node (node (node (node (node (lf 548869) (lf 123151745089547) (lf 909820588183601184) (lf 548869)) (node (lf 26940786647049) (lf 7527136367765052981292) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695947) (lf 9150639015030982262860) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 7305577260705321746440) (lf 8523800631) (lf 8523800631))) (node (node (lf 900803497552822404) (lf 16643981323) (lf 909828290939273254) (lf 900803497552822404)) (node (lf 450611) (lf 119859653066816) (lf 450611) (lf 450611)) (node (lf 66526426865689) (lf 1130507969201946632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 7453340364479616499720) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 7379472332187444281368) (lf 7453367415764194721854) (lf 12013707411)) (node (lf 140200551833759) (lf 8265042165009354391606) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161129118) (lf 1103489671180615706) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 765688909849247756) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 17046683688) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 8486529200181396406336) (lf 15503777987) (lf 15503777987)) (node (lf 59930564976683) (lf 134703462531120) (lf 59930564976683) (lf 59930564976683)) (node (lf 3482023) (lf 909808495971876884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 981879282806915079) (lf 111056580591648) (lf 1204359)) (node (lf 1053937981860438154) (lf 7822338316140471222316) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1843401) (lf 9150639019429028773972) (lf 1843401) (lf 1843401)) (node (lf 16712130745) (lf 74774172844040) (lf 16712130745) (lf 16712130745))) (node (node (lf 11611021453) (lf 1116998269764829248) (lf 909818391576526886) (lf 11611021453)) (node (lf 11437512784544503480342) (lf 116561923440716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765561280206010400794) (lf 1130494775330652172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 666609713886167052) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 128653061865496) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953567416) (lf 8634031089679745056822) (lf 12953567416) (lf 12953567416)) (node (lf 6913024067) (lf 138002265882656) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 8191264172823892541452) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 954875276826345512) (lf 1335331) (lf 1335331)) (node (lf 13490495625) (lf 8043735289215570313288) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 16845832302) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 91262686642198) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 882795691481890852) (lf 2483134469)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 9371972933313251541088) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 828752500516749320) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 981896874993221643) (lf 107764488110128) (lf 1187979)) (node (lf 105565532897432) (lf 125358956118106) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 137998641790996) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 828747003226963980) (lf 3227943) (lf 3227943))) (node (node (lf 48930482233353) (lf 9371846792941266337816) (lf 48930482233353) (lf 48930482233353)) (node (lf 8338874188302428700867) (lf 9372062982216054931510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 134701180977188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277145) (lf 891794094777696276) (lf 3277145) (lf 3277145))) (node (node (lf 55528357404707) (lf 1117012562409111592) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314800843) (lf 9371954905720602493000) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 1103492972668338246) (lf 974899) (lf 974899)) (node (lf 83571943735320) (lf 891820483057057814) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 319495) (lf 15033491552) (lf 891802892078989348) (lf 319495)) (node (lf 7449468967) (lf 9371999926323713490988) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 16845283438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 7305676339897124077576) (lf 3285391) (lf 3285391))) (node (node (lf 1140957193) (lf 1026943869671735392) (lf 7382695984) (lf 1140957193)) (node (lf 1548461) (lf 139653412798566) (lf 1548461) (lf 1548461)) (node (lf 69825498701855) (lf 134703328296982) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 7305649320498383061004) (lf 3178801) (lf 3178801))) (node (node (lf 14832328845) (lf 1026915279751708712) (lf 14832328845) (lf 14832328845)) (node (lf 125908377247941) (lf 8043735284817523802176) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1130525563401519142) (lf 15503777959) (lf 15503777959)) (node (lf 3457381) (lf 7231889370199221420052) (lf 3457381) (lf 3457381))) (node (node (lf 56628540153895) (lf 119858310889516) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738507) (lf 9150539935839179931724) (lf 14832738507) (lf 14832738507)) (node (lf 2056371) (lf 6051162634893771505672) (lf 2056371) (lf 2056371)) (node (lf 1116976279532273688) (lf 7453340374375221149722) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 286731) (lf 136348502523944) (lf 5905973280) (lf 286731)) (node (lf 1333091880732491784) (lf 8412580083304722071596) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 8486484175180238897236) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 666607519023661064) (lf 16712130743) (lf 16712130743))) (node (node (lf 221195) (lf 17046790270) (lf 7231979452087373643814) (lf 221195)) (node (lf 12282388643) (lf 128655746220096) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 1130512367248523272) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 882780299661443080) (lf 3211535) (lf 3211535))) (node (node (lf 945853788618653843) (lf 8412490000317058220056) (lf 891820484265033796) (lf 945853788618653843)) (node (lf 1144019871287591070) (lf 9371846809433940754486) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690018337) (lf 1130514567479771162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 76971719917580) (lf 3506497) (lf 3506497))) (node (node (lf 12819095707) (lf 1053942375476805672) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 9371981922920320254016) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535475786) (lf 16442392624) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473779) (lf 90162369658902) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335435) (lf 1026915279751708679) (lf 747687701318516772) (lf 1335435)) (node (lf 26941055131685) (lf 8633995055385167888428) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008919579920498832) (lf 8486511200076538052698) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056411) (lf 738665108095631368) (lf 2056411) (lf 2056411))) (node (node (lf 13758734477) (lf 954873077803057159) (lf 101166478655530) (lf 13758734477)) (node (lf 135802505339063) (lf 126457528238156) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 1130512367516958732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856673923078) (lf 9371765728147973521432) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 16845226016) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 999876090472939532) (lf 3293515) (lf 3293515))) (node (node (lf 3422904355) (lf 1117004865827602472) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 8634031099575349706824) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 1130514569895690302) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506557) (lf 909818389160312854) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000343173) (lf 13691314252) (lf 90167335845924) (lf 10000343173)) (node (lf 103365704237196) (lf 8412724198492798189612) (lf 103365704237196) (lf 103365704237196)) (node (lf 46734814781461) (lf 9371999954911015813216) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884026638398) (lf 738665111585325064) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695889) (lf 1053954472319729740) (lf 12348932144) (lf 1695889)) (node (lf 1116998273120780440) (lf 139652607492186) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853205) (lf 1130512368053829652) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 693631314334793740) (lf 3408169) (lf 3408169))) (node (node (lf 10268868744) (lf 9150539907251877609496) (lf 10268868744) (lf 10268868744)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 134701314867238) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 81371242692628) (lf 3490139) (lf 3490139))) (node (node (lf 88255274378863047984037892) (lf 1053965465221333032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478226456714) (lf 9371972920119112007752) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13651122103079349665842) (lf 134703462858822) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 10200743943) (lf 999907975236206614) (lf 10200743943) (lf 10200743943)))) (node (node (node (lf 1630343) (lf 15301927012) (lf 828755801064947750) (lf 1630343)) (node (lf 12819226791) (lf 112162400469046) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 137997836271624) (lf 16577716423) (lf 16577716423)) (node (lf 3449251) (lf 882780298319101960) (lf 3449251) (lf 3449251))) (node (node (lf 3288473609) (lf 1144037459110920203) (lf 909831590682116158) (lf 3288473609)) (node (lf 8523358271) (lf 7379562420672666271798) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862875) (lf 138002265882646) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873))) (node (node (lf 120956615032972) (lf 1144008871808172072) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172896167502018) (lf 8634031095177303195712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023753) (lf 1130507971483648042) (lf 15504023753) (lf 15504023753)) (node (lf 3408231) (lf 909808493555744788) (lf 3408231) (lf 3408231))) (node (node (lf 88859811120685952419553286) (lf 128654404042796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738501) (lf 8486484170782192386124) (lf 14832738501) (lf 14832738501)) (node (lf 9224480056518695862450) (lf 7231754255613330292744) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94560953106443) (lf 90163174998048) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 111063023042592) (lf 548899)) (node (lf 7181000739) (lf 7527172396562072010796) (lf 7181000739) (lf 7181000739)) (node (lf 15101190345) (lf 8634085149367948017748) (lf 15101190345) (lf 15101190345)) (node (lf 2023655) (lf 747672307484508168) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 1026920777309929483) (lf 7305793449980110340134) (lf 1269899)) (node (lf 34638307680295) (lf 116561655005256) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 137997836812296) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 74774173384712) (lf 3326223) (lf 3326223))) (node (node (lf 10268876947) (lf 105563317338136) (lf 107759522218052) (lf 10268876947)) (node (lf 35738356162593) (lf 8412634131997808754742) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 137999715434528) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342661) (lf 909828289194442764) (lf 3342661) (lf 3342661))) (node (node (lf 35736342700049) (lf 954868679756480552) (lf 35736342700049) (lf 35736342700049)) (node (lf 1477229061188665412) (lf 7822338331533634011208) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 129207851638955) (lf 138001461477438) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424633) (lf 111055640723478) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 1035922481624170540) (lf 7453232293481722200100) (lf 1597603)) (node (lf 59926403964941) (lf 8265096202707324796972) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 8486529214475047567450) (lf 1745107) (lf 1745107)) (node (lf 2056381) (lf 882780298318970888) (lf 2056381) (lf 2056381))) (node (node (lf 647185) (lf 1008916276754251848) (lf 101166478983210) (lf 647185)) (node (lf 9076653869361651925158) (lf 119860995244116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1130525561656688652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 666609718046916620) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 8265006119719660945432) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 134701180649508) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 101165002047508) (lf 3490125) (lf 3490125))) (node (node (lf 15235063971) (lf 1035944469373550632) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 8412697192288196706376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538450182190) (lf 138001460871230) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3408255) (lf 108856349163542) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 101166076330020) (lf 11074117765)) (node (lf 3288719403) (lf 9371954890327439704108) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 9150639029324633423974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204511576254) (lf 7010510420318724866056) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1302663) (lf 1035944471588290644) (lf 891820483057057840) (lf 1302663)) (node (lf 4228210715) (lf 136354475212896) (lf 4228210715) (lf 4228210715)) (node (lf 15101305037) (lf 137999044263958) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 765688905285763084) (lf 3162411) (lf 3162411))) (node (node (lf 6107160603) (lf 9371999915328597213208) (lf 6107160603) (lf 6107160603)) (node (lf 97926090784102505085681668) (lf 7822338327135587500096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 1130507971215212582) (lf 65428391780391) (lf 65428391780391)) (node (lf 3318163) (lf 747678905225494548) (lf 3318163) (lf 3318163))) (node (node (lf 94569074278532) (lf 1053968763756265512) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132458688581) (lf 9150639012831959007304) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007251) (lf 1130525565817438282) (lf 2007251) (lf 2007251)) (node (lf 819738704125280280) (lf 909811792090497050) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 101166210220070) (lf 40134926082057)) (node (lf 35737416605737) (lf 125356540198966) (lf 35737416605737) (lf 35737416605737)) (node (lf 16510501062) (lf 1103472077786349576) (lf 16510501062) (lf 16510501062)) (node (lf 3178761) (lf 74774173057032) (lf 3178761) (lf 3178761))) (node (node (lf 1187977) (lf 1144050653854679160) (lf 107764488273988) (lf 1187977)) (node (lf 8523341879) (lf 8412580088802280210486) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 16845226006) (lf 15101321375) (lf 15101321375)) (node (lf 3473719) (lf 7453232280287582666764) (lf 3473719) (lf 3473719))) (node (node (lf 120958896734348) (lf 13690830888) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412670172896167501956) (lf 8486484164185122619456) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876169) (lf 1130514568553513002) (lf 1876169) (lf 1876169)) (node (lf 3359083) (lf 7453340371076686266388) (lf 3359083) (lf 3359083))) (node (node (lf 819750800901554310) (lf 7379517379178834346028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 8412724216084984234060) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 630578722004631560) (lf 2040053) (lf 2040053)) (node (lf 1138728) (lf 90165859352608) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 1204357) (lf 900814488306286603) (lf 909834881834975264) (lf 1204357)) (node (lf 129204227498147) (lf 8412616112101741101100) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679561) (lf 8634103163766457532500) (lf 1679561) (lf 1679561)) (node (lf 1693419988264583256) (lf 891787497707847688) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9887652990688889487364) (lf 900825487650652224) (lf 7453376409769309945894) (lf 9887652990688889487364)) (node (lf 65425170161687) (lf 126457259802696) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 1103463281961631756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 666609712812425228) (lf 3162391) (lf 3162391))) (node (node (lf 14295441557) (lf 119856968712216) (lf 14295441557) (lf 14295441557)) (node (lf 106115691421881) (lf 8043735279319965663286) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 16845832224) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 882782498684698636) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884619280) (lf 918844280247222312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646791) (lf 8486421118188385828936) (lf 1646791) (lf 1646791)) (node (lf 1126029114627145898) (lf 138002266783818) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3539321) (lf 90163174998038) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 1144008871808172043) (lf 7305676355290286866468) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 9150539918246993887276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 9371999951612480929882) (lf 1794259) (lf 1794259)) (node (lf 137455329837244) (lf 999873890375434248) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 385055) (lf 1117002667811340360) (lf 882798991359115306) (lf 385055)) (node (lf 106115288719513) (lf 128657088397396) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 137998641659924) (lf 1810525) (lf 1810525)) (node (lf 3293473) (lf 76971719704588) (lf 3293473) (lf 3293473))) (node (node (lf 48929945346057) (lf 7822320290746845429784) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 9150611981338590085174) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130507971080994852) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 81371242610708) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 1008926169741606952) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8412724213885960978504) (lf 120410282221763) (lf 120410282221763)) (node (lf 974965) (lf 134703328460868) (lf 974965) (lf 974965)) (node (lf 3539327) (lf 108863999754262) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 3154468903) (lf 9371972904725949218860) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 16845283360) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 747672310840082440) (lf 3219847) (lf 3219847))) (node (node (lf 1695903) (lf 1008926172627337306) (lf 108857557303344) (lf 1695903)) (node (lf 172627486654490) (lf 136354743648356) (lf 172627486654490) (lf 172627486654490)) (node (lf 1810637) (lf 138000118136854) (lf 1810637) (lf 1810637)) (node (lf 3309867) (lf 76973196181516) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 918828887084204072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 8486421113790339317824) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1130512369261789222) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3514795) (lf 7453232284685629177876) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642884) (lf 105564659515436) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153092) (lf 8265096220299510841420) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2023635) (lf 138003608354910) (lf 2023635) (lf 2023635)) (node (lf 954846692946640920) (lf 101165404913690) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 79791760605869320014209030) (lf 15704580202) (lf 91265371078694) (lf 79791760605869320014209030)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 101164197281800) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 1053925882802274328) (lf 108864000081990) (lf 1812127763)) (node (lf 140200686117047) (lf 9371810780636921724982) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612367) (lf 1130496975293464602) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440955) (lf 7010528436916257636364) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 15301640232) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 138000118693930) (lf 1925227) (lf 1925227)) (node (lf 3162479) (lf 882786898207604756) (lf 3162479) (lf 3162479))) (node (node (lf 8486322024707295297670) (lf 8633895976193365557292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 8634103159368411021388) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 6051198663690790535176) (lf 8523817079) (lf 8523817079)) (node (lf 109960223064104) (lf 891803990382395424) (lf 109960223064104) (lf 109960223064104)))))))
set_option maxRecDepth 524288 in
private def p39276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fe91c8214a47b1e8c357523b8266067291cc6370c5a48de1278253013209b46d35235842a18dc31680c7019a03d4127923384a6369e0d9822a8e331e8438c472d8d22198c38e837c8ccf1e8c347400b82b21abc359865f0cce1a3c39680c500160eca10ac2151b4d48c635987810e5948be32d922d8d6e067a90dc0ff00ca489a8eec6370c56477265cc19d018a47d435b4215a41a35fc10a806b01b23274697921d1b2908566ca920d1afe08541178d4b046232e490d8d2f2446327490ec06301e247fc12b8091243a064c0c78ddf19ee34548f5813b245703fc914c0c5244f1a44912c6630d4604aa90ec2570c560c4c18782ad062a33dc6b4813b2439488e02b86370c6a03cc0eb80810066052c0b89221831e472a90dc215241a35fc31b86350c56033406e825504de35a46ca822f0462352c65c805724360c2c18a8d2f243e327404081d7029600cc8e58170a43f487409d8cf6a43b081407891ff033a1af433386ed0505486e066920d1afe08546ca822f1a9608c465c826f1ad206b412a80dd052a486c67b521780ce07ac361865b0cee03bc8ff92170276000c03c521b80ae075c01991cb1a2a060c07f92131a5e485c64e92198296020290bc0670276081409481eb242b1a943c086c8a42718dc31a8170a42304a403c91f38d3e47b63d086768fe31ae42adc7a30d3508566d38d950fe208542ad862b03b2352c1008d6923da0ab418947f1a3e61fc28f6c2150ab609bc6b48d95040207646a547f18c5e20a40ef862d0bca176c0658193031e377c67b8d1501fe47b43f8520f8f6a1e22906c62d24030264900520987d20f3a8eac0f901fe47528b1c09b22c5480e33486caa3e718bc31685e50bb647ca10ac62f0c5a17942ed8963042a47ce0c9818f1bbe345424e87f19bb2085e8be847a842b18b44b587f1240635fc10a82170ab627ac2d085230fd61fbc31789630c5625bc0ef82e923e60c2c187829504de35a46ca81eb0d8e198c3489209018a482e0788d2ea41347ac1d8864f0b1e481e3db87798f521de28f9c3150c5a25ac3f892031afe08543f587ef03be34bc6ca80f123f20fe48f952058d9603143348694a40718b4900c26d044d077e8ff8d2e83b3076401081dea3ff05f467b51fd835a07aa8fdc5071bbd47e613e91f7818a1b9c8fac7a10d1947ce317862b01e209f437386ed0cb6199c34686bd018a47ac6ef91f18a0e47be28481a2a3db34548f5808f0c6e18d424e815902e605c435980550162199c1ea872d07660cbc1f88dc4a3d718bc316840107fa47a66e8917d1bb1479e31580d701b20c4a8f2c5e50bb611d28f1c14b02e1478631580cb019a0c4a8efc06d04de06c40fb408780d6021a8eec0cd23b70ca41874c678bfe46d4325455b98ce18b42ba855b14c9475e0378335238d19be011803703ad156e63385771bba18ac5118a690ad62984302852523ae1ee433787710ab60e4c1c78c9d1b8a47660299150a3af18ac53482e90c9547568e58d14a3a703cc04251d18c0a473e32591cd8f6619d43d2c7a50c65472e31791c9812e057a633c2e918ce18b431585e50bb644ac53391c9144a15bc53185250c0218843c986750eda156c1bc8476a39318ac6ee848f0906244c8cf8a40a25717fc89551c78bca176c1c5841108e947161568da6a38717942ed8476861b064c28e430b861a037418551c181be0c3a37cc5fb06c2136c23146738ce61be28dfc5fb0c5146f60dd81bd0bdd463617284df2319188e22c87410c4619c6338879ca37746ac8dac7b30cea46d28dcc6010c3d46de2ff864ca323464437d51b58f26187a8d9c28f007146c630785f7058218a2387c5150eba19c4387831aa35f06d401c51ad8cea1c228d5c6070c9946a60cc831aa34f19d4384831aa34b0c6c15291a38e121bc63da86f0a343144c39d87a90eb1467e2fd843709ba047c232519d8cde1c328cdc4dd0c7d46661c38346a32f134431f478d8f1a173a39ec7990e794656315860b0ca5464e3a7875f0e051d263da8748a3231ed43c9518f8cde1bd4152518d815205ca89fc5e30baa44fa8c5c2e50c7d46261368222a30f09ac11251858a26460e3cb87990eb5460630382f1054545fe00f803506e13c7e78f823921b509160d982450445456e19e915aa2fb026c206833d07a545ee13f91798d8645de3d086e6a2eb18ac8b9c2e30c7d45c60378617071545be38f916d8f021a928b5c06f081a15961c585618ac215942f7516981aa036c01c51678be615248b2c6330eca1e643d541b5836a06dc2f744738c2e11cc037840d0715458e20783d2a2c317742f48474a2bf01ac1d58084a2bb17dc3058628a2b7026c20683ca88f311e42ef8472a2b3146c31f51579926127464c514b81360cdc8a551558812454e037839b066a0e2a8a8c06b01ee0e9c042514f80d610241d0838aa29b01ac07b83a70105452e1f284070795452631983190f4e1ea438551478bca175c8a2c4df22870b9c31f51418bca175c89fc2e509be18fa89ec4c5075e168c89dc4a10c661d2489cc7b50f4944de0dc8222a26b17c4310854322671e543b1c7a90ec544c626b863ea25f13141d784a6a25b105c21480e2a2571884325879322531ed43d951278be2122431251258be2180c311443d887610f401c5123850e0bac16d5121837209ac0ff511f83ce082230fc5f10c3d) (ReplayFast.packedGroup 6 0x18bc3168cfd1a1e15648be8d0aa273173c31991390f1147368e6864c8ceb19d43d9864ca41f173c9078760a523024c033868f0d22197c33186af0d8e07b40098158a51f024403381ad24e24a3610c928b8d8a4a263d186d8a4c7498c363528780ce49c2942cd61192649c4077917aa50705ec06280a10d1a1e84341528181d608e413f527f8c6e18d4026804f02e948262039208a4fb0ffc2018dc88cd71c8c062866b0d2d001e36186cb0cb619a433b8721000d49ee34880c4a4f3031434686910cb6198c33b871d000f001c03e52778f221c7293ac6cb0eae1c82939c1a7045549c60d681eca4df15649355209812a18bc3169208a4db18dc31585e70bb60aec194830aa4d70cc41c1525f8c5a023c0488d011ad636968e5826d1b0300cc1154d6d84da08aa68fc17d19c13326317862d07fe100c336cd8d22fa3622005c00b247248343368cc91ad9338e07c80ff244233fa664c215001619b4137806d0c6e18ac0488d8106520c2c1878295019605e40c9818f19c6347c6d2925f026604d4040804f199149a603c800302514906028915e8fd718b4315896b12de1fac2d891f8a46b1e8c3744d81801619b46c051db809e02028e2c09b080e038a336c26f0c6e18d431582ad24820c4a005c26f00da002c0d8866d001609bc10a86370c5648d48ed81790326063c194830b052a4712933d2650189497692e80c4a4c31e4435151c5812a47149288d8124c2015c03680810266369612e8ce31a3e340c03280ff01e204a46d292658d46498e3c88690a4c34944671925f990a019412e80ef1a3e340c6d2813b01fe4976349925ba2da04a28edc26f0c6e18ac8ed5259818a1a4433186a30261495e062869505021bbe33486ee800f001c1bf5251811e024467f524b8362015c0eb400b84de18dc315800b249549262d689ec876f33fc0c18cde81671e8434f400b801609bc04a91c500da085406581790326063c1db809104c6494405981f703f20ab49249255809a494e2b98084a4a301b469c8cdb19f6345c6a480f1080a48ac09981350276330463c8055010102ce10a826f012a471400583b704c602440c7819302f2032c31b824b0c5e18b40598d1d1a0233846c98405247e320c02680b107d236342c5849d138948ae032922aa49f04cc040523f80ca0104076813b246301e48fac0c523ea19da059c21504de02548e2800b076e06ac0c7819302f2037c31b824b00da08bc3369231012a18bc31680b301e2493c9048d26a463098c04892310dce196c3468da599c636940328405018948c6131827ea43709bc036866d855a07da1dbc26f00da07dc1568d6c801718dc1378095238a092c10a86350c5e18b40108033006e4884336924d0196037c0bc819301620f4c0b883d5243600cc91081a7004218dc13791c5049601b40488263247e019400592511a02364c6c680ff080a12742c583b724620562359c7810d654946103822f249e367c90c8c92a49f098c048862f0c5a0ffc2c58a4904321b6432f868f018a03c467c849d1a59002e69c8cfb1a2e35246a280ff01e2002a926c63704de18ac925c30f06260ab419452499b02081c642523f8c6e09bc8e2824b0c5648fc18982ad19c548fe0199221006e18bc31680df03260f4c6708cdb19ae33bc67a822f0b161274524521ba436337a336c63704de02548e2824b042a19b415681f5131e48741098d6ca46b18dc31580cb23b548763168982931f18b4315896b12de16b44b4466d8066488401b80210c6e09bc04a91c504960784317862d0c560ba418591e106260c5405880df02f2064c1ea83d30cda338466f8cd919ea336c66b8cef04ba02440788405093a08bc41391f88cdb18dc125862d00ca486c90e858b0cda263a90ec263012236346a28d271bae08bc078840523f119b6317862d0c56162c4b589c513b60a1c30382a30de619b437e82dd093a35241178d92a437346c6b58cff1afa35dc078825d011e03fc005c405093a002a8e2c62d2435085631b862d042a48fc04a91c503be09bc125921b837208aa90bc39b06e5077e8e28d4b247e48d42f285db1ad2077c1018c9d00d601348ffc085074611da0efc1df23fd482e14a8315248d45e68bc827ca3ff36548e28d4b1ad206a491f8095042a08b431b862d049609b411580332442345404791ff241647528ffc26d0c5a48fc04a822b005248d41fc91eb01c6064c6ef51d584b2019c31580c523f21a4418a866306161b1c14a81eaa38b48fc91a8215045a18ac12380571afe3654048825723aa035c0bc8193031e377c67b8d151a5e47ac03280f1018a1a4433186c7238a35a48ff91f923fa0c5414a830aa3ff081464e80810266486a8f6d1ed0d854716036826f036247140fb51fb830604a28eacd2f1b2a18bc31591ff01e2487406c80e104de35a40339217193a4924099924b052a33dc6ee91d502521a7c32d86b7033e142428791faa497487406c826f1ad2485c64e92490266019c6ca80f123fe18ac1858315033a33dc35b91d5243f196c34f812aa42f48fc10a82471afe48741378d691b2a095c315921706160c5490f5217a47e08546ca8205048e35fc0d68257052a485c67b5249a47e015c91a8080a48f09f48bc81eaa48b1e84361521da47e08546ca82471afe015c91a86370c560c4c1878329057e487464e924380d60202920c18f02e5)) (q (ReplayFast.packedGroup 6 0xab4682832519ae04ec49d4cbd9a22484c65e806b009e4ae2688d21d25d2484c65e81331a020a5466b87ef00ca04bc34f87a10cee4c3c6388207040a33ec67e805b036234440ed93070a9e010c684530f8296340a986c6770f421a7c097493b8c5618b449d530b8dbe4c263ab868aa60f03bc03d8393072a342c684856722a9255e972870c9277255c177893aa42704449095305855a0c92981c1b904d608aa980c3911a114bfe283841108ed4bf631092fb8c661e543d487a6a5f30674912d2250d754bde3c386d304114bd62b3847aa5e701340bb4cf399e634ae6958cd9028e31ba695c13f027a31d2679ccf31a5604ec64b52e98c5a29ec974862b0c5a0bdc57551db8196035c8ed46238be210cc24384c30c4519c63388740a307460c28a52e98c5a4ba453d525f8bfe188268fcd1d040a490463a4667a4be347c6b58cc9190608640768666a5e30864977d2250db536966d28d508e971ea43a552e9a5da4ba48d587b70f521bf496752ed8c5a18ac57552eb8ae22b8a974c5db0bca4b9e2708474a34f498436d46fba34e1bea972c7990f2d4b8e34a80c4a5c302040bb473b8f521cea96fc315168945de36b917704f94b76315862d14ce0bbc509528d835a4a348fe4b458c5618b45a282eb05ee2e4a5a2c62b0c5a2d141778afaa35b0c648d686faa5b736bc1ff8db6a5af025c31692d6a5b3063c18952d78452089c01980dd23954b5601e803f195a058466552cf850e0bdc16e52b1827604dc65f51dd8f6a1ecc8db51578d361e8c33c46638cc62562689ccff0b16343a331c00b0cc6355410082051a7a321492080cb23b913a68ab8c7082af055c2748d12a54f095c12c8d4c99c701946be8ce3031604c2331c6631b494a6e20083fd254d4a661038d32a4b70414910498f8c56263a911c05702e5263e18982bf061d198e33187ef02f2472c01a80970c5e263c10a920d0c5a1fac2c591d323ab101c1e951d39a4e05f4677498f8c5a27ba3f7d29919ae05ec66c47eb9a3605f466f46698ad245f494246638fde08141008215241a263c3f58c7f0cd2198a3f5c7ef0402263c3f58caf23a604cc10a825900ce48340a591d51a6a336c6608091035a03ec92d91e6a3ab32bc31a814b00d618dc8ea51e780ce1a4c36480c50b6607c28ead22302ed263e072929d01e2490468b47efa3a6085412c81e100ce18bc2f185db0c5a263c4b587ef0ad216c48be91f7253603c48f347eba3a6085412c81e10c5e178c2ed862b0c5a0a54185831523aa263c4b587ef0fd615a494d80f122fa479e2c58d26a3ab18ac14a830b062a47848f3920d040208140f191d5256231fc9208d34a59b0864333c0c50cce1b62958c09104b2019c92b82810b621b9c10c87a10dad4756075929d01e232949118d16a3a718ac4f94caf93ae196a040c0f30101275e03580f70756022232fc40307fe0fe40358caf24fa32cc1d0804d23a5196e4eb82151b4a196c32f866987fe100c950465f842a36944eb865b01e2019c12e91d518fe024406292b70d1e1a5432f86690db21cac3c192b10cc608c463480952599198e033821504ba024406286910cc61b1c347865f0db206b431582190b164a842ac81f1052a495c18a830aa59b4aec048825d00ae4824649858b0b72154c2ac8c8f00de03d4204839f01620e2c1ea832b07694ac60d6809104ba08b491c82190b16482464951d58c5a02641368227045608b491c82470066069c95d922123aa023c638465b81e218b4102865b013209b4113822b247200a4019803724424ac4968808f0f9204ec66b52b18c5e18b41fc83ff080a0f4c6eb80f51203064c071465b840a03c4033862d0c564b3c96683f907fe100c6b892b10cb619dc9698cef027624042d888fea5a718bc316917d195e33ac01e813b00f135c6317862d1aee45f46b852cf81221f2409d8cdea59b0814078806704ba18b431580c50d1a1a4432d86630cee1b1c95b8cdf027601e448088ff000a16b40f652b780ce097406286910cc61b1c346865b0dce4b324ebcda500ce085412e800b0c5e18b42f185db256e4a7463a8205259e349c8be85691a4a100c2ac880b13ae4b4468d821323ed4b3e033825d01260ffc062868d0d22196c33186e70d8e4b3c68d92d1813209b43168227045608b40d391d4a59f019c12e92cd8c5647f414a830b25970c5414152c98c5e18b41e78caf07aa00f405052c7835a15640f852c580ce47f40f785591ae14b0e3c886c6a58303fc92c52bf99be331463f92bd826e04a295dc201040a31e295bc06b256e4ae607b8080a56f18dc31a801f009a48840b952b58d764ace3c8867aa563019c12e862d0c561a3436180c507fe100c950820524e216bc2d989daa54318bc3168c9322fa323a94bc067040a4a5a6d2c00b1b4a4abc66e92a102fa34626d2c62d0116023c0488cfd1a9a063c6d252af81e23462950c00b19ba019410a92a904ba031434886630d463464950813d1ac94a8695092ad80ca04aa955c13b03394aa6317862d07fe100c953cd6122fa357a92cc06524b14a8607c80ff25414a963da86faa54703bc075920918d14a869108cfca53f037c1894caf8c5e18b404d917d079e0fa4657529d81e203bc63a529ba41a03c468d529982fa060c67c52358db248d413f5297807e01e26e4cd610ab2372294ac7a30d0947de8fb827ea527) (q (ReplayFast.packedGroup 6 0x374031921100f2096412f80411a7132fe09d80ed0d0a05e465f92111a0709646804cbf8d0a08146804ca58c6e18d43428173241232941028d8c994b04ec07681792422099413381df1b5d0bb631b86350d0a05cc09d80ed02f2018c67e808f01fe1e5c35286a30f021e4434986b102b20bb49048d6085db023c0bc85e70bb612746b38193057a355c96f82ed07620312342c17901be0374068862f0c5a063c0c8868525924a6c6528d571ace34646ad8d4d25ae08ac116803707a635840498cbf062e354265fc13b26864c6c0ce92130d7a4c543c08cc30d12058404f8ca6994b064497b92f5042e47ac65242178c5e176c31685e50122024c10b8d76994b4bdc0c7817900c632946b78d1b01da340c65f80c49a074bdc99e4cbfa5924bdc68d813b197d3296964818f02f2018c99992d51a0604ec6908ca504c200f4062868d0f421a0c04f822d046a4c6468b533381ce4cca96ac07125aa063c9a0817900c632fc062534184c2098c6db4cbfa5364b240bc806326821a42652cca502c232fa999c1550cce03b465292092666349a98cc1b12632075a9a0c7910d4604ba97ad2f7259206440c7817900c636d46968d7d01da024413092f5018a1a343d086b726820c5c6c952f5832218bc31692f51bae45f46e684031bbd4bd61ff8ddea5374a6c0c882950d0a359c97b8d7d02aa199c06f80dd01ae0344317862d03ee00dc1e98ddf0b16375a94dc685031e05e406f80dd01a2018c317862d25ea4c6c6ab8d192536356c6a692d7045608b401b81b307a634cc6b080931aa20c5c12d820723f1356e342929b031e355c98d81550cce05e4031809104c2031434887910e3a356c6b0858b1ad14d0e01e803f194e05846614d5b8d0a4a6c06f80d100c618bc316917d07a6357c195833706fa0e446ad529b8c5e18b494d533d84d235fa999c58b1a5d4c3618b8282a5eb0a540c880dd01ae176c2f292f503f94b260c88cf52592063c672868519ba4bdc66f826119b203b40bc80630122031434a87570f06055433380df01ba035c068862f0c5a33dc2c58cef07a600dc986855303f14c3632385bca57302bc128527381ba034431691fd03d649cc66f4685831e4ae4672826519b203b434285e70bb6078415e80630c6e0c946708205062e224c99e52b980e24ae496ac0ed253a347295cc68502aa199c0c8817901ba018c95c82050406347469c93330f024d0a95cc685032205e406f80d100c64b5413292111a0604ec65f8d2d02c23294046926925721b2a934c0dd01a218b48fe81eb24e6346a908c06324d21d5c36581eb00260014908526980c619fc3539268a3d710148f55263a4c607ba96ac685031e05e403192d51a4203b409d930d00f12cc6317862b05de2cc2692cd2722fa34929a1c6a502f2018c09d812ea68305e4955533f8f021af40ce4685831e4cfc14e8685040a360a99fc18f00c618dc3158cd919ca03b41328325266a081418b933d05ee22aa99eccd9031e339418b819119ea4b240bc933b818a1a343d086e705054ce6677933799be162c67b52c98c5e18b41fe840119de45f46754685831e018c14e92d51a4203b409d80790cee19e43d087a30d1a1a7c34292c904b2360a964c18f1a4204ec0bc80632592332c07d812aa593063c69080ed032236d40bc80df01a2018c0b08cad011a03141fe8401259236ba99acd83053a3382999c25f035a024434986c9018a07c42d791eb1bbd4cc693086b0a65f1d5c36f4d398c5a34e46b58da78132369a996c2d71afd4cae1e98d8ca65307640ed93278366093a391c7070e454c9602b8247264706cc0eb53218d1e031298ed15702254c6e0768d18a62b03ec66e53079ad60b5c6c152f781324c0a681c1371a054bb635d819ca56b4ad40ce521b8362486a90ec0ff1a3f04ec9094cbd80c6039c04f807b0f674acc343479781fe04a2369d2f724bd199e49d932126324ba498d81db0bce176c33380d701ba063c15e856b03f1199e49d932125d2487403892ed263a32f498393150be208b404b80630c6e18d42f385db239604140bb8247014e1b4c15e82e9131e44ac12a8da5040a347c6b581ad0ccd1b4e98e9321243a4ba449d879725da18dc31a91cb020a05dc12380f900e232f498382bf262a497c991879b0f0e1b4c099829500c60784156820901de09d43d982ef1a411ece92f87930f6a1ecc2f8831719ca35bc89591b702fa04a4048840524cd4c8e3168a8ea4bf17c492f532192764c7404b92e900e218dc2f385db197a4c1c99082bd26064c4412852f7a5ee1e6a990c637031e263c136824aa63b1e5c49d92e9243a01c498e8cbd260e0afc99082ad1a66081469c53218c5a34fc96e8d3904ee2a3a98fd1cb020a05da98ec93b25d24c640eb931b8bce176c01981b124420af218ec27706394c6631b8635262f016c02b8176a33b46743684797a5da4c542f8921d040e24ec97480710c5a497c3cb87990e1a32f498382bf26262a3a98ac93b25d201c43168cbd260e0b0c574531385de0c62981c62d26054c460b0814ea61f04440a753078bce176c0a6925b05714ae63ab86950d1603141fe84012592349a958c7b70dfb1ea437e521380c603b40be819d0252344693086ba9977472c08292b11976340e0a08cd8997b18b4493807119e524ee974921d0c6e34046888cf9197a31c41028d0319fa) (ReplayFast.packedGroup 6 0x55e6518ddf0aae35f404781550c5618b46c9820513b6055c95b4557811e0bb4031862b0c5a0264981826d1ace08ac1898267034e06cc14a8d49040607ac36587570d2a4d6c062429799460a5c97b9268852f328c9348ca31ace377c1ff808f030a018c24c849f1b26081414b45558ab20e0a14bc09904d2031434887910d8e319431691f7045a08a40d381b3240a07ac6a485570aaa0a5c11d9138a68f08c49a380a29a8b010403e4ca38c5a18bc6a2917d194536de10a8db699c71a8c176862b06260a546718cde814700f40514d45893a47ac0c3808f1bb235149af8d7726c636bc137936126994d8e24e935f05ae35da9afd1eb011e061c6a2825500c612746c680ef018a1a343d0867701a64c0c6b082051bb209b46d7864724e6154c6e491551b7a010c03e83951ba949ce06286950eae1e0c2de4d45893a37646a28d7704c647ac0c3808f00c649cc9b080c4a4e712746a28d77030e0bb4031862b24e5351624e8dd923d6061c047936126be35129b0c0ef1b194d366b08d8d24fb081495b52738d221e4435182d71b5e0c4c14a934d24fa349a6a2c0630c5a0264981822b1ac200a401b81a70366099c6a280c50406010434692050f42154c9398dc8a6bf035424e8dd923d6061c04782ed00c618ac3169303045635840d381b304ce351406282030d221e4436381eb052a0c4c9a6829d1b5d4d7695986daa6b705ec6965351a6a203129acc62d013208ac01486370c5a0264113822b01c606cc9a95357845e198a9aac42501c54d4e07a8252a6a31a44959807c996f482465b42ed85da4d3e07780ed1a391a5e34b80c4a69b33d424e8ceea6974cac6b753499ae20ffc6bf51e98c5e18b48f4534787aa0f3a9a2c13702554cf6031813b02554cee3338d139a263452999c58b07714cae130933c9947176c2f2847a8d0b18dc31a817285db0bb465186850016360a342c685194634041769301a5ee0b5c6b5527980c649e2651cca31a5e018c34282ed1946002c97b931b1a4249440bc80df01a218bc316932b1a36162c59880c50d221e4438e82d71a1e45f41e98d0b053f0cac19b930106f90a6614f829922714cae90e893aa5834b0466f4ca38d0a0bb497b925102f2037406b80630c6e002c192931b194608b4125824f036248240fc81f70ace0a5469a80c524ae1a4418b87911a0a3394351927d82761e5a69ad27d1ba20fec6ec4ca38d0a0bb497b925102f2018c69a813b028e33946bd9333265608bc651532b84624cca69ac2ed25ee4cac69a53338c560c5c16b92dd24ae28542d88d14a657018c020820700f219ec3c886eb04fe4c341178d6e9a6b0bb497b8685265634d469f532b85da037406b932aa4971a340624ca385da04ec651924b19b534d667d82d71a694cae0d881f90ad6076298dd34104b635ba98ad25119fe06b49025309a612099c1348d56a61335a41328db6a5a708b413f52738cee4c22909c58b2425487616b8d1a85db0bb48f25205a40a07b2909c3b9002a0562176c2ed19ba484c1028ce0a4270bb466e819319ca33642f385db057a484c96f86ed19ee48743428cd7011e0994076817901be018c93986cb0eae1a5433f80c50762100c9698ceea4e7099417581eaa4270bb466e921d0326339413285e70bb60af4031921303da33843428cd7011e33940bc8637064a2d1467b85af2629487606e80d10c5a069c0d6822b19bd484e03182ed032633943428cd719ba3364076921304ca1b0c3d086e705064cd2909c08f04ca05e406f80dd01a218bc31692730d961d5c34a80c505ae337c115803707a6349667783ff19ed2cc6317862d07fe100c69242ed85da2cc490e9212a63308b4113521385da484c690531584ce018c077933aa4270bb498a8d2d1662484c3428cf9011e05e468e80ef1a5e347420292d1256e346a98ac1931a414c261c5838d00f91e2e3d4878b0b9d4876342921d19f14bd60d98252a5ab4c2436549938c560bbc4c9526985ae35f290ec29d04ca05e4031807119e61e5c35287810d9249a4909c2051a392cc61768d188ddb0bac59846618c5e18ac57a82f716f50bb637682ed1b4a064c09d80ed0d0a05e406f80d100c618bc3169213243a1aec35e87910f02198433d86a30d264b5403c820503ca078c6808d93011e03fc062801907fa0cac99552d5827605e4031929b800604aa90ec13b01da05e40ce52138d0a05e46529212997f018c101804100f11bb665f81790dda32941768685242748746804cbf8dda1a14176813b19fa03fc90946ed85da32fc3768d569ab74acc37546ed8d0a33f4176813b01da05e406e80d10c5a067435e82f505ae1e046a686ed0456089c0d9822d1aa234cc103827c997f1a1409d80ed02f2018c14e8d0501fe4be2176c31505da356c65f522580c601ec90fd21f0ced356e342862b052a0c2c14e8d0501fe04ec076817900c6356c912819e9ab718dc31a868502e618ac14a830b053a341407f813b02f2018c095869f0f4219dc6ad929b1b654b261f8842ea5370e3428480df01960e5421783f11b51356e3158295061604ec076806300fe081499a4cbf862a18ac176829506160bac6ab4ca5827603b4102825924210bb61768cbf011e018c09d8179197e1e5c34f87a10cee356c10182050d461e4435880ff01ba32940ac849d1a72364c1088193260d356e09d80ed02f2)))) (q (q (ReplayFast.packedGroup 6 0x4b6c8be86948cc31bb433049c3876e055c31b862f0bce176c31686690d5e100c1ff934901324c0c34a8325166245f415e8daf13330c5c33046af8c6e18bc6db8d7f01324c0c6b483251a5e081418b89988cd333246ca43b782ae30e435782150016077c1db8cdb0aaf018c038862f0bc6176c315862d139227142d682130b1619a44e143b78d5e002c0ef82151872055c047815505da018c31785e30bb618ac31685571a72353410289c9138a16b44e1856906f235c41db92910189155e357800b03be08540478063081630c406281870aad30c6176862b0d5e03841898295061e0c5461c84090816002c0ef86910f22338c3958cb71abd1cae03182051b911abe61c8157011e018c317862d186230f497b931b018a1a3c3d186af0e5634cc6a282d71b6e36ac8be92131b5d35166998c31011e018c61c8c3d25ee4c6c062868f0f461cac34687a10d06055c317862d1b1236dc6a28daf0136482420393471959362616b8d33987a4bdc6b78c3118724c6c0ab86371a661bb419286609a674bdc0478295258130f66188c3902ae023c031862f0c5a4c24062868f0d221e8c3c8872b0d8e30f469982d71b56355c6db917d040a36bc93893330aa60cbc8aa8da89a6730f4618808f00c64c24062868d0f4219dc61c8d331b56355c6b782051b1245546d4804300fa0e546d94d89813218b42a98d889a6730c404780632612031434887910d4634cc618808f00c64c24062868d0f421b9c61c81570c5e18ac10289c905de0a0a61ecc31011e018c98480c50d221e443638c39187a0b5c6ab8db7040a15649384c3da61230c461c808f00c618b461e8d571ade36dc10280990ab236269028c65834e08a411691f6987b30c404780632612031434887910e3a30e461e8d691a9a319465bc0e1196d30f60ab85db0bc60de42b48c31011e018c98480c50d221e44363868d0f421b9c61c862d040a30f404c91f7050608b43768229052a069c0f54c3d86f218bc3158d7f258a156417b8c3c9873055c176862f0c5a36446ca8c391b1219b42048d391ad6162c5654d3984da4d6261cc00b1aa2365431b862f0bc6176c31683790ab215a461c89c3040634e4108858b042636345239209049d34e66b5826d1a71364604780631b0606146ca8269018a1a443c886a32602360c0c28d911aa119b6317862d0cd9336e1028da483bf4c2466d81de9b93038406a862d0456089c0d3822d248d3706953825f1aa135161989332986306140c18ce48aaf155c6be4c2f986216b46174d2ba4c60312692c25f23f91a560aa86370c6a1a5469a498f828e067a32dc71b0aab1e8c39543cf81360f3a0d2c063018a1a343d0867700fa00149024157a69e055c0058d2a82af18bc0ab862b05da3514283850902aa01c43168dc10aaa336c8e1917d0fde49b46798da50cb62cc46648d2501fe329499e82950d3e0c2c3d083150d6e069232dc08f00c6031434686910f421e4433b86b70d46196c136898f040a4adc03c929b19bd263e68e8ce101fe4cf232dc2ed00e218ac187898f062a196c0d28d1c9b6b038c04a81728aab35242aa862f0c5a36ac6da917d25b537062aa8db69a57055c2aa8d450c5e18ac17685070a1201c46d98d211a5605ec67280ff267a48bc34f4db5a6121554047806319ca36cc07f8183027e48a26a4c37923853196201837900c6352419583311af6372463283809af718bc3168d6581360f4a6a4c40300c60df41c183930ab235926a2c40b02ad336e12e82671aa115569a782d70aa90a5e0c2808f052d31961c98dd48aab15540aa86370c6a1a5690481728aab0614632855508060ffc9a4809926063494954829d1a4e32946c6455598ca09a40c2808f00c6031434887910d46155497b8cdf01fe04ac09f8d7a8aab319434a855502ae0614134808f00c6031434887910d46336c699c06319ba03fc095813f1ac9336e04c826900c6031434887910d461a343d086e705d218b469980d91a9236441028cdb25a608a266dc6910f221b1c34687a10cee018c01b81a7036607b40f58553053a471c66d838d1a89364603193351b22338409f812e9a93026434887910d8e1a343d086e704d2018c3168d89040a35241168229034e07ac14e8cea9a9309a413f4d3381320bb43168227045a34cc20893589a671a343d086e704d23624651c20504fd1556134808f030a018c06286910f221b1c38e83790aaa35846e48d8d040a07b400b83828aab023c03180c50d221e4438e83310aaa328c1be4cb781321a343d0867700c618b411581b31a660104103807d19470e4c6b245558662018c06286910f221c742aa469584d2023c0c286951a99319617485e70bb635fc6ec8099260635a463283b1057a33dc96f80ff053a347c6974c659afe02649818d6905d24c240c2808f052e33da4edc29d24211b2e12d82651aa11a5666f829781fe0a7492c41578c5e18b4651815722fa373414b86cb05ae36d49ad8ddf0d2a098c201808f00c606b42ac89db24091b2e0738cb6852f328c6ef862d0c5e055c8be8dcd0806026c0478d7d2606359c1338559052e155c6da81850d950a5e65182968d97026c9818d670d9618b4317917d1b9a49e44edc2051b251b2e316862f22fa37341c8914b1b81055e6518157052f03bc6c941579946377c6eb83ff052e36d42ab8d7d0b16055c34ac00b1acd) (q (ReplayFast.packedGroup 6 0x18bc315831701e2126c6b492a90816141c8f786bd0f021a4c062806519b9126e0788317030a023c317862b00ce126c1ff80c50d1a1e8435b840b23e1126e03380f1062e0614317862b0816141c8f786bb0f221a8c67b80ff199d0b4e31b83250d0a19a424d82d30c86359a24dc637064a179c2ed85571a590b4e079804d0c6e0c9424d8185011e03c403386cb07fe031434887910e3a18dc192864300d60b4c1ff806724de373224dc5e70bb6377c24e849a8cd302fc317862b193a31d42748c99062e191c5bd46678d9602fc6418d511a3a19a403586670d4b013434ac0f30cdb0b4c8e14667995603a414b8ce08c8b026431b862d2466089a321c5e70bb6155a2d7c6930189155e24e82bd0cc1126e15e899887a702fc16b8c7e85db00a401082d38746021214fc2d50c8644e20efc40b01c5055e93f808482571914169849a8187344c49d40bf817e002c09540bf82560bb4317862b0c5a077c04d80bf02be00d41e980e1081e0c3c1898315052a0a7a05fc1df0136055c05a80bf0256030c176862f0c5618b467e8d010aae33fc136830f062608ac18a8295006e1cac1e945578186340467e82050c5a18bc0ef917d075a04ac33385e30bb608542b49293042625a4904923883bf04ac176862f0c5a077c04b815f006635b4095821502ae030c33387eb0b16474a14fc62f012e0bb40af80f902ae0a7c68f818b1a590a7e66c818119e9077e0ab80b5017e04ac06182ed00c618ac3168cfd1a0208146188099241a09b4115822d061e0c4c0d3920a82af04ac9a7800b02ae026c176862f0c5a155c0af803507a603841fc81df053d155e0ab862d0c5e45f409580c300c6178c2ed8cfd1a1634041028259042a15a42018559262a202c96841578256055c176924c82af4d3c09582ed0c5e18ac316815704aa0c3c1898315052a155c04b815f006603e41158dc11385155e0618d0319f9055e09582ed0c5e18b40ab809702be00cc6b685570256030c333806300e20854671840307fe4aa42d78d71040a084c942455782ae04ac14f826d0aae02440498d768aaf030c333812b02ae0a7c1368ce3042a018c062868d0f4219dc376858b24fa358214fc62f012e0bb40af80f9006604ac031862b0c5a0c3c189822b062a0a5465d89c30122031434686910f421e4435b86a3033a04a466c415782560ba40618d011a1e33f40ab83ff1b6d055e10280c31a1e024c09592d1186104ae06182ed0c5e18b40ab8d05012e057c01a812b23aa36ba095c0c302ae199c0958d5725ee35bc2c58db68257055c672812b02fa3482095c1571b06030c6728d050c5e025c176815f020a332c09b934f252e19dc3d0869f01f2018c095415782ae155c97b8c3d196e18b4317917d0136030c17685db0bca0a7c34a8d0a853f18b4317917d01360bb42ed85e50d2a030c0318d0124a234540778403018a1a443c8871d080e0a7c6bd4557996e1b2c316862f02ae45f404d83ad01860bb42ab866d1a16357c077815f040a0414664455782ae18b4317917d01360bb42ed85e50aae1a560af803507a6103c23d45578d960eb406180631a2a340467e9293080603bc10284071af60cdc6848391034a001c00781ec82af030c333815725ee1a540ab92f7186218bc04b82ed02be041407c934f0186199c671932b1a92018c03886370c56155c8f48cef19a235dc09b80910d4a03142d8832516620c5c0a7893c8d4b018c913455782ae4bdc618862f012e0bb40af810501f24d3c061866719c64cac03180710c6e024c99b8557018a0ffc1d88cd5026e0c94697814f062e24d22abc0c30cce4bdc99b80630d221e4435185570b1633122abc6910f221a8c0318cea82af32dc6a493090d8e18bc04b82ed02be04149a7815719b619b20abd3091a921b1c04b934f0c5e0bb40af803301f204140ab80c30cce1a9410885570cd20ffc1d886ae8aaf4b5c11680930c5e025c176815f020a03e49a78063018a1a3434887a10f221a0c33b86a30aae30e49a18cdd1986027c09b8ca700f2091c94c4c398126018c062868d0f421b9c1168ca28aaf018c6708cc70aae3542352c62f012e0bb40af810501f200d40138c390d491b1e0618d15186234046878cfd01260ffc66f820501de026406180630c5a031434887910d8e335c14e8c6503d5346e18b819c99d74d1466a4cc5a68a3312671cd8d1ad6162c6ca41578c5a0384115815699bf05fc67c4ccf853a04c2664cceb1992333a24dc49b092a44e266dcd6119de33441028cc9853a04dc9084cb7831205fc66c46ed8c5e025c176815f020a35ac6628cdf0dda353261ed34126951bb609b92968d4b018c67b8cd51afe35a46e88189053a00fc09b81ad0dda377434f86a50f421e0434c86c9022a07c422a85531b8a0e741c54c398c5e025c176815f020a03e4061866700c6024c1ff858b1a9a331466f8137053a04a435287810d2603140768d1a9863030c99d49c399be347c68d415787f2030c333806302ae024406286910f221a8c376858b1ac233bc2ab8cd08ddb018c67b8cd50aae35a20abc3f901c20354031807102ae353466f8093053a031493292be8d2b062499c4557853a4af21dbc7190ced055e06182ed0c5e18b46878d771b02057a061d34f02ae0bb41db83f901861a5410a800b0cd2100c9548d39269208142ab469593860b5c1db862f0c5a) (ReplayFast.packedGroup 6 0x31e236bc0bf18e91b2e05f8c6e8d8f02fc63546c3817e31a2356c0bf18e11a6e05f8c868d0b429c20186848cf745dc10c4527828e443221ac20501e205ec0d6808f04b2019c07e8141007e4a5c33b86790cf61e843d187910cb21ab436186d70d361aec00c815924e247f410c8115033e149c21a82d90c1208cc26391388d5f4ad403c46a58a7200e2351c14721851a7e33d87910dd60a0a34ac19d028e3faa347c0ef252d05be171824a82db05bc31e816c8cc3096c078831704f9155e118822f1dd102062ab86612126434c7f390b91f8a096404781ad203603c40408f1b0462086436f87570d16027c01d8049008a441c7bb90ef02964532040d0ef1fce03fc0c1808f01020134079806b249e1a3a040c04d01e60254035822d045e02c482d84df052e02040a5817105ca0b242bc81d88d1f06b412c806725e1198633086458c8a3f82330c5d30cc21a3c348cfdd1f663c040759007062e1a44349c13d21851a460c2858d1a220672347c1ad0122096c16b8ecd1fae03ac118831704321b643d186e905011a3616390168d0b0e8484f45d380d603cc02686610ba63f747d9924f030a163434f87a10d6e401c336c0f11a35174e16b8f8d0cd2174c0788fd68cd30134079806b249d174e14e8189009a03cc7eb831725da1e447f1806700d61a8c24f92191e8116360c28067053a1e5a2c4c06525dd155e2c685572126434c7f390b91d0e3f142c4813b203516262c48f7700aa06b4047820504b2019c80d866701ea174a333c0ff030619dc3d0869f2679174e07785d30c8703bc03c8043220e025411683f10161162607f818301de019c90f92968aaf19842ab85891c5a3f847c68189194a3f5a2c6c6430b1a155c330d07305ae3f6a2abc29d0aae3e322c6c6430b1a190c2c4865f85ae41ca2c4c5890c8b0b5c858458985ae06147d985891cd1190e84990d31fce42e47438f1b04b2023c0d6820501de08c42e9d235043116367ed8e2d1fc23b347ee806704ca081404682312519162665290068b0f141c21f84ba8aaf0a7416b8fb282bf1c1c39840c58f421ab2061c0c3018a12740af858d2395057e08281510c8504ae04680eb0472011c04f40c5818602fc0af812b190e16246728d211b0603c46d78093017e321c169817d00ca4bdc61e806d0c6e18d40bb80f3010a45441d0838d0b0e36a46d580c5065e1cb2095c0c3017e04ac6498d8d1a4e1624078831719de334407d80bf1926190c09980651a4e474c97c412b82be4bdc31b8325018604ac2c485568b1b06448f24587874234d22abc0c30c6e0c9497b812b00da0b4c31b86350d2a05da095c0bf19064a746378c7503120c5c0958c6b01f604d405f8c6f0763019497c412b817e31fc6418c5d0c6e18bc3158161020a31a412791cb04624b745058191142a161c2c6812b1931057e06180bf02be321c16985890c6a179405f8c8700d618dc2ed817701e647fa0afc0c30bce176c15e8637064a02fc31a85d30bca057c6498d611b1a349c67782d30b120a7418b8cd108ca3754579845522a236f20afc0c30bce176c15e8637064a1984365815525d2055c04983b10aae162432181330c8a062432f80cb01ca057c062465f8186179c2ed82bd0c6e0c942ab82d322bd057e0ab80970c5e057c07c81890d1a1a443d087910d6e1a8c094829d1aa234649578d1a8c8b3364670817f01e20c5c65c464385a601ac31b863525c11626082814b23b6472a2abc66102aa4ba41d880930d96055c05f8c83253a31bc63a8189062e031434687a10d6e48ec163449f81f604d4094449d817e3212169c04f0c6e18d497941a38af60b220abc06500ce3372061c1a325ee030c0d1806d017e0b4c64380f702ae02fc1d58c8685a7068c03682d301ee49fc336449b8362076a1e9c38508ed0b4e97b83d2853f031434987810eaa13aa0d1c1a319fa019c68780931a0a1b2c6808cf902fe03c468a83ff018a1a343d086e7261a02fc63880f70402490467d429980a645320d1c1a31b5e023c690817b25b6365c6c18d2101e2355c0338259018a1a3c3d186d91b6e02fc643806b01ee0eac14f80851ade007414c429f84b202fc643806b0c6e18d40d6858b043208bc1188d3f195a01448f18080853303dc03586370c5a0eac9208085004201341298228852f01ac028808483471b2c0c2808f0c6e179c2ed862b0c5a0c940d180d101ba0a5c6b08d8d1bb2349c033831701e20af46778b45053a2bfc16b85b11aee4c6492b4297834603740688637064a179c2ed862d05a6138415e8297044e191412382991a32317c68e8d2f19b2345c14e820113260a7a14cc22d0bce176c15e86610932127c3658185011e126c18b80f1168a0ec424e85890b02155c6308cdd05320a7a2abc06724ad12766b48d4b00ce08048fc449b8bce176c15e8661093e35446318d95266a0a7c96f913d0c560bbc0578b1c853f198424c849f0c560a7c5a242978bce176c15e8637064a1b2c983921d0cc203c45a283b1266e4cb42c582971a990b4e31b832505a6190c6c941a38d96061404780bf0c5e18ac24d8c931ac236346ec8d2700ce0c5c07881a31bae1a1404e840b0a0e47bc35e87810d26197c06241a39a4e061404791eb018a1a343d086b70346143c6ea449b817e199c1698685093631d403586a4853f16242c0829f15fd126e3658185011e))) (q (ReplayFast.packedGroup 6 0x1a143468ff500ae03bc12b8f97030603fc664822d01ea3e5c05880ff03060fc480f80430c8933260d68588998f05a40b5863e998706d40ee4cb9866a0e2a63ec0ef0d1e01e40218f7a8d1b03bc12b822f18f919a6334822f1ea603f4347803f263919a607781ad04ae31f410c8f530db64acc34740b58d0a06b412b8091016a04cc3348edb046203ac10c867b0db60c5496181eb052a1a32334c0b50cd238ea05accb901d63b6c65c80b50d0a38ec65b81ad04ae08bc10c86db202e4984598814b1e92330c7cb4cc58c261942661c0fd255932f60c18cbb81fe4ab265cc685035a38ec649822f196f202c7fa41b783ae06dc2cf4c63835a095c1178c62995b45b49564cab835a324e12b8c62990f33bc676863e968b2dec90a8b448d0b40043428e5d19261a1472e80f1190e3bdc118803d013e3ebc34380ff18e9321e3428e5d01e2321a653c54f06e9321e7d790a302f6321c33b86b7033e142428790a501ea102c653807b008642641d292c8994f03d41c68395085e0fc484c4ca58e92128264bc315059131d6930878c8d0b421c3428c751f5d1a1612b80f10d0a3bdc1188c6f206e014464b8ca38296327607b924299330c541844c9781e23bdc1188f5f01fa011404f86870d3a044a649c13b1f5d323e0bd803f0d5d322e2a783f1066a0dca643c0ff190b02cc3c64c8381ea0fc40584c7f866a0dd263ec1ab008208649ae807898f3052c0b64c75827a428a638c8f905ce093a637c047035631ae04f930b04311a160798b31026603c40bd825701223ebc03280ff18d640dc14b8685245131ae12b822f035616262c4821898d349849564c6584ae06ac631d23504311a46319871106350cee19d83390bdd197e30984f50ca1191603c86770a4f02cc95640818c8a149c32f80810d2242e22e9c7ab0eba144a040c65f04b2149c0d685d325121ba40408fe71fae3b3418b80e904620a02040c65f01020a540d682590a4e174c36d926105ae406c7e28b45027a44322e9c2190ba608c47664695a52a027a321c6c922da04c22e9c21905ae08c478d45278c8a174c32f80810a4e3f7485c8e69030a401c351829521720c5c10282590c8607ac00286ae8c8742e418b80ef267e1b22293c65f04b2174c0408295035a1a547438dad1fce406c102843516f63ddc3629203251219fc10c80550a4e03d432146958d2a081416b8e2c8d2b0a545bd86c90d7a0b5c7168fd701de0c5c0bf86948ba7174c322c64521a5174e32f8081052a174c7e290b91fce318c100880b20b5318e5bd86c922da19a45a24c61a4ea0dfa62fc03d013d197e7ed865f2125190e031864298bb061c915467b84ae19ea61ec067240930e60338d2a8f6b099c8f347b181d24a0a2b2c06f0ac9001e03480068f5f05f491f447388e611d23d6c33d22d5085e270821684b7096c98647a980d24b1a3d3c3fd24d51e8e0468cbc8f4301bc8e3449f82fa127a3ccc06b24a91e4603592528f1b05f499e478782fa3292051c08d01451e1612f928e89d302fc274478380b6075a03ec06300f901e6031807880f7018c03d407f80c601fa2a2c5f30a89151e2f9854683d7019c0f54219812208620acc08f02b10dfe034837e813f023404f43b581260ed21bec06906f90e0e0348382870301a41c041f180ce07c20f6c06703d907be03381ee82630194098412d80ca04b2097c065025d04a603281288767024c1d940a1811a0282052c08d014911762fa845c88b717d422d44598bea11621dcc093077118862f886208c4b17c431244578bea115a2a4c5f30a9115062f985408a8717cc2a147818f321e323b8c7990ee11bd63cc86f48da31e6436846ab8f321aaa3b2c7990ec91dfe3d487a68e671ea439946e38f521b8a3a2c7910e891a763c8869c8ebf1e8492546598f421962389c7a10efd1c4638987108e0b1c4c38246e58e261b9236ac7130da91d763af875c8e9f1d7c3a747418ebe1d0239bc75f0e6d1ca63af87288efb1e1c3be47738f0e1dca39ac7870e691c9e3c387268ecf1e1c3b346658f6a19923bbc7b50eed1db63da876c8e0f1c1c3c247178e0e1c5a3abc7570f051d1e3c087468d7b1e0435e465d8f461972360c7a30d8118ce3d886328f571ebc31947a78f4e18ca3c7c7ad0c651e263d586328b9f1e3c2e746658f12173a00cc6650031197632e80188cb3196400c46af81da018c3574c3180c605ec0778141040a00fc3574b7b80ce34925a2c0ff00ca47ea598c0f3009a490a4e1c60d237d266604c9186932702648c44245813209121e5c09b079502c604a80b083ef01b40fb43cd81360f321e8c09b07a1166e316859a83ff01b40ff41fb80da07ea0fcc06d03f107f603681fc8457026411542238132088a112c0990449089e04c822692d3026489b4229813208a232bc62b0cad194e31586528ca318ac32846558c561952232c5fb08c912de31784b6897318bc25c44bb8c5e12ea25ac62f09690e2e037838a810701ac041408980d602222a8c5f90aa111ae2fd846a88cf17ec23344638bf6118a234c5fb08d11676316859c8b3f18b42cf45998c5a1662042c06b010918a62fb8628897b18bc25e4935817e4a82405c0f724811fae03691208f2f02fc64e4755817e3262398c0bf192d1cb605f8c928e5702fc647471d817e322a376c0bf19051b9e05f8c7e8dbf02fc63e46d9817e) (q (ReplayFast.packedGroup 6 0x334626884ba996f016c0ed471ba52a1c6a1dbc37f076e01f23d3c0650f4e45bc0984cab808a0194074809f093e1a0e0598682994717e40ed4c9d8a661662645c4d902ed321e64290df072a435a642c3910726436a63ecf290ab23c8263ccc791c76039c76d4c7981da03a46f94c7189f231be21f84b498d7184c3294237813e08dc0cf4c65862e05fc3574c6383120a740944b45887e133427684b491ff08bc63246a58a761a9247cc6150ca10cfe1a0833f0bdd1e0619d83708df310241c546dd824a1b6e26e81728d4710dc231469d8f021d342504693835232fc8f681ea8d1b184c27a86548d171ecc0504685a3460c62334c4c10f11199e131927a8c8b0384217458983260c222abc4db0c7d10d621b86f881030b9c128401980320204865429b833e028411bd2950d71020600c8081216906de19d8374818b132c31940b58a5a167a052c69d0d0d020600c8fe3014a04cc05a81ad04b202041188019196e19a42ab80491cfa0a6487a40a580323f8c05a81ad04b202041188219265e1a2c36e86bd01d602440338019196e05ec334819f25c6155c05280490a120fe41ea90f51cfa03dc1d3842e810300647f180191e2e32dc05a801919b61cb473e80811b3610d47b9408182d205ac6ce863e803302041748019036e41f47f090b11b163c3412f81ad201a05ec074858920961914739829b007a155c11682371f7203fc0ec854f21b2438c1ca807b0cee199c06281588ccf03a433c867d252a1af4050819d098a4522322cf0d20fa097c80680e90b12412c0b6814b00a232722c4c23518dd155e01e80e718d506de00c80b504b2191407881b71fba3b340d6823104321b6c9598f8d0aae38b4102803d027601e22abc2591fba3b340d6823d1e82013c651423d81e2011433341b7836e155c78086a3007a35cc102817b01e21abc03c86790cfa4a5435e809f0142067c11e84c90c661c147d991230f0d155e12c81ad0aae00f43344557840a03c475e80ff02761a34774855700863c742a781d9045a318a2abc13b190a01e20dbc557036e1a4c7d941b78aae39a40db8201101641020dbc5571cd231e4780816d009e31c447f822d047206dc82045578aae04cc2c4803b0d0a388475e8049010e0ea47e446858b1204f474a813d007604cc7928049010e0ea48894589835a09643348ebd04b206b4334813d1e49155e0d682590aae080447c803b0b12388433dc0f722bd162612c81ad040223e4001817b0cf61a14118858891f319a46f9868590163ba22abc5571c4205b40a58ebd046231c22abc1ad04b21a142ab867b81fe37cc1188cd10431155e01d8b45052a06b404780f102da052c33d824d0aae23e233dc14b0cf51a165a28295035a023c07882590cd237cc0b681ad009e052c3428ee90cf70b1c47f831519be19ea342c1c5045e093447c466981e2199e1188c6a8c8b3f5c65b9006876302cc65e40b59fb61a14839401999b602d483e8fe1216239cc03381ad201a0ec4101904b0c8a00647dc464580ae010c86c83f10a9e0e941b98527806e076a00cc0ff053603b40bd9225011e05ec07f829b0032412c87183950726436486e805719150ec614d80ed02f6023c1d88fb901fe19121d8c0f504be06b4033803b008643641f880b1045a08643c286db2512154c959932122aa01fc1bd90dc853704ec7dc4019873e0e9486e90d9065a4ab48b680188227102421740b599b61cb405a90731aea39a40898cc71ed1044e7ee80fd007e401c0a0931d0d1d02d666d872d19ae06b405a8205192238b465b8cc702250926124863e8227382466a8e2d1c12044c71042338aea0762089c25702f603f40788cd1043209dc1d840b581ea335c66d808105d202d407885271a1a38b40898f4100aa3e3409d878702fa0a6c631822d046602c41f88fe9008601e433e86bd033e3fac16e8511254a1e92293c0b519ae336c39685270cd2338c02a80f518c608b4058816902d60fc464380f10cce36ec31f466999c203c407a81ad04ae19a402b8cab045a02c41f983f102e231f4172867703b249140f582950aea0b22333c0430cce01e2642cc850ced33b614a82c899d700dc1b94ce58cfa1af40cf4113835a095c0a0803f0d1e19dc33c92450ab607ac9438609050e0b7437f81130dea03ec1524ce3828e04ec7e84ce18282051c7c24cdf845a06da05ac0b51fad337668892ac99b70134079915e99af1a147ed4cc988aa0452631c0f11955149e07a85268d7f1d7c916452781021a1465b85270d7e32443968cc68d7f01540a592428a4f3324099852701e61afa293ccc9026603c40d682570a4e382407e8c631c9a015c6688219045a02c426f83f1036e335a66cd2ad2662056266bce8d1c123a542358455137133460bd86db24c24ab47104cbb8eae16ea293c13302f606b412b804d19760864116822f0162202c7a98fa320d203f41f890610096115408a85270d3132ee078817b0db6498465d80fd18c64ab44058fa2997732ec79c46bf81960334078817b19a20c2418a86bf0339334614a8b451c411afe06580cd04ae1afc35b86ef25963342664ccc91662382466ac1431d2933262ce88fe996f1a1405a8205040232dc71d4c938052075a05ac685035a02d40778cc91db608c46494cd1835a49140f58ccf852a0c22664c0b519923e5c09f902699970b6489c4cc9816a) (ReplayFast.packedGroup 6 0x3d167a2806b1c3739fc09e8e1aa45f3cdc9178e0300d648ce09a8e1aa45f3cdc7a2c06b1c693cde7a2813b02823cda7a2cf45026e3e4a321c64303e138fe013801b024938960358e251c7e04d470647fd900a06643fe522d85e246ac915c31924531c443df4dab85ce36aa913c8b70fb6066444f522589a618fa90fc06f00d63efc73d813b2029487610282032089486600b8382a42701bc0358e7b040a4322905c01b0052076a8f9d1f3025d481612c8ce0800f001c0f651a5830606148d241078216041c0b851ff865a0e3c1be51fd835247ee13381eca3f301340798082a3e345a41c551ef8ace3c821f6c3ed23db0cdc1e551eb8c2a194a397c25d01d649ea257c4af23910ed61da85b90eae1cba8f4c06503164b8a8f3c441068a17ba8f1c189026147760c180ff026a33628edc0f30109475610c86e10e0e16e284fd09f0b71474e0cc91d19a1a18928e3c2a7225946fe08291c8a32714cc2e385c5193a166c1d682110942464c16d51bb8f1e1df42c7518f82aa0b728c4c02b0036109c210837290df21bc0e487f2a30f1e543b18540a2ef1844328516b8b560f7a8abc43722a3186c2f7510d8b4e44328a6c04f010d44e61a991378a461502890c61505fe1952889c43f096a362c23d510d86a21502883c3531add113e2e4844f0a8d43fe0b9817100aa02c287ac3c107ed43be29085a70a820f7c86ec7370ed143663c7873507c5435e26084e30941434e17380af049d430e87d8e81072243fa36ed06f210e162c8464025804a1b7444450b58c22194a83ec4c70bea0a1c17b8f409dfb1d9437f4d2b84723bf236ec6dd1f1923360e4854890b7026c04b881989a612e2012d07d10323ee44168024906b1d0422b482d89ba0b94414402581aa034c0688025012a025c172817302da335425f84d30222216a40dc5ab11991b6e04a80970db51b7636e88891a5642e440d48298bf618fa412c09b013220d240dc81b0c060b947dc90b5105a2094263847f0c3e1e5439d8095012e05cc0b684d30222116441448358b4e168c41a80b51075094604a801d013200bc0ed8250a1730b8c46750b5812a025c26e8175023e0b327dcc2e51f7142c6301862087a7185c1e950a789aa355a852c3ff24e5427e3ab92e29a571b746958888a13317c417b912aa127148c2a1507d81a6034404d862b0626030a466c09b013216942d488cc9a570b9406a80d301a2009404a8097059a3ee40b6817319aa044408f84bf09a6216e2f8886b10a6216c43185ab1a551b7616282e50db9116621984588b27084c2c9505b8136025c267905aa0e713243c45069822205b2830c3af0b291b7604a802d003a025c36e816ca0b710e425d5041812a02641285027807a01e280fc77d0e01406e1628f8ca02f1e3c3b38540a01b007401781da919f025404c824e919b233c05a88cc897b026c04b843f09f612f2803c8190b4a220a800c09b013216727f4c6031fd13fd637e86f29fd7463c3dc4fe9854a187c7f0c6730f3d3f6e27a851c9faf026c04b8fc9887e12ea7e2c2e506453ee604a809709b205ca7d9c095012e05b27d7c2e3065134ae23f84331a561e227d1cd7f08ad3e5e2f88d009f1b18343144f8584d606e40fc4f77a3e604a27b9c059016126864da89a706a226827b4c43708c611d423b841122a53d4e2d285ad23a13d062d282130f4a4a9416d4f25837e07042f74f21836207e278ec2e71b050ee61fd83310706196c1dc465980ce06a432c4f0d87fe0cc42ac83829bcb03ac0788de49dd304fc0974edb8c0a192a746c1b304453a1e02880829ce747743c94e69a266188272ec5230a8d3936759813f1d3538ee1638628854f01bc23c42a18542171c1534e2d80b60492710c58b076937ce3ae87aa9993012c66445bb8b1616ea6efc09904da038a6eec26f03ed375e1ca84551bae01ea6ecc0fb01fe3a726ebd1570229375608591c88d2b1a5433c4dd180ca48a26e6c05f0a9e076a6e4c05f0071371629a86190bdd370612b81ab045e08626dec0e1019e07e401080849b1710346c54db582fa499c0974db3831e36be13683089a37131c68d85129b5b0bdc8dd4dab89be02bc0bb4da98a42150a6d2c76d0ec1367626c851c9b37135431f4d9589aa118a6c9c43908c536462fb863e9b1b0b143144d8b867a0e2a6c4c7650ef50dde057825286df0dbc01183769b0703d40584d8180b20fb419b83709aff1d043d54d7589c6130428a4d73899e10e42324d718f2a3492681c5a11a0535be39d87630a82172422b4d6d89960d541f04d6b85de0b7a6b4c62d0c7d359e30d847a9ac310dc2334d5f8f1e1df42ca4d57886e11926a8c3670aa135361e08b449a971d346a4d2e50c41351627084b69a7f14b42cc4d3989a20f0425a47598eb2144a69ac61b08e934ce21b8d2f89ba118a252c4e3094933e667c875a9a5b1d043ce861e9a571cf422c4d278b4a1652692c5ff0c3d3486136830e9a3b1e5430f4d1b8eb21d6c39d92e508b2171430f4d19824611a268bc5310a5e00e2689c4390969344621f84b699df130c6774d0d92ae0c6a684d2e52249341608f84649a07024c0488cf49a034bec30f4cfb8e9a33e6972861e99ef102c21680e299eb148c2ca4cef8866129a671c26d25b13386033872124ee480c93d800f03d9337e04983ff0ebd335e00f81d699ab137c8c682e51b69))))) (q (q (q (ReplayFast.packedGroup 6 0x3836035838d00da397c015801b00520dcc7ab856b1c9e39d493492469c13006c78e863e991b4b0c0f64c8980de01ac64a8c8d071e3222703c4371b29381603791c29c0310843d84dff8056006c2fd85f906e937ee015801b07de11841b84d1ba6ae1b9a41cc4c308b1201626d86a28f630ecc433472f99ca32fa2aac06b00de15547038f83071a1cbc7c083951ef200ac00d90a709da1ec2397c3b30aaa01ac0378e0700da3d744028f6c8aab15541c8838d1a3620e403586c70e5d201610288049a370e342aa839107263e2485384ed0056006c7be87b186e20fc4938816c8aab01ac7068d1b03d2382c1c785550f62381268dc3b300d63834947806b1a360e3c70285550f621f8c24788e88f6301ac1c680610056006c27690a72296329c1b88dfd1c1237fc1ea83f124e2024c1fd8de10f6237ea68dc06b1c151556035806d1c02099c70745178cca1e4a1d9c06b0a120ecc2aa85171c15235e38f927722da49ec00692ac8a2f142428b45558a1207a406d80d700de122423e88d908f249b42838d730a2f07a428b84891109145e46b8555071a499c0f480db019210bc71f85fb09b6145a46bc3b300d639fa2aac1330aaa0ecc0358e4f00da397c0f4801b0052076c934856b11ad333629185a10a851ec602387b0900317a42ee84768aab036c064838d076610bc0f488011c7e136c35183490aaa2212400c3b303d2047c400848908fa2362400c06d00d6397c73a820110011556244862507321ca43ce45178c7e0b9416843b3999a43f41c680291e720e441c98f491a3618943ca879d0ec61d7428b85130c6212fc26484c107663d5c42f8d9310ad0ece93381e901b603240368f55085e3d8c1d98d4720723e9431f8787052a49ac42b43b381da01b403080410766426c8558fb124aa0f9412e817d00f2428c66f8676876707447e58fd307ca100c2ac8fd123fa0cc41d985550d8907460d48259008203b409d80790cee19e492286c103a207b47b2c5210a813d8e036907f21b6439c7dd904d07ca100c13390e301261eba7afc26513b53d5e2a78cb69eab3d54101820720fd3d5681c8f4f840a41327a4c1e911093ce666681e91e7207a4037806d2142446c86f8267040a203c037806d2142437c10280ef1f9a036406b86250f361e74393875d072e145c021813b02fa1e1c4ed82950d5e32648854f438c2e494279cc48908fa122c46c811f0fcd235e47987e51a36047c46b4ccd999a3ce279fc4db1aad3ce6036806f1eba3db410287f2999b0e3493383910e5e20e6015801b0bf617e41ba8ccc8e5f036c064842f0e5e01b47ad8f7f0ab2099c20183d501b200a441c8f7b06620ed42bf858b04563d9a41cc06d1eb63dac10280ef1efe099c1ea80d900520f9c1f4863f1d5a0b9c1118f6704624a1c96a80a28e5f0f541f283f107de18fc41c82e70e5d3cd674f8c7982fa3a6a41cc06d1eae3a8c173806d1ec63d7c06c8029044616747aa82310b1620e2397c0610e5e3cfc7b88f4f1f0e3adc077820504b204ec0be809307f600f4918472f80d601842018f3518f23d2479c8f6f1d6204ec0be8205011a00f43974f358ab2099c20180d900c200a40498331076a15fc2c582251e6a3a947b28f43007a039c102813b02fa1cbe03c92b30e5d43f687e848b24693ef67de813b202543f61c681e901b60324037806d00d6054c3f3848921fa3f048449019072205f421780ed21ee0f9488190cd2202100c2ac8205066248141c14ca78056006c6534801901e346c400521380de01b49099084a52f153c90552938bf218fa79dc13b1e753d1e0378f95026e3d1a948c4d124e14a3e035814ea51b17fc324528587821662941c29d04ca36d2335c66b070549f63128793225249e617791b6a4eb0cc41d9527181ae009c8e4526f863e0b22936c61324a149ae172811f0595499e06d80d700d618ac31785070ea9029605080a50229499600b8005076d23362d488cca45f0494035922ea4c713048e6523f8cee1c641be471b8e360282314c60f058618a281ac57b10953cce037806d00d6396c3fed035040e41ea0f4c1e90ffa1834928885690df01bc23b47fd8af6212c23e886683d33e343fe82c3026615ec0f447f98402080c73a41e980da01ac00d80290aea076c0f48e5f20720104437907f2156081c077825d24ca01e20f4c01b005218342ba81db0ae207a43fc8203247d1fe60358e4f040a3cca0f4c06f0ff220240f4926924c6499c86f526980de01ac74b85591d25499e00d802903b601bc077926320ce21bc65f92659ab609fa931c7ff0056006c1c88559222e49441ba524da4c6494492647fd8ffa1f42931c7e30fb6494423e87dea477036c06b806f2476141a91fc06d00d6397c00d80290aea39d40ed82011c9d3cce00d80290aea076c82647fd8aea48fc306806b003600a40ed8f3324c649949338e3d0ffa080473a526784061fca932c06b1f4a393c09d8ff6a4c7494c2bd924ca4a718349284f338036009c92a92531e654956036806b1cbe3ec409d9002a4a749440924f3380da01ac9298e17028a3cca929c06d00d604fc09c8e00a4a301bc927c43708ed49369268485090222da926c8d3091622c2713c06f00d6387c70a8e271c32492e2ac924784022022920c1351c7948fe06d80c900de15ec217860d228211da91dc43f08ed48d67e0813b2031) (ReplayFast.packedGroup 6 0xac00d849f87ca452c6b98370869710bc8538370849301bc124900b008e09243e1806f1f2a03ec0888f4700da3ffc34786770cf2156c94a80ef007e0e3403081150892127c80e834f069602847068ed9200a4c947f9865901261f141f49022893f01bc015801b06e20f541f880a11db10c7e1778c8884931f0c023838d01b6036406b80c900de01b4124817d02f605fc0c08fbf1f5a3e2c7e18fcf093e49c418f830f09de059421783d51925127e124817d00de06047e7817b1f1633a4035872b22b201bc674806b0e560e3406d80c9085e4a4431f42498f86011c1c680db0192328c2178249093e32ac67684df18e933b60888ccf8c7205da655c0db01920e34217814100de01841f483f318ea33a46e380931b0e373c1ff81d098eb01bc035872b0c7d127e06d80c9071a10bc3e1806f00d61cac023806d1aba127c77a868787e618fa24fc06f00da3eb407d80db019210bc1ea803f18e909261c680db0192328c21783d50f86011c0a080ed007e036406b806f00da01841248e2719263eb477a907b1bf606743438315062e49848488ccf093d324e0378de9242608141018d431e163edc649920b045a0b8c2ba8ced195537a60a080ed007e036406b806f00c201e433b86790cfe02cc94a86ef1bf63aec785849f04b60964141829519323c6263acdfb18ea1a1a649c06f19264122124c7c30fe618f431d806f00d61cac1248d439bd201bc7998cbf84064122651c7c3008e387c35d8e2725660504037806d19463eb407d8c6899470504076806f00d61cac65f8ca3084213647044ca380de006c0148ca31a85389e3e18047028203b401f86bb256601e435c929500de389c04f822d192637a47998cbf2091324e00d8c929c4f01bc0368ef50d1e3c2a70fc5090f86011c0a080ed033d1f0e037806b008e39ec3e18e929c1b02440d6865c9c0301146fdc0e901411f0e1c68dfb089200ac00d806f00d61154745837108fa387c09c84df1c0201ac0378df1022238e40bb80e90f8538061c6802b00360fc41b84dfb80d601bc70f81390222053c3ef88d989ba355a469c8d30912236211bc02b0036135411b47c380d601bc70f817d01f601b472d80d901ae01840cf86bb24c2127c63182950f863a12124c01b005209240eb40a5808a03a40524df7853a1e1a6f7c61708f537ae3cd862499cb1c4418c4c9785ce4a4a479c1a903d5202610991228fdb19c431247b180de1a4e2f485dd08f515562f685e108f5011e02383b389c20a9a0e8c0ef040a09643af8dd10cee000c03c4047871a15543d8804703a20e441c983b311e6146c88a43b3808e074434983930722036406b806d0766408487b8fcb21363214076813b02fa1e1c102825913b60a5488487c3863e0c22397c1ad18790ece2aa804703a20e4c349806d00520ecc7dd8fb11eae08147d282e702d23afc11c87ec8767155402381d107260ecc03680290f8641fc8078f5701da04ec0be872f20991f0e2aa804703a20e4c1d9806d005203bc3e1900324aa3d5c0be90390082081c67280788f87011c0e8820504b238041c9838d0056006c1b9856b0a9e20243e1837b0ab240a43d7906c8d270e341c883930d261c966ff8dbe8d2702fc31f423b84be4a1a0e8c04700de1a4c7e69025027603b403690a1076607448878043047601e41028c86847701bc7e6902502fa04ec0768ce483a301bc3498fcd0aaa011c812813b01da01b4850802906923d5c1cb90670e4a010410181a9197e1d8c33c86c121be074411d81cc8d2701ac3498153243e484c3e34693808e0e543d88555192e146c1c6802b003610843498deb1bde46241b8856b0aea0b2430d8f689bdf036406b806f00da40747e390970f0e0a7414a8309220937ae05f806f00da37ac80e8fc7212e36e43c3829d0c7e0c7c8824deb817e37fc8c54693817e01bc03680291b0e321c83d8fb72016438431f8f57231204fc076817d04ce41242ba82030d26276c14a926f21a137a61028f329bcf08448914c97871a01bc88c8395222237ec28e4c899ce6497a479c02b0036118411bc4d706e1011e3d882a700de01b403580471cf6395473f81531e8a13d47c687e90fce17fc92f84830f261f7c8948f430c9215643f240478f62155415383b31c0238341c6851b1c0a01bc0358047046e32247048df1071e37ba11bc06f00da01ac015801b005237fc1b98e091be237a47ab856b1bd637dc9258de6808f38341c6806f00da01ac030802b003600a404680471cb6385c718838f027a05f40748e591ca639841b98f5704ba100c2ba8e431b6a08e414a8c9724ad011e706838d00de01ac015801b005208dc1b9853f11e638e40748f571c9639c40d48047040208e412c81cf04fe1b0437448f3871a006c015837306e200a47ab856b0aea389c71f88f3091e047c3f24e3f811a01ac030837b0ab2390473b8e5102fa03a412c82011bcb08e48fb423780de01ac6f282371d1638de2ac8e90846f01bc035838f046e39c26f2c06f00d637947378e0f871e39c26f2c09d011a01bc035806104b2379411b8e8b1c3a38dc748813d02fa100c6e888d7002a0e0a11bc06b013a37940378029071e012470f8e39027a05f411b822d04721e0c7254e0d8a363814037806d00d601847498c951c46397c71e817d1c1237d404680e91c1a3a3c1968e7524d23a5c12c84030cd5)) (q (ReplayFast.packedGroup 6 0x2bb42d68ae4a23b120c892511b8c2e0e1423850efa1de2a4a88cd24913e5445e56c85ad15a544561a290e0a2231d9c89b4e618c021882655c5f125f90f861aa85a30bea1eac3c48e610e6e1d941f082351955443e3c7877d2201440e2b8857b179143f62d090fc868b00dc0118344a20314942d6858e97ff16942d189e294b71e243b287ca945f296c2d485a7145d296e52d85ab17fd43f62d285a314590d161a283370b7943de2a8857706e143d62d185a116b943be2d68a8ca1cb168c2d08bf6a1c71f2c8998d249ae335bc6b850e1880e0f3286dc5a70f8d357e2d18d5e9aff35fc22e4f819f022baa868c33d081a0f32854c981130e260c2d68edaa14716843bf424988660922848c5230b4241b68b28542a0d7148c2d091baa053185c2f7502589b60f942038463087610e46b250218c564082811c09b087a118c2328337023600e24a1c489091a250a67cc4151ac9145667c8514a043184c2f74d19806a35921b4c4db06d2346280ec2e31b21402e2f885f315bd40161758f449183011c46048bf808e22fa7ffc047113d3fce1788f44917b011c45e4fd38be222127e8c033006a08ac0708d649f0f037406f8f869f9f09b40c7830e9f9b03dc0424fcb82aa05ca67ac5a119e93f1e30382f10c953f0e2e1861e9f6f17e48a24fad8c2e15a2124c5250c0209227cac48317793e2e3a087689f1318442b44f87845600dc6b24f439e861ee27c1c47f09062f0a7c0c2f114f53dfe3ca86208ef717fc6a4877a9efb1e543124f7ba3ce35927bcc60d08e1357e2928d5e9a972a1c5428a8915222a4c21990d70bfe352a7b8c60b0ca13dbe1748c889edb110c6b34f6b9ade1e527b4c443021d3d9e2718c889ec7008c0ed4f5d8ba218fa7abc38519d13d5623f845c9e9300a406c822a9ce739cc30f4f47836615427a2cd0d22493d0e972925e9e7317c42fa8ac09e671dfc795c79524bd36d60328db49097011c4254ef588fa11fc5e64ebb8bfe44d274ac60d0bdd22c602388b09d2306e4135822a9cef4ac43254e618b42148c6af4e5d8bfe3402729d2fb0c4939462ff860314fd36861648da09c8311f423f8aa29c7f11fc24089289c73185c79243b587fe0ed271bc48d23a536b63038dac9c4f10fc69a4e1f86a243ba4c7c0ed131d1e9e0c587a6847b095c11e4cab8b4232aa706c0671c1937ee2d091389a87134487a4d158bf6455a252c4c10949323e0a08c8e84b703c412d47a984c61ea23d1c03d0f45343e2f8912a837706ec6a148d38322234a685c5a11cb933fe17891aa8f3303cc3cc40a381ce028a67ec08f0c5a18bc0498d0f22fa342c0488cff25ee33f468a85e30bb637ea704c55910f112be0c884ae904b16ac4124dff809a476a4b4c26b12d1001e2ac80069bf715642b488789be706c40fb4de983921fd26f1c4391b29373e17f91ea9b8f07242d48da89b0f07242d4820b1b521b3e3b186ce9abb00cc00f81da9a870aac0fd4ced836207ea632c141007e3192330c22f0cc1001e932800699d3184c66ec43f09f611c265fc4fb1a2132ae1aa8e5c994f3cdc73f499f86aa0d4c4cf4695807a1a52257c10d095d328e0d4826503d5324e2668c85887212da631c53700711f062ff87c0933306e44cc469581ce1a5403c48f9821a12cc8e447fd8ffa081465f48e9861e23e418448d3881e12c428347e589b2450a3f1c6c10d890ea602983a901051f2e2d385408f8f180429091870c41145e29082498a2e1882064c7e308fe07a43f340618ab247ea023c06d00c2092402380c907263ec40358fbb040a04440a78f9902821f1a064c06b0d9604441c68e23071e38740648de31c321f94153806b1c4631b4365811122b2053c70992970286385411c82e70f951f7626f81768f8b130c2198456817f1e542618433017d1f068da86488e7305f429447259be61462347c2af055217ba32cc17d194516f60eb85508ab7137c1fb4529833e05f407d8cdc86f70a546d94237a2de0e0a064cdff046d02fe39d845680c30324023837b026e09241c8803f072603ec088806b00c2053c3e083b3017e429c27a84ed0fbe1fa43f085f50866130c22b87390e92128425183fb0662060c95686a10d52197439183830c0a14a41458664817f0e34124839307221c9405f8047022244542ad82370492011c01f839300da42a4795911d21ca0234198868f0cee196494b906a819303241bd8047026e044403581e90fb90326023837b026e09241c8839301f601b40648c852136445c34782590806156433b80b30e261f146318c890b790326124837b07260e3406d80c9085e011c09b811107de355c036806b194e3d540a787c68fcb0e3406d80d700de00ac00d84790fca0dc46b9926d0a0d1f760a787e686f7011c1bd87dd04911f9679f81e911a611f424188e88fbb04e4088838d00de01ac0a784791c0a1f9427687dd1bfe08dc93890688fcb1f8c0f484890fcd1f761c7811100da01ac6b08e590fbe120c3f385711c6e1f921bdc04701f60924088838d00d6324c71e814f02fa32ac1bd83fb0fca4ab474a8f430d42156c3ef92951d1e0d3c02587dd1bf60fa46fa4cab992601ac0238111029e1f0471e817d00da01ac72f80fb1cea0964651c0f11ba1324e0359241008d08de06d80c900360fc42178f1d046e18fa63ac17d01f64ab23e2c18b25591f0e24b81588ab7) (q (ReplayFast.packedGroup 6 0x4929f5c2f715e54fa684c8af296f32de42718b8296372cbc58d8b29161a4d8459b53e78dea1ee29f2d1c902d94f8e26984b4a7c311041a353df89c2389a9eec28727b7079c8c053d98c3611da5b1cb6316f22dc49b08b52a7af0bbc76d53d595122a045438a83150a138c9b053d389b218fa9e8c0a702e54f3e22384b6a63b188492f931ca51b0bdc5354f439e864a327cacf9518254f361788c66a79718b426c9172a7930b9c943c0a7049d2fd65fa9286a78f4e6c24789e09227467c48953c59542123c9bc53c3954a123c8cf892a920f4f0c2418487120d4f0e50c848f12154f065b3848316994efe1a99248a77b148c88653b195964ec455853bb956a1314567481d808e20729dcc211075a16529dbc0cd01960c422c7c5230b1d4ed626184cb1625339613b8ce4a76715cc55753b1898a34029d7c2f106314eb61a487c6a74b0d549d253ab89ea45da9c2c4d91b213c7e78f906284874e1412153a9a452192a9d3d3a7098613145f353a79822132c5f953a586a62e8a9d1c3511199108e1aa83531731104e211841301c519d62708674a5df17c4799519986b64662631c4c525dd14d629a8c62a743180c8ed53998be64e629cfc927273b467c55f51db8a4616848ed539b93ca467c4814e738bfe39ca6f5cdeb0a854e662d48e5c9363131c4d850938b42424a9cbc6e30e1529962d485a114c94e562468624a7273e2c3e24deb8ece37aa281c5030ca132966528624a127187c652d133212530d66528760983730d460d5391815a1f729c7c4c70982304a888c077222223323adc7650eb54e3613b823e87c30ebc1f0538b898e49ba9c4c5ad14214e1e2918590a70b1b943b55383898e13046065381898e130455b537f839223ea9bec47d06a61f129bdc1e70ab94de68cf8926a6ef0ebc1ef537586a62a52888c7690e520e6287ec47d222128be87e8a2ea12317cc84852ffa5fe11d29b9c17102e60154092537189162ec29b7c0df085d4db62428a9aa6d70ba48ca5369888240829b3c5f11cb944e60cc91390c654d9620783cea6c711042f7520ba4161dea39ac47d0e694d861a7847d23421f129afc4e11ee14d762698d90a6b70d3c7d1535984f209cc2d7535784ee48b29a7c4df1b214d3626484c7154d4d2e3bf87b70c914d263bf87b70c9d4d1e20783cca68b1324799534382aa05c25fccbf91cb94ce6270847897d7294c799475997d64ce239ac433069e1cd43e283af0e764c0c3ac534188660ebc99fc47d0e6b0d3c22b83df0e6a1cfa58cc4e122ed27fe58c85ab0b4627fa58ccb190b4a27e299ecd2d0f894bce1a787c497cb461430f4a3d97ca16ac2d18a3c97cb2f942d28a2697ff2ffc97989eea25f10cc897533b804200dc1b85339a67213242608bdca6732f7c2628c0aa5d317147d14bf9a5d2168c2d28a2894a7294c2d185a51455294e5fc85ab14a54cde2718a0aa6634cc44a7533588fe120c2438940a667180c3008b24a66312042428bc4a65b306c2448bb2a6572cdc23e8b0c9867131c2618c32a6334c645b4531d8c022b9a98dc277063139067208aa315ae11f45604e41a63639042448a96a6372a6c2418ab8a63312245a553159642120c5834b75898e254e2618b74929f254c4a2847d129d445e56a8ad915ae445c3e0530d808e1f6a985c4c1182137de7e090891cfe433480c8df721e14c262ff86030c022d0a2dec037004614bc2de530789122462981caeb09c62b2a980c48f15354bee1e792f9881e3dc23d8c0d70a0e1ec2979c5ab15614bc626484c1155133e667c83f68fe313145154115822a1fc40cf52ef8f4a1d2489752ed86ce302619b83cc94cf299c2d185a51465299e53385ab1811251e2468489233e251a392c48b0e49301e60385a30b4a28c2603ca650b56301a969c4dd25a54ba652485ab17e148ae915864aa417497c79987932252125490552e1836a075a253c155094d4b7e19b83d0a5bb18047cb52db8b4e1eaa96cc5ff0b4e32aa96ac1111aad4b4e08f846aa5a316a43e34bed899213045f652cba59613142608bfaa59730cc2648bf2a5932cbc5bc82f118814b1e30c85370bdd4b1655584c51589052603b8148a58317c472952bfa57e2d6c2628b74a57f13042648b58a57b2fdc2628c2ca56f169452252b5a266187a957c4cf0872118c6b98337255301741b952a78bfe180460251b58b4246d2288c2f1254e1444285831b245246aa953c2f1224a3fcc3c9850d225246aa950cc470992300a94dc4cf08724a6602f805b08d14a5e1788c88a5230bc48a4528f84ee4522607cc0f098a2f8a903c5ad2202481c76d5287982613145f44f478b4616845f042259e8e0892938c407079d49be51a84c1146d49b630092fca4d7461469252698692499e2d08e69226d49962d4877ea2230d4c888524b86a637ec41ac8350ed149268b29136a48f130c2658aa8a48307dc2b44f478a623d1a91ac47d06a6115a5fac4c309962fd290fc7650e19484e02f83748ef71dec880520b8b5a1814324520588663e8a8fdc3551add476e0e49134a223444439f8456a3a7071489a51c38986131c5624beb8986132c2638bea986b130c2638c34a37711fc59951b58b4a283a8c4c4cb07c1183e30782c1056d461e2908601226945be2d085a513d5455e23f8ad2a28707244bc472583321c9289cc71106393e8e2fa8fa2a257) (ReplayFast.packedGroup 6 0x497c6448d0f0f3e1c4418d8495003216b42c08e5d0a1a2b4a2c0c5a52231125692f879f0e220c6c6878c890be2160472e84950a1a30ba2c0d25f0f3e1c443c991291a1e16044f788bba63642a2395cdff018618fc0b493f91c824fca05fc4df1bfe2f6c45d80bf0e560ba41f480c30c7e05a49fc93f29edb0bac5a34b93815a015c0158d82942b2f6c50a4afb8eb24f523d8d337141902b610d85510b7a15ac5c98afb0bf2086c2a885e3015a14c42de80950c7e05940b485eb0bd2043c3d84afb843615ac2de85510bba17a457d4c5b8326141c070830e972717742f484df15f703d4a0a86f908e1285645d8a6725822bb249dc21b0a5a24ec2a849f585de0c6a49dd3250b351ea64f8931b13091cae5ed93ff0f3e1c4418c898704ee27ca2dec02b043616f22c9c4d324be50143ca84e10dfa4f8c25b83ad02aa164c96794028b27497c3ca8779213227fc57d859313e9091e1e48d3e817f2e4c50a8b95171e169496e402b843615ac6ff85f9045a0b9c057802b017e4f4c31685e30c5e15441e882470e5a030c37386ed0f2e0c2c00582570df2162c14a86df0e5606b43d4928b043102fe05f852d0a6200ac05580af012a24ec27c8c5a927702fc2a6893a8f6345a43d88038927700ac05f852d0a6217742f482e70ad6092c11580dd01c2141c1c5847089f3134c27c40bf9c8202fa1e1c4e1063d02fe10d8551048e166c0e9802b0156029c057856b012a17e449d83c30df202fa27cc44702ba408c9a384ba8787134c317843f0bde408c30d84f910964f8205fc0ab014e02bc1738759012a02fc9ea83c30886316a1e1c095243a22fc01c83c3282a3db290ed21d063e138431f85db08e1487631a85ef0c360c2c16493f2817f1d6404e80be927700ac05380af0ad61be449d502389a64f8c25b83cd02ba45a262dc84b007124ee2f085ed282a11c2015c2e7043637fc2fc852f0aa2091c01593d30dce1bb424e8257012200d46ff82d102661b5c90487970e5a030c1ff858b24421b2c49d80ff0cb100ae05380af022600aa1e1c30b05924caa015c5f9043615ac2978551048e166c811921d0056029c04a8c5b0c5e11142f783470786186c9f0c30b19da09c407184fd271f056c25b4c5b815e1104938834698832a946208ab5185631449a08c5aa43b029c057921d02264f82811c52f043615ac2fc85ed0bc2408c6c58476a60743bc3e0521d89a649c2811c2e70bce4f4c2f680a7015e044c1a34d01a2562ba261fd30309c630c62d68ac88fb73dd47f28e7f219a422480c93f3186102fe55a93f5017e1f6a3ffc0471fa61ffa5c8cb03160e11fc5864b798c32505c2f748b785de50422e0cbdb117622dc2e085c516f230ac2198c4096f3189468087950b4a1cec61487c5187d2bf607d817d1ba12bd656187c5159d1c962648724917b2bd417788bd15fa2e0c83e8b9095eb3904a0284e10c8e50645bc8af49fa7408c723921d2061306e21c93e2917b0bbc5b848b7917622dc62d9429185522de2f88625116e1e5245dd38f183522de39d84570efe169461448b1819a032c187489f916223047e98047113e22ec45b88bd098e3d4e1778f52a85316947d154278bc211daa12c21315d150067a1831f21dd445e2f886250f2a445ca00877e849317c41245423943a11fc50c5389a7121f02a02c31f280950869848d00a82f0a3ca0b421b8436320a8d9cf6d23663452a0fd11913dd320e02c8c82a83b0bbc687541b9446295423e8a3ea7130c7c9c48a12a83310fc9f153ef94aa138c5255023a0464fba10dc54f0435505e1488038a82b102c2175413808e1ffa4a0c40b08f124fe4a0893f091a2ea24a0c48708fe25020e8c06703a1501e2648512a1b3171422b47db98b64364615421b815e1f6c10d8d81066e137497683d1081e10e425b816108c9086e1738dff0bf2501c10d93d3281f0b4424e4f498332132428c421b8fb60b9c1258f49281e0d7c02c80950bf2504c10d932ca8270b9c26e80a7015e18fc21780c301be102c474541185ee2bf2a07c7db00b202bc17385f906e200dc125940f04564f4c13680c2a81f01640578371006e029c173940e9bef0b446fb53718b0e11e2998d08920ae080c73f494fa662253c9b88c18a81f092c322822aa80f0b9c12587db00b202bca0380e1045600dc8cf8370a81b43bc7a18a90a8170bbc32692b105bd501e8cf9406a813168c5ad54078fb6016405780a705ce17e41b88037045609b406193d3085d50163e08c8905ee500e57d85ad15f143be8778a8ea1b3168c2fa90d8a803131c2648be8a7ff189457653418b464d023edc2e70bf218b42968d3f0b364f4c10f87daa047081c1008e548fb7360402c88ed1182408c02388bf116e227c3ed93fd85de38da811d19f1b0123b626e902291b7236c47b847f11d94fa630d8443052217ba996c4dd087a00e408d846496c71d645b18b8297b72f6c9f4932ca7f734d423c844107154fe60a782d09893193c76d8c3b09c631229fbc61b05754fd655a8ac3069e2a9205fc625159e02fc561532b85de43c273bc2ef1cee0b7a98cd32b16512d4e98c8b5316e211f45c15319a632120c23f8b4e97b72f6c615847d18a14fa6241847f178d2de61778c6696c72de45b14af5a7d234943ca873b0f8a426457a53f3a1e2433418b9018a7e30bbc16d53efa0ee487473653ed80ba)))) (q (q (ReplayFast.packedGroup 6 0x30c34786d88e6b0abc2b582450e6a2fcc8b48a6722a2445a8b4cbf3055e091439a9169055e15ac5f982450e6a4544a064bf3855e091439a86250f2a1de42b583ad068a349c9a38bf315eb0bbc63387db283d09161228d3e949b29043e28a4c942b0d2457a4245942a0064122852d0b360f942a8932300b605b287bc4c70a31091687b8a15078214b42cd83e50aa2335c12280dd239143de31687832525285650a83451a7d285690e852d142a43da910c6fd259e29aa50aca150366166a87bc52d21ee008450a521d81c214b42cd8e8d21ee00841114d2795ce2bac4f985250426349a8ebc2eb14fd45a618f915189c25062874d417215943160ae93cea15b10fc8a84c3b8c7e4c7c0b945878b0e12e2608c34507992fce5f9843f27c643446b34bf3887e164a39ac7590e692fae1e08d3e96ef084c16d4a3d8be22f6c51e8bea95f7079c5bb4a158b3610bc06682228e6b285439a8afa8f07137415784d909be134c25f8c410f051cd61778734965f4314788823920a1271e5dd8c3b138e30445f98b2f069e079c8474bf984ee083a3c1ca1515f60bbc5fc42af803217e417282af09b24f4c0b9817724b60c92157c2e5003217e415784dd0c7e42a426e87828cc7483433182310dcd294e34786ec8f0717e4172863f0bc63e643c18550855f0b9400c85f914a60abc31f8783215348e41925023836608a23c1c2e502e605dc7ea8782988334fc3f78371880e34fa157c4df09a618d452982e5003217e41b881d31f5e093c192826d045614b462082cd055e0aa42f78d3f080e37da620c2e5049e0c941368faf09be0afc1898c2f81964dba1b8ce4106e1191606686449637063c8e4437189be134c25f8a5305ca3ce466b90231c5a0474991821b0ad60dc419182e916350dc679c84df09a612fc15f8371185e31021b8cf3909be12fc1b8502394a6335c26982e5003205b48e4818f0649335e0198cd694a70b9400c85f914a618fc2f185511f3338140b98177012e3f54082925b00ba030c7a5c33700713cee19b8e23880e0f2a705c3cb081e11e262bc4e119112fe67208f391637382c39acf3916363ce45fc873494a739045294a3d88fe28f47994a538032294c172825309a6137c62b8f39097e34fc705ca671ca63102529c01905ca094c26984df18ae12fc69f8e0b15ae294c79c8e5c9c173ce47058735980e2b045598acd0e6a2a8a705cbf905d20c925fccc8909c62fe26c0c021006e43da1b8cb1b097e134c26f83711e722ffc72e4b1b9c1a2b5a1b8cf3916360dc45664b1b9b02138c17b8b1a9b030bdc5974c57a4e20d14296821b21ee0f2c0108bc581c2088a0d0c1a11e963cec7054a4b84061aba3f7c345079506860d08e2302823e620d0c135026e38f2025cc1917f60d3c5e2401980320b946ff85f90342137431f862d0bc618bc0258d5124e2030c36c862d09ba0b94376868f21323f540b887ef023e32ba1b8cc071496138c8e685c70c0a3d0462b41a180320b9402581a109b2137c81180591b020dc401b8c831a7e4262811d0230aa142661258325205709b4115502381ea50548b04c2f94ce5082525ca31149628fc9f78c2e9c1b294c72e4c8f8406323a68dd42513e106862b582e50bf218fc2f181a10aa11a3e31692011a3506862ed85e523ae11da025c01905ca37fc2fc93250d1e13649e9854f0dae1274373856b00960584356817b03421bb462cccaf0649068636b850900ae0c5409982bf034233b435c86df092a4824944825f035a1e5c116872d0b160862347c54f264a00641728dff0bf21a3c0b581610c7e31643734c5b8f4211da62cc62f0bb6179435682d725fe11d40c9869a8d1f00641728dff0bf2316c025863509be31647d783250a9a053c34782cc8d8f1cec9fa8af480974c9402b82e5062a17e431f862d0c5e1c7424e86e70d8e012c81181d7045a02bc93886ed01861cb412b921b065e1b7c0b8929d24420a0407c8e0d0dd1408e17281711fab00dc019862f2392488406f8f959af6030a62dc019228231640538c5a9d3317a42cd4df786860f2a62dd415022611e262cc0571b0530fe2f8941d187e4b1456a8aab0b46397210dc52d0b35006610d8d330031312626e8d9297234c542448b9096c72d8c3ac92c905e22cdc2718b1a985f4d845114b93903a504c98d8ffe949339fc8668205211100ae5fa8f950efe1e5431085c5254e180489e8c588033086c01580190ad6125401180570df220042a8493b980e4e9c54886330e22227e17787a88e57138428e45bd949216b452344958842360a056d23b054d0066720893b003216f401585f9015a1cac1f484948fb7497c3c9879f22521c4445d4495887e1252395c05703ae37fc05880cf11620f3421f81b109a612ec9888df6815b086c2b580190bf215442f480ad0929160644f881c892b134c31784bb02ca18fa05fc411071502b66c5880080332e4c26f80ad00ae24ec015856b0bf2075c05f801916a6352c1d6849505d22a448778d0e892b06c46ff80c30c7e05940b493f90fb5006605f84df07d21cac720805703ae06c401993251bfe16048e482e900322b04619830b052a316c17484948b030c2c14a8c5b05d2063c00c8ac11866125624a93ef158217d42c08c4913b330fc56b45818f6e1efc3bf87110b4a4c6c4ec44959a0243a481590ad1d321e1c7ea40198be2) (q (ReplayFast.packedGroup 6 0x1f6e9e98f990bca36523d4c8bd0f5217c45468a8724164f121e1c36b0f0609141e145bf89da34421e1c36b02b61e0c1578c4107a20f0a239d247156e131455343d185de315c28e43c38be24f0445e87a91e66130c2628b5686d70dac0ad87831c820d9c351436b82b60dac5ed8aed128e2b621b5c15b0f060dac1e18d931c810f0e1e1836b02b61e0c72084391ae60f4425d81630bf218bc31f43d186be10e49a38473096d0f0e1b582af02b61e0c2fc852d07a2112482d84391ae60d7c1b6811f05a2021c2df8163097612dc1d68d8b09c21f6c45f8a9107860c2c17790ed1cf240440a3839312891f6e1a48c8905de497c3ca8a4d278d16fe1b583d10f0634fc1af8439003205cc239c8d308e50f46720815a86d70abc0ad878306d60f4435185be87a314b43f7855086d70abc0ad836b18820f442df86370f061f6c1af87830fe20e2c61793708fe345544a047db82c6355a1b5c2af02b61e0c00c87db0b7e216c0b9836d06be025c92f879f0e220dac99680332392037c0c8915308f116fe5a98759147a16fa0adc56b02b51c2679b8e352466380a0adc15b0842056c38487f114ce44545768b450be24eec729485b980e216a3f8c2af02b61c2488a87f1180e2d1442dca9105de2b345728ab315d20ebc90347f1855e056c384911510b6227c5a28d250f3e1c443c991290fe217c43d48e5d150e1314541489f8bfe17c49c484e11836227c45ec5f11422282c5098a070b46482a42dc70902b6216c88a8b448cc71bb433186c29177491c542489f85de319c5ff91192761216e157870910b63ce449d485b8e12056c88a8b450bfe17c45ff8e5d2762491c607920b156d1ffe08f8d728fb73cec69f47b18b56132c947470982b610840ad87830b2709146204271845e0c62122c4ed0a39056e2b582af048a23040ad878300321c2413887b107ee026c1a28407084a33e421c846906d2046c2c947b195da299c2f88ab51ca6132456c47098a5a256c138c24502b60d241b38aed04e22ad456c85f10b561324729427194d225bc51286250f361c9c1cc8077122509162b5815b0f060abc00c824504e20d9c1fb809b068a101c2128cf9087211a41b4811b023e021416885930b7b00a403681d70ffd164e2fc80390a6215441e1902327c109c612282af04e22a44177889f0e1244a45728ae922563b6a1e8c34507a109c612287b104e20bbc3ed42718f0609c40ad82af048a16f421c84690246046c82d862f1a4a1e7c388836b10b60d1486893470072164c29891b290b7306c270940c8f631e0c138815b055e09142de843908d2048c08d905b1a4a1e7c388836b0bf24e242708c1b068a00e429883c315ea164a2dec5bd117617c495f88bc8b7b16f43d8938884e309140ad82af003209c44f88a9110b616fa4ecc5c70c99216e2a5854f20b60db41af85f9178916fe60392cb05de227c38587090efe44a42df864b13b21932138c15b06920914157827110b6306c270940090b7216c2de88bb9a4a1e7c388879322521fc617788ba8b7b17c49c482ef18ce16f427187f11c19216e692879b0e4e17c495f885b117b39743d4c5ab0b4a2d82138c2af048a34940ad834900320eb497680e1044e153c3d48271222d1ea63cd87270f2a293442d424582b614b45c9852d02b61e0c53088bd02b60abc69f88bf15220db41af83490a5a17e41d6809b1e76091456b82ef15661ea4264870b0e6645aa5e2c8bf05de467c1e18b2f85a20c2c59742458c5a25b48748244917b14b40ad88bd172735442cd9323086e0da245ec52d02b61e0c45e8a618aa2364c3f7cd3f04361fbc0d98bc492b715440ad878312b522f6157878302b622f45308d250f3e1c44177931b12fa25dc2f885ab268929861a482af0f06056c45e8d250f2a29341d68d3e949b2a243998a83099245aa45ec8bd1b26310250ac12302ed256e2cd9323024611aa45ecd250f361c9c1a4885b05de27a42248e372735216e502895b073201dc8cf8904848b298450093dd0de61bf489182110b35056e0ad8aed02b60914157856b13e23ce45608a9115ae131c5728f5315d11cd62638ac08d270bbc98d4581a15e34ac81e43bba1d643e432390fa86d73ffc1778b9286bb026c7a5415b848a0abc3c180190bf215ac31285810f2a1e6c39d87270e6a056c1dd862f0d260fdc1a4835d06d6152c8ec863f154a0e647eb8fc90786058c1648f37029a24aa349c2450ad618943ca815b0ef20eb469345c1898e26f21e1c62f21d109c613890b31e1e08d482643bb8f0600641dd83f70692170452643bb8f0600641a28a1519f1056e5f983c3117a506445e8bf30e6a0abc122856b0f06362c1dd921d084a056a138c271045e08e478142719dd608c4821415b8c4a1e5437e85810d26216c21f8d111ace05540ad830b19da038c13882111ad51a4e3498550a43b0f9439a48bd97e61cd4157856b048a1e0c00c921d07ee0d2420a923b117a1f6a91dc6250f2644a43ca873b271248ec52385bd27ad48ee3e284e3146d488617782dc917b4fec45e521d848a0d142038d64a2d3472408287dca22f0bbca0f8c6697e71cd4157856b048a1e0c00c8bf3222e50642709302a22f0abc122856b260613842b58d8b00320abc3c1873517e618943ca843f1a2205546b3922097e718943ca873b1a960eb41fb8349150a1f14543468f8dda) (ReplayFast.packedGroup 6 0x10dc69a4c35898610cc29183550f960ebc61a4fbb9bf6120c95a4fa5a14e13547cdc05d08c53e0e17b828705b53db6299859a9ea708e4075917a9e9b0fa402a8d82971f18ec31c817095f32e3c17b8af8800f100c0034f4b8c12079c6074f3da2460bac8d64eeb94ee07244ee4e1b80823baa70cce1b028e04ec7e04e159c2a051c09d8fba9c2b3cf470c47d99c2a051c3ec4f3d827a39d270ace4f027a385279dc205128d3cde01883729e670b940b94f119e4a088a787c40f23d9356e792899284fb356c13e4f038ac617ba775c20700f11d1e33e874709213b1601e807a9d2f101c6044e79875a12d2706c01f1c19394e14382dc83bb017c01c835f03b93896048808f1d89383601a83729c070b9c9c24dd7837209ac0fb40178022005c61e4d95880a144a668c3c119a1364e26684ef096d36062678cbe83bb017c0ee4d7f8c0216b43244a558c5e4d72486c6130ca213ec485c40f07951d4e3a9890d08fe242a488ca3f14aa12044884753891a121c51b44eb89d6056491e87529ae718b46c84d4b880e1662480c42512011eee3b987ba9a570f2425a4d27888611da5e2c5230ece1df45e285429a1b0b8c1924d0580be0d72680c4fb283133763038feb23553216031935098af159c8a9498f880247fa47bc0f700d6064c0ef48db813209ac07148a787f60cc41be41c1844e088c0e085989143143c0c0898e913300fc6eb4895831604c2448c4cf19091f6609d8fa48faf03bc03e42a78b4e3e5a0a0ce2502823d3409d8f3c828304dc0a08f9a83d3183443381e9110a123423f8c570fae184c15347d79142467c3ec42a790ce07a4442848d08fe186c15384e111224a5c44a919f0fad224646d919f0fd10ece67f922913e907a662b83b3112207a406c80d70c36184c44c88f706220bc416490f09123183445343b387662242454c287231d226e264877e9123315c30d8613113622446d688a89137186c3098cdd05d60bbc44d4cdd9ce6222a649c3ad0b31322e109859498eb0a1c1514c7182aa4b3a634c4dd2315318626d846298bb12248c191b898af036c30980d7054e141c17285d11c0a4892620c61300de337261fce550ab239ea60bcda50abd303e14382eb05452fce2d087630ef236a45e2cb63038a2e56108824a972704d463a455b815e156a2c7c5a10b1d2e4626e8d0496c716849c34b618c564a4a57ac5a1226d16fe26685be94d3134c8624a67827231a228bc5f30a2d29860339282949b024c8524a3d80ca49724e3c17b234925be0478c5c91af019446b495b8ab2318403049478d9219f403c800503d925162f99264928317d46bf493b898a1e22489c4d51fb523060278082917b1a3421687f0913f343431047f186060c0407147a989da3e0c5d78489182d1e0e27191aa8d8f014c04345bd80b201740b644f18b3625a42b443f7812a026c1fb43dd88ee02fc23a40f381e602c21e2d2f12589012e269804a8787130c90242af85ca322a025d3e3097631c40c880e280572e4498c4019909600ac00c82e70786094c0e9804b0db60754083c4dd087a118a025c56b00560b9c157801900960b44083825303aa021c24e8fb68777137c9494107809600ac1738019020e0dc6129824782ee05cc0828e2c820f012c01582e7003213643ed81d30f52134c26c87db0b7a00d47168c2f27c9012e00c802b00961f6c27881d309be0b9c2fc8246809717e400c802b05ce012c1e28253049e06cc7c28107045a0dc411580cd052e04cc7208d0107b90dc602585f900560d0e1738d688097006401582e704a6093c0d98f85020e0abc26984d90f5216f469f83710686362c79d8c2f1a42141c5768d6705922d8c1dd89c721e6138c02546959eda2e52083c10709be00ac17380190bf21fc40e98695048f091c1274695805613c626f82e70c5a4a4a1e2d3d3191605cc61d862d0c5e045c58d80df079e030a083c02b00320b9c1e2825303a617e41278107048f08ac06e8c3a820f00ac00c82e7055e0f14129824f013208440e981d50bf218b49e98d3f1096041c72084f0820f091c21f803902ba045c083810e89e30eb46a586250f2a1b1c37e817302aa35aa1eed0e71d2e42ac79682050d290f163c184d900560b9c00c87f103a60f1469f87a8878b134c26c84f10056074c17380191b161ea415784bf09a613649ea8f39003214b42cd85bd04220cdc22083c5185e141c92f8d211ace1e541dd86fd1c82448c1778e5d14de0f74788485b8a6236023f8c02b00321f6e17382528f07136472082af097e134c26c84f10f064f5416484d909a6186c22087db187e0c7a3edc4d909a634fc6c5840708f630bc28344f197b613c23d4c24f0c8a08aa3c1c2af097e134c26c801900560b9c12993d505921534173825303a6075431a85f9063e13849f491f108f116f62698e231a7d164e30d936289e31b1c7be43c380560b9c00c854f04a50dae55c87c51589088608f851d02da12bc232402b8ad600aa0adc2131ad500ae1b5842100562bb41b58783048a0abc0158c4110b500ae1b5842102b608849e1822106d6056c3c18593222a2d14533872b0be200aa110c36b08420dac3c182af003217e41e187db0f52416c21c8d731b261ffc02e8163229a0d7c1688c93097613c49a3852d0b7a4cb467b82210b351ea6157878302b60dac1e18c4107a21ea23f7c213047d))) (q (ReplayFast.packedGroup 6 0x3aba176c0dd05da159c0fc407f9d3600540bc80dd1bc2393474f80ed1d663ba48b6867d00fe01e41c980411d5e47bc750531585ae3a9249ec93d22bf06440b6493d81ba07dc1768478802b3a6c8af893d1bc20054921c13b1d3d457e06580dd03ee00848af8133248639346f0515f81ba07dc01080cb22be005249ec93d1d3e159c75b8eaf046e4c4609e8eb2846f100c14a8e9f075608dc755931112bb03c4753493d819603740fc802122bd0e062018eb6802b037400a81fd1d363aa41568380802b3a6c75b85671d5e100c6f0801501ba07dc0d88ea1262a37821c0c93d1d3d00567578eb70aa605e414a812f0d521c8c1c0838300ea004400a8a3d04d2098c4ae8eaa99331aa439183808f5f0a546eb8ea504c6024406e81f703623a8401081fd0196457c6f087af0806326249ecde101ba24f414a8df326333a8498ac2071d4d24f66f080ed1d5603746508c9f1d6e09a49888eaf0ace07e47c28ea5127a024475a84051b694c460bc826908064bd646b8db5012247f60088ea50706154c7c2514f9bae02447524cad852a07da64cc5671d5d257697a8ea4846f09bc07b8e9f02fa47640428ead00420cb40fc8553046e04ba321c33f071507c60c48065053a190c93d92592586004c0f84643801a003c32147a99d6e100c20283ff1d5e3ad47588eb31eda0e14868917d1e7e13b427d857117b616c43d48bd7189a11f4613495b849a08bc103895c8e430c5c3af86b712223a6a364c257045e09fa362c13b1d3509f612b822f193209f21a5c1811d3d073607b895b06963abc20481cd0e42154c360d2b5229d073603586c50d921b048b6812f255a0a740018dd91d560a5c0c78ddf1d423a940e68ea68e4347f414b8ea08697256c07b82670ab2100c3908f0d25560e0c7588ead0656101c1f2805306951c8638f872122da480c95681ed802607b24adc38d07420e9c7578ead065a100c955895b0e3e004c6565289875603dc14b8ea11b7b080475343a38746159c6de838a9b930244130927a8dd30cec6e445bb80da328464f8e1b00f23a8401d81b1008600e419d8eac85e7097475b42ed85da033c1d180370ace0e2a140c58b04ae02446e0822f0dc24a2438386e9264216ec1798280a60737cc75051d584c6475297acdd725e30ab4754472f81221cba976cdb31d393a5e10082051d42202c6f04c3d87ca3a5a3c2c201045e1e120d3c25900ce30f48fb81a7035a08b44c98ea4830b06340c28eb509623a724edce9b1c9a276a964c2071d414b161c98eb2a56b008c33d52ab8ab20cb42018382839b06ac11781cc929f0b9c05381769297140c071493f929e24fc99a848f0912252a487c90f254f16ac4a44b8b8b52169c51949098b4e24225a1c487091a305257ccaf905d62d0a5a0cb4105d62e2a57bc2ef05ee2bda7c9c2ef15f124f6236846f237924be49682eb127924b6496892e916f406471a813f1f251a5645b8694a52f44945a052838a42157a798c13f028a051c79844fd89fa4992488c0ed25551d4e3a98910a4cb134c9c7525d81e223fa24dc5f9093536662fb82d11b3136862fb8da098ff016463f45bb84c616ea92dcdd111ae00541be492d85de24b21f9c0f507e65052924cb2b05d62dca787cdc712e912a62d38a1687d70fac2548f0ea323008401b837498c7168c6315029886e40a241bc0990b4216a441d8f6d106d239e89291912245214e43188530982108443548e38842237c47384c111c5237e26d836707ed232e26c920a9193237c46584c11191237e26284c911bd214e43184c510a5491e04a80990101161e1b186a281ab18bc06a80d10136025c2c3506b8be641aa91dccb702d9034e06980d1004a0c22919c09b0132167a914c037006a0a4a90ec4dd05ca2d82907d2b515e9482e315863ea1530b9c05790a92289481e17380af02ba00e497a90d2816b026404d80b4a40b13ec66251ff85de4ea44fa51f186aa2bd23d9c6011249028e3d980a288972b041aa8ab285ab0b54088844b029d471e56f8985039227c286ec97d15a207244f4452780be149c1ba47758abe1dd415043e38b4e0f8c86e8548a3670a1c15247758ce61dd23a3c74700f5112e2e885d708ee0e8c22551ad8e321d0a8d2c5d10bae11da225c1110c7218ec6ff817685ab112c16a451783922792229c5fb1571112e0a28143022218e431d8177166231ca16ac2d50bee24a216ac5f90bee17ec48e8e3f1246248422584530906469448c892b235a17fc27084ed123e15cc492925f1912145c3ca874b05aa128a8d6c5d10bae0e7c23851a58c723f6a8cdc37908e1463e9078540a30709640f6517b8a42405a8b5c5a124910c3631c830ca26f180c44f512b8bee17ec720511998423bd462251158906445288bcbbf1dea2eaa88ac489182931fe2fc85fb18fd13ce27991c690df17442eb886ea1f718249bd4b95972a448a87cc5fb05ce466a879c1c9199935be6b78d1c856717bc2b491bd056533ae0108cea856709bc15981f69f373e6c6ab50ed89b60d9c23150eb8c26141432a50e985ee180c63a8fe124bd35c61a784cb0b4e35c2862c40f193942ce21f8df698eb079c63a50ab8c6e092c34750a5830605ec7095043836232da13ece1b040e09f2811c43727b13ffe2fd862f099e18fa08ac0fb02fa04527f5c63d049d03ce02680f29faf3e5419b80c29f83) (q (ReplayFast.packedGroup 6 0x77c0f98eb1187a0cdc1f2914b0afe086c1b9818500be4b8c750932f1b8107ce16b826b1d4a3adc0ef840304de3aac753893d0216378403181f305023a820f9c1b11b99077e0858de11d5a0e440f982d704d63a9475381df19da256c75041df8216378416b826b1d4a09bc75581df1d3d07ce16b8eb7080609ac753893d021637842a9856303e60e8c758858d1d5a010c196839105da0eda2c6cf6d18790e8e75b8ea5021637841d6858b0b3e0bb44d283911d5a3734750824d069708bc4b542ed821637841038ea11b9a3ab41bf8eb285af01b4753893d021637840318015238a3ac404982ed1d5e0b5c1fd8331040e3a847548eb71e42486c12e85531d563a6c0c4866a85db01b400a840901c600c42b392b485af01b400a83ad05ae3ad420588db01c63a9475b858b0b3a203216bcea71d6e0d2c12e833107f6024c49e810b1bc2018c93d92770706097449e810b1bc2018c66f86770aa63c847508e4d1c350ad614e8e9a84c3393491841ff80de038c018838a834b46f40fc410b9d4e069475b83ab01ee163404280230746042a0d2c2f3127a3adc1d58e9b1d3e03dc2c68f5f1d6a10140be8eaf0cf6008402988d71d5a4aac1968ea30706154c0d292f483bf3a9c130821101221b1463c80ed00da018c00b81df040e3a8439081b11d360fe40ff82d700f60ac4756805f05690b5e1fc806d002e00ec0218ead056b0d7462b8eb107f63aba0ffc31703fd0ac61ca8eb283ff19f435e891083bf1b1463c82951d4e24f400b92f11d560c5c0ef8ea905620aac74d85bb0d5e3dda0efceab1d4a025c16b8e9c839b3a6c0c489da805b100c759825d127a0e4c0168ea5012207347518e97000d0736759839324363aac74d8e4d0312496a016c25d127a00b47c28e971d45069e1cf812d9b161be41a08598821b0e4c1ca8eaf22aa3ab2085c1cd1d4501862968550805b0e4c0039214802f04b475783811d6e3a9c0968eaf005a3a8c2ac81a71d6a01840ef8e9b05da3a5c90c801680c300b4751812d1d5e3a6c176806112ba3adc2ac81f11d5609b47538ea51d2e08ec36687231e1a4aac758914b1d59018675b895d00c23a740d38eb509623ac4249802d1d4604b47578e9b05da15640f883b91d56162c1368ea4805b00b40308e9d021a042c781402d805a3a9c49e8e9b04de3aac0c4826b1d4a0244642402d80c23a740868035003e009c01680331942327c0fb81f90ac62de20efc027005a005407281de834f00cc0d38ea30f5209bc65681a71d461ea41378e9b031604b475780611d3a043408582ed01f200cc6508c9f112a1aa439187a724b2024404980111d4a3ac41c185531d2207fc2cb82b50bdd1e9e01987a70aa607e23d4ceab025a3abc07c8e9b0f522254354872324c2069c751818b00ca0bb44ae92591b9247f23d4c1a71d460a5409684e100c23a7408680331bde07ea0d3cea71d6e24f474d818b025a3abc17685591d2e005e67080170705018675b895d025a3abc20181a71d46156474d8183011e019417692e30d2e480c3918ea71d2e01823d3c12d1d5e3a6c07c8027005a005407280e30816101c75a87a71d610a0e1c08eae834f00cc0d3826f25e207da0d3c95d1d56069c0968eaf1d6e100c74d808f030603e41769258834f0a546eb9314825b3a6c90c8a611d463a9c176893d0f524c442a989471bc208143978ea51d3604b414e8eab052a069c141808f062a4bb2141c93d034e0a0c0078c8d0dd529862b39310928f4c441c28a61006a007c6518085019e45c422184748f531ea44a38eaa8f534c4409682951d360a747518dd70f51251e4a38de107f24c44013801501ee36f66ef87a8928f3a6c6de9243128d36f69888567263e3a8a4a3c0b701824c442a98e9b05da03e4956916d128e36f2991ceab1bbe3a92988c035256b10241cf838a825b102400f839f025a3f346f0412d9d4e24f401a839f0716154c1768e4d025a45b479d8dbca43305f474f412d9d3603e4726812c990b0bb407c803324b2069614a81fa80c34864030407f834a32142a9804300fd25764ae8e9e9e07327c65086171e050bb69918255006607dc9918eb704d20bb2357c13b02fa000c35747d7840a1f5a1bfc043065a100c1c7855306fe1c8c3408ea701de393403d528981da051c03d52159f0a3a8a7afceb31d4e47646518eaf1d5a0cb41c782f31d3e03c474d817d0702376646b837c99474ad405f8ca31b7b159c7514ca39d6e073674f8e9b02fa4a240e64a619d364c4474f426584ca07c203fd1531d59005674f80151d463a9c12c80f11ebe37841d580cb00fe1636099808880ff0054751858d1d6a01fc530808f001a3a740c78e9b1d564c9414e8ca28b1b3a6c0c88e9d03263aac00a8ea3053a1634651d2151d5600547518f5f1bc2202c7508dbd1945298600a8ea300ce05e42d7916d1d363a7c00a8ea3264a37640c78a611d554c960bc92ac9ebf3d7c755818f1d3e3a6c6ec9325265745b43c653259ebe3aac0c98eb5031e3a7c076807f1d3a023c00a8ea300ce05e42d7801526473a8c12c8ea69ebf3a6c72680151d463d7c98fc2051d4d3d7e00a8ea302f23d7c0778ea69dd33c94115493d81e23a7a3d7c25d050508de0778e1a80ff101475b4015802a3a6c75b823700fe1ebc74f42379d363a7c988823685db4bc47554237927a3adc74d82ed046e) (ReplayFast.packedGroup 6 0x21fc441841b117924f66e38982925f13142658acb0ffe2afa496c5fb1b3524465758d250f2a1cec488892d0f8a2d14565492d869e0d5455084f58aee2b72153c92f084e1084558892d15d213b427a8acb15d613142ff8019054e2b72497c427154224b4574848f09064e7a496c57b0c1a15d44968abf09aa1084397492d8aea2b744c1857b154213b4565843309860d4c496892700ee121422b873f0e4e0e62496c4e10c1a13d4575857115c615d456e85210c52363453d8a8f19fe1edc3b182611223108455848db890635c246bd29b198522de1718320913308047a948958c2e11da406c5a10b52284a27ec18102fe39ca025c04b078e13f407147fba2b218fc1f982528faf17cc2fa8baa8f5f14cc29b822a8f5315dc00c47a781224b323c6d229067d1d16317922485730ae415d826f03491d0e29082608e5f10dc6ab846300ba0dcc19a84768e470d246994721a3460a8a389c6031955096e635859b05d2096a366c2870f151b2627d8e268d8b13ec357c43f1a711aa63b890fa8d3f41ec1c790788cc3147c2cd40ad815a17a466845b785de4d9c6928e730f3e14342db45bb891a34922dbc71113e9167e09d813d1be9164e0be819e880316849df41f1881e07c2003c3ff000d0ede1db84011359163604e82310b0112ae54a849186aa2a5a200c9a1076e0d3c4d143b7933e2682060c239046240b205bc4910e861d1438c86bb06fa030405b819e87471004287837d235a12421c0c2eb05ee2d521bfc39f02250dee1ec85d2869703f444c434182e601540b842f38b22407c16d42ed85c63ffa16bc6110c1615f215ac47f1f2d0ac615882b51c66080c7fc42b5840e080471842b19fde38bc1028fec853b014404342438486150a141c19321690a0626d8d9084fb169c2d08bf084d72b1c4bd89e71b8e2b22130c3550f95096e10882da83e7197c0f9423b85ce05c20f9c5ff159d07c619b8d6483db101c1f483ce83bf06448e441cd9c3222da0dcd205003106c621b90ec831303fc66c410d84263e0a085d2cf05ee05546a28e7281670bc498d40ad8782167a03fcc332616306203ec1e9015900b649682f7125d005e1728324802b063c0b6400f87d2360c01190e0800f0cbc710400180020bcc7534003829e0b1a000c0011d4e042c6f08205001e3a8a000c0010216001c00b8eb11d3e0e047578e9b1bc2005475180030cee02cc922842b1b16154c0f6878c802f0ffc75b40039d3e00547518e9b0216378409d80071d4e00041c08eaf01ca01e403e80031d5a45542a9932b1e75005600b8007019a4c0c74d810b1bc204ec7538017000e039406680151c3619fc377802d1d4a198413e8eaa805b19fc37786770e263a9c00b800701ca1fac2a98eb70f5e09fc12d8315045a3aac9db89990c8215fc2db400f9d4e00040858de1001e4b2200bc001052a005c7518e9b0216378474f87871d4d005e14a80c11d36001c072810b1bc2003c7508e9f1d4e04ec8f98e1a801f001c06691ef0505000600780011d46005c978810b1bc2477c98c40179d36042c6f092431d36486400780011d46005c74d800701ca042c6f080632462000c0208a3d1d420a540ef4017800e005c00a80910126023c7528eb11d3a06e44c991c90956253a000ce9b02163784921802d000e0394753807f062a1a7c016800701ca042c6f080791e6a0004086407f805a003c74d807f243204367538e9b021607446f0407f9d36001c072810b1bc2024404780b91d4a3a741bd9210805b042c98f8de0801f3a9c016810b1bc2003c1038205021a3a840d88ea2801f001c072810b1bc2018c74d8eab0312003c93d92c324c201fc751829d039a004c8f1407f805a042c6f0807f00823a840efc1b1000e03340fb407f9d363aac0c4810b1bc2018c00380e5001e098203ec10b1bc2010c03f400f805a3aac74d8007019a0244000800f1d4a01f475081b3021a01fc33b9245039a37cc75141cd853a07aa086c007019a042c6f0820503ee3a8a03fc00701ca042c6f08e4d00f101f60168e9b1d56042c6f0820700fa3a8c14e87fa80fb453c016ceab1d4e00b400682951d36042c6f08e9f062e347a016ce9b0312001c072810b1bc2018c3af86b71d3606240858de11d3e3a9c18b8910800f3cd40e68eb10126001c757840900fa01bc753802d1d4609640858de1040a24f400a807f0e5e077c991407f9d4e00b47518259127a073475880930216378403e80071d5e1024102807f0aa6043475941df80fa3a9c0168ea304b2042c6f08205127a0ad461c41cd800e3abc0c28553005a3a9c0e68eab00fa3a8c12c893d03e23a6a0e6c0071d5e1024037810b1bc23a9c0168ea3040a00546ef8ea5073e362c2a9858d04763ab492280430cee0ac43eb407d800e3abc03e8eb707fe3ac40c2c39f1b1501f600a80071d5e01bc1fc8ea7005a3a8c12c893d0216378410281cd1b7a3aaa003c10b1bc24b14753802d1d4609640858de1040a24f40038eb6805b0b5c1358ea51d6e3a9c49e810b1bc206141c6807d1d423aa41cf83a51d5e3acc756837f005901f6020820700fa19fc37786c8830b0b5c1358ea51d6e3a9c6508c9f030a3abc2b386f91b160d04758859f0b16077c676859303763aa20efcea502163784750824d040e0d2a0c2c2d704d63a94048826f1d563adc12a8ea7127a042c6f080630806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x882550c30118d52a3e263933e94f718bc8564a6185c6094a509c509271527be261934093b70a3c96349a58992387a4c1c1d903b606cc7f549278736044a441c05b235d21fe074819e90fb052c8a646558462317a28ac0eb1bc913d60c78dde831b063432392728977048c08d8534878709bc0fe437b866a485a18fc4c906aa11fc6b741f58be211fc0fa42a78be21e247cb87650b8644320fac4330f560f0c3a7837b094106e625d8ae9054e2b5427a8abf08fe0c7c17481b903ea21f227ac31f05d212ec57482a715aa07d4547919f1c6e249a18fc31f15d6184c0dc84bb15d217c41538ad5216a195457184e109f6180456584c118ba2a8428a847f157e10d497e8ab10b4e13d218fc1f5151e0bbc0fa8a8f09762ba4320831f0372474218fc4bb15d20c7c0dc81f5151e0a9c56a847f157e3f0453d8f81226d06e64ed898315420a9c56a887f157e06e456e888309762ba44d28355083e2ac24edc1b915ba07d454782a715aa066449385a70b522ac44f78dab015e0b9c08e8c32934b131c3874983854e2b5443f8abf098e06e456e888309762ba44d289831562169c60c49a583722b7443f8abf06a612ec5748883054e2b544f785a91179260e1a984c705ce36ac05781111eaa094c39f8741038a1d9c3ce8fc30a8922f626392e9056921fe0fa8a8f054e2b540cc937888b313242d3877e837322f439d888303ea2a3c1538ad50332249c25d8a13233e2afc2b58ae310fe1e743cf875d0e2226943098577154206e456587c508b20d3c0888ab11b5627bc28984e10caa0ba498d8982934b12ec3d448bd91061e5443f856b15c5220e0fa8a8f054e2b540cc892709762984574487f897646e4574470f9ed6189225dc4bb0af62a8225dc4bb15620a9c56a84c9117912ee4ed8abf09be355c4ed8abf054e2b5438784c11596269421c84df02c6409425d470f8e1e15d456e85f30f1e1d9c3bf89db157e220c575862b0ae243e443f8ae291071c2c1538ad503ea2a3c177919f2352249a387c9db157e0a9c2ba8add11062b540fa8a8f0c6216a44f782e7228e43e452a8b910c562b2c4938aeb03320bbc271870e93b715ec550857515ba220c2fb82a715aa131c1a989db0b5227bc173914514aa18ac5658aeb147b1f1427191a093b715d456e857b15420d4c1538ad5098e17cc441878f1f461d9c2e4854092bb183427d9112927b1bd41514883854e2b542bd8aa1091611f49cf48818c1231d243fc93d13dd07d651e84e105ca276c1538ad510fe220c0fa888115d2257457584e3159618bc21f941909a612dc9498add18ae27bc63c85a7156202bc1df920704a6016c6d54c7993b64d9a62bd29315ba4e64575495d91022ba40fa8a3d09c20b944ed887f11063234642917718f1220651e82e513b621fc4418983110232344ae89ee91030a9c56a8aeb09c6220251ec9db03ea315c4f78a3d15d2260c4aec95d0af62a842d481c922ce0d241a98d33157d28f60fa8c5713de0b944ed85f1147a327c56e85a91cba3e5c57586031b9e29ea64fc61d003232142b58c79a5ba2b8a51ec1f518ae27bc4ed85730aee2b8c56e860118f107d61538ad503ea2a842bd8a3d15d1315e441887f191a276c62b8ae90bee15ec55090a9117a2ac262bcc5705d23432646c2e50c26140c68683010fe24d4c6d393c8990b27bc5ff85a909be2d8456e4c798b523e5a62bce7315d530e627f865098674ca41294c19a20e3df20fac2a715aa122424581f515d10c7e2708aeb0bfe0c7a5f8c2e51ffd2d561738d9094c311fc9ce4a13854e2b54263939c93b70b944d2c2a715aa131c2608abf1ffe2b2a18fcaeb134a0c7c57489db142646c41778a8e94272bac17b8a7a93b72bac4d28ae3063e2ba42ba8add0a42260c2bd8aa10bee19343db87b90ec61bd46e3910d13de2ac44ed8a13124e406c3148a8f27ba29ea509c2a702664514061869b11a649fc04349db8bee064c17380af09be30ea18fcaeb1ede276c550857715ba0c7c4c18ae3054e2b545098a3d88fe12349cf4a13a3721e543b18dc71a1a27ba18fcaeb063e2a3a4edc38d0c3a00642be49a5854e2b542b9857115422ba44c184891a4a1e6c39389a5098e130455f8acb233e249c03b8c4906920e624d2c48924d50dde173837683eb406c49341c383ea070a4d1c2e5065126862198459094604449a1499f899647ea4a3c4cb26b511c61c28617086e11c2497c48325e5244629090fa90fb474454742a7854e21f44888f7115d121f643e8ae9122324444a3487d90fa249c2108ab1125e109c45e8aa090fb21f415384bf0a3922f62ba857115ba2664571487d90fa2a3c45e8ae925d621f454788bd15d210845588427154226644aec57515b921f643e895c933317cc29085a722ca44324aecae312ba2ba426c8ae30aea1084558842715420a9c56e85f30a42169c88687670f1e13142658acb157e4abc689495d95d610845588427154218742478d250f2a00643b18add129f1484886487d8aa6109c43e894e91032954565487d95d60bbc550887d110217fc2478e7318ce187c202879f0e2247449898197032a097484f495b85de47424a7c57115d124462138aa1054e135426b84cd157e2ac45658483069e1f143a0879d23722b8c8bb8d2515d522f62138aa1117a251c26a84d7099a2afc24192711221251e153851c917b) (ReplayFast.packedGroup 6 0x12842e28caa825304a48bb84e10b4e30d48bb84e1098a2f5c0fa82d9a7562f0a094c7d708660d542d384c502520ebc2918c3515ea13843b087670ca21d243bb85fd225e165416c85ce825345ec5e840ff87b2169c26287d701fe2ec4319870524da2eb48bb8c9d216a3db427083ad05d2084489d85cd05b503fe1ec836f0c560d543f485530c2214cc8bb8c9d216a3db4485915b0af2064c1368035056647241848dc31b32339c6dc8d07052a100c09980ff030604a23f4c3d90fae1fa240ac5dd0ca51fa61aa85a7098a1e243b282611eca170c5e9831f0cbe2f021ecc4c50fae2eac5e68b5108660f645e585a3075e318c89e84e122ee2f2430085251996357a1eccbcd086613143f383d9179245dc64e90b509c20eb417484a1232633ea1ecc4c50c020f643f447e79dea1f9a1ecc433098a46e43ca86fd0e761d2c3e283d90942138432885dd0c2a166c6f38b088fd30ad43f3c65f177d1f869af8c348fbf11fc96047d186aa132c8b54027804e30d2352c99f1ef915e62ef84ad0ca1111615a865f17350bd63008caa857b2ec49d28bcc83d3006c2228d2b007107962ee81a2839b006c35241a389de19420a0c3551695036e29c890a81af084410d40c985fe3f12023c35b18c1006e00d8047206901f672c85591d1501be2d3893a80d717b4a13402989c2367200dc01b1095009e27086508037109c03e8c41084e006c0d18029057e07a44339251110a215c420885f08fe44943ca873b1ae201ac987401b8036068c21381e900de12fc43382cd0fce49440e687df0fc2032401387e909c649aa013cdcf0051006e0d1842703d201bc0148027003604cc1669251024a073406b82ff0c7a0c9401440d790be219c06d80d71116141c2718140839b134c03741a3884e07a4013801b0fa204cc928922e8343080463d4143898e138c4d04139850e079417a82a280df00a41728e0510de18fa036c4cd1ad100a6014806d034601ac0378e4f1d4639d2037c06f03460814427406f80da495415e40298052068400d881503b501b60d082bd00de0734035802900da15e40a1813880db0af40d1806d00d60ac470a8147027a1f641008e168af332dc2bc82d083430af40d1806f008e01ac40e9227108a38f40d092551062080c7fb484590ce0af4037924d091a183445f481d903a01bc0e68e051c060b4240ec2bd03462114035881d04ee21de70a8e331f2204fc807484f857a068c036884f027e4134101907e909f01b47cf82031f4d20c603781cd004e38b492982d0857b0af4037857b261920562bc82bc901f055463c47f389da444a15ec06f05a207320d1c1a3057a203a09cc06b1e62384c09c8dfc857b15eca09427185d609c489141a3839a187403782d081b305c478e816c80df1fcc0d181cd0586221443b80290036068c74f81db108a0364037806d1cc21e543cf874b0e22205423c90230c363a6421f880109c2235421885ed11c20af426184a105d20eb498d883105ce092c2cc822a902b21dc73087950ec6371c290873b034601bc23c90231d3210fc7508867102a215c42f84af04c235c483480af109d21de74d88769d4701b403582070402397a750c42710953a7e2bb884a9d3b168c6554e9b8ae6212a0d1c1a310950c7e2d3831e8347068c0e64a5b8b4e148452d4e9980de4f620e6c1cd0fa31f440358152839b01ac0e64e979d2e4152707ce6f1c1e39d274bc55920b139761038e5e87c70d441f145d984da1762726c30721d538c63f88c6a98eb0bac63a8fe11cc1362623f89e48b1f36242c74e298b16432a005c00b1f291f0e37287c29c4f10348594ccf8c76333a712c22f1dc537663288312825f38940974011a4b600446ec4c99811a024c76644ad895a103c6fb4445888e111401c4129993204a2712c4031931015e02b81da843306b412f82189c234294714817d1c21388629d8e1f843e166a5cfcb9f17c60d4c5fe45578bf6155a650cca122c1386e241847f143938669778ad69bf307244f94c55887e11d225bce99096d2bae0b6817709a62c6a32dcaeb0cb6229a121c5a904ee07241214a5d8322103c8e580351af528c65188c010b562972518c5a90b4e28c2532ca6514ba169462a4df5878232726f9d0ed0bd23542390c721063537866f98de126da2ae26f9c919124211f448e4de584220b7a342c2eb0d0a3d2a6f0c48b09022a5a6e4cc791fea3d2a6dec5f322d5366e1d68c9c8df70bac37d8c788293122c0a445038c260cd4281838a9b1b18045644d7188fe20e26b7d417007214ec68a4d458be245aa153c5a7054d34d600e8f3698bb0bbc67047ed8fda317268fc4e324f9344e27b8d3482873cc40a1813d1bf1338618d895792ae497a656c21d0b39328e1088f6c994302fc4004c9fa2b637dc23b4c8d835606a483a4c8581ce409a4ecc2ef13b2488263cc2eb1ca5317e8948eda857317ac15c4b418b2e17ba57bcaf7168117662f085d90bce17b4774412185ee46aa08cc119024200e243fc17b10fd267e2d3899e98bb131c91a47ef8bf640a23e1c5a50fdd061e0c387c289f300cc27c4c5785ca4d4a60cc4d904892bae1fd92748a3718b480e43f38a360fca331d2390cc52ba63168e0295c7039c7624add8c26140a56ac08d1c492b2e21b8fa494cf03ec53343e189860f8255fc4c721f913e600f84f8956318dc7cc422189b2)) (q (ReplayFast.packedGroup 6 0xecc09e891884af009c552412794da180c0138381117a20040938b53169e36b430f84e109c61e545a686fd09a622a46884127824e2ea49fe82571912138428784e30df62e9c0aa84d31a21049e093847f1535049e1438603224a36b49e6895b1fd2095c3ca8405030204d49fe81270dfa188c27592209003009c1c08a6d005222f2395c72b1b59095e14391251b5a4f344ad8fe90f2a1e7c20286fd0e223e0c910931304ae200245ec603004e2f3c5d988bd17b62f1c89284c70f2a3e5c37e89450b4e394c5128ba502aa257617388d5815e137c0b948bd917a169c2108ba4917b136445e8245177922f6261871291230bdc89492a5235613844488e52915b138c931489182aa2242400c0f112dd126e26592ee805300a4644417589be05d21c0c49b07022bba24dc2eb05de2c3a013c02709ba126c31588bd09e2182c39742299e4a08a22b2c5f3202d126e45e80270936133c2b8895c893722f40138b8f0c5222b454e8b0d0c1617ec4e18571086e15944ba8a81093617cc5bc89e111aa44e448c456595ba18ac32982a920421fa42b28800971f009c45e89c3086e2e441634b79943a2f042508bc2888b11143294b5184da036a45ec8bd004e23862fd862b18d122f645e88e0961b009c4a1c62b21f1238648c88ad11c2250a581c21316c5288e58384c11609238690288e08933126467a4943915a04cc013862b21f22c0c5868b51128616a4511848d14392d465a885a9140a288c58c8a1c96a32d445e68bbf163306648024b0d96061c4c5514b038c56009c87c8b03153a16a450289f714462874585d1eb05d238da581cb031546123454d4b03a5822a8a222c44501b526863b0877716c5250e5e68943177d252e1098cf48fb31f644a58ff7027e3e3a4a5c7d91c5d034e17f80d30fe111ae26e846508d610ec1b9805902ed240658d90eb239123b658d801691c32a6c46ac4c1153122fe65281b8917b467c01348b585ce4ae2456c913004d08868c38a9e81b313741108b91023e358428e805907e212bc06c486f95ba21ba445c1c91b8e09dc442c76b0daa447a00dc01b1add220e00d88828233006c08c44bb803612ea025c01b009513d600d84f48a6b006c29a486f803638c2433c01b23891ba600d86e890bf006c68248578036252a427c01b16f1212e00d8d1683bb006c0ee41078036041a3f8c01b0fe10d7600d835c908b006c99644138036104a420c01b282d20d600d88ec9063006c6ef481d8036335240ac01b19ed038e00d80e28ff7006c8964039803600e221ec01b08791fa629c9368804f009c27d8d0122ee362c67447e780360b9426990011ad217442ea8c390ca619442cc87f109622e3c9e88f4d1e6512a62d484a88faf13bc66241e589de068c0f286570bbe18542cd8db31b251f0e7d185c51f2d1d262658355063e170c2e288350f951a964cf8d1c8d3b121c35244f185ca4d3a013ca9709e217dc01387d70c56451454e8a99098627842b885a9153e1e243b28f0e8b9f006c85c85cf22ea109420a83e70fe220542cc44f1952e2a6434e84f10fae390454e87490b5227823a4caa309861e243d592e50eba46e454d8a9f1632144a34ec4a7004d173e00d90010ba2175432986510b36352c0c9826d26a9129e31591450ba20ddc86981b3094e1656115851b84da194a253c01b05ce18ac8a288cf21a617542e886531a960874480865082eb0b9c057855b02ea0eb425344f1804e135c7ed449b8b52168451044238a6613c21ecc2e504b7137c6b9412989363332013ca95152e009c094851b0fae108c54c83550b4e1f8412d91b11615096e219825b07b1108e2658bb7179610cc1d791030846373c58444238a4a108a28dc60b0bee18ac3298f7101b6111428d82e31c421fec1f98cb71aba2baa094c129152912866e381c904ee126e3e1876a888b09b431581c10af2356a094c129152d108e143860926be1a72094c0270fae2a7409484230fa22ee2211c3550b4e132c3f0917b07b315c45e8425b8a420a1c304918e82530d54265860b01fe194c7b8819301b609b4184825b02522a6212dc3550b4e3d9454f412988663dc427087610ed21d243a084a10f8a0eb40e0915d05862ba46f040db8b3a036c2cd40278fae009c5cb801b1732130c5ce88ad174615f48bb90b505d2064c07f8ba10b421e9495284450b8e180c16d8f411602084450b830515ba0b9c94380e281ff006c8bb90b5032618443158533193a3db4862915b0af20f2c6ef8f8909e20acc011849b0c764d4a013c7d701fe04a42be861122ee42d46e7830104b6009c5d38bbb160a180c18f93ab1769009e00d90b506020ba46e784c5004e2ebc45a8b03050e2b747188f4114320b8c07a8a6105b3369c127402787b2373c30880271616180c18f82d884b714cc64e90c522b6096c1e543d997ae148c219835515ea009c3b085fd0c2a19941438b0c82531f5c5db8bab179a1314219812917960ebc1ec8bc922ee373c3f384e116121284684874c87b310cc5e685250c02373c3f38b090d9a3472094cbb71b9e04a4308853322ee327485a890b22b60c0412dc037248104a65e48bcd1b9e2c24301828717561f9c21987d723721e5437e878b0a3e096a07fc0ff176e2e9c5dd85a70846197c5da847f117903fe3eb84c507b2169c07f8129175e2ec41d787ab0e9e49b45d6917709c2) (q (ReplayFast.packedGroup 6 0x187416781fd194e0b9c496894314ea4ff453f4ca783fa29aa58cc4d3089929263ca876310022bd218fd1f9229a05da0fec61d063e07f4337c5770cbe00620fec6030c3e1e5437e831f0c3a0b3c524866f03fa335c6cc8b191c5a15dc14e8ca6963317e430e8577003218ac26e84370c2606d494c81d683fb19bc18f861d059e15ac82b8b191d4a42240fe826f27e53a9e091811b1095360632281fc8cdf292418f86030c3e1e5437e86e31d4e07143378a8913be0a1c109810d0b4a0b841208a9325820ad40aa854f013a12fc5e58a851b0233e2753c31f0c3a0b3c2b585770032415c4b98ea52112323e0fe826f18d52926301861f0f2a1bf418f861d059e29247508b190aee0a747534b1991f62c644be4a498c3a0c7c73c82cf191e3aa414e856b19da29244b94ea98aee0c7a647c2e70ad615dc00c8ba1094e415c42d825303f62cc40b58167211239fc7ba9019191e3f92753c56b19da2922752c20121993a8e0f38a8c9d170b9c2264e7985ce156e26e844d8aee2e8218fc44d063e180c30f87950dfa39e4491861d059e2c646d18ad0889b180c30f87950ec62bd429185a1063e17c42ad8ea325823a2c22686cc9d470c7c301861f0f2a1d8c66681c50dfa3a861738b948ab7180c30f87950ec61c8c57a431f8c3a0b3c54586030c3e1e543b18ea10ef216842918ccd15ea07141a4855b063e368e6d08da30fc90c7e57a83490c0634cc5448a83063e2a12750ca8b199a3a7e4b981c913bd2d8e10985ad16c53a6e2638a74925b368c4964e998b4a168c50349539f2e0ad44a94bb997722b625c4c7790dfa28245c48213128a33d425f8499075a2f12745c6030c3e1e5437e880913c939e640489ea9ceb20244f14e33875a340270dc5a11c3538c62d584cb1c5f0d3c3e14bb3804e2eca70dd0930a46483c70bc1c50692156a70ac4c90e25384e2ad8a6e8a5714ac5d5474988fe1d22702c62f232d31d63008c748cab039c32a410988be042227cc03509f12ac631a8ab09933023c64c4e038c6e094a6fec4c10a25226612c889883eb13040fa4de78be61e226efc06324613766306872e856b131c15a434b85c64262025c43f009505160a2834a91c7416c4714d5ba41a356a6d6cd9328352afe2d08abe9b332024481410b8c3a042a2adc8b52772156a6c9d4231c36122451b4d739f7617149254b4b9696121c2418930969724cc2478b4a97db2fb495e4d7191924b026b7c3531621145604685148ccb17c42919267089a1992627cc4f098e30a26afcc23098e311a0f8c0c322fa07c423d4d2b9646131c5994d178912123c4904499850e202410982e109322d9a4e5d383182905d61a481748477047c26e823a9357131c4e549a7935626cc26489a69a132b4c2638abc9a0f30a45b988091481341655784cb157916fe0ae85be97132e245b94cfb92fa11fc4bc4cf794ea11fc5384cc588163762282c505198933a6568847f15752df6301860116752be67c98af896d72df42638b6a99bb309423f8c4a9687455c55e4b25966a11fc5924951968625421c2c617070a493a66ac5f92315332e9a68ab909962aaa652cb1d09962caa63dcc030996308a590cc7b162a132c5904c7b8992131c5884c6f970a131c5b94c69888211da62acb3908fe2caa620c0cd01960c4c00b4b89971228220c6c40503192e260868b6e901b20348da8b888a8f17242a34c3588fe4d9a5ebc91300312e865b08018971b2e342d28a1094432e8450b85a314412e862d285ab174116ee27b85ba97a703645e8c61d0c452c7e58f84c516212f3e0dc85a513c92f3610988e696132c242418b22929b123c241894c97972a242648a829427284c93784c314852f267c2824a978f13742c3444388862ec2182c30523d52f1627d8c6e978713648c549cda202138473c410982124fb24dbc9cd098e26da5e0c4371a252efe2fc862d0a5a4fa25dec1930a0d2ee61778a88976f3e142cd4bb58b4606e25d8c61b07b921064208d14975f187400c4bab8a5e32825d4c425082a038a5d3c5a3075e443a4a8c95108fe2532422c35910892e8e266863e838307042ce415382a2054c08e80849733130c26589a89357131c26589aa971f032c067850696f30b8c6194b4d9f3600e2586c4190856038a582c30501c50206598808080af0b9c02b4b0189ba17a425d846480af092c02b824e95df007c0558aea944745bc0dc49f7890e120c48c472b8bfe130439549c395960dcc70348d78872235a064c2bf0191006e316801a92df0afc4d148d78bf618bc46b495b85fa038a45ec3852045045609a8114901f134c4078d109123042c55148018692381a2ddc4d50a3911ae2768c54824f469c65e410b824e0b942dd810b10022a6c448811f172211ac2f285569123123448c480185ca095c69287932252200417b8a9b0f06224454c48019a4a1e545848b07100218bc176855713ee2c04454c4c91289200658385ff160a288c395c4e317c9042e2dd8e410b7629b412b8d250f2644a417b8a9b0f062a642698d250f2644a417b8a9b0f062a643ca86fd087e042a37dc5a11789188e16689a28b7729b41c0825689d708440b7438185ee00a2093ca6d024e095c1c084eb169e467c498848d0b7636b43c984e311222d32275d19f12324ff454d438194da009c1c0812704ae0364540828709ba1cac28e84e119ba) (ReplayFast.packedGroup 6 0x10744fd85a5258232ac01586010ade2c92226c9070b06040c30e844d0b0a4b04655802b08fe15bc9994585820624b2226c2e70b06144430e844c8b07241c0818cf7020617c431287950efe168453b4511820600b42c285110206241c41c85830b46040c65586010ad62c9241cc1032582168c5374511820600b42888585a33e2c822c1cb1108fe2c5228ed1bb1645144608184990c3a17c4483878925ca18849608601005615cc59244998b42168c58b44518c424b946f342b58ec61cec2a085c908b5040e08181b88493120c352417590721f14088817482071144016851d056a06c430182490c421e4c37887950dfa04cc30e84210aee144400c9205093232ac2d28d930dfa0bac63c900502f6040a288c4510a3a0ad40d884210c06092431087950dfa18742bb8019240a12645e78caa8933202450944518a3a107415a41038dfa180c1438c790b0a0a94081843319b1107630e8930856b160c511802d0a3a09242c18421233e180c31087950dfa1c4c24c82b5083a2024527441d8c06114420e4499805a1474210919f0492160c30186210f2a1de437e8b330a2213046839205146a126460645838a3a09240168603233e108448284a70c0618843c9912915762b44570847f056a239c2c18fc6920b168431087950ef21d8c332c52324ce385c66642498a3a19940d889050c3a15dc210801916a615ac90282870c0628244a985a5171a09245054a0994122da45b385a509821c4a332c905101a1474301802d233e1084310828719561e543c98b6b0cca2e22482c61d120a1474498c2e7089b137c22649058a3a180c1bb81c50c421e543b18ccd151514764988905005a180c30e84d9233e109c7ed851d003213842768a2f160e18843c9912919fe2d2a583d19f160d149629285ad21f5241659a8b191262241c30186210f2644a43ca876325ca13642138fdb0a3a13842768cff169e24146018dfb17492d3e2f88c131e8e24ec5f448cb8bf2232c213801896332c6459ac2e71262187426c8ba1084e24c258cc931120e43d4583c4d90a3a13b445d8712939743446f7414186a20502498cb071262180c016919f139618843ca86fd16322ccc482880914552cce4048a369633180c31087950dfa11fc58c8809144d2c1e016919f12622c1c5998b35090624142bb8b9a966b180c31092e50c3a17c45ef85a3127624cc6054b33805a24c48cf8b07091211fc58c8577172d2c662d18e14960f2c1c8728b18960f11fc59949cb926200b48cf86030c42272c3ca847f28122c1a498c02d233e2cd449891250f2a1bf473a85a316312cd64988b3505ce44943c986f10c0618742bb8ba1097e15ac7cb85a312ee3d2c5574b35805a467c5998905163216845564b339e8e2c666658712926300b48cf89311d32180c30f89cb160e1e52498c02d233e0b9c49886030c3a187c3ca8287139615dc58385a31742134c2b58b5904922d7a583c5f10efe0ad42658b5a93972da45ab85a3127313246554937a48e4d4c071493385ce2c62498c9070c0624c45b58e9d16b924c630185a119963e5a483d19f005911462d0845124cd161630185f10b0917864e59383098630b22c2c8e70b0a1b322ecc5e10bb2194a464d05b119124162d184cb0e2523f673e8e810b16398a2c3c9e5098e27a2228c4511955107630186210f2a1de43c98ccb1c360a1c5e6866513c907f62f890a2805b06e4016891503fa121c20e802d14e110760fe802d091e137420e858714d910760fe84dd005a123c246841d1c0e0d244898a770ea7499c2ff8a7e883b2ccc58385a1070a1a8c9d68b34805b1074016860303fa23f431087950dfa1d4c4048427120d1d4e30186210f2a1bf430e88090ea523f647e841d126207f247ecca703fa121c542841d91fa24cc016860303fa18742f884dd1b4618849728bd706c61074624891f17fe24ec48d48fd926600b447e86030c421e5437e8d9891fb24cc016890512724e8447e493383fa24dc49981fd091a123c0168603169e13542c38a80969f28345a785a5097e32aa499c6031b2e18843c991290f2a1d8c0fe848f1266381c489834915ea2a7457083851f8e16b456d4933926607f26cbc1fd091a2a2430186210f2a1d8c703834915ea2a2a499c48d126612fc26d90e50e2500b630181fd005a18843c991291b2e37ac70984d9123a3f6c4fb892b1f8e16b42b989249c27247423f89209bd7180c30e84dd1b461a3473c89229b47180c31087950ec6248424484371232118c1b1834915ea248a6cbc02d194f24dc0fe4b4b97ea1c4a49bc6030c421e4c378828705d60a9409e91369267123430186210f2a1d8c21b846306922bd4568402d83fa329c016893192662d2c23f8427126d00b630e82cb0c0624c42fd89430fca0c2c0168d969263137449b84891262161c69992691271329e0fe8487150a07f4246848f0c3a13746538b4f09ba0b9c2138ba0994f07f4247861d1122109c0fe848d15112d3e2c38b4e8d1b200493341fd83fa06e228cc2111f0507f60fe89150a3207f4346492d8b4a2772346ca6b0c4a1e7c388897113ba09dc18e931b262606641748a7f0d1a29d228cc92d194e18943ce875d03fa18741678da31cf237ac53a81990a3137ae17384bf1642107c5d0492d83fa24b453b86250f2a1de43b185a10a4637ac57a8a71038a0d244cf8e12925b)))) (q (q (ReplayFast.packedGroup 6 0x15f41d583c30ff1210647e8b969073187408784270af920964af8e28812f025c04d84b88fe7243c5e789088a7b14f452747e3904a11fc1f5cc0315a10d2e1728744848b0b9c42041cf8996120c717410f8ad615dc1f5834b175e18ac12289ff0c3a1fcc87c8c9710b6073c2a885e90bd614bc92382e704a602ac0b3816b021e00e20e7c62b21f220e449f862b21f2216c173822d0c2a0a5429f8bc910721b1c1688e7f2662415c84480410b2a323485b81cf0fc62dea41cc62b21f2325c17386150bf2094c0558dff02d61e040a682a923d51fce1228bab1072154459088c9103627243f94839869620e45d547f390361fca5d5cc1117561542608cc11175e0d2c2fc850322fe185431593d9120217b42de878098232ebc1f5834b0c2a30e46088d0087d70d2c5d780610a5a185431585f9060a086c2cc865107d612b464b8f10939332ac30089c89ceb12b42cc4d718bde15e62bc8598976303848e04b338ffa385472547fb9f721fea590c5e91d4e119a15cc5e90bc60ae24ffc57713fd20e621b835f17610db61b6835f1071285625f92ee93ff0d2c6e78bae937b137450a498ba6762cca3f9d05b1ae1070e14781c2899b13343f94933857e0ca2191c2ff0645226e44d89769197467c98389208ab70b3424e434b9cea18741a5802b05ca156a1e3c4c925dd0d2e1e3802b0c3a216c1a5816f1d321ea21a5c3c7069615ac4658b2113fe2c921e3c9330c3a26f41e349338c3a134c74583c791960f1a1a5c61d13160b9c2ad89330056262c42d834a926718744c58933137b14b42cd821d00c239e44de87a892671874499898b931600ac75482e50c3a156a754c98b1196180c5ff8ccb1955262e752898b00c13a9630e87a89d3b16ac9774e9b91ce25ca72ec28705c1232e30e88cb05ca00ac03087a903ca3972025cc5705ce012c10e824a9d332a8411543c780c20f1c72e4e7d95722aac54d834f06d539d630e852d00c239d43d44e7985ca01842fc87451cb939d62cc8337121932162418456985b2aac2448a9493932a7c2448ad28147028c64249c58c7a094a4dec9bd066e34fa4decc2d1a7d262e9028e5c92c7262c4e289c9021a258a4c4c989137a258408689b89ce33e143fc4e638a96345272ed14b1a7d32ee24187c48d4f32ec3534e5b890e1a9272cc5a70b5227e24afc5a70b52257a0f1c2f724be1e4c37887950dfa343c64484050bfe15fc87482871f060a8c10881e31eda47542d58bfc9c6b17fc92f8cab0f2a38a44a285a712bd38a64b385ab135938768ad8c9c9c370ba48f5453d88fe28e2017c02f006214f270bcb7b2516086270ac7fd1cb608047384def961a15f22b0c62b0a6615847c44deb847e4e5c98d49a1934233326f3d18d01c537163bf86f31e952d463098b5118d526564ce899513361d244cb4b25964a4b025a8c58916a219426d1c41f0af936660e49090982f18240f38c171b8d365e18090b4964b2c946554d6f84020a8a683c1c91789296e1aa8a5a99ef0c041818b0c837b07ec6eb81bd0b350f1e10d8d3f19ee0f1c0668577085d33de746885b044533665508e8c8a37146c2c442bd97ae0af22c4c5890ca532fe9008652994f166c2ce85390795300628092648b1316243284135826a38725c5cb8b180130b648583cb0cae037c474458584da166a25ec4bd0b0930562e18bc4982714842ae40ad98f202b48914b258c02180c5924c0d8c264814222c4450ca11f0614382eb1fd113966ca84e50f81302e2d386329807169c2d48a2a815b08440aa80ac9803300c2d58a5e97ef17cc8bd4be189c21aba5e6c4db1ad12e6e6c5893d1735250617b82ef15e11c4e71a8bcd20250d1e2f683468a3b1c4c28e444f8f1e25047d18767089d24f629c85988c97181c325893d0f712e7688b91152231209641285a70b52289a254c4a9173a16ac50f4bdf86a22c8a5ebcbd717be3082412ca390b562f82410d24905de4faa40dc81b104a20825efc34f06a630025ebc35106a62f9a5e7c5a9254d2e8e3178ba2979b0e4480a4bc58be641b25cdc38b1b1603840e04b97982a0d3c5fb48fd86a20d4c5ef46dd91fa1b725c6c17d0d952e268be8476969f05448fc4b4b95d60c922cfcebf0b3e3b725a2c4dd09be0dba59ad2bb0dbd2cce2988550963f375c10d4b1989aa45ca58ace5b071e3962584cf6d043615f2583cd6f162d1fe658387f91e9e393a583d07f1cba40e2504c905082219424fdc05d06e923f64fd820511f927ee8578e29219d254e4a98e5e9397432486383911cd9254e84d83912141163e2c78ccc925b0e541c98c87040e417a483c0f701110d1e2f58346920b038494f44018be61002425c5f50f1e1d9c1a985410b923e8a235c61b08d5210631784d3252520e642588408ea7246c262891e8cd7371429a884e8b0b2f1465f83bf02ba00e2199c069066619aa2c1c2071bbd12665ad835516d100ae01581b8820713b45a2843f139500ae0158103048b18743374103820629dc0158421020600ac24c8583048a4ed458f4245897e09122c1c9131c0e0d243a94499820600ac2c1842109b2109c24c85f125de32ac960878f0b862c243b38fdb1656098458e4583820600ac21084990be21dfc3ca925f122629fa288c1c9005b09dc094402b8056040c016919f089b3a6c538441d9c2e2bd2015c583120e1444081861d089a) (q (ReplayFast.packedGroup 6 0x2ab228ec351175913e629f8bc889cb148460b4443806a110a0e1c537038510ee2fd8bcc808f10ec02343c7a5ae3c420c6c269031907a61738aee812f025c0f443b988fe1fb21c0c3911b7d04e60bb8105163500a60148dcf021e00a430e81392172315c00b83030602215c0faccf70c2215f209cc381021e00a41dc83c709ca187430989a30ca20b34270919f145e06e409c87591b3225ec4be897703ea25e2272c10f0c3a0e041dc83c7145e268c166919f0eb2117628e92c0878f481401443b9821e00a430e90010fce31ac1818301075f03fc6f743818cbe00a21a0c2131341078e90280fe827327a44f1874913c9012e64a8d8f040e351a014c0290272043c5708987156a012c56c87491586467c26e85fb05c605bc5308d6921f23a44598830c809700a40878ae1156a136402581b9068224ac0f1869d15861a342fe85bb0e5e1fec17d801683c739440f1926706aa2b0a1a0cae101b22b0c1aa926712de3942025c029021e2b8455a85a7027218b44168ac306aa132c025892b090e1c3a025c2e31266012a186cb350dd9078e728868c826b17ec1a0404ba7960b8c00b824b04da0c341894029827204d492f87950ec61e6c2ff82e30052012c0dc8af503c61bec2d684f90ae60ad45538fbb15290ad69de91f1152d012e09c8029217218b487c82b5154e2aac23f804b0e562aa215ac139026a18b487c816f043a00a45308c5724be1e743ae879b0e4e1e5439987630bfe0ad44b78b3107021d241dc8979123a2a5c24685731ce10e0655c8e5b12410ad600b831303260dfc23c41e3a4be1e543bc87630f360b8c0b782ed0df608442d68cf503c62aac5548aaf0e5615cc61641e3a77a0ebc54c8573159104d609c810f03c62ab409a85fb09ba0e040dc8a6105da43e44b782b487030b8c6b442b596622b1c93883af0e5904d6087813515a233a43958ac712fe21cc0b7804b06963a444844135a4be1e5439d810f155a2aec265897f05c629842138d0d1f5e24cc598836f153a27dc1568923069e01dc158813508b9078e0878aad021e0ad4568810f12fe29dc0f183c6868318b458c42b5821e0e0453b40299a1a0ba401441e3821e168c0f181b88273043c1a082b51716261c55a8df902722b642648491982a32aa09cc2b502722ad44f989870682124406c892b09ca109c55244e586a2123c8884491930e2b0c4f98ab506aa23343b487410922121c4d182bf12551246265835521b21a9215ac2b50682139424885a924be1e542f8889b09ba0b9433547e3a4be14f64a2879489230d0415a84e50bf6497c3ca876309aa0b94248853d12ed124617284d50bf6497c3ca87630fc6109c24889748fc70b9426a84e50cd717ec92f87950ec614f687989c889cb497c97285f113c6169c272907313d10ee62d3894f077113964f185fb24be1e543b184d505ca109c4f08491a77a272215ac1390682043c27282b524be1e546658944856b139424882b489f32abc1aa8abc8923497c3ca87630b5207242488dc7128a15cc68244e58bfe278c4f286a5090e25bc4814341821e2b8409c810f0a7a27ac5bd84e5155a21cc26e85fb24be1e5437e92ef098a2b1c21c862f05ca35a400b8329037213e417482a9042619ac16f8155068114f608789eb0a7a043c2fd82e509ba269c92f879322521e543b18adb155a35a40dc8d7f0ef613841d683af283209aa29ec10f16f513962d58aac85ab18742be413985aa043c2f88139104a27fa09cc10f05aa04e4272853d13e62b645e7879511522ad229ec10f05aa04e427285fb0bfe14f48ed81b905ca13746b4453d93c6043c16a813909ca23f42ff893913d10ee62648489280e0d449de84e307be0ee41cb44e595c22ab42ff84e50b5624e456844e5949e13242fd84dd17564bba09cc2d5021e243c16a810f02722b84199cac3156a1d2456c4139821e0b5466587e31072332c09c8e9d155904e692f879d0eba1e4c378879b0e4e1e5439d85ff1996154c29e8a4f147227f451684e5027215cc50f413990661d741a79407072e0e6422b84e700ea04e419942d59406043c5e880d9130e0ad6412925f0f2a1d8c17284d9142a25e44bb899f09960d548f882b503720b546b44a15935a26d42658e349407280c50a861d17a637e460182cd1a7a20b2601c0d914052f4e50a810f15c1280e50a810f15c2280c5e988cd15860d5455a4a03940628cc52086030d4a120c2138a2497a71d9c3cd8bcf9ca218825e4c35506a22eca248c7630922152250acbd314292ebe723839120a92eae17289a6942b043c92f87950ec628545bd88cd084e12462489375154d12469d1849096f72ab42d592ef155a132c55d4a15942a23f45bd4b9786aa15225bdd2ef13ca132c4f14a1593fa28e451684cb25de078c517485b8c5a20b23f1c10f10b61f8c41285f113ff261c92f87951137226c4be47e3821e1f8c5c58ae11bf2461c57347e38fc64c2492f879b0ee617ec0878b7b11fa285417289ff23b627224ffc9ed13fe27725bdd25f0f361dcc2fd84dd05ca2b6c53b89ff8a4a27266b481b8934f35a4517485b97a61f8a41cc8fd25dd1f8e41c9309021e216c3f18e6919d227244d38cfa939336a45a149a7a1ba07246c4495f8c3a390242dc839021e216c487c9a71c6a261a484cd631b1e08046a3485b821e216a47ec5a90b4e278a42dc61d002e) (ReplayFast.packedGroup 6 0x13746ec484f8c0e0a8c9f391aa906f16b42d0872c903b071401442f385ee0bca38dc5f315391b6e722904907264132361c5750f5107561778a8083a707540e980388d1f15ac2bb8d8a8c2f096410088f2835306a444c8201230514d686e81990a3f3a7c54544bb88ee11e421f8b8e877f017c02c82528707236426e86a308be026429f81230ae60dcc19a88948527002c0154099852617ec04c862f08722fc482d836900560e0c42783bf23310e0e04c905b05262fc4015843906d214d425d815d142902662a980990a3e2c0426e842107ee1b6c1a482e7106e20742b240998526137429f8553086e10841c1868f23321b0c04c83f70692403445a86168d870da42fd884f01111a3e14990248707107c1b48425010a10541ea87970dda1a3c1d68c3d2412359495189350e3a1b0c195840300921c6c1c1468f8186198c05781d90d1d269e4d389748c2f20dc40e845085270a4c64e8617106b00dc01188348c2f14cc91984dd0bf610dc2c2cf9b0b090a4e7b6862d0bf610dc1498e390246046c7b68dd70a6648cc64e8039067a3eb2149c5730a7e02242fd862d0a6610dc26e84691c1a33ac30b82930bdd08ce0ec8577036706cc4c9823303b231ac00c4b299652131c59b466b8b9619ac3304b71898a2e9a4c8c1c913212da618580c288df11bc23681b496cf1e543a587fa87cf0f9c31f4b519cd643041c890be967309dc6f54aef925a2bbc1c78e6e966b479c8704b19a3ce0f2a587c5f30bea26d2584cb3104a52bbe70a904894a70f0c8ca4a4b9e2a37b41c88f129473018c0348e7a946f3ef409d83911f7d163e5d7905284bf0eb42c741ad835a097c3d3437185ce0dc2298c53103a6154251ac5f70c564512279c4f301c528561488f6893ff10e431785fb25364b824e9c05f007127462fa8a96937f2a2c0cc8922937b294c36c44598be611624ddc3491a8526ce61384c7189926c64e884c71375269e0e489e09337266c4d984c3137d266e26089b0932f0b9c52a49899f4617242b2432385c60c8a4b1c997098e266a4afc53f21ba131c8a18586927325ec0e489e6889f17cc1a9844e92134dfc4814107820e0d96091836508cd232e62884c7185521ce1a98aa690af17cc2658a5a8e6b1cd456b484596e2131c5c145398a72328228ec53f173e0d5428e481d90d6130443147ed923a131c49047dd9196123498047918c3a39041e98b428b8317044e9437996ea0de2346cad9098e2b0a2c2c62d0d19087e10f80968ab70c1c5d4451ba5a62e441b285e91c3e10f21d7c0ab13790dd61a9835116ad0b5e00e803106ea0fda0a1c6530ca2064c5d44107908a041a044c089001600ac29f80af05ce137c3168e2106ee43e46ae81db02ee04741d74089884a107c0a180890c3a002c16784210a7e00ac0858b090422375c0ec8d171fa63a6c4b84143a33e002c015853f0c3a107c2be8533250a050c16b851b1611050e20f853f021610840a187950e760ad44a2887289ff177c2f489a6875f0b9c716817686f32d9c2608b68839b10e41b48cd102ba073494242b5a3864e0455c409789a629a404b41f59a324722005c2b5001607d430e8435233e0b941bc8c410aae020c2ad437982464e4215ac00b0bf607d417280d389be482a005c1f50016034c2e782e509be0e5c08bd0d3075e0dda069c00b03ea0b9430e8329059a0ad4181830109fe2b7406980a90fba045c1bc44ff95ba207227ec4ff22ed0ad600581f509be0b9415a4379a40a472215ac3970ca5050e92f86250c42180c49c404b8476220a005c1f5001602bc26f8f331a1a338c869400b83ea44fc1bc81f52282005c0c9926505ca137c06f861d0b0a0ad44b1862313fe14fc0ec8c410ae6257c04281430ff2377401b800b009618fa1cbc5db1eb90de617281f50c3a137c2c282b512c6188c4ff853f03b2310400b9201062609bc2b9879112be042c27e88570ba215a41bc8143072e29fc6fc8603146a34721cbc5ff24be1e6c393839706a61fb48ed81b88287261c0a18f2a90af18fc61d9209215513f609981d9062a0d2c4848d2910ae13f44c3496383ea187429f8da282871d2c39d86fd130e258c4c484c3028625144b249ff823a4e42243ce13090e123455c458583ea44fc4ff8585002d27fe0fa914109be0b946b485d108e9215e6a38d631a5232540208a4a87030e046e545858326161418942b5884207d211dc0371ec507d630e853f047600a44fb900d002e0c0418182b503ea215c9e483af8366165215ac7e7075d08ee30e853f056a00a44fb8d5d05da005c58d8faf04760b3215aca150052071415a833324be0f8e51a8794856b27fc01481c5142a14fc17284d9262e2de4213809d02160ad451a879521622c7465283e2946b1d8c50fcccd03710ad62ff925f0f2a1d8c0dc82b51f762a9a50ac53f13fe280e0148d5d05ca38840ed80ab00b62d2a4ffc53f13ef076401449a78a36166a49ccb3918aa122421a8b0e921f16a468348a985c620e244dcbe11ce503561e084d101aa10fc7e48d39032232b45d4487393ca1d644f348399c0a17549424833884a21ba3fdcc9321ad1fb630e8a35146e36b4395475986a632ea396cda918be1d822bcc5e90af11bee0f38ada88b70d5422d468d8a66213a335c21127e117f69028b5088a317c422885c3202d0a9e24482a68b77328c0dc4537976a))) (q (ReplayFast.packedGroup 6 0x420c0ad9087065e0ad4089941521164214224811721120e3c1d18ffa856b04ac0ad9087071a420c1978449022e1a8c0b58eef00920f6c1ab87150e2e1c6434088a715c642141d08e5482b7028c203812b189220d41e5412b874a028c0638927210a4224230805d022e354c6aa8c2f0c8a219c843863f1e3a3bbc0ad80851ca9028e0638d531aaa0f54023812b210a102440283f106c2017422f83671dde45c42ab82e71986021481881171caa41dc7e98239014504ae40283e5210e0d9c1b08ffb21120f5422480c71f520ad408f839302550ad61988117004e0e8c453865b21161c7c249840b0a0e45b40c8821f997a3f620adc39306620fec91f8ae2828f08b4118823920de08cc818412b87523952025d00d0095045e7fd9089027a3ea207cd07704ba4232063d08d2112039407b80f51dde3fec06390831caa00f41ca928901f219e494a9077019a195404f906f045a3a3207cc0f90cf1031e83b825d01ee395403180f51dde00f40468ffb01ca031c842840321120e4c94486770ebe04060be8fa881f34a5483b812b2061031e1cd833522aa41dc12e80f71caa03d4777803d011a3fec6a98d552112051c0808fa9018e0ffc84383e52296198c2498fd923ba15ac9548f58818f05f419a80e5018e377c32c8fd301f211bc4e9410181ee39547fd9089028e41dc12e806301ea3bbc04680e52116143c20281810d7d02b621f911a80ff04041b8807f022e084c79e8277015a15d40ad40ad82020a5410f80ad005626c20adc10100fe045c40486ff0eca18c44dd852305c2150a08bc1b9015b332c15a86c50159035e316934f0f5102b66658101015a035c0ad86c31abd035e0568101043e01fc1bc85e1133609dc06b8f3c815b0ad40808ccb043e01fc1e08c9d02b631bc08b80ad0dfe1d946e385c082b70f0417b86af0b3a138410891ab25623e0a080c1010899045e62584c7184904061dd82b5022e1ea4080851102b6087c03f8c4f13660c8492f84c70f3e14045b74511822e1ea466583c1193a368a190c21f00fe313c4d989571701056e10f807f02b631bc2888d5e82b7087c03f815b064217fc92f91db0f3e2dac280c7110d250c8610f82ef1089056e03f83210426056a190c21f00fe17fc92f91db0f3e33945b5415b843e01fc318884516ea072459c4101999601fc249821f0b8226c44b182ef24be31746448d0f0f2a1e7c270850d080a060437e8711100e200c3579313139e4d64109815b0d664fc40808158822f15c42ba82e10a020c844db85c10c0a332c10f896305de18c46d48837087e1d8408b86751a71140610f8b010d1a01fc3498d09137613f690f8dc687771b2415a43719602087e6658371056a0b9403f822d043e161c3a281d905c234ec15f84871a8d0b8603f822d12be22fc86e421f86e2002c17086e9056a01fc30e862f05ca0eec6958d5f1bea087c08692a50ae61e4c5ce8d2485c31ba415a807f045a0dc406987351b9e00940058d2b043e180c14382131efe13f46cb86fd22ee0b8428081551bcd1cd61e0913f0b311ba62c386e90e6a373c3464735856a0dc403f800b1a562df46af82870c421f9c00b8795043e0ba437e8b768dd3450415a913f06e24a1492f87950f261de489481b9139a34222c3c2b50c5e12fc66a43718e6a332c15a862f09e10c864d589b4843f310c2638c1e822f273c26389b880ff0ad408b807f0f22332c2c380af097e087c15f8370843f02bc17292370641045e3c88ccb1152161a03fcccb0b0e1e4403f88a9022d05760578d4302ba18bc9428e210bd617542ee86e904a501fe3c88ccb0b0e24c4509807f0016178208bcccb0b0e1e4425f821f22ea174408b421f8f22332c2c389311426087c6af800b1195087e5098791043e002c4d986311996161c5c18a130f22002c59492cf02aa23525c1c5230dfe1c043b2877d083a333246acccb0b0e1e4417288d4843f332c10f858693772b4445fc4c715751e466658a130e6a26ec2c3821f015e1e445c188bf27011e4615a8791170707141bb47918c62461c3c848bf8c4a44cc45f49bb94261cd42c3821f015e18c44dd8379094e31bc2ff925f0f2a1d8c3bc866517020f046a18c9d06921f1c5bf49bb8b0e129c5bd48bf8c6215244dd88be96f72de456c4791887e1e425bcc2e724be0bbc3ca86fd11aa05546f290d2843f087c4988ad0843f131c10f4b759842131c6224b47860a038a223c56f003105760ae844719a1087e4988aba81570b9c129824b0156087a509c5f7168e284c25f8b550c5e0ad2509c74514252d1e1738586966f18bc6c849cd897e18c44e68d7e92af255c3494b01950a131c5444303860643aa09bc13701452be65c686d6926315d44984a159f0e472a4d3c0af14c124d62198abe91e7181c17b88ac916b0bbc59c479789b20b94530931716f11d5607686be8dcf06e46fd89a68ccf15d401346098c1218145a346638962242a11dc0910ccd07de06784250795063601180370c5a3f340c681f7018640ac85588b5047507de36f86370c5e178c2ed862b0c5a0eb48be893503da198c3cb85690d3615641928af8831b18bc315862d25ee07ec6ee81f70dce154c34d80c30dda101c06e8091075a49c49518797126a10840348507031a1d5245ac6370c6a15d45d047dd8c3a1f72069c2e50bf2034a3eec7dd1c8122660c98830912b) (q (ReplayFast.packedGroup 6 0x4060cd90f681fb0b3405240f985de226a079c43316cd03b693381b8818f02c449580c70b5a24942b889290bfe3eec074c3831239031e31d8637228a031a073c1b912461684058892b0b5a1814073842101d224a47a1877b1f7613841d68c1b123903a6058892b0c5e02dc2d085f31b2203a43b1877f1b521fb487c890881d316b430287b70c92138421f82e7096a242412f40e7924606e4058892b0b5a181448f85a10be602c4495842112421304271934a81631f5402f80b0818f240c4848340816f136c26884d7123a247c49a8920816302c44948089124615ac05b8925122a23ec16681e7000e0f0c19340b7816224a404489230ad6249448a82cb00562c7c05288fa816324543ea8571124a23ec52981e7000e0b1c8ca8425082a1fc2052c1e7000d02861728d6881371a8c48e407b8372476c47d402d8a1201fc4a184c1123e142403f807b0faa073404d81b912522fc448b8059120623ec484802c8137130448f87d500f6142403f81cd0136034c6e782931245026e260891f0a1201fc2fd862b08721f540e6822906d212fc015809b1246235c0368601124a070c25e409b8982247c3ea850900fe0d9c59089ff1aa101ee48d87530992068c490406d8c421e543bc81b90a4616844818c8b037200ac93386210f2a240c4a287d507ae246c02fc3050ab647aa02ecdc711f501662ba892280ab10cc0ba4053987e3a02026c29d161101263f5824a808b0bfc686404384ee0bc4915403f872a4554823403d8b4a084c14382f28013180430440079ff603e40038fa9007a3d6407d804d210e0ff404981170cb241da003c04d210e001c1ff908c800f4234003908102fe42240269087012600f47ac82690012420c01f8eef008a03a4021804900c60152021c03d1eb200fc77780e9000e4204134817f21120134843809300863954031927b14ce3ea2021c38d007a002484180c700a601b201fc0092106422401f804300ba3952021c059018e0e4c8428c8307e2249c17380a0807f001c840826902fe42240269087012600f47ac80431caa018c01f80ed00ab47d494440438012420c84580c71aa635542058c8307e20e9c1739159085d0026003908104d205fc844804d210e024c01e8f59022e0d2422a80431caa01540048069210a01ec777805f1ac20e84457407b87b6029202fc38d1bfd0156026908701264224003908102fe09a40218e5500aa03a403d4055809a421c0bf8269022e337c35b866d20ed010e031839501da47d40214007a112422c0638193081620c4837805f2106001c72a8063072a03b402192b3211a040411d4007a11a017c8458193018e102c418804d210e41bc2c59083007a3d640638d531aaa41dc1d5880b206206ac6e0823d0dc23bbc0af800707aa0154217405f8092422c0c980c7081620c4837804d210e024c01e8f59022e03b4846826315fa3ea202ec03d071a2d3a02ac7e501e501367fd804d00aa3f62026c0e700ba3bbc058908b07d2101c844809b075a29a47fd80b7079a013472a80ed00bd013602680f31c4200e205bc50f007a3d6408b832b066e0cf4841908508aa0e3c05b40e780ba3bbc058908b07d2101c844803d1eb2045c1f6915b0796420c842832b1ff611541c783a281630fa425881910cc600d48e4405da11200f47ac8117008a3fec074805d2116101c0588fd90962452c84184551f5203ec08a80a50a120f544698613193d02c602a8ffa80bb0eb4073803d1eb201148448117018e03a40c0850f0536067c1ea805d0d76420c93b898f210a0e8405840e79caa039c02f40b1881a456c60c842e80f7336c777405fa10e422401e8f591caa00fc08b80c7080e017c058842f071a01ec33b8719074a031c8449083131e0dfc84240b1807a3d6401f811707aa0fa41f28eef21060e54095405f9caa017c2849089007a3d6401f811721060e5422a874680bf395402f9031022e031c21090771fa64234077825d046e19fc377928104fe3bbc1168f7280bf0e9401e80c700be153c20d842101460dbc69a8ceb087a1192051c3ef085e13541b7406d82a2020a02ac0552111017619b8053074e127a02ac17b007a3d6407e8fa900aa39540768a67028a1ac484181590926452a02ac03d02a23ea47ac80fd022e0a648418cc907621a62021c043251100f66aa8d53014600f477780c700aa017401e8eef014605a46a98d55226101763f280b08093476472a403d82263f640b18ffb00da3954024908300ba028c84480e70a12045c063803d014242141c98ae30cf219f494a86bd033e22840bf908b2102102c27a906f0caa41da050c4d907363e345d0837a807b00f40738d531aaa0f5405091590d12422c35e88a082273fec0368e55007a039c024908300ba028c284811710fe1aec35c92b3252a2b8c05083d521120e4c84291550ad60dea036c0a30092420c03680c70a12045c1d382991f52047c7fd85930d764984089821e80930124036c0e91ff501268448fa90092045c0a9871f0d12051c050908507aa0f6c843915b092601b47ec8183031101b6868915b0146354c0b1806c82a7028c28481170d7a164c7fd4147865a0e3c1be8403211904ae57180e70d15028e051838d022e04ac77783ab1caa41dc0a387a28257354c6aa8cc6824b1b443c440a381463e3472090888227017408281530249028e06380a30256) (ReplayFast.packedGroup 6 0x1dac36a81d921ba15ec54d8d8b03662a24073827714ea08241078e9700ee0b0c49041b3828a017456b857b0aea25f454d8ad115a627a410f81b31b0d087e0a2805d15ae15ec6c5857503b243744be8ad303ce29d41608e9683fb163477141e580ba2b5c2ba8ad1028a2b4c4f4897d1b8e1dac36a90dd0af62a6c10781b380ee068e80d89208137026c569814580ba041e2b88ad68137017456b85750372026c56840e793d225f413b80e6813727a4109853f00ba2b5c4be90dd1b8e12844d08761151216b43788ad90136373c53a40e78a7e27a44be90dd110a371a052ca7512fa0b24052405d828a2b4c30089e900ba16a42d585a515a22aac0dc821b17d614b41198ac51aa215440838ab906924cf202ec14515a6039c0f2807f034614b402e85770366086a0d1c1e5097e068c315814515a618044f486210f3e1c4466a8a89005647ac174931b12f907960a282f515a506c60a281ab81fa002a0d1c9e90c3a068c0a28ad30f52039e0738ad0834716a43d48ad0828b15ac568814514ea180c4f485a919560e0c03f41458ad62b444f4897d21ba05142d48dcf216a2a241748277167204a42dd41458ad643744be89e915a216a430e8ad90bfe497c8ed879503721b8c7b6809904224e3454441179c821f0a083c61d021e15dc6f98e4081fb373c30e8ad3018e4c743ca873b01fa16a42d089e903720b8c454843b158a2ae43ac841f153503f68c381c50c3a031c4d3853f21b9031e6e78aab018e06e429185a715ae2b6440e8eba818f14fc316809915a6031c1aa882d157103a603f92ee81cf43748c3409995ae373c56c925f0f2a2b4407380e903b24bbc014809900fd03a656b862d0ae62a6c0748ac511520bb45558ab91c82267a074c73b0eb243e455c40e78b52169c2d089e9155606e46e7857305c622a456c8a9b08762b1492f8ab90ce21d62063cad70be2154c3008521018e16a42d3862101da27a4555879505c622a43b1873b08762b142a28ab906d6121c0e28433057e05bc3c5861b1f0a0a1415d40c78f8e2b5a05bc437020d02c691487e881374dac440407b822e280202ecd51021d016622c8794808f0114058891b008e248c022802d125215c42bd892501d22462023c91b008a05fc2b58921124a13242ba857712522464087860103ca2f942708059224233b4023405982fe24842648575125215ac49286010aee24640f28be509c2153489392e50be201640dc85a30f110166022856b124a086c5db8657046608744748307008f23ec07e8914808b011c02281ab016e01640168929084201ec04d4045808e246c063857500ba0114492406d9f16253a023c047123606ac03640478362248c210804700f606e2063c929028a02de4948019005a248a036c3d500da24840bf84d5124600b46ec892880db0f5448c806d0d86248a04dc57b037224842ba8923016e026a023c1ab1232011c01680c7125202dc21b8c6105021b1c39840b7805a24a448c80c71242247449a80b7166e247a04dc923035601b448c407b805a24a40d180470356246426f8521005a24a42fb8d6905ce240c2d4807b0aca212c1a4809a80f72484260807f123e10dc11b8f3e808f06ac48c87d503ca24a42ba860d0ae2248c49281fd1bc201ec21b80471e7e136c0738f9b07b2046c00d8e3a83fb10840d5891903ca24a42b889250aea246c02284d51bb107960168489124605fc49041ab8af624a40a2c02d0aee248a03dc92100db246c264853f00f60176491802d0ae224a2022c923005a24a42bd8919123a132c4cc402d8c3a00b430e804500ba24ac0368dcf001501b630e804500ba24ac48185a90a7e02c4036811f092101160a28045240a24aa0a2c045125602c448d87530b4e03fc3d98caa808b011448b82ef191206ac48f84e3124210840a285a7123506ae022861d122e0bbc3e987cf0356497c6448ce10f2a1e7c270840503021c4435793131236097407884590d7d01160058045125607f40f2891e83fb002c022892b24be1e5439d87d51a1a0ba417e82fb19122c34271891912421d6409a891c83cb0b8c1768839123a246c26592d881d3169c4a787650be624ec902891e80db246c2648753124207942778f7100d901ee4cc892480db24a4016c07b125601b4492865f052618640dc85f1124200b43ca86210c4a17142448487123211c421a8f5709c2246c89e891e805b00b40fe81b8805b00b432f892080f724a403689250bfe03b42b9891906a603a2036c1b9125201ec48b806d1256070e2d6941c80db1804076806d0162246c1aa8943123901ee494829300f6373c495407b925239843ca87790372148c2d08601226a071402e85ad09d6164202ec9290bfe240c03d89290386245c92f87950ec6240c10f805d124908de0b18cd0843f240c29f800b24be1e544a285330c32087c48d87530996247446b8028843f18b410f85fb250a247c2608bc31241087e48e84c3250a247a0e1c3151252497c3cf87110f2644a42ff89030b52245c655927913ea05142868920835724a4a0e8916834715c4492419f922236947b2419b8b1606e20c4c5ad0a4a1eec7e3417f8aea19ba0bac5a525dd05a60dc85ad15d9057e10988b482b7438461e81538a5e15420a3c4030ab2427a0a2d2ef097e0f42095ceeb12e1047e4848922822f264459f4115808e2d32089d2232651))))) (q (q (q (ReplayFast.packedGroup 6 0x23412e82051c22051c73d4225844a1854298859483af061c15a856b15ba15dc30a862b0bf2140c1c5868f006e008c297833f0aa2075c17392870b3217620c6c05f030f061c0c685750aee237c03f80b50c5639049608fb7200d06362ba8888830f06342ba856b030e22220c6c81b05ce233a0c3c2371956180443d41178a42243a043d305065100567c682c5002a011c2fb82e5010e25dc0c68117064215c42ba857b130222544bf832b12f214840c3922512f50c86023848b090225d41908978831b3e341628327008d021e2b8857b065900562b8857b065a005c2b8857b031a18348d8801514120e2a00ac60d08ee349c21f85710af63e342ba808703b246c41e1889505ca0b1458d937309b200546f087f8810f3e342bd8575112a18342b8818d058a1be4043901d1a4e11e4198816b1c5a298219bc43f1c4e382a043c5e5010d0cc61f981e4831b18348d885f7031a1e34634432d89e24504043d1b1031a176c62d40158af60b947c682c51662005c8a6831f010e0054269801f27c90cae31a831f0e610c9e1728f8d058a17dc26c89d719e618fa190c60d06410c8e129805113050c86699839d249d0c3636f82d31f990bfe6ae8e2c85eb254c58a83950726425a179d19d223d0b8656e86428597080472442bb990e383a15cc56719d90ad656e8e4d168d0a6e3018d48853313f498d415f8b4a057a140c4c109c64d22134c5a125dd010e303804284c74004419425f8c5e285211fc5330a7108f6265845a838717740e141ab898a06aa0d1c0df034508ee2458f48846f232403f421f867a10346bd87ac841717cc52d40418082160a104c4831c6107f62f987d083cb0b945a541c38baa0ae20d6c2e7126d06ae2d19376834703846624187890209841aa9392820f168433240fd815e1e5a063c05d00ae045c56b8187026625f404c8a7500160b34568856b15a6079c0834099822e2b5c02b8099018e03f456840c78aee015c08b8dcf003102662b5811715ae061c09980571b9e2b6492f87950ec617fc4be805d05c62b4404c80c70372107c6668a9b038a3eec530816f1612114c34392f70619061e490811715ae015c0c381a30016070a0c3c11715ae015c0c3857703562b420c3c921030e045c56b8ad30c02068c02b800b15a2045c56b805700ba0b8c5d084dd048a1f746968e7c834725bc02b4187830e2b44498805c830f045c56b81ab00ad045e02b81a30ae215ec02e805705c604cc8d88187009a045a0c3cced0fd605ba08bc05d00ae15c42bd8a9b12fa01dc8d88ad314ea079c09986df1cbe43e46f04107916e0f0c00340a585820c8a04dc73b0e96015202bc86b0136029402f805715a6026c2b88ad700ba2dec54440a58136015c569856b15a20224083409b80ae2b4c0e1805d00ae2b4c04d80a503c62b645558f6d042217cc2d3811714ea3e0c3828633078a0b9c52a838315ad045e55585a700ae2b4c04d81e315b2045c1e285711c31045e02b8ad310d6026c05285fb193a133c21c83c90b090296555805715a601fc55c856b15a2169c1aa85710ae6045c56b409b8372026c54d80a515ae061c55585a3035a073c55c41ad80ae2b4c0d681c38ad62b420d6c0a515ae015c1c18ad2830f029456b809b0372015c5698a9b00ba24c43ee8ad1070601fc6b98ab8814b015c2b88ad28137015c2b98ad280af154c544805d045a219404d8ad90c0a029456b931d0f2a1e4c3cf86fd22521bc4388805714ea00ac7e38cff0afe16cc4fa93132246303c0c080f10359015e02e8057030e06e42d085a315a224c4555418780ae154c052809b15ae4c743cf87110f2644a43ca86fd15b218145448bb91a1e46dc44f83190b6616d4078818704362b442d38da31555061e56c8a8904223e149f8828510d2060443286bf0266039e16893f680af154c052809b15ae4c743cf87110f2644a43ca86fd0be22b64544886510d2070c0dc8bb91a1e46dc2d985b513ea4c4c3bf818101e216bc359805704224fc416f828d030d015e02e8e210436015a052c09b15b215ec54d857515a202940dc85ad01ce2ee476d87b70ec6253c57a8aab03c30d2440240e7953601fc2008ab8814b15d45688521014a15ec54d805d0bee18b40738ab906a60b9c3148de114aa45141b58aab0e7e1d9c88640e78c5a43e402e40a5951229d404d8ad912fa06240dc862d01ce15ec54d857515a201fc02e85f7228a0292073ca8901362b6453a82f10af6017417390f906160ebc7e6869a814b2664555409b80ba029451a80a50c1617dc02e862b0136194c2bd85751ee20b9c6c8857907e6094c6ae804b15d5026e052857503722aac0528ad101362ae43f08ac5132e0172052cad70be2180404d807f157218843ca87630dfa039c555874315a202940f081b90b461dfa0f0c6150bf218ac296821b0ca634fc328821105d212b416d82850bdd029656b8553005606f405241b38bf218ac2968d70828b168c83040e795ae0174435893115a2017c044409b9286017604d80e70b32017456b857515a2051456989e912fa371c3b586d503b243742bd8a9b013617ac29d81b303ca406c0238077041607840f38a750582183c7e989931bfe07f20d9c0e700ba2b5c2ba8ad1028a2b4c4f4897d1b8e1dac37285a921ba026c5448277047e08442ce40e780ba2b5c2ba8ad1028a2b4c4f4897d1b8e) (q (ReplayFast.packedGroup 6 0x17f40f78b1c824328a490281e081d3022455380e9002214fc08540e980fe0a9a056c07f00220224149800b036218745a980ad01d22d5c57985a70282180c3e3861f16da1e543998d9b07bd03a6044800b0e92281c5788b4905ce180c1dc83750c3e17243ca81cd0ec61bf45b28545038a146412540ad8022002c30e8b5300fe02245ad84991572169c3874011839a0044056812101d215cc0eb40e98b4e06c473090db230e1e541aa81c50dfa03a45208ea11655075e0908011018e1d2455e41218022169c0d8812f1a660e141a487c713d902b600885a7001606c4056812f1a660e141a487c7142102b600881cd001602b45c2874916e502b6056800b150902b603f80110b4e002c1aa87c7186a15cc5bf40118016073404481b10a7e00445b28b5b140e2bc401c8b5708fe34943c99129128204843c184e116b202b45af90e91329004604481b1002204bc4f14011818e07341c68089036201fc2b98ab5011207840088be316223984178879519121bf427084e303ae2f72008c0890526002c23f801103de1cac58941ef928239cc080c4e11c42025a008d309052611fc9e68e211a4a1e4c8948cff09ce13843ce875d1b2a0bc43c1879f0e221bc43cd877301123d1408093af0332097404b8bef118e23148fb81e725060044150409785ce134c0559317012d078651989f9144e497c178847f0f2a39cc37e84e109c628a40ebc4d318e234420e6c00b052602242fe41b1839a075c0d881ef07062b9c0f092d0839b06c40f781d7039a031c11b8c05099214f48cf939512a908de1c181ee839b07bc39192d0836307340d88029045a14fc0ec41b18bfe16a46558237039a08b40f781b105ca136c92f87950ef217ec4e484c116c60e0c5644237839a2fc40f741cd83de08dc92f87950f261de4894827f0fc6015c42484c1150e073421c81b9139a0e0c546427f846e17fc2d48bcb195508de2ff86210f2644a42d48cab018e07c62db850b24f107be03f81d70b52031c97787df1585075e06385a903de18943ca879f0ec61bf43bc871103e212fc03f84c903ae0e0c11b8aaf1b5209c48cf8a6f1616011a11bc0890c2a0c1411b823ba002050a11bc08903722bd41a483f700bd075e06384c100fe075c4248bcb150e07340dc82131c6633d20f8c1ef0a7a18920f7c1ef0f2a031c2468047233e01fc4a241ef818e1234023853f0912009c730919f03d715cc5a141d78016031c0eb86250f2a2514470807e83af12340648046830f0bec4ad418384761d6c4a7417b866a4aa2097c12f09ba0b9c0b882e709ba20a4097919f007200bc21b862f0bb618b45c480c323c2230436586ad030605be65786ec82c3250c01c802f086e17ec306801508ee075c2f3830b043e030a097c8d902c20b9c08d824f025e00bc6d984dd0bf635a487c825f018504be17688ec807300e487c40e7a64e094a05bce21016d00e6017862b0c5a10d431786350d464b7c06189050bb610dc1e99153249d00be21b802f03d634ca017c225046e137401c85fb0c3600bc21b81b5044a020694c81da8073467c0178225025e186c21b85e30c6a00e407385690102410c23440e7805e467c21b8635044a0a7424e80e720860ab47eb846881cf00e42f1861b0ad1020631785e30c36033c743849d0ad20ab40f840398c6a10dc1c3838908c60b9c4678437005e18d494c822506e63e54317862b00722ef47e04039886e344c209826d21a500be8cf822502f604bc30d84370bf609fc01c8095005e380c2f7403984fe061c6998359086e0d9446c811b02de07bc30d85fb0072039c7c291bd05a2020424e40e782de07bc0bd80e682df17ec09782b70c36061c0bd843704fe089468a802f016e3c940b742b7830e10d4097861b05ce10dc315862f0c6a410423192df0186315c17e82fb09e64bfa13fc385030f07bc173818704a60a5413f91f9281d09fe11683150496094c97b91f90dbe1b64376861704b24aec94e9178830f0b9c125827f02f634542b184370bf6276c0f7812f2056186c0c382b684ff089411bc1ef0af908965e384dd05ce2e840f7c4371a6607bc1af8363044a15b43d093d8844b07bc699817b1cc507be26e8d3303ae07bc0578ab083df186c21b872f03d70e749ec41d785ce13746c841d380f21b0a0d9cfaf055234320bdc17b1a65061e68682d082f705ec1478291030e025401c8335204506361c1857c830f0b9c129854f051e0b9c12981db02f70b9c1df414783b64102097c62d21f101e60c68add000a01e46048d01000a39341828add0a9e06b4002818d0a9e043c0c6800500f215d40c3862b0bf2152c9f4836d1e72301c96581d70aee18544808ad7154616f43c085ed1ace1384560847d0ba501e656e920523da34fa029cd01163500162bb856b088615dc30a85750ca214ac0eb90231e7201fc2708187031a15dc0028053043617e49b4855103a602645ff8e410ba5014e10d82b501ea185431585f90bda17ac1488551240a24049388347110605b2002c2b501ea03dc072856b060a18542fc82951f0a08942bf8c6b177e48140d98b1b05523034003822d025e25d438990c31396097413f86eb25664b0c0f581ef000a014c51b8078825f0a5411b81471cda3f7c80490c91f6a433c0bd8559027604ba0a3ca39040a09647158e111cf63a040478146846f28e452590c31396) (ReplayFast.packedGroup 6 0x251a046c4df16c2035a045c5f5018900ce5ff92c08003000404587950c42180443c856b011e00040458795006618842e1925f011a024c47882431025023e000808b0f2a023c310860110f2189492f8091017220fc32f882b08fe122441188bd103d02e605c80938002022c3ca86210c0221e432f80930ae6009a05cc00101161e5404786210c0221e4312925f005e2374241857311850246000808b0f2a497c048888d0002022c3ca86210c0221e42b7800101161e5404780b90c4a089432f88b308fe22e205cc65f0127000404587950c4a12242418d17233e2ae2048c00101161e54310860110f2497c41f865f0ade20ac893881e811f022c3ca80012162210a045c6fd0066023c0488d6b18f20b7c4468e1b1085014e30e8446806b05fc03c4033806a000442380530066211c000925f1b9e223201ac033006a0002029c00b0066225c3018621000100d62b58e6110f100ce4238795006a00cc02982ed10e21b8c0468091102e16a46f4824080a721c442c87791a0606e4399834b0baa014c942885080a7024c04685a71ad900ce3ca8779006621c4681885b037100ce3a58032806b1e5401a85f902fe373c3ca80990e96023c049888d094a0d2c43040358dfa023c0488e5d108500ce047809310b233bc430400d8be6302a000c8870216049c4238035000200cc006808f0122014c161888d1ad60bbc37e870b063227d40458277105606643e6408b900e46a43e44053811e024c0468d9f1e2e014c7f140358066000401a830b16d217dc0478093011a022c44e82eb1ca63f9c78d870102ca059c3be92931ad223c468188f4811700cc000803506162da40478093011a0bbc7f380531e3500d604780931156229444982f7259e1c0c382874f0f7e12948d591511145000642380b90002138404780910116502a000c091000200d405d808d1e0a059c6be8104806b00d405d80dd02ce00040a0810582ca364206ec0bb000202e4302860d011a024406e8eff031e23e423a40dd8c8e023c0488e77108d02e6019888c800302ec00685f725ae00040e684b30c1a08a2000c001001a25a404680bd0ae221e40c281d6800302ec05c80bd0b2e00cc7e7800d25ae17dc04685750ae221e42bd81a7000223e406e86450c1a0f1a06ec5f7250a375474a40018af608cc4b492d701ba30bc111934f0042058c33d8001020a156478c8f0b1db22ccc6328df0820b3b847768ed51de20c5c28f40b9817a023401980b91dbe02342878f2c8177023c04680bb017a3b42070c3e91b0502ee047808d017a3b04767850f017502f620383e901ea15ec21740bb801a017205cc08f012222944778e770117181401ac57110f100ce7b89195006a003401980b915aa4be4305862b0bee022c0c980bb09f64bec7bd916301522c1491440bb8066003401a80b915aa4be427d83e9194d02e697c860b0bee023c0468969197e165c8ca81931ab620c425680a91d863b4c2368fad1c123b2a01ac60b001a17dc01a8f71232a12bc6ad4035806602e497c8641017a02ec04680911ee212c40c881df03ea3ae4082857f00023c1c76b86a7172500ce315800d0bee00cc01a9195001a182c047809301223f7465f826d038102e631580538bee00d60b281670c7d00ce8ca808d012602447808c99132600cc029400d806a3dc4070812103c23264046809301223c040068f1b116213d2006c09303c202340908f2903de265c75e80351e4e32c400680bd017202ec047864702c222ac47288d111ba0bac219813118c61a9a0f7c09303c202340908cb3046d03864cb812103c200d4046809301223c040708c9901be4724019822b22c216620f0c035132e07bc07080df25f20c3c10c8217039a18b41de81e083df07bc10c423785ce4d3a10cc08d0242024401a8ad51952265c173934f03c107be3068035132e3dc42fb81ef1a42085c6ea88f9039a18b45a04217806a3dc4090808f011a3b447698ec90c8e22320f7c9971f0e07bc0fcc2e704b507be4cb8df722b63de401ac9970242183401a80df032232644ae8c9e806b265c30681210bee023c04681f903de103c9b2890b0a0e18b401a91e70162077c76382a9232907be30685f7012602340488cb31e0232648e48dd5095e00cc2f781ef0a0e250c10b85950a5a21c20f7c08d0126024478080e108221ebc0f7887883f328d4205850683df31f40fc8ef68243048467e81ef09a62d520f7c12119fa02bc0f790f9042f01fc42c8861011e024c67785f30e9e4b6c42841ef8aea21c20f0d15b0bee18342aa847b1632037c47c412182ce17dc1a18120824f13640938ae9024304845aa41d79df63cbc2ac8f22839b3e1c7e891c88243024c04680910c5e33f40e68ca9024232ca0e6ccfd1faa18bc0578141205608ac06180e1079d050667e8093012235dc10b8a5d1af9049e0858847102e02340bf88710ae221e429082430fe904867e8825e8217005444340e9833235d2008c0ad025e03a42d381b1015a00440858a1d06a21f1c1c18a50821703a4008853f0216132415340e98362002c14980110afe02240748a1713f228ac30186210f2a1e4c37e86f10912180c50388e7181e31e417587c1043238dc09340e9825e02b606380e90e92004429f810b01d20d4c1dc85c908fe18943ca87630a8a071405686fd08660224149800b036204841738b951626))) (q (ReplayFast.packedGroup 6 0x15454e80db1546009c54e80a9003101560138aa30be20a4c02992e500aa1e242d081b880ab2a8c0d889e100fe2a8c013802f0525009e08788911546043c0a3802702c2058c26f816505ae03cc0b382e7034601540ae8a9883472d4c5bc8bda80ab01fc55180530f2a1d2c39d8055176601fc55180530f2a1d2c39d80550e562ae20b3caa300a61e743ae8027144a364c50e8a0502ce286c0c9c4e31bf9059e07c8aa281e7137c5518053227e0b9407980af14c225bc12340f3944a286450e928501e6286a0b1caa3021e05840a380530f2a2a740b1802f142e116450e41639546043c0b0805325ca2a742f8807f0f12169c54a4161828e014c3ca8a9d02c6011c06c842102c20b9c4998257153a1bf43b18131152a2a0433587ca82c3009c2548160828f2a7401381b10b52058c552804725de036454b84cb02cd043e030801881f7244c06940e39286034a06dc035003103566a680d4815b02b403f845c81a7197c06980ad015201fc01186130ca6194427080610b1209b47b68b7d0c421e743ae920501b6107c0c980fa81a7184c32f80d30ca213840308653060e400418280530f3a1d7403f810f15722c340718512821f197c087847f018d043e309865109c2014c3ce875d0cbe01fc07dc513018d034e01a80fb05ce094418282e701a503ee2f8865f00fe014c3ca877f006a288a069c2b515ba393405382d9035902a6011802a812713641a14061800a0182012c581012638947844023804a02c401140258046034c011817f004600d4012403381f60882012c023021e336410d862b105a15ac2bb807f004a031c2448032804b01fc5108b2480470c0c01189f7240a008c0548dcf004902a6172918d015245a2071c489004d008e17292050c5606d400b830101c617442ee8397228a166471188670046029c4c18c5681c706d400b83011b9e0b940d185cf1c42051c071802903a632dc05381e483bb461431241b58c26005c0ee8029036a373c18081a31b4e4f243f841dda40a25748df8daa83a73574014413985ca04e479941b585ca09420a3c01d028d064e30e865f1739062e32984250fe1033613b82f30165023e0c581f4800b1b0c0c980b1019a153c0bf808f000a00aa047c6c3032624c42ba857702fe02d41228aa303722acc7208ac1159a168c0474193926203342a78577016205fc361821b18d608746178005061101e603c8972830b29f40f38984819b03340bf81d2819b15d405882c90aee03340b5cdff0fb503363ed85770aea0b9c5d0816b030902c63618245217200d431585f91542250c43785771f6e005c9e480cd1a7e02c40fb415384b2064a066d02b1b4e262a05ac94300b501e67518a6a80b7018490e817f00f200ac2ba888900b602d41af8152816b184c21b856b0aee2b741c5847680b710dc309862b0bf206d466b805b03ba119a02dc05b0c564b82030c0611a7e0d1405a8367121902d610d852d04661542030c061043605fc63580790a0a36ba030cd3f043605fc2bb80b503fa018205ac0b5019907f61f286452676088a0f5c0530f2a040e2f8877e813f10d44fb4053813e040c98e8053193a07ac0fe8421066d07f62358c9d27b210848ad41eb88820cf49ec410380a610841158235013e497c0f5805302fe1894081838317ea08dc5d28bd903fa2eca11bc48317d230a427c8d44846b027c029817f0c4a497c54e84831846429c7039023084205ea115c57303d74c7404fc65f00a718740f5822b013e07ac11586210c02497c11a81eb00a608aa11ac57717a908ae115802f0c4a1884300925f046a122411b857314c606c46294237953a06c45124235988e06c452b422b8c4a1884300925f0c3a2f6c2b98cdc83d708ac06380790c4a1884300925f08fe12240f58bb284571894063848d233e011a0a1c47d1095033643780cd0c2648140a18e8d01b61942000c0010ea9010600080408453000435f422580020a7a110c0010cb1074600081d0843300048f44217800236d20fac0011ba107ce000865c83df000434b41e1800216ba0efc0012641075e000927a839b000497141a780021ed20cec00123ed064e0009256830b1c240a6804682c7058c4ba81c902ca06120b1c18502ca0e0c0b14185952e1a740b3c4211529059601789e082c716a41104161944a285c24d8a18828305fc2be404999da0122098c4ab024f0d444394121869e2c1a062c571159102e63148046807f00540628641017214fc2b88a8713ce076449c826b12f61dac13b86d5007e083a085c60b0c5617dc170403f80e2413401f86da820b0a0c8bb40c5946a0312064cdff0645031632080b90c1614fc4a180dd22ba0314064865281bb0e3432f80d701ea406c31482e70fb64a1c07391951b6648ea064c38d0191035ea0a8f7081930b0c56e82e70cbe10bc07a82531aba0bfc57540c5959e182c05dc0151c7502e656780b90176009c2bd8acc817715dc3338bba81732a6405c857701750096012886e817702ec064800b158d02ee6e78bd0817302e454c80bb0aee2b1a05dcaa90b4e14fc05d81f30c4232ac3ca84730ec6250c1c1826a81772aa42d383c5195615cc6c640b98172009c4318a8700be02245968573186e31d44e040b98aee2a6204fc38d0031024e2c0858d046a4112048c00102fa03ec5c98dd10d42498494a86bb013e09cc0ce408f8866) (q (ReplayFast.packedGroup 6 0x2e8c00980cd084217c455685371275033600082e31746004c0058421026a2ab44978aba818b43a40cd8ada807f031c244802315c20004172872b0e8a004e0098015150e004c01f813c8093026403f847d08ad00fe0008049002600fc5678a7312f60314314857b008a009c03b82ef019a279c1738ae90fca01340dc869b0ae230c410a40cd8276467434940c592f6004c01f8acf018a06e406689e71272057a066c0c50372004c2bd812f004e2adc03f8400818b0004009862d0ae22b2406289e70686451487c84bf1552082c55b40c5802625ec01f8acf05de0a62024c97b002600fc56780c5031206e4066829505ce03142a9804903ce004c01f8acf05e20c5418580010c5a451487c83430a7e15ec5a28131211d03160628012819b004c01f8acf0ae22b244f3897b12720332016c48b004d004e0098acd159e034c4a180b51226058a009c1a100022b340168013005618b400887e513ce2b340168013005629cc543897b04ee07240cd813680272b3408381590362004c02987950ec62bd4666822d0ef205d44a583d70842068a0acc6410d862b1a083c10702b2004c56680530f2644a40168ac7150e24c40bf8c5d24f22aa402b850f0b4616da083c15900262b3402987950ef21d8c2ff802d020e2bd41a4816115522a1c8f893fd156e381c02b4161802616840238acd0bfe014c3ca87790ec60564083802d03d6058445d80d9257d058656681eb0026014c3cf87110f2644a462e9313283a49e40f8818104ba03c42d8885d045105660168a0b00262b3402987932252190462e941d24f216b452381590a1e16dc223816082b32b34009857f148605fc0d48a4480272b34029879f0e221e4c894879b0ee61e5437e82950bfe00b40d681d11416209c62e9313283a49e40c0825d01e210140d381df0f4e48f400981af02b248820e8cacd00a619043d48ac703a21e540d88945084211ca0e8c02d150e06b44f38acd03420e0c029879f0e221e4c894879b0ee61e5437e82950bfe16a40d880d91592011c3498c5d2626507493c85b3230e065c47f818104e6069a0d0c641034106b609781ac834f0bbc9f882df0b960a3414581590d6a1acc3ab81a703c216e40dac0690abd06b60028acd00a61e5437e8763005a2b1c54381b9156e2de433582611551068e51481c9135100b60d1802d0aa614fc0d68da3034600b42908acd00462b3c2ff802904fa474a0d6c001159a068c016800b035a014c3ca87630c5a451487c8ab70e862aa20d6c001035900b600081b5159a068c00580530f2a1de43b18023159e17fc1728ac907062adc4b7802d0d3a2aa426f8107139106d60008acd034606b6005853f05ca27dc0d484df1ad106a602987950ec624e450f41a3959a008c0d0c7a9158d066e92f87950dfa328c7c1418b889e009a0b3c353004d05963cf87110f2a1bf44fa931324ba4fc20b1c9e703622b1a0b0c63104d24ada09fc3550a8e08f209ec575158d04ee0e48bf8801b17cc2d3800d229215948b386730b9635ba09bd25f0f3e1c4436993af15f5044e383875703de086403382a081df03c40c0819c8003000407b83ab000237fc042804f199d01065c986831c0100068d2839f0002044c09b842102cd00060008027026e0e542fc85fb022610841b78ce702ca348c0be81611b86097409f80ef082217442768c9f1b760ffc0e882170082356414a82b91a8104de6368c810002326c12e806502ca102c2e881130a1213b42108c73193e03c409e817d19220ffc1144113a256000664a81650bf217ec8d284110002363c6df836f18fe0cd465c83d5196a27ec9098cf119a6058c09b8d468003363c8d28165082218e42fc863b0bf6000416b8421031604ec6c583e911a6154c2b38cb51ac606a40898d46827746940008cf11bb6097421283d501de17e42fb8dd3065e15f41ff81650822154c2b383b51ac6162c1328d79113236c2000c02702ca4694208806309c217446948ddb19e2097409d817d033614242768c9f1ba60ffc000419b8bf217dc2fd8bd700fe07744204167804e17e42fd836f02cd062e2e8818b00be36820b3c381072a0e4c6dc41638ace058a09bc239026d05962e885d708e9058e0b1816518ee08146984165840e06820b1cc811a6e080c6a7416199020e546c2414797161dfa02ac9430031009e02a8027153d028617784e30c6644ec45682810e0a0eb42e382db193a066a013c571004d0156050814700aa043e2d681b880ab043c0a381610142181402a80270aea1c6c54e81b90b4205947d7816282cb009c2ba871b0582058e0ea91ce82c329b40a381b902c202844ba8189150105862a9810f05ce01244ba80a1028e009c2fb834b037229b454c81e7061a20b48a289d116e22a520a3c0270aea2a74316810f028e2a5487c8857152d051e0fc8026821f009c2ba8055153a25d408b89e081e70b9441684dd063e1b6202ac0550143009c3338aa480ab009c00a805513c225d425f80270bee2a042ba8a9d03aa028430280db8c623b6c396922b0f7208043b88c12814316b417389c880ab25d40138575153a015418a81d5053101560138575153a25d46e387610eee009c2ba8a9d097e17dc5408b63014206e2013caa3004e015406d8a9d0526014c3ca87630ef2287c12b81b90bfe2bd40798a970262041c37340f39492014a06dc17f00ab) (ReplayFast.packedGroup 6 0x22a02cc61d0706016421a805d028206c202ec059084200c407c815700a61e4c89481590a7e277c4f98a23020607c402e40598062055c029879322520564076818d00b100c607c81590ec614fc2f880d309ba059482d8031145e214c3bf4031812a00c42108cf903620d2457a883a82cb055c02f816482ef10e46008ba882cb03e40ab805325ca056429f85f1145e059422c893b00261f5c06341658a7e03e451780d3070605643b18aaf1eca278c1a48e07036103e60bb816501f201640ab80530f2644a40ac818d836217c44f988fd00ba07c43bf4177838603e680080f882df10d40c640f982ae059407c805f036227ca07cc41f02ca06c402b89df0fba347c07c801282cb10840ab808b0fae18540e741578a7e055a0acc53f0f2a014c0abc03f084e0042076c0fb0115016600881b1141a014c02c8a06811705dc2f8808b233e0e0c023815901da277c5418157151905662f88ab513e62b9c0abce6125a24b940b740ed82ae109c2ff853f004e00fc247835100a603b487187950dfa19aa0abc9e3109a2abc1778e61230e4b4414c8c5d1912343c0e581c7032a065c21384050b5a16d4013816503be0d3414681f2811705dc0458a83156a0bbc0ac89768117082c0458a8511b60d5401390db0ae62a32045c5f1039a1c2c38687110efe4b94045805302ae29c2105cac306aa132c22841cd8416073497784cb13c9082e29f81ed884e00fa0e6c05325de1e543c984cb0ec644a442a92792626507462e840504f209cc0c08427039a009c3ab894f277a16e20bbc5a70b5210844f1416f869224ec6f1801282b3497c3cf87112636278a06cc5a7172d02de2bb84350be2004c05b815901b225243f9893a82b302dc2bb84350be22fb43c483eb0fe6004c2bb84350e9a2e4428d84310bbe17a43fd81cf1715055e178815700260a6c37f87b91ca6125c8db41578c06352414a831500560bc425f86ff0f72394c7c191b702aa084427084b682a711cc0f541398a2e2aea07eca3501b9039e7b380c6814f021c172862d0c5618bc31a8013014e0ddc12580e712de0c94194890519c62ef41e78171029613a2073c0a705ca094c59882e50dda2be462c40a7814e18bc17283250c56021c4b78905177a4792053c0a70c6a18bc1728325166204e2053c62f0c5a02c405380c303da0b9431a80e7196e05da053caf902dd021e0588087002a03f400b89a31f7210a420b81870599021e00a84d901fa0b9418f87970416029c7dc822d062a0b3400b8087030e0fe40ac86d7171a1bb436f815701e2054a105c4d9093a056207ec2e52036036421380b101fa082c15e8933007d082e058842701b203f41b781ad0f2e37fc38e42098c26481413181ce84070b940d341fd8c5e06b20fcc2e7036d03de8798efd16ed03ae22f89fa8067414c724906510fa241c2018f5102663e840198ff0810b01c48ec89071bfe03dc042820f02663b9402780eb1ea211e47d08ff1282a05f4284852883ef27cc4c38a7f1526222c5734121960e04845ef41f583ea07dc0fc822f20be0e4c83141f9a17a0e4c5a841f783ea0e541c88b51045e419a0fac1f703ea08bc735838f1ccd07de724822f1cc907d6725838f1c9d07be17a87f916662bbc496838f0595000600083e68127000404941e580021e320f0c001043d0776000834283ab000459a41a580020692025c0010095074e000856083a3000490541cf800211120e1c001181906fe0008ba2836f00043a241af80022f0a0d6c0010fc906a60009130834f00046b441a380020aca0d0c0011ab5066e0008f1082eb00048a24163800206da0b0c00114f5057e00089da82b300048b9413d80020cea09bc0010c7d04d600085ee821b19a406341078b360b440e14055807e187402a80d30031015601f861d00aa016c00c4055807e187402a403f820e04340138097007e04d40008011012600aa09ac13514e2022472c81cf14dd04d6069802b0afe180c31080890f2a1e4c3cf87630dfa1bc438888fd026a0d4486d910d0a92172c124882106320a8c3c29122826b180c310879f0e221e5437e8763154e0d4c2a4827113c5043604b8011007e00ac09a813701122b2c2df810c826f009c04b803f150a0d4c2418011026a1f5c09b808906de1a945b287d70616250488441378bfe180c57f4135804e025c01f8013020e034c54284830eb21d043ce8d25224a2bfa083c097002200fc01581070246046c044810d9c0e270c675835d1279041e04b90a70021025e01f8a8b007e025c083802b0002184c21b84dd0c5a355c697924f047e11d408d833502f648cc2f780bf022a06fc7b6410795c229dc01f8097020e015c3ee8ff3233e26fa083ca7705e200fc30e8097004e0364167830b008e123c8784097807e009c04b8a8b0266034c4368a7715c22aec1788483223a3d147398c670f2a1e7c2708181080a1bf438893af01e2097411484e3101e004a062c0f10339025e0698ae1008e29dc01f8027129a025c0628ff30332015c55d89eb0412108455640c5807e2a2a04bc03f1516000401f8027129a034c062879322521e5439d802b1fe633fc0cc84e11c42025c0098abb09861f1404d809310810336000834a818b349494b403f804e002c53b803f00462b844bf925f0f2a1bf406689eb021a03140dc40cd8002008c0058ae124be1e5439d92e505c6)))) (q (q (ReplayFast.packedGroup 6 0x15cc071400180022b7a074c001030901ee000807a81cf00040b440e380022b9206cc001238d034e0008d1a819b000422540c980020af205bc00117ad02d60008a30815b000434a40ab80025092054c0011111027e00088ea813700045f3409980022aca04bc00117f5022e0008a908113000453e408180022b02037c001102101760008a3e80af000441e405580022bb2029c001135d012e00089f0806300044b6402b80022612014c2e509be0742011c001006a2992000c031005200ac000808b1405002e173815c8003000400980230096031c0058a8b05de3d9a025c04b0051008e005802315c10006005802315c2002c545800b0002015c1778adb21d232249ef8a76805300c4011800b15c200c4000800b15b600a48748056805300c4014800b14ed00a6011861d0f5200ac01484df0406008c005809b00aa2b82014c02300a61e5401489f700ba015404d405d801617c463d814680ab014c3cf871100ae002c054403f886a15f2014c4dd0056080c30e80230f5200fc21a8028807f187401187a900a61e743ae92e50be200fc0098055084e031c334881b171601743f9848d01d2026a02ec02b001604cc05b40558c3a008c3d48028807f187401187a90052187401187a900a61e7c388879322521e5402b85f10ffe109c063806f0efe1fcc044809a80470004015861d0046034c071803f0c2a18b403083050ca215f40e08435039e12b43ff819b020d00fe069803f01c6070c015402980020b52008c4e300510006000856b001615cc04b400180021864015801100aa108c60c8e1c80ab0004025c093005500462108001802200ac64e804b0c5a0b9c000404b802200ac6fa801300aa3db42f686190ad6031c0d0857323d6009c244872b013d004602a85ed00a61e7c38887950c3215ac01580570be2004402589f71eda06848f5877f01562e2a025c055005615ac30c81b30016017415582e7034e3274148828f0bda18b420385730ace10bc07a80270192094c025885f013205344df871280bb0b9c0d385330ad2134c70e401180aa0a3c2b584bf0bda01fc00880530f2644a401580c703c601ba02ac02b00aa14cc31687ef02c2186409a843100ba1084063405d805614cc00980d300a615ac0058b6715c10156015862d0a66058430c8135005614cc64e8d4b1bed00ae02e86c3005500fe21a8054805700ac210800b007e020429b800b0026014c97285f112762ab2040c00b00ae0174015862f035a02041728ae1092600fc029879f0e221e4c89485090016026c989941d13ea49e4349827504f610140c0882f044902ae005809b01531a4c4f5409b80162a2a040c1bf005500fe0f6802b805600fc04c802b007e014c3c991290f2a020402e809b0152027c0058b79151502a62f880a90efe01be005863100dd00ae02e80810056014c3ca85f1007201fc3bf841f0153002c29b409f80162b8204dc00b025e03344b78099002625443958ae080570b9c005802b019a004c1928ae105d2039a044c00b0112311c3498a4e8113002c9fe8199063a297a040c08100fe022451181ea8113288c05640818016020404b809f005502062f8805325ca031c0408bf10026288c334408180a61e540638793225201740408435004e1224511800b00ba2a2c00585b715c1020600585f1145e1dfc037c4c9254207c45ae405d80ba03ec063405d81a6250c02e8a2301a601bc054830500a61e54972800b0be219a43bf801311c605da037c0a900a61e5400585f1145e1dfc2648aac80bb016c06940318062187403740578c3a015c02e806f816a1ea202ec00b12fd015e005897f0063034c75240298d5e004a008c0810051002e008812f0015004600580310526024c00840318062014c3ca876300ba0714666800b012606e2018c0530f2a1d8c02e81c500ae00c403780d9150600c402e81c500a61e543b1806f01b2034c55a805d00de014c3ca8763038a333400580c708fe06e468f927d0202004a037c05301121e5202ec0530f2a1cec02e80270136004c3ac803125ca17c40378aa6813707e4005405d884e01fc018805d25de034c199405d80ba002c018805701a6169c2d0809b03722a9c04c8a8308fe49f427080aa8137169c55a405d81a600c402992e50be2004c0378ab50be2014c972806f00ae00c45538099150611fc68f4057806200a400582e30062015c02e85a7013606fc0a9409b80a61e5402b808980ba116455c405d80622a9a02bc1c5001600c4029879500ae009c02e835501a62ad417181b7010e25bc0098099090e1caa02ec7630a8a152429085a72765015e00582e300a61e5439d8763006200a40e28057034e12fc093854500ba1724642405d8ec615242d38aa680af0f8c0294031806218b400581ad001600c402e808900a61e5402b80ed0c8203e4081809b01aa004a081cb79150903e629f861d02dd03b602e8057001600c404480530f2a14fc30e80ed0026026c07c816f158503e6253800a81db129c173888f02b90176018800b05c6017204dc4c108fe026a018c08900a61e543bc8763001606e450f85a10a461072005c00b037214fc01889f701170b9402ec4df034d002e02e80130062002c02985a125ca17c408680310016014c3ca8763199a0714210802880bb03340184059896a004a018c53f01f2288c02c81590be21dfc03f80310842) (q (ReplayFast.packedGroup 6 0x1a7c13b851f16ba0d3c81940498bea009c58b81210092132c2d58124806717d459d8a5918a62e1c5fe82f10f610076210850923b2001401185710d820eac405867b004200540fd801d004e15d40388353007e11e427b89ed102a072412a90470066417a01fc67b009e0eac4eb880b23b200fc72c8f650ed61b54024c12b010900fe099807103ce361c83c8f5b13be09ec7d587391ff900c63608030806b0d4c78f40318cf6013c1d58dff0c1a11dc23c843f0816457c28340258ab240e2011c3ab101605aa002c62913ad000e0028003060a008c33d91951ee2007447b40238062008c01a8003060a0704002857b004a2e6c3058651200215d40ec80270cbe18ac02f80bd104a073c00383c9096206940b692a903dd00d60188003060a008c002857b0aea009451784df00be109420a80d107ee07fc3148fb302124f62018c0050aea15ec013862b02ea03744a180050c562d540ba82e70af615d432f80d701ea46544e28c331aba38b40f440238006197c0638023000a15ec2ba8049004a18ac018817512862aec3148027008e2a9c0c18abc806300142ba803112fe0014011857500622aec31484dd009215ec013831513d6011c4df831d0e1a1aac96a8148806300c402480050af6009c31480470332122c03b89071c7900c62f98049000a15ec01387f70c52011c392805f12ed008e002857b004e00c423e865f0aea18ac011817505ce29540098433089201fc0a18947155900c632f80c6804700142bd80270cbe01242ba844900fe031c0a185f500b627ac89c80b8800b009432f80e30006001401a80010a4200fc224807f0062000c0028053060a185411d8022807f014c0018005006a000401280570b5200fc02e4057800a000c01a80d9004a038c00180350cbe00040298521178a00fc03f40538006001401a80b50132000c0028035004a038c32f80010a4203640294005928602043158175000a000401280e310ae0262024c0490116373c001404980ae012405280028093015c4a1862b02ea15ec013806b06ea0b9c0db8013150a10cc012865f00062a34541806d009101ae2ba8a8a80af15d400191b11516197c01285750af6000c18291b100d631ac02b81c1075a400401380c7134a017c541405785d2147c0ec8227101a2a2c6d487610ed61ddc372897313be06e410980f7160604a481e8241050a0ab404e80c10216156402b406b804a2a32030ca83155e29bc44589e280b700ac2ba897e80530d4401340078bd239d2001c0070c1602ec003857b0c160094315865100c211dc01480070af6182c32884af000637fc0b64003800e016c01480031f1900a6003857b0c160094013805b0aea18ac328806101fa294c7c6806f0cbe052c035847709fe18ac01381d9197e04740b1843108da07bc15d81f5005101be02d80070c1610dc5c88e3a80c3079405f405b802a001a014c96112d6259455f8966800f0094647805b004a038c074800700520b2202dc099004a197c03785771b0202540378061000a15dc013805b0c2632fc01280e301020d3c07480d320e2153c816409580de0184002805b038a15dc01381b90cbe031c04089ef02b63404009406f804a038c000900b0b4e025406c800900de00ac0448dc50115025600085a7004a038c290865f00a7031c2648bc4804b00942b58053012a15c400080d9041248140dc80130a4633343b087770132034c0a2409580a615c40044053804a078c012856b00a615c403791770cbe15cca0a80f5000206e484881c50fb501be32f862b21f201fa029c0530ae202a202bd03f1dce08c482440538ae6014c01290b522ee197c02b864511ed015e2b880d903b242d472380270c2218ac0158fd300ee158c2b380470346163c19c80eb02a1014e012857101b215cc85a82c900560ab4154830503b218448bb85530cbe18ac320941511ee039415880531c8a40bc7cf904f00c6099c0be8a4d209612b40e981d480a700940ec85710ae603641648295216a0ab48bb830511ee015c32f941501ca0aa416880010c22154c315805319d604f408c814e80a7009c32080531c920d4404c4053804e01bc7d08f9d06a20814029406f80c6009c0be8787207640cc12e8a4d06a20e4481b8053166612b40f04057804e0dbc05b8fa1208e40cc72487871fe1009604a90b5020a197c3158415084a15c42b5883100023db40dc85a10a4600942ab824f00fe00c606c8bc4804b15c42b58001020a105485a842510623db40dc85230ae6197c31e80251752027c16b900d00de416c923801300ae130448740258ae2041420a90b5084a20c404a857306020c141648031052e0094126804a806315c418290b506020b241378105082a1094418856b012a0b9c0ec80251fa600c204ad0b5020a02542b8879900be2ea41f4830104de09b464e82c903721b74015409782aa2062004c087014e05d40048645185e03e44b78017025e02c406481f90026009c000857d012e06e407f8312812f2bd43b487370e8206ac04d937d012d03e6171812f001224fc0268731026e011c01380b102ea2d140648e8f00ee00aa004c009037215cc07182e3034e137c09784bf016200042908099019a169c2b240098ae6038c20c842b01f6040c00480b100020b8c0808bf30ede03e2081d0b910dd0406071857f01cd03ee85c81871a1903e60748c1281db) (ReplayFast.packedGroup 6 0xa62d48988803f000408b857514ed006600a82ef2519005600a8000802715c40004005800a0002008c57b0001003e00780111d0a01bc885401180be0214744400fa2123a0c03b910480133e3400040078b4e001a000c00b0001001e0148bf68003000c007800700fe000479c801100aa031c3d5875d0012022415f80870326001c17280128013003c0638081000e0024025800300aa3ce4008907d11e6007c0dc4013807e012409b400f800e05fc00481d901b2003c0098cc1035d004e00384d905ca05fc004800103b20364213887d0db204da000c003000e002400087a903b1000600380090056006403f804b005e00c4000811701da004a017c007001200ba00cc007000605fc04a8d3d035d004e04080111c82062a003c08b0026000c003804b00aa3ce4008807f0efe1c2c01940138102022c00c8f3900060154177801308420262019c6930055004e001805502fe132c00984e101350066045808100063ce40088055000e0bbc02580190066132c947802a8067107c04c401982ce0064000402f806a036200bc4c3002e01fa00dc05d0f89002e097803903b200cc00d8039005e002c21b812f233e0da40018425010600ec41682cf015a0c2c06c90508077000c36c803b137a1a6a019c02f001600f43228c2f0006010426e82e500660c4c43380c3026d010601e802f185e1914001800b0622006c01c812f233e011c16780ad202214d4828403d8036002c7038913007a04bc64180550082012c8cf8b2e807b467c00d800b0c4500ee03d82f700a900e6017801b003100be2bb83850036000c071803901b2076401d801b00720004290800300161374101802e8077006c00582c9061602b4828402f83720224025805501ce00f200dc00b0c1a467c05d400b801615d400580190aee002e26e800b0c3615ec6ec86a306b615c421b83dc8017002c6ab8123023600bc01d8d3306b20d24054801b000606e400080d91a160234015403b8016467c6ab802f05a2011c06c81d9229a025c015400b9a66355c21b800b1ace00ec1ce817a807700bc8cf803a80170b940548d570236002c027803f026d002e172861b005e10dc06580df05fa064487f8fd708ee10d41ad800b02be02fa027cd570236013c0298f3300b2238402b4059805e467c0678f73007710d401d404f85ca00bc7038bc11b3a013c641805302e500ee06c81d901e5004e003804b00aa132c00887890e7a1e3c3b387a5254a0f5402c817f0076000426c809d037202ac1f0918905be0eb4009409d82fe136400080110f1e1d9c3d292a50406022c335854081370004008878f0ece47342e18540807705fc00082ef0116003c06c803a810f031c71f808080830224178808a803f01241014017807e06a2009c1550025003e08884d905ca05c404382af001e04dc0c891cb003e1252007c4d902220abc0438495003e080c00782e502e2005c0c780530081025e0368e46812b001c06c40918ffa01dc3fc408d800e012c04580550a021daa02cc17f00022004066404180820162013c399004d02161c8802680ef0e4c013407380e6009a03ac075004d01be1ca802680db01dc013406b890a009a02fc38f004d017623e802680af124c283405389264722009c4b90025013e27680128093134c0094041887e004a01fc62f002500ee2d3813e8067000c620403180061ea2005c4db0229001e02a86c3201600240458007018e002c00ec1f90025002e1778011098222b42e28030800f024c00581b901ce038c00380110d86402c3c787670d86000409780810ae637ec0134007803a18bc00380128017002404580550016031c1778db70359002e00580130012022c361900b00aa00441778280801702a401d81b903fa031c019800b013100ce264803b037200fc004808b0d86402c02a8011006500fe02a80110b8a181c302808901c615cc64e82e701aa00bc01383ad037e02640408a8f018d00ee317800901161b0c805800100aa0044177801d0efe1e9483591cf0f6e4a941d6803a803b08b40d6801d00fd00ee32785c709c2025c16e40078986001a019c2ef239d00c6050860501c500460188033002206e2018c5a50b461684025809912620002008c62d011602a40018055006a00042d485a7009602640d682e70016031c0098011000e137c057863108663f2c018403580061b0a019c00905ca012c2d485a50b5600040dc808d013100c625187510e9e1c143de89d880231384008401d825e012a00cc0030031001e0978080800b476433d804f1ac2001401185710d820eac00180310842001c4c08575104a0edc5878015000625e400e89d5131a26744d6860505e2132c99c91cc803b15d44128f8d0c4e13345cc8bf6800f000c2ba8005004615c48ec86c10756202c33d802100621084284801503f6007454280330c1a11dc23c8007006a04c401f4035983e308c0c48b22806728ec60e81c904ee1474823401d800615d400280230ae247641d5880b0cf600840278031084200540fd8dff004e007401d804103ce00cc01a89ec8083048477590628077426c77c90031ec23ec41a78040803b000c2ba8005004615c48ec86c10756202c4eb867b0042013c0188421002a07ec099803b1bfe009c00e8033009227f45168a0f14be079c1a7869f213a3d6c7798fab1ffa09ec2d980908093009c8ec804903ce))) (q (ReplayFast.packedGroup 6 0x2af400a8dc6801b004c003802300220004037804700da059c00b89ed00120bbc0068eda802f233400ac6cf0275001e00580110002004c0038abd002a34141738016802b002c0378047157a059c0358dbd131206e42d3802c800f008c17786050012008c76d87bf0e22001c000806f008e17cc8e7831b0b42066404181b8801b002c00886050a4200243dc87710aba1efc38887b70ec600040378047004647fc98981990402031c2a284210261001e004860500460bbc06d400180060054003808b0001001e00580150a7e003c01180110026001c1788fc70c0e1edc3dc87630e761dc44888abd02ce2bd40dc8019018e10840068aae8033002c55e801b0061001e0058a7102ce29e40038dbd14de00bc0dc4015801614fc0078013002a01fc00c802300863f1c01089ec8033277400f8a78802b14fc00780190842002c3188011002604c400a8d050996067c5384019801600440098421026223f400a80110026001c00c91668047004401180350091008e009804f0046000c020402380161484025805702ce008c01d85a9011a15243b487290ec21db400490fb007e01bc023806d004d008e0018035008200dc009804f00220094011803e806f002c02481b90096004402b816715ea1d843b685230026013c04090fb004a00fa019c7c500390096037800b008e012402580570022059c036806b05ce01343988e8f026e149c1b783f5138900863dd8910801f004c0048adb001226040078009004200942d385a1037200b60178aae800b00442108005010e031a012c5f3007a04cc3038009004a0bc443a80010f4a4a448e686910de2097407884050302075c08992610b724244100918105420a2495640018c8212fc02980010d360b4c33d40258012013a010c009001e2604027800905e227b42d480b303922ce438582110ec643cc0dc86610a8500660e489ec801f00240098a788013004401a800b00ca00944b880250c82014c2a98009004201c40168019001d00b603891910a4e0242010c553002216b401040098022154c2d68009004304b40dc4009800a00d42d681b90012009403286410256154c71081fb00a6022c03a4009801200442a985ad00ca00940108ced0c8200d40168b3d006e002c019403780fa059c0058b26805b00d40ec855319da38846e68053001e01f40058060804300d401b4009804a004402c8005006a154c36c8e4f00ce392c0fd800900be0084724800b02c500960378047005a0094008803500d601140ec80770fb10116034800b02710096008802d021e01bc2a98025006a047c0ec80451736419a022c5530ab201e481c4025805a00d40ec810f00ee16b42d985b50c82009417780891c9e01b402540258aa62e6c03b804500da0092022ce931d1215640288e5e804b154c5cd803503b201dc0318073008a014402a802520cd015602a899304da01ec01081c102f221dc07085150b3d015602a855921be23fc8604055a0fe23fc83a40458aa6442c82e855921aa425447f8f85217500b60878553002204b40878077008a00442a9805500da00b4749855900f2397a016c02d0107024c0634055808a004402a806b00d3002c4bc40558aa6043c00885b50b6601e402a855900d101e611f8bb680d301a403b8045002200d411686411cbe01cc042909b20fe067417c90950106025c05181dc80ab16d42d985ad00ca043c03b8045002208b4749806300e601e402a90a080f3014488590df05f2067202ac22d0c82385c860821d21be06740bc82f900aa442a03bc06f13ad01160378641008901d674285591cad019e72185591c95019600880650b5a06e4011c03500920a5430285530c82012c03c8067007638840fd80530032220437b90950ee64a0c03b80231cad019e01a82950aa608b46c384e5039207640428077001640e4831919103f5019600880650b6616d414a803d02660bc403393570166079c13b870d0da21bd410693db054201d4144808e80cf002c01a897f12f216a40b3885717ee25dc210807e80cb16b42d985b500ca181402d81e705e20a542a98641037200f4099803513d621b471081fb00a642546e48685050e271c13d884f0e42143c114406585e216cc2da86050be6148404f80a100ce019404e86cd0e15019e29082f10c0a019c04d91b280cf019c03487748143027c2f98521050e18143c586f327b5027e290805905e216cc2da86050862173404f81e727b6213c37b84e10ee6466c941409f8b9a0bc4302809f054a1bdc04d877300ce06d204fc43100b20194973809e812307ec048409d8636027418c409f876648b404ec17d0189026e33986f50f7e1c34326831b01de0c62004c1bb001101be037800880a30ab40044037852e014401b81da811700648eb8040810f01743fc403d807a002201bc003019e00dc009838b00b210b425d4061810e059c0454015802a018204cc01503ed01e600a8078812f00545d84095802a26fa046c0151d3d00065aa80008117005457b4089802a147a043c0151041020e00a88b081030054877407b802a3482037c2c300010166306800080af00545424055802a0c3a029c0150615013e00a8a8c809700544b94049802a2a2a020c015152500fe00a8a6a807b0054163403b802a277a01cc6fb14ed00ce2a78526806301240ee402f8c5a05d2015c01100b9009e0358167004d) (q (ReplayFast.packedGroup 4 0x2c0018011000225e402e805b018e215c2108976800b00044c040038016004400089790026016c4c0816710ae25dc210807f0006002c000897900522562001c00b000225e400880c700ba01fc0018987006a25fc0b38a3d003900060028001006a004c56d40058046002413b800d018e197c0028001006a2b844f5800714ee01bc4eb87310359002600680c70cbe0014000803515c20024873400d806a0032003c00903ce001a006c0230aa600040018ae10c0a0024006806f14ee00e4003c2f1000d0036000800315c2008c04a91fe800b0004006865f000a031a006c00b000200d45708abb001a01bc023801100d50036011800114ee0bc4009800f15b600e4003cfc70c961ee42e586a8800b002c01a802b157500060058003002200045618167000e0054002806f008e01ac006873f0e4e009a006c00b000600cc5614005800600040098ae7004629fc006800b0002000c0098ae70a42004456181670e862bd42a28ab5037207140de8004802b002c001801300022b9c29080111586059c011806d008e01bc53f80150a8a081c34240158006004c0008ae7002201b4023806f14fe008c006c7610de23d2a003c00b0022000c0008ac302ce004c01189f30132005c037806d008d000600580110026008c000806f008e01b4003800d13ca) (ReplayFast.packedGroup 0 0x13000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39276 : (runProg 6 (evenMask 217) (s39276,get4 s39276 0) p39276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h118 h119 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s39276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4150 u84 84),(R Z7417 u80 80),(R u1 Z4 1)⟩,⟨Z971,Z5220,Z971,Z971⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6735,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4299 u26 26) u90 90),(R Z7588 u28 28),(R Z188 u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z5340 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2255,(R Z5986 u88 88),Z2255,Z2255⟩,⟨Z3359,(R (R Z6847 u28 28) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z404 1),(R Z4767 u84 84),(R (R Z7755 u28 28) u108 108),(R u1 Z404 1)⟩,⟨Z1588,Z5443,Z1588,Z1588⟩,⟨Z2443,(R Z6252 u88 88),Z2443,Z2443⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),Z5634,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2722,(R (R Z6496 u28 28) u88 88),Z2722,Z2722⟩,⟨Z3823,(R Z7154 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4212,(R (R Z7464 u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z1062,Z5254,Z1062,Z1062⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5777,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6758 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4430,(R Z7614 u108 108),(R Z269 u14 14)⟩,⟨(R Z1362 u28 28),(R (R Z5359 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2316 u61 61),Z6032,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,Z6887,Z3424,Z3424⟩⟩,⟨⟨Z481,(R (R Z4792 u26 26) u90 90),Z481,Z481⟩,⟨(R (R Z1654 u88 88) u128 128),Z5466,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6316 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7016,Z3649,Z3649⟩⟩,⟨⟨(R Z781 u14 14),(R Z5128 u84 84),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u104 Z1851 104),Z5659,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 Z2777 62),(R (R Z6554 u28 28) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3866,(R Z7207 u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4254 u26 26) u90 90),Z7506,(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5276,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5837,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3211,(R (R Z6792 u80 80) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z315 7),Z4510,(R Z7669 u108 108),(R u7 Z315 7)⟩,⟨Z1427,(R (R Z5380 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u62 Z2351 62),Z6116,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,(R Z6917 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z557,Z4842,Z557,Z557⟩,⟨(R u65 Z1701 65),Z5498,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z6370,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3713,Z7062,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z856 65),(R Z5166 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z5688,Z1905,Z1905⟩,⟨(R u57 Z2936 57),Z6620,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3895,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4283 u26 26) u90 90),Z7540,Z88⟩,⟨(R u7 Z1143 7),Z5305,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z5902,Z2180,Z2180⟩,⟨Z3321,(R Z6817 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z332 71),Z4626,(R (R Z7717 u88 88) u119 119),(R u71 Z332 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5407 u26 26) u90 90),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2401,(R (R Z6192 u75 75) u88 88),Z2401,Z2401⟩,⟨Z3525,Z6946,Z3525,Z3525⟩⟩,⟨⟨(R u78 Z683 78),(R Z5063 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1749,Z5604,Z1749,Z1749⟩,⟨(R u116 Z2642 116),Z6428,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3775,(R Z7103 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z917,(R (R Z5196 u26 26) u90 90),Z917,Z917⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4018,(R Z7347 u88 88),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4170 u84 84),(R (R (R Z7434 u28 28) u80 80) u88 88),(R u1 Z9 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5237,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5749,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3033 57),Z6742,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4308 u26 26) u90 90),(R (R Z7593 u28 28) u108 108),(R Z192 u84 84)⟩,⟨(R u57 Z1251 57),(R (R Z5345 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,Z5998,Z2259,Z2259⟩,⟨Z3376,(R Z6852 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),Z4773,(R Z7772 u108 108),(R u65 Z422 65)⟩,⟨(R Z1600 u93 93),Z5448,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3614,(R (R Z6982 u28 28) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),(R Z5092 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1808 107),Z5639,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2731,(R Z6508 u88 88),Z2731,Z2731⟩,⟨Z3833,(R Z7167 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4224,(R (R (R Z7485 u80 80) u108 108) u119 119),(R u65 Z26 65)⟩,⟨(R Z1074 u93 93),Z5260,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 Z2074 104),Z5785,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6764 u80 80),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u78 Z288 78),Z4466,(R Z7627 u108 108),(R u78 Z288 78)⟩,⟨Z1368,(R (R Z5365 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2323,Z6056,Z2323,Z2323⟩,⟨Z3430,(R Z6891 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z514,(R (R Z4797 u26 26) u90 90),Z514,Z514⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5471,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2522 57),(R (R Z6334 u80 80) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3658,(R Z7026 u119 119),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R Z5140 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1860 116),Z5665,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2790 62),Z6572,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3875,(R (R Z7217 u28 28) u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4264 u26 26) u90 90),(R Z7515 u88 88),(R u1 Z42 1)⟩,⟨Z1119,Z5288,Z1119,Z1119⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z6798,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4524,(R (R Z7690 u28 28) u88 88),(R u71 Z319 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5392 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R Z6132 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩,⟨⟨(R Z572 u28 28),Z4853,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R Z2586 u52 52),Z6392,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3733,(R Z7076 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z877,(R Z5171 u84 84),Z877,Z877⟩,⟨Z1914,Z5693,Z1914,Z1914⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3979 u84 84),(R Z7266 u75 75),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4287 u26 26) u90 90),(R Z7553 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5312,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,Z5956,Z2187,Z2187⟩,⟨Z3326,Z6823,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R (R Z7731 u88 88) u119 119),(R u7 Z336 7)⟩,⟨Z1553,(R (R Z5413 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2417,(R Z6206 u75 75),Z2417,Z2417⟩,⟨Z3546,Z6953,Z3546,Z3546⟩⟩,⟨⟨(R u78 Z695 78),(R Z5068 u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨(R Z2665 u119 119),(R Z6448 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3782,Z7112,Z3782,Z3782⟩⟩,⟨⟨Z935,(R (R Z5201 u26 26) u90 90),Z935,Z935⟩,⟨(R u104 Z1954 104),Z5716,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2961 121),Z6718,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4046,Z7371,Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),(R (R Z7444 u28 28) u80 80),(R u1 Z14 1)⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z5766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),(R Z6748 u75 75),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4318,Z7598,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5350 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u43 43),Z6006,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3385,(R Z6862 u119 119),Z3385,Z3385⟩⟩,⟨⟨Z440,Z4782,Z7800,Z440⟩,⟨Z1604,Z5454,Z1604,Z1604⟩,⟨Z2467,(R Z6280 u108 108),Z2467,Z2467⟩,⟨Z3619,(R Z6992 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),(R Z5100 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5648,Z1822,Z1822⟩,⟨(R Z2741 u61 61),(R (R Z6520 u88 88) u108 108),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3854,(R (R (R Z7191 u75 75) u80 80) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4230,(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z6780 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z296,Z4474,(R Z7637 u88 88),Z296⟩,⟨Z1376,(R (R Z5369 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2336,Z6077,Z2336,Z2336⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨(R Z519 u43 43),Z4826,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),Z5487,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R (R Z7038 u75 75) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R Z5149 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5670,Z1885,Z1885⟩,⟨Z2839,(R Z6586 u108 108),Z2839,Z2839⟩,⟨Z3879,(R (R Z7223 u75 75) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4271 u26 26) u90 90),(R Z7522 u28 28),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),Z5293,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2147,Z5852,Z2147,Z2147⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6805 u119 119),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4551,(R Z7698 u88 88),(R u71 Z324 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5397 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6148,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,Z6929,Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z4883,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1724,Z5592,Z1724,Z1724⟩,⟨(R Z2611 u118 118),(R Z6408 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3741,Z7087,Z3741,Z3741⟩⟩,⟨⟨(R Z888 u26 26),(R Z5176 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1922,Z5698,Z1922,Z1922⟩,⟨(R u121 Z2949 121),(R Z6652 u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3986 u26 26) u90 90),(R (R Z7279 u75 75) u108 108),(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4291 u26 26) u90 90),Z7570,Z141⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5317 u26 26) u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5968,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3337,(R Z6832 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z342 7),Z4691,(R (R Z7737 u28 28) u108 108),(R u7 Z342 7)⟩,⟨Z1560,Z5432,Z1560,Z1560⟩,⟨Z2431,(R (R Z6218 u75 75) u108 108),Z2431,Z2431⟩,⟨Z3572,Z6962,Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6468,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3787,(R (R Z7127 u88 88) u119 119),Z3787,Z3787⟩⟩,⟨⟨Z943,(R (R Z5206 u26 26) u90 90),Z943,Z943⟩,⟨(R u104 Z1963 104),Z5728,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6724,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4124 u84 84),(R Z7403 u80 80),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4192 u26 26) u90 90),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u1 Z18 1)⟩,⟨Z1046,Z5248,Z1046,Z1046⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5772,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z3059 121),(R (R Z6753 u75 75) u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4362,Z7606,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1353,(R (R Z5355 u26 26) u90 90),Z1353,Z1353⟩,⟨Z2304,Z6020,Z2304,Z2304⟩,⟨Z3412,(R Z6882 u119 119),Z3412,Z3412⟩⟩,⟨⟨Z470,(R (R Z4787 u26 26) u90 90),(R Z7827 u108 108),Z470⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5460,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6300 u80 80),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3642,Z7002,Z3642,Z3642⟩⟩,⟨⟨Z777,(R Z5119 u84 84),Z777,Z777⟩,⟨(R (R Z1844 u40 40) u52 52),Z5655,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6538 u28 28),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3861,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4238,(R Z7497 u108 108),(R u65 Z34 65)⟩,⟨Z1088,Z5271,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z5828,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z6786 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4487,Z7654,(R u7 Z308 7)⟩,⟨(R Z1390 u75 75),(R (R Z5375 u26 26) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2345,(R Z6100 u119 119),Z2345,Z2345⟩,⟨Z3470,(R Z6905 u75 75),Z3470,Z3470⟩⟩,⟨⟨Z550,Z4832,Z550,Z550⟩,⟨(R u65 Z1694 65),Z5493,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z6360 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3707,(R Z7047 u75 75),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z849 65),(R Z5153 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5683,Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z6602,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3883,(R (R Z7242 u75 75) u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4275 u26 26) u90 90),(R (R Z7530 u28 28) u119 119),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,Z5865,Z2159,Z2159⟩,⟨Z3317,Z6810,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R Z7706 u88 88),(R u71 Z328 71)⟩,⟨(R u29 Z1464 29),(R (R Z5402 u26 26) u90 90),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6176 u75 75) u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3519,(R Z6939 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1740,Z5600,Z1740,Z1740⟩,⟨Z2632,Z6418,Z2632,Z2632⟩,⟨Z3759,(R Z7097 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5188 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1930,Z5704,Z1930,Z1930⟩,⟨(R u121 Z2953 121),(R Z6672 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3998,(R Z7322 u28 28),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4295 u26 26) u90 90),(R Z7580 u88 88),Z162⟩,⟨Z1196,(R (R Z5322 u26 26) u90 90),Z1196,Z1196⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z5976,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3352,(R Z6839 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z387,(R Z4751 u84 84),(R Z7745 u28 28),Z387⟩,⟨(R u29 Z1569 29),Z5438,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u107 Z2438 107),(R Z6236 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3579,(R Z6967 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z705,(R (R (R Z5078 u26 26) u84 84) u90 90),Z705,Z705⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨(R u116 Z2706 116),(R Z6478 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3803,Z7145,Z3803,Z3803⟩⟩,⟨⟨(R Z966 u84 84),Z5211,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5734,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6731 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4130 u84 84),(R (R Z7412 u80 80) u88 88),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4161 u84 84),(R (R Z7419 u80 80) u108 108),(R u1 Z5 1)⟩,⟨Z973,Z5221,Z973,Z973⟩,⟨(R u7 Z1996 7),Z5742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z6738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z189,(R (R Z4300 u26 26) u90 90),(R Z7589 u28 28),Z189⟩,⟨(R Z1207 u56 56),(R (R Z5341 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,(R Z5988 u88 88),Z2256,Z2256⟩,⟨Z3372,Z6848,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4768 u26 26) u90 90),(R (R (R Z7765 u28 28) u108 108) u119 119),(R u1 Z405 1)⟩,⟨Z1589,Z5444,Z1589,Z1589⟩,⟨(R u107 Z2444 107),(R Z6256 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3595,(R Z6978 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),Z5636,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2723,(R Z6500 u88 88),Z2723,Z2723⟩,⟨Z3824,Z7155,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4215,(R Z7468 u80 80),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z5256,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2071 104),Z5778,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6760 u75 75) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z270,Z4439,(R Z7619 u108 108),Z270⟩,⟨(R Z1363 u28 28),(R (R Z5361 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u61 61),(R Z6036 u75 75),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4793 u26 26) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5467,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6318 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7019,Z3651,Z3651⟩⟩,⟨⟨(R Z782 u14 14),(R Z5132 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u116 Z1854 116),Z5661,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2780 62),(R (R Z6556 u28 28) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3868,(R Z7209 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4255 u26 26) u90 90),(R Z7508 u108 108),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),Z5285,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5839,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3229,Z6793,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z316 7),Z4511,(R Z7674 u108 108),(R u7 Z316 7)⟩,⟨Z1430,(R (R Z5381 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u62 Z2354 62),Z6120,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,Z6919,Z3498,Z3498⟩⟩,⟨⟨Z559,Z4843,Z559,Z559⟩,⟨(R u65 Z1703 65),Z5502,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6374,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3725,(R Z7070 u80 80),Z3725,Z3725⟩⟩,⟨⟨Z859,(R Z5167 u84 84),Z859,Z859⟩,⟨Z1908,Z5689,Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R Z6626 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3903 u84 84),(R Z7258 u75 75),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4284 u26 26) u90 90),(R Z7542 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5306,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u108 108),(R Z5910 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3322,(R Z6819 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z333 71),Z4628,(R (R Z7719 u88 88) u108 108),(R u71 Z333 71)⟩,⟨(R u126 Z1541 126),(R (R Z5408 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,(R (R Z6196 u28 28) u75 75),Z2404,Z2404⟩,⟨Z3528,(R Z6949 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z684 78),(R Z5065 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1752,Z5606,Z1752,Z1752⟩,⟨(R u116 Z2643 116),(R Z6434 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3776,(R Z7106 u119 119),Z3776,Z3776⟩⟩,⟨⟨Z919,(R (R Z5197 u26 26) u90 90),Z919,Z919⟩,⟨(R Z1950 u40 40),Z5712,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2958 121),(R Z6714 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4022,(R Z7356 u28 28),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4171 u84 84),(R (R Z7437 u80 80) u88 88),(R u1 Z11 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5239,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5761,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3045 121),(R Z6744 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z194,(R (R Z4310 u26 26) u90 90),(R Z7594 u28 28),Z194⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z5346 u26 26) u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2260,Z6000,Z2260,Z2260⟩,⟨Z3378,Z6856,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z430 65),Z4774,(R Z7778 u108 108),(R u65 Z430 65)⟩,⟨(R Z1601 u93 93),Z5450,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2455,Z6268,Z2455,Z2455⟩,⟨Z3615,(R Z6985 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R Z5094 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,Z5642,Z1814,Z1814⟩,⟨Z2735,(R Z6509 u88 88),Z2735,Z2735⟩,⟨Z3835,(R Z7181 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4227,(R (R Z7487 u80 80) u119 119),(R u65 Z27 65)⟩,⟨(R Z1075 u93 93),Z5261,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5788,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4467,(R (R Z7629 u108 108) u119 119),(R u78 Z290 78)⟩,⟨Z1369,(R (R Z5366 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2330,(R Z6060 u88 88),Z2330,Z2330⟩,⟨Z3434,Z6892,Z3434,Z3434⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4798 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R (R Z6336 u80 80) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z7031 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R Z5141 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5666,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u62 Z2792 62),Z6576,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3876,(R Z7219 u75 75),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4266 u26 26) u90 90),(R Z7516 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5290,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2140,Z5846,Z2140,Z2140⟩,⟨(R (R Z3233 u61 61) u64 64),Z6799,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4528,(R (R Z7691 u28 28) u88 88),(R u71 Z320 71)⟩,⟨(R Z1443 u90 90),(R (R Z5393 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2365 62),Z6136,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩,⟨⟨Z586,Z4861,Z586,Z586⟩,⟨Z1714,Z5588,Z1714,Z1714⟩,⟨(R u116 Z2589 116),(R Z6400 u119 119),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3735,(R (R Z7078 u80 80) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z883,(R Z5172 u84 84),Z883,Z883⟩,⟨Z1919,Z5694,Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z6638 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3982,(R (R Z7268 u75 75) u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4288 u26 26) u90 90),(R Z7561 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u108 108),Z5960,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3328,(R Z6825 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R Z7733 u28 28),(R u7 Z337 7)⟩,⟨(R u29 Z1554 29),(R (R Z5414 u26 26) u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2423 u43 43),(R Z6208 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,(R Z6955 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z696 78),(R Z5069 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1757,Z5611,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6452 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3783,(R Z7120 u88 88),Z3783,Z3783⟩⟩,⟨⟨Z938,(R (R Z5202 u26 26) u90 90),Z938,Z938⟩,⟨Z1955,Z5725,Z1955,Z1955⟩,⟨(R u121 Z2962 121),(R Z6720 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4121 u84 84),(R Z7384 u108 108),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4187 u84 84),(R (R Z7445 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u29 Z1032 29),Z5243,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u104 Z2058 104),Z5767,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6749 u75 75) u80 80),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4319,Z7599,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5351 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3386,(R Z6865 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4783,(R Z7804 u108 108),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1605 u93 93),Z5456,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6284,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3620,(R Z6993 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R Z5101 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5649,Z1827,Z1827⟩,⟨(R Z2743 u61 61),(R Z6524 u88 88),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3858,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,Z7493,(R u65 Z31 65)⟩,⟨Z1080,Z5267,Z1080,Z1080⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6782 u80 80) u88 88),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4475,(R (R Z7639 u88 88) u108 108),(R u7 Z303 7)⟩,⟨Z1378,(R (R Z5371 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2339,Z6080,Z2339,Z2339⟩,⟨Z3446,(R Z6897 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z546,Z4828,Z546,Z546⟩,⟨(R u1 Z1674 1),Z5488,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),Z6352,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3672,(R Z7040 u75 75),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z843 65),(R Z5150 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5671,Z1893,Z1893⟩,⟨Z2842,(R Z6588 u108 108),Z2842,Z2842⟩,⟨Z3880,(R Z7232 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4272 u26 26) u90 90),(R Z7523 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5294,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2149,Z5856,Z2149,Z2149⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6807 u88 88),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R Z7699 u88 88),(R u71 Z325 71)⟩,⟨(R u29 Z1458 29),(R (R Z5398 u26 26) u90 90),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6154 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3512,(R Z6931 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4887,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1726,Z5596,Z1726,Z1726⟩,⟨Z2613,(R Z6410 u28 28),Z2613,Z2613⟩,⟨Z3752,Z7089,Z3752,Z3752⟩⟩,⟨⟨Z897,(R Z5177 u84 84),Z897,Z897⟩,⟨Z1923,Z5700,Z1923,Z1923⟩,⟨(R u121 Z2950 121),(R Z6658 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3987 u26 26) u90 90),(R (R (R Z7289 u75 75) u108 108) u119 119),(R (R Z3987 u26 26) u90 90),(R (R Z3987 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4292 u26 26) u90 90),Z7572,Z159⟩,⟨Z1184,(R (R Z5319 u26 26) u90 90),Z1184,Z1184⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z5970 u80 80),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3339,(R Z6833 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z361 71),Z4702,(R Z7738 u28 28),(R u71 Z361 71)⟩,⟨Z1563,Z5433,Z1563,Z1563⟩,⟨(R u107 Z2432 107),(R (R Z6220 u75 75) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3574,Z6963,Z3574,Z3574⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1761,Z5616,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6469,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3789,(R Z7131 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z956,(R (R Z5207 u26 26) u90 90),Z956,Z956⟩,⟨(R u104 Z1965 104),Z5730,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6725,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7404 u80 80),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R Z7455 u80 80),(R u65 Z19 65)⟩,⟨Z1050,Z5250,Z1050,Z1050⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5773,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6754 u28 28) u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4366,(R Z7608 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1355,(R (R Z5356 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2306,(R Z6026 u119 119),Z2306,Z2306⟩,⟨Z3413,(R Z6884 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4788 u26 26) u90 90),(R (R Z7829 u108 108) u119 119),(R u78 Z473 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2482 104),(R Z6304 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3644,Z7003,Z3644,Z3644⟩⟩,⟨⟨Z778,(R Z5120 u84 84),Z778,Z778⟩,⟨(R u104 Z1845 104),Z5656,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6545 u28 28),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3862,(R (R Z7199 u75 75) u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,Z4240,(R Z7500 u119 119),Z35⟩,⟨Z1089,Z5272,Z1089,Z1089⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),(R Z6787 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4494,(R Z7656 u108 108),(R u7 Z309 7)⟩,⟨(R Z1391 u75 75),(R (R Z5376 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2346,(R Z6104 u75 75),Z2346,Z2346⟩,⟨Z3471,(R Z6910 u75 75),Z3471,Z3471⟩⟩,⟨⟨Z551,Z4834,Z551,Z551⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z6362 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,(R (R Z7049 u75 75) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z851 65),(R Z5155 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨(R Z2849 u56 56),Z6606,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3884,(R (R (R Z7244 u75 75) u88 88) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4276 u26 26) u90 90),Z7533,(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5299,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2161,Z5871,Z2161,Z2161⟩,⟨Z3318,Z6811,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),Z4586,(R (R Z7708 u88 88) u108 108),(R u71 Z329 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5403 u26 26) u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z6180 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z6940 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z629 78),(R Z5060 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1743,Z5601,Z1743,Z1743⟩,⟨(R Z2634 u52 52),Z6420,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3760,Z7099,Z3760,Z3760⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5189 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R (R Z6698 u108 108) u119 119),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4002,Z7326,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4296 u26 26) u90 90),(R Z7581 u88 88),Z163⟩,⟨Z1199,(R (R Z5323 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5978,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R (R Z7747 u28 28) u119 119),(R u1 Z389 1)⟩,⟨Z1584,Z5439,Z1584,Z1584⟩,⟨(R u107 Z2439 107),Z6240,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3589,Z6968,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z5631,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6480 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3805,Z7146,Z3805,Z3805⟩⟩,⟨⟨(R Z967 u84 84),Z5215,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6732,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4131 u84 84),(R (R Z7413 u28 28) u80 80),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4162 u84 84),(R Z7427 u80 80),(R u1 Z6 1)⟩,⟨Z976,Z5235,Z976,Z976⟩,⟨(R u7 Z1997 7),Z5746,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6740,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4306 u26 26) u90 90),(R Z7590 u28 28),(R Z190 u84 84)⟩,⟨Z1235,(R (R Z5342 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2257,(R Z5992 u28 28),Z2257,Z2257⟩,⟨Z3373,Z6849,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),Z4771,Z7769,(R u65 Z418 65)⟩,⟨Z1597,Z5446,Z1597,Z1597⟩,⟨(R u107 Z2446 107),Z6260,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3596,Z6979,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1799 107),Z5637,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2726,(R Z6502 u88 88),Z2726,Z2726⟩,⟨Z3825,(R Z7159 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4216,(R (R Z7470 u80 80) u108 108),(R u65 Z24 65)⟩,⟨Z1072,Z5257,Z1072,Z1072⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5782,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6761 u75 75),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z4443,Z7620,(R Z271 u14 14)⟩,⟨(R Z1364 u28 28),(R (R Z5362 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u61 61),(R Z6044 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,Z6889,Z3427,Z3427⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4794 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5468,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6324 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R Z7023 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z783,(R Z5134 u84 84),Z783,Z783⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5662,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u62 Z2781 62),(R Z6560 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3873,(R (R Z7211 u75 75) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4262 u26 26) u90 90),(R (R Z7512 u28 28) u88 88),(R u1 Z40 1)⟩,⟨Z1107,Z5286,Z1107,Z1107⟩,⟨(R u121 Z2126 121),Z5841,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3230,(R Z6795 u88 88),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z317 7),Z4521,(R (R Z7688 u28 28) u88 88),(R u7 Z317 7)⟩,⟨Z1439,(R (R Z5390 u26 26) u90 90),Z1439,Z1439⟩,⟨(R u62 Z2356 62),Z6124,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z6920,Z3500,Z3500⟩⟩,⟨⟨Z561,Z4847,Z561,Z561⟩,⟨(R u65 Z1704 65),Z5505,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),Z6380,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3727,(R (R Z7072 u28 28) u80 80),Z3727,Z3727⟩⟩,⟨⟨Z864,(R Z5168 u84 84),Z864,Z864⟩,⟨Z1909,Z5691,Z1909,Z1909⟩,⟨(R u57 Z2940 57),(R Z6628 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3931,(R Z7259 u75 75),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4285 u26 26) u90 90),(R Z7545 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5308,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u108 108),Z5942,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3323,Z6821,Z3323,Z3323⟩⟩,⟨⟨Z334,Z4647,(R (R Z7727 u88 88) u108 108),Z334⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5410 u26 26) u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2409,(R Z6200 u75 75),Z2409,Z2409⟩,⟨Z3534,Z6951,Z3534,Z3534⟩⟩,⟨⟨(R u78 Z686 78),(R Z5066 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1753,Z5607,Z1753,Z1753⟩,⟨(R u116 Z2647 116),(R Z6436 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3778,(R Z7107 u88 88),Z3778,Z3778⟩⟩,⟨⟨Z922,(R (R Z5198 u26 26) u90 90),Z922,Z922⟩,⟨(R u104 Z1951 104),Z5713,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2959 121),(R Z6716 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4030,(R (R Z7358 u28 28) u108 108),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4176 u84 84),(R (R Z7438 u80 80) u88 88),(R u1 Z12 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5240,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z5762,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6745,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4311 u26 26) u90 90),(R (R Z7596 u28 28) u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5347 u26 26) u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2261,Z6002,Z2261,Z2261⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),Z4777,(R Z7783 u108 108),(R u65 Z431 65)⟩,⟨(R Z1602 u93 93),Z5452,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2458,Z6269,Z2458,Z2458⟩,⟨Z3616,(R Z6986 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R Z5096 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨Z2738,(R Z6512 u88 88),Z2738,Z2738⟩,⟨Z3837,(R Z7182 u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4228,Z7489,(R u65 Z28 65)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5817,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6773,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4472,(R Z7631 u119 119),(R u78 Z291 78)⟩,⟨Z1372,(R (R Z5367 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2332,Z6068,Z2332,Z2332⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R Z517 u43 43),Z4800,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z6340 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3666,(R (R Z7033 u108 108) u119 119),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),(R Z5142 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨Z2836,Z6577,Z2836,Z2836⟩,⟨Z3877,(R Z7220 u75 75),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4269 u26 26) u90 90),(R (R Z7518 u88 88) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5291,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2141,Z5848,Z2141,Z2141⟩,⟨(R (R Z3234 u61 61) u64 64),Z6800,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4532,(R (R (R Z7693 u28 28) u88 88) u108 108),(R u71 Z321 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5395 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z6138,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4862,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1715,Z5590,Z1715,Z1715⟩,⟨(R u116 Z2590 116),Z6404,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3737,(R Z7079 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z885 u26 26),(R Z5173 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1920,Z5696,Z1920,Z1920⟩,⟨(R u57 Z2947 57),Z6644,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3983,(R (R Z7274 u75 75) u108 108),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4289 u26 26) u90 90),(R (R Z7563 u108 108) u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2226 107),(R Z5962 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3331,(R (R Z6829 u28 28) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z339 7),Z4670,(R Z7734 u28 28),(R u7 Z339 7)⟩,⟨(R u29 Z1555 29),(R (R Z5417 u26 26) u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u107 Z2428 107),(R Z6210 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3548,(R Z6960 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5071 u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1758,Z5612,Z1758,Z1758⟩,⟨(R u116 Z2694 116),(R Z6456 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3784,(R Z7121 u88 88),Z3784,Z3784⟩⟩,⟨⟨Z940,(R (R Z5203 u26 26) u90 90),Z940,Z940⟩,⟨Z1957,Z5726,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6721 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4122 u84 84),(R Z7398 u80 80),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4190 u26 26) u90 90),(R (R Z7446 u28 28) u80 80),(R u1 Z16 1)⟩,⟨(R u29 Z1038 29),Z5246,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5768,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z3057 121),(R Z6750 u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4330,(R Z7601 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R (R Z5352 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2297,(R Z6014 u108 108),Z2297,Z2297⟩,⟨Z3388,(R Z6870 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4784 u26 26) u90 90),(R Z7812 u108 108),(R Z462 u14 14)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R Z2477 u64 64),(R Z6292 u119 119),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3632,(R Z6994 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z764,(R Z5116 u84 84),Z764,Z764⟩,⟨Z1833,Z5652,Z1833,Z1833⟩,⟨(R Z2744 u61 61),(R (R Z6532 u88 88) u119 119),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3859,(R (R Z7195 u75 75) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,Z7494,(R u65 Z32 65)⟩,⟨Z1082,Z5269,Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z5822,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4476,(R Z7646 u28 28),(R u7 Z304 7)⟩,⟨Z1385,(R (R Z5372 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2342,(R Z6086 u108 108),Z2342,Z2342⟩,⟨Z3447,Z6898,Z3447,Z3447⟩⟩,⟨⟨Z547,Z4830,Z547,Z547⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6356,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7041 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z845 65),(R Z5151 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z5680,Z1894,Z1894⟩,⟨Z2843,Z6592,Z2843,Z2843⟩,⟨Z3881,(R (R (R Z7238 u28 28) u75 75) u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4273 u26 26) u90 90),(R Z7524 u28 28),(R u65 Z66 65)⟩,⟨Z1129,Z5296,Z1129,Z1129⟩,⟨Z2151,Z5858,Z2151,Z2151⟩,⟨(R Z3260 u128 128),(R Z6808 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4566,(R (R Z7701 u88 88) u108 108),(R u71 Z326 71)⟩,⟨(R u29 Z1459 29),(R (R Z5399 u26 26) u90 90),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u126 Z2386 126),(R Z6168 u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,(R Z6933 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z599,Z4897,Z599,Z599⟩,⟨Z1729,Z5597,Z1729,Z1729⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,⟨Z3754,Z7095,Z3754,Z3754⟩⟩,⟨⟨Z909,(R Z5182 u84 84),Z909,Z909⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z6660 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z3988 u26 26) u90 90),(R (R Z7291 u75 75) u119 119),(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4293 u26 26) u90 90),(R Z7574 u108 108),Z160⟩,⟨Z1187,(R (R Z5320 u26 26) u90 90),Z1187,Z1187⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z5972 u80 80),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3341,(R (R Z6835 u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4719,(R Z7742 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u29 Z1564 29),Z5435,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u107 Z2433 107),(R Z6224 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3575,Z6964,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1762,Z5625,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6470,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3792,(R (R Z7133 u28 28) u108 108),Z3792,Z3792⟩⟩,⟨⟨Z958,Z5209,Z958,Z958⟩,⟨Z1968,Z5731,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6727 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7405 u80 80),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R Z7461 u80 80),(R u65 Z20 65)⟩,⟨Z1053,Z5251,Z1053,Z1053⟩,⟨(R u104 Z2067 104),Z5774,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3071,(R Z6756 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4367,(R Z7611 u119 119),Z247⟩,⟨Z1358,(R (R Z5357 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2310,(R Z6028 u119 119),Z2310,Z2310⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4789 u26 26) u90 90),(R Z7837 u108 108),(R u78 Z477 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5463,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z6308 u80 80) u88 88),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3645,Z7010,Z3645,Z3645⟩⟩,⟨⟨(R Z779 u14 14),(R Z5121 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1847 116),Z5657,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6546 u28 28),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3863,(R Z7202 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R Z7502 u28 28),(R u1 Z36 1)⟩,⟨Z1092,Z5273,Z1092,Z1092⟩,⟨(R u121 Z2119 121),Z5831,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R (R Z6789 u80 80) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4498,Z7660,(R u7 Z310 7)⟩,⟨(R Z1393 u75 75),(R (R Z5377 u26 26) u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2347,Z6108,Z2347,Z2347⟩,⟨Z3472,(R Z6911 u75 75),Z3472,Z3472⟩⟩,⟨⟨Z553,Z4837,Z553,Z553⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,(R Z6364 u28 28),Z2556,Z2556⟩,⟨Z3710,(R Z7050 u75 75),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z853 65),(R Z5156 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,Z5686,Z1900,Z1900⟩,⟨(R Z2850 u56 56),Z6608,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3885,(R (R Z7249 u28 28) u75 75),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4281 u26 26) u90 90),(R Z7535 u108 108),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,Z5874,Z2162,Z2162⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),Z4587,(R Z7712 u88 88),(R u71 Z330 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z5404 u26 26) u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6184 u75 75),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3522,(R (R Z6942 u80 80) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z632 78),(R Z5061 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1744,Z5602,Z1744,Z1744⟩,⟨(R Z2635 u52 52),Z6422,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3762,Z7100,Z3762,Z3762⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5193 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1943,Z5709,Z1943,Z1943⟩,⟨(R u121 Z2955 121),(R (R Z6700 u108 108) u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4006,Z7337,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4297 u26 26) u90 90),(R Z7582 u88 88),Z164⟩,⟨Z1203,(R (R Z5325 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3355,(R Z6842 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R Z4755 u84 84),(R (R Z7750 u28 28) u108 108),(R u1 Z392 1)⟩,⟨Z1585,Z5441,Z1585,Z1585⟩,⟨(R u107 Z2440 107),Z6244,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,(R Z6972 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),Z5632,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6484,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3806,(R Z7148 u108 108),Z3806,Z3806⟩⟩,⟨⟨(R Z968 u84 84),Z5216,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z5738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z6733 u80 80),Z3018,Z3018⟩,⟨(R Z4138 u84 84),(R Z7415 u80 80),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4163 u84 84),(R Z7428 u80 80),(R u1 Z7 1)⟩,⟨Z982,Z5236,Z982,Z982⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5748,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3031 57),Z6741,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4307 u26 26) u90 90),(R Z7591 u28 28),(R Z191 u84 84)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5344 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2258,Z5996,Z2258,Z2258⟩,⟨Z3375,Z6850,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),Z4772,Z7770,(R u65 Z421 65)⟩,⟨Z1598,Z5447,Z1598,Z1598⟩,⟨Z2451,Z6262,Z2451,Z2451⟩,⟨Z3613,(R Z6981 u119 119),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1805 107),Z5638,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2729,(R Z6506 u88 88),Z2729,Z2729⟩,⟨Z3830,(R Z7162 u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4221,(R (R Z7475 u80 80) u108 108),(R u65 Z25 65)⟩,⟨(R Z1073 u93 93),Z5258,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5784,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u116 Z3106 116),(R (R Z6763 u75 75) u119 119),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u78 Z287 78),Z4462,(R Z7622 u119 119),(R u78 Z287 78)⟩,⟨(R Z1366 u28 28),(R (R Z5363 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2320 u61 61),Z6052,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z6890 u88 88),Z3428,Z3428⟩⟩,⟨⟨Z496,(R (R Z4795 u26 26) u90 90),Z496,Z496⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5469,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2521 57),(R Z6328 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,Z7024,Z3656,Z3656⟩⟩,⟨⟨Z811,(R Z5138 u84 84),Z811,Z811⟩,⟨(R u104 Z1857 104),Z5664,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2789 62),(R (R Z6568 u28 28) u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3874,(R (R Z7216 u75 75) u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4263 u26 26) u90 90),(R Z7514 u88 88),(R u1 Z41 1)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z5842,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z6796 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),Z4523,(R (R Z7689 u28 28) u88 88),(R u71 Z318 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5391 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),(R Z6128 u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R Z6922 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z564,Z4848,Z564,Z564⟩,⟨Z1706,Z5508,Z1706,Z1706⟩,⟨Z2585,(R Z6386 u108 108),Z2585,Z2585⟩,⟨Z3729,(R Z7075 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z871,(R Z5170 u84 84),Z871,Z871⟩,⟨Z1911,Z5692,Z1911,Z1911⟩,⟨(R u57 Z2941 57),Z6630,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3978 u84 84),(R Z7265 u75 75),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4286 u26 26) u90 90),(R Z7548 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5309,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u108 108),(R Z5950 u119 119),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3324,Z6822,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z335 7),Z4652,(R (R (R Z7729 u88 88) u108 108) u119 119),(R u7 Z335 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5411 u26 26) u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2411,(R Z6202 u75 75),Z2411,Z2411⟩,⟨Z3545,Z6952,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z687 78),(R Z5067 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1755,Z5609,Z1755,Z1755⟩,⟨(R u116 Z2649 116),Z6440,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3780,Z7110,Z3780,Z3780⟩⟩,⟨⟨Z926,(R (R Z5200 u26 26) u90 90),Z926,Z926⟩,⟨(R u104 Z1952 104),Z5715,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2960 121),Z6717,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4042,Z7364,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4182 u84 84),(R (R (R Z7440 u80 80) u88 88) u108 108),(R u1 Z13 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5241,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5763,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z6747 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4312 u26 26) u90 90),Z7597,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5348 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,Z6004,Z2262,Z2262⟩,⟨Z3384,(R Z6859 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z436 u75 75),Z4778,(R Z7799 u108 108),(R Z436 u75 75)⟩,⟨(R Z1603 u93 93),Z5453,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2461,Z6272,Z2461,Z2461⟩,⟨Z3618,(R (R Z6988 u88 88) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z745 71),(R Z5098 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5646,Z1820,Z1820⟩,⟨(R Z2740 u61 61),(R (R Z6518 u88 88) u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3839,(R (R Z7188 u75 75) u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4229,(R Z7490 u88 88),(R u65 Z29 65)⟩,⟨Z1077,Z5264,Z1077,Z1077⟩,⟨(R u104 Z2078 104),Z5818,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6779 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4473,(R (R Z7633 u28 28) u88 88),(R u78 Z293 78)⟩,⟨Z1374,(R (R Z5368 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2334,Z6076,Z2334,Z2334⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨(R Z518 u43 43),Z4812,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R (R Z6348 u80 80) u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R Z7035 u119 119),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z828 1),(R Z5146 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z5668,Z1879,Z1879⟩,⟨Z2837,Z6580,Z2837,Z2837⟩,⟨Z3878,(R Z7221 u75 75),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4270 u26 26) u90 90),(R (R Z7521 u88 88) u119 119),(R u65 Z63 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5292,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6802 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4540,(R (R (R Z7696 u28 28) u88 88) u119 119),(R u71 Z322 71)⟩,⟨(R Z1445 u84 84),(R (R Z5396 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2380 126),Z6144,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R Z6928 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4866,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1723,Z5591,Z1723,Z1723⟩,⟨(R u116 Z2602 116),(R Z6406 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3739,(R (R Z7081 u80 80) u119 119),Z3739,Z3739⟩⟩,⟨⟨Z887,(R Z5174 u84 84),Z887,Z887⟩,⟨Z1921,Z5697,Z1921,Z1921⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6650 u119 119),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z3985 u26 26) u90 90),(R Z7275 u75 75),(R (R Z3985 u26 26) u90 90),(R (R Z3985 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4290 u26 26) u90 90),(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),(R Z5964 u75 75),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3333,(R Z6831 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z340 7),Z4671,(R Z7735 u28 28),(R u7 Z340 7)⟩,⟨(R u29 Z1557 29),Z5431,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2430,(R Z6212 u75 75),Z2430,Z2430⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5072 u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1759,Z5613,Z1759,Z1759⟩,⟨(R u116 Z2695 116),Z6460,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3786,(R Z7122 u88 88),Z3786,Z3786⟩⟩,⟨⟨Z942,(R (R Z5204 u26 26) u90 90),Z942,Z942⟩,⟨(R u104 Z1961 104),Z5727,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2964 121),Z6723,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4123 u84 84),(R (R Z7400 u80 80) u88 88),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4191 u26 26) u90 90),(R (R Z7447 u28 28) u80 80),(R u1 Z17 1)⟩,⟨(R u29 Z1041 29),Z5247,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u104 Z2061 104),Z5770,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6751 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4347,Z7605,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1352,(R (R Z5353 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2299,(R Z6016 u108 108),Z2299,Z2299⟩,⟨Z3390,(R (R Z6880 u108 108) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4786 u26 26) u90 90),(R (R Z7814 u108 108) u119 119),(R u78 Z467 78)⟩,⟨Z1614,Z5458,Z1614,Z1614⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6296 u80 80),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3641,(R Z6995 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z775,(R Z5117 u84 84),Z775,Z775⟩,⟨(R (R Z1839 u40 40) u52 52),Z5653,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2764,(R Z6536 u28 28),Z2764,Z2764⟩,⟨Z3860,(R (R Z7196 u75 75) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4236,Z7495,(R u65 Z33 65)⟩,⟨Z1086,Z5270,Z1086,Z1086⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5823,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3199 126),(R Z6785 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4486,(R (R Z7648 u28 28) u108 108),(R u7 Z306 7)⟩,⟨Z1389,(R (R Z5374 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3469,(R Z6900 u119 119),Z3469,Z3469⟩⟩,⟨⟨Z548,Z4831,Z548,Z548⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6358 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R Z7043 u28 28) u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z847 65),(R Z5152 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z5681,Z1895,Z1895⟩,⟨(R Z2847 u56 56),(R Z6600 u119 119),(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3882,(R (R Z7241 u75 75) u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4274 u26 26) u90 90),(R (R Z7527 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5297,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,Z5864,Z2157,Z2157⟩,⟨(R (R Z3261 u119 119) u128 128),Z6809,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4570,(R Z7705 u88 88),(R u71 Z327 71)⟩,⟨(R u29 Z1461 29),(R (R Z5401 u26 26) u90 90),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2388 126),(R Z6172 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z6934 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u29 Z615 29),Z4900,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1734,Z5598,Z1734,Z1734⟩,⟨Z2631,Z6416,Z2631,Z2631⟩,⟨Z3756,(R Z7096 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5183 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1929,Z5703,Z1929,Z1929⟩,⟨(R u121 Z2952 121),Z6664,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3990,(R Z7301 u80 80),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4294 u26 26) u90 90),(R (R Z7578 u28 28) u88 88),Z161⟩,⟨Z1193,(R (R Z5321 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5974,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3351,(R (R Z6838 u88 88) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4730,(R (R Z7744 u28 28) u108 108),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u107 Z2434 107),(R (R Z6232 u75 75) u119 119),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3577,Z6965,Z3577,Z3577⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1764,Z5627,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6472,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3801,Z7139,Z3801,Z3801⟩⟩,⟨⟨(R Z964 u84 84),Z5210,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u118 118),Z5732,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6730 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7407 u80 80) u108 108),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4207,(R Z7462 u80 80),(R u65 Z21 65)⟩,⟨Z1056,Z5252,Z1056,Z1056⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5775,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6757 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4422,Z7612,(R Z268 u14 14)⟩,⟨Z1360,(R (R Z5358 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2313,Z6030,Z2313,Z2313⟩,⟨Z3422,(R Z6886 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4791 u26 26) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1633,Z5465,Z1633,Z1633⟩,⟨Z2507,(R (R Z6312 u28 28) u80 80),Z2507,Z2507⟩,⟨Z3647,(R Z7012 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z780 u14 14),(R Z5127 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5658,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2771 u119 119),(R Z6548 u28 28),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3864,(R (R Z7204 u75 75) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4251,Z7505,(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),Z5275,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5834,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6790 u80 80),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4506,(R Z7663 u108 108),(R u7 Z314 7)⟩,⟨Z1426,(R (R Z5378 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2348,(R Z6112 u80 80),Z2348,Z2348⟩,⟨Z3473,(R (R Z6913 u75 75) u108 108),Z3473,Z3473⟩⟩,⟨⟨Z555,Z4839,Z555,Z555⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6368,Z2560,Z2560⟩,⟨Z3712,(R (R Z7052 u75 75) u119 119),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),(R Z5165 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z5687,Z1902,Z1902⟩,⟨(R u57 Z2933 57),(R Z6614 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3886,(R (R Z7250 u28 28) u75 75),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4282 u26 26) u90 90),Z7539,(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5302,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5894 u80 80),Z2171,Z2171⟩,⟨Z3320,(R Z6814 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z331 71),Z4624,(R (R Z7714 u88 88) u108 108),(R u71 Z331 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5406 u26 26) u90 90),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6188 u75 75),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3524,(R (R Z6945 u80 80) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R Z651 u93 93),(R Z5062 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,Z5603,Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6424,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3763,Z7101,Z3763,Z3763⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5195 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z5710,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2956 121),(R Z6708 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4010,(R (R Z7343 u28 28) u88 88),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4298 u26 26) u90 90),(R (R Z7584 u88 88) u108 108),Z166⟩,⟨(R Z1205 u56 56),(R (R Z5326 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3357,(R (R Z6844 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R Z4764 u84 84),(R (R Z7753 u28 28) u119 119),(R u1 Z398 1)⟩,⟨Z1586,Z5442,Z1586,Z1586⟩,⟨Z2441,Z6248,Z2441,Z2441⟩,⟨Z3593,Z6973,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨Z2719,(R Z6492 u119 119),Z2719,Z2719⟩,⟨Z3818,(R Z7151 u119 119),Z3818,Z3818⟩⟩,⟨⟨Z969,Z5218,Z969,Z969⟩,⟨(R u7 Z1993 7),Z5739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z6734,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4142 u84 84),(R Z7416 u80 80),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39276 ok39276)
