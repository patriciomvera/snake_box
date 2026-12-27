import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329000472) (lf 8191048005539336503318) (lf 57349)) (node (lf 125905692565637) (lf 1080981565829988376) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 12214255668) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 1103478676735262756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9740061028098951421958) (lf 100064618266676) (lf 8191147092427720228900) (lf 9740061028098951421958)) (node (lf 4228259887) (lf 7822239228152575868956) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 9150503894947532996662) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 6051207670890045292552) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 14228185172) (lf 8781541985277836836906) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1116987273641295912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 116561923440716) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 7453367386077380771848) (lf 3473717) (lf 3473717))) (node (node (lf 1946378253) (lf 131948911853592) (lf 1071975465952673872) (lf 1946378253)) (node (lf 15369543875) (lf 1035953265466703912) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 136353804124246) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 972878683977744396) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 828759098526138390) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1117019159478976536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1117004865827602484) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1103490772168654896) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 909817291662245924) (lf 81000834017446539126980612)) (node (lf 62125695639569) (lf 9150449837458353291292) (lf 62125695639569) (lf 62125695639569)) (node (lf 122609976631447) (lf 126456051843126) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 693629114774667272) (lf 3260685) (lf 3260685))) (node (node (lf 83417800140907063963435012) (lf 123152416636939) (lf 96764003221552) (lf 83417800140907063963435012)) (node (lf 532533) (lf 954863182198259752) (lf 532533) (lf 532533)) (node (lf 123160269275294) (lf 13691076684) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260741) (lf 972852293282758664) (lf 3260741) (lf 3260741))) (node (node (lf 6375596055) (lf 116553870114840) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 954857684640104492) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 15033253984) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 6125057704176870785044) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 105562444922920) (lf 7453367393773962166294) (lf 2483101701)) (node (lf 57727649128457) (lf 85769020833820) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 14362001460) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 134703462809670) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 954868679756480523) (lf 792724800862027814) (lf 1187979)) (node (lf 3557187619) (lf 8486466129995403804700) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348761) (lf 8486466149786613104704) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 6494001586253917896712) (lf 3227927) (lf 3227927))) (node (node (lf 84022336846697872777953286) (lf 136348770959466) (lf 108863999836230) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 1080969471201902632) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 8855446078252865290324) (lf 6778806339) (lf 6778806339)) (node (lf 3440973) (lf 7969660049559096819724) (lf 3440973) (lf 3440973))) (node (node (lf 15100780689) (lf 1080963973643681816) (lf 15100780689) (lf 15100780689)) (node (lf 14564253833) (lf 8412580083304722071596) (lf 14564253833) (lf 14564253833)) (node (lf 1630363545429098570) (lf 136354877866086) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 8191102047635353419796) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 131950724382760) (lf 828753601907441700) (lf 13221798021)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 868404) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307046488) (lf 7453115184498247565320) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5436219409) (lf 112157300195335) (lf 7969903258232626429990) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1035913683316555804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885015) (lf 8855464081656258527296) (lf 16711885015) (lf 16711885015)) (node (lf 3227943) (lf 828759097586614280) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346057) (lf 963856087935844376) (lf 1071978769453793374) (lf 48929945346057)) (node (lf 13624729795) (lf 14227767336) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 1080981565830021206) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178841) (lf 6494001588452941152268) (lf 3178841) (lf 3178841))) (node (node (lf 15235063971) (lf 112157300195352) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 8855464070661142249516) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076833871) (lf 1103463281961631756) (lf 61030076833871) (lf 61030076833871)) (node (lf 94567060045848) (lf 7969849205141493235732) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 548869) (lf 196619) (lf 738672807629848598) (lf 548869)) (node (lf 125355399856260) (lf 1026943867054456856) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464460) (lf 1008911876090232884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175186156) (lf 1103500666968145956) (lf 16175186156) (lf 16175186156))) (node (node (lf 106507) (lf 117653515960327) (lf 972878685588357156) (lf 106507)) (node (lf 7449468971) (lf 8412535038512355262492) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 8855392018564662329398) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 828744803935240200) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 117654858416139) (lf 891813893100847152) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 112155286732840) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 117661435084876) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 8191246156226359771144) (lf 3408183) (lf 3408183))) (node (node (lf 14832345243) (lf 864785690750451736) (lf 1071975465952804952) (lf 14832345243)) (node (lf 14295867589) (lf 126450951569448) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526599) (lf 15301640282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 972854492306014220) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335431) (lf 10469212171) (lf 8191147084731138834454) (lf 1335431)) (node (lf 1035927981061849222) (lf 1117024657037197336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 1026937269984591924) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1103512762401538096) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 425995) (lf 8191327236412815376420) (lf 112711552966797)) (node (lf 91882494649641645356941328) (lf 7896161312436369653788) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 135804653068439) (lf 9150503900445091135552) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211535) (lf 6272631650169745866760) (lf 3211535) (lf 3211535))) (node (node (lf 85771907383428) (lf 1080989262411497483) (lf 999895881279586352) (lf 85771907383428)) (node (lf 434205) (lf 1026920777309929512) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 8265105231896812109908) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 5534689831825006821388) (lf 3211591) (lf 3211591))) (node (node (lf 1564831) (lf 125351036878872) (lf 1564831) (lf 1564831)) (node (lf 12027736550504384708614) (lf 1035922479140732972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 1035953265735155812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309935) (lf 7010501419716539875348) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 116557561364520) (lf 8191327228716233981974) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 774704901304713244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151171) (lf 1026943867054456884) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 134706147213392) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 1026926274868150283) (lf 891813892429758502) (lf 1302667)) (node (lf 12282388643) (lf 117658213859356) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 117660629778496) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 747672310303211528) (lf 3490073) (lf 3490073))) (node (node (lf 84023517546408279781031942) (lf 1117024658312331376) (lf 111063023091786) (lf 84023517546408279781031942)) (node (lf 12953575601) (lf 1035940071326973992) (lf 12953575601) (lf 12953575601)) (node (lf 6913024035) (lf 8855464092651374805076) (lf 6913024035) (lf 6913024035)) (node (lf 3211601) (lf 6051207673089068548108) (lf 3211601) (lf 3211601))) (node (node (lf 123155906789520) (lf 1008911876090232856) (lf 123155906789520) (lf 123155906789520)) (node (lf 13289160840) (lf 105564659515436) (lf 13289160840) (lf 13289160840)) (node (lf 16175177957) (lf 1103458883646619656) (lf 16175177957) (lf 16175177957)) (node (lf 3506553) (lf 7969759133148945661972) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 1138728) (lf 747687705076613156) (lf 319495)) (node (lf 130303739125901) (lf 918820090991247388) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522401300) (lf 7822284278442500816950) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 5534689829625983565832) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187977) (lf 13691347020) (lf 999890383050244134) (lf 1187977)) (node (lf 105015777091735) (lf 1080949679992946716) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 8855473088855513284672) (lf 16711950553) (lf 16711950553)) (node (lf 3408169) (lf 7969786148149640167432) (lf 3408169) (lf 3408169))) (node (node (lf 1261056275853246472) (lf 85769020735512) (lf 8191264204709729747014) (lf 1261056275853246472)) (node (lf 15235375299) (lf 1035945568885194792) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1008923971389489238) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 828755799320117260) (lf 3359067) (lf 3359067))) (node (node (lf 12013887651) (lf 963886874261880856) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 11543593004) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 1103492968776024076) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 100059182202891) (lf 891794097059708948) (lf 100059182202891) (lf 100059182202891))))) (node (node (node (node (lf 548875) (lf 85770967089180) (lf 6494001593950499291158) (lf 548875)) (node (lf 56627600613411) (lf 1117015860944044056) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465227) (lf 1080969471201902644) (lf 5436465227) (lf 5436465227)) (node (lf 16175169712) (lf 134702523793446) (lf 16175169712) (lf 16175169712))) (node (node (lf 1155211) (lf 6040223755) (lf 855774096133701668) (lf 1155211)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 117659958689846) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 675614716265152520) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509587) (lf 7114276875) (lf 1071957878195994672) (lf 46731190509587)) (node (lf 12819259547) (lf 123151745187880) (lf 12819259547) (lf 12819259547)) (node (lf 12913153249393756520526) (lf 8486511192379956658252) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277119) (lf 7969903241739952013320) (lf 3277119) (lf 3277119))) (node (node (lf 14832345237) (lf 1026915279751708696) (lf 14832345237) (lf 14832345237)) (node (lf 14295801989) (lf 136347495776296) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 16643981402) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 828744804740546580) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 94567328481320) (lf 101165136740374) (lf 1597579)) (node (lf 22542605918217) (lf 85765396955164) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 1117009263874179124) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859763) (lf 16443179088) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 954863182198259723) (lf 828755801064947750) (lf 7527046286980976582794)) (node (lf 132504104607889) (lf 8486457122796149047324) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076770979996205891734) (lf 8412670166292385923136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 7305649318299359805448) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 15301640203) (lf 999903583229689918) (lf 954848892909928580)) (node (lf 1432179870104207406) (lf 12214255656) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 123710025212121) (lf 8855401042256591503444) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342663) (lf 6272559594774731063308) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 136347495333912) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 11543150636) (lf 15503777987) (lf 15503777987)) (node (lf 62129454227497) (lf 15301689444) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457393) (lf 738671708118220820) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 123151745089547) (lf 6493992588950267789338) (lf 10000343173)) (node (lf 94569476931722) (lf 7822194192156302082076) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 15033172020) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 5682227753418909384712) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 1116998270033264704) (lf 999900283486847014) (lf 1695903)) (node (lf 3557187621) (lf 8412724189696705167388) (lf 3557187621) (lf 3557187621)) (node (lf 12691900403601495457816) (lf 1116998268757950528) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3244315) (lf 8781397851398063046664) (lf 3244315) (lf 3244315))) (node (node (lf 118209782210711) (lf 16643981323) (lf 118759604551760) (lf 118209782210711)) (node (lf 4765294659) (lf 963886874261880872) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 8855473099850629562452) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 7453160222693544607756) (lf 3391829) (lf 3391829))) (node (node (lf 123158188490896) (lf 1080969471201902616) (lf 123158188490896) (lf 123158188490896)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1103473177297993736) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 792714905257377812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 7969759141945038684196) (lf 1368199)) (node (lf 130303739076749) (lf 1026906483658752028) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 8486367065097252634678) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 6493920521460625080328) (lf 2007261) (lf 2007261))) (node (node (lf 1543675923) (lf 1026937272333533268) (lf 972868785957175334) (lf 1543675923)) (node (lf 105015642841239) (lf 136349911810076) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 9150666030031676768320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 891813890416492552) (lf 3244331) (lf 3244331))) (node (node (lf 10404368998033136959498) (lf 94560953106456) (lf 108858631127110) (lf 10404368998033136959498)) (node (lf 55531042021443) (lf 123151745499176) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099004218327990436) (lf 8486529212276024311894) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490139) (lf 792710505600253964) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275619) (lf 116555346771992) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495237412451287052) (lf 864791188308672564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16108085454) (lf 1103473178103300116) (lf 16108085454) (lf 16108085454)) (node (lf 116557561364504) (lf 81370840432660) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 8191102048734865047574) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1117018059967332376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1008918473160097844) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 134702523826218) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 7113965579) (lf 8191246171619522560036) (lf 1155085)) (node (lf 35737416605737) (lf 8412580074508629049372) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415303) (lf 8855446061760190873654) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326217) (lf 6272586614173472079880) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029701) (lf 1138778) (lf 8191237171017337569328) (lf 29138736029701)) (node (lf 12752142490) (lf 136347495333928) (lf 12752142490) (lf 12752142490)) (node (lf 123710025162911) (lf 125358016593996) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 999873890375827464) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 11543085080) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 16643981352) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 1035951066711900256) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 6051225691885624573972) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7158066364012550996100) (lf 100059182333963) (lf 1071957876451164182) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 963856087935942684) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502292496) (lf 1026938369496236084) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 134706147819630) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 1035927978913873974) (lf 7305703377987562766374) (lf 385055)) (node (lf 1080969475564863632) (lf 116558702215196) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348821) (lf 9150539929242110165056) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 8191093033839028895752) (lf 3277077) (lf 3277077))) (node (node (lf 47830433718291) (lf 1117019160754192486) (lf 107764488208452) (lf 47830433718291)) (node (lf 12953575583) (lf 1008911876090232872) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 14227816532) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293515) (lf 7231790286609372577804) (lf 3293515) (lf 3293515))) (node (node (lf 12953313437) (lf 954863182198259736) (lf 12953313437) (lf 12953313437)) (node (lf 127008023044291) (lf 7822284272944942678060) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960349040680) (lf 1080990361923174502) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424627) (lf 6494001592850987663380) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 126452897726504) (lf 972878684917268506) (lf 11074117765)) (node (lf 3020251173) (lf 8412490002516081475612) (lf 3020251173) (lf 3020251173)) (node (lf 963886882651390098) (lf 15301640244) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 954875276826345483) (lf 7453376409769309945894) (lf 3288473613)) (node (lf 1499191) (lf 1026906484061798428) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1008911876761583680) (lf 14564384981) (lf 14564384981)) (node (lf 3227941) (lf 7453250292487068925960) (lf 3227941) (lf 3227941))) (node (node (lf 963870386419851398) (lf 819740897712504856) (lf 999917876880851032) (lf 963870386419851398)) (node (lf 13356277955) (lf 1035944469373550632) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 14227947604) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 6493992581253686394892) (lf 3539285) (lf 3539285))) (node (node (lf 2886000675) (lf 963882476215304216) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 11543461932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929871) (lf 1103486371437723656) (lf 62129856929871) (lf 62129856929871)) (node (lf 85763786211339) (lf 972878684514615316) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 79790579942186610048679940) (lf 1116987274916986924) (lf 7305703376888051138596) (lf 79790579942186610048679940)) (node (lf 1062944631225090188) (lf 1116978477548339228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 7896125297933001785398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 666607517010395144) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 116555346771979) (lf 7969786166841337839658) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1008900880973791272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 8412670172889455689804) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 1071957875511640072) (lf 3244337) (lf 3244337))) (node (node (lf 711654513434574986) (lf 117653515862040) (lf 999910174259544138) (lf 711654513434574986)) (node (lf 11953940561512599404548) (lf 1035951066443415592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616135) (lf 126458199326806) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 882806691430170636) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 1008923970718318616) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 100061598367796) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 134702523662358) (lf 62129856913489) (lf 62129856913489)) (node (lf 123154362794008) (lf 8781650059574266019860) (lf 123154362794008) (lf 123154362794008)))))) (node (node (node (node (node (lf 90117) (lf 131948911722503) (lf 6125057705276382412822) (lf 90117)) (node (lf 94569074278532) (lf 1117010363385823256) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472097464516) (lf 918839882200645684) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662138928) (lf 134702523777060) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731907717) (lf 116557292929076) (lf 792723701350400036) (lf 9731907717)) (node (lf 7449485359) (lf 7896026204447548293148) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 112162400469046) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 14227767307) (lf 909820590197129258) (lf 14161207443)) (node (lf 136902151184567) (lf 11543085096) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 963882476483821644) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 882780299124572168) (lf 3506485) (lf 3506485))) (node (node (lf 1946329101) (lf 136347495235608) (lf 122052770775120) (lf 1946329101)) (node (lf 117111747289283) (lf 1080989262411497512) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1035951066443415642) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 101164465848332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597573) (lf 85769020735499) (lf 7010555464011580047382) (lf 1597573)) (node (lf 127005875298467) (lf 15435874328) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 13690830900) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 134701986218032) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 136348770959412) (lf 972867685371740196) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 105563585773596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 118211661586583) (lf 12214681654) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 8191047997842755108872) (lf 3293453) (lf 3293453))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 8191327243009885143088) (lf 83418980732527781374738436)) (node (lf 532525) (lf 963870381587218472) (lf 532525) (lf 532525)) (node (lf 1008928926440472734) (lf 9150666036628746534988) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293509) (lf 999873891047030792) (lf 3293509) (lf 3293509))) (node (node (lf 6375858207) (lf 117653515960344) (lf 6375858207) (lf 6375858207)) (node (lf 56630687948871) (lf 963864884029063212) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 9150666047623862812768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506539) (lf 6272631656766815633428) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 112155286634507) (lf 882787995705966614) (lf 4630585349)) (node (lf 10920940892388331929636) (lf 1080949679992406044) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6107603027) (lf 126450683035700) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 134703731048522) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 963875882433953856) (lf 8781442903887011250214) (lf 1187975)) (node (lf 3691405347) (lf 963856089278496796) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 963875880487796800) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 828753600028393480) (lf 3277079) (lf 3277079))) (node (node (lf 84023517438318590189256710) (lf 868359) (lf 999907981276201030) (lf 84023517438318590189256710)) (node (lf 175926223028272) (lf 1116998268757737512) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 9150593983432754987092) (lf 6778806307) (lf 6778806307)) (node (lf 3457357) (lf 8191020978444014092300) (lf 3457357) (lf 3457357))) (node (node (lf 15101075613) (lf 12214255640) (lf 15101075613) (lf 15101075613)) (node (lf 14564237449) (lf 8486367059599694495788) (lf 14564237449) (lf 14564237449)) (node (lf 1630363545429098538) (lf 16107044970) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424633) (lf 747678908983590932) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 136348502523944) (lf 7305658340891777351716) (lf 1105927)) (node (lf 130304007577771) (lf 94568469331996) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522515988) (lf 1117024657037197364) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775325369) (lf 630578719991365640) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940489) (lf 112157300195339) (lf 909818391173873702) (lf 9731940489)) (node (lf 101717107957927) (lf 8855473069064303984668) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 9150611986836148224064) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 7010555456314998652936) (lf 3260711) (lf 3260711))) (node (node (lf 48929945329673) (lf 1008892084880637976) (lf 130854232637544) (lf 48929945329673)) (node (lf 14161600707) (lf 117653784674344) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 14362034262) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227993) (lf 828753600296828940) (lf 3227993) (lf 3227993))) (node (node (lf 11476983971) (lf 1080976068271767576) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 9150611975841031946284) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 1103472078054785036) (lf 61030076833839) (lf 61030076833839)) (node (lf 9060122648) (lf 7453367392674450538516) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 155655) (lf 85770966990876) (lf 7969732112650693017622) (lf 155655)) (node (lf 1026915284114751620) (lf 1035951066443415576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 1026926274868150324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 134701181108260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 221195) (lf 117656804573236) (lf 999900283352629284) (lf 221195)) (node (lf 4228243495) (lf 8486322014807327686684) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 116560447045686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 7010438362724686807048) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 101166881570864) (lf 1220629)) (node (lf 16644513974) (lf 116553870114856) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 1035940071327088716) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522871) (lf 891787499989942280) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 954857684640038936) (lf 1071978764487688286) (lf 86322065875085)) (node (lf 15369609413) (lf 1080990361923141672) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526567) (lf 15435874394) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 6051207677487115059220) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597575) (lf 10470121500) (lf 792716004769005590) (lf 1597575)) (node (lf 126456052375686) (lf 16107044888) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 1035944469373550644) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 134702926594110) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 1138740) (lf 972867686445547556) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 954848888949997596) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 112163071557696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 6493992579054663139336) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 1080989264223535204) (lf 1071953475720249392) (lf 954848892909928580)) (node (lf 368669) (lf 1035927976698888232) (lf 368669) (lf 368669)) (node (lf 1585320401457315920) (lf 8412679184486756958292) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 5682263784414951669772) (lf 3227975) (lf 3227975))) (node (node (lf 1826975) (lf 126450682724376) (lf 1826975) (lf 1826975)) (node (lf 12027736550504854511622) (lf 94565113954348) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243881) (lf 8855473108646722584676) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342703) (lf 7231862348601457147924) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 117656804573224) (lf 972859989864153110) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 6715389547731715719196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 1035951066443415604) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 134706147213416) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 1026926277485690944) (lf 909828290939273254) (lf 1695883)) (node (lf 12282388627) (lf 85769021243420) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1026926274868363328) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 7969741112153366380552) (lf 3522841) (lf 3522841))) (node (node (lf 100615985488019) (lf 16107044875) (lf 972888582535184458) (lf 100615985488019)) (node (lf 12953526449) (lf 112157300195368) (lf 12953526449) (lf 12953526449)) (node (lf 7181459523) (lf 9150611997831264501844) (lf 7181459523) (lf 7181459523)) (node (lf 3244369) (lf 6272568601973985820684) (lf 3244369) (lf 3244369))) (node (node (lf 123158188507292) (lf 1026926274868150296) (lf 123158188507292) (lf 123158188507292)) (node (lf 118760544960648) (lf 112161729380396) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177933) (lf 1103463281693196296) (lf 16175177933) (lf 16175177933)) (node (lf 3539321) (lf 828759098391920660) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 94567060111404) (lf 8781397866791225835556) (lf 581639)) (node (lf 97318390243469) (lf 954848888547082268) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 7896071254737473241142) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 5682263782215928414216) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 963886877550231636) (lf 91266445082662) (lf 11879456905)) (node (lf 101717107859607) (lf 10469851164) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570708) (lf 126456722931776) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522857) (lf 8191147077034557440008) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 1080949679992307736) (lf 909835983359918150) (lf 1269787)) (node (lf 1613893) (lf 117654858416168) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 8855446079352376918102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 7453250294686092181516) (lf 3391835) (lf 3391835))) (node (node (lf 15235113123) (lf 1008922871206674456) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 9150666019036560490540) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 134699570298892) (lf 132507192058063) (lf 132507192058063)) (node (lf 112155286503435) (lf 909808493958610964) (lf 112155286503435) (lf 112155286503435))))) (node (node (node (node (lf 286739) (lf 85771235524636) (lf 828753600967917590) (lf 286739)) (node (lf 56628003282983) (lf 15033171992) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465223) (lf 1116998268757737524) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 134701315129382) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 125353386082356) (lf 882795692287361060) (lf 1269899)) (node (lf 26941189365801) (lf 7822284264148849655836) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748119) (lf 12214550582) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122323) (lf 136348770959450) (lf 855780691592855600) (lf 46732801122323)) (node (lf 12819194011) (lf 125351036878888) (lf 12819194011) (lf 12819194011)) (node (lf 105784551419033653416149022) (lf 123158993305676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 8191264170624869285896) (lf 3309887) (lf 3309887))) (node (node (lf 14832345229) (lf 1035922479140667416) (lf 14832345229) (lf 14832345229)) (node (lf 15369543813) (lf 868392) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 8855464099248444571744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 675621313334919188) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335443) (lf 9060122664) (lf 972878684648833046) (lf 1335443)) (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 14227767348) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 134704671424600) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 963870384875814966) (lf 7305676356389798494246) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 954848890023739420) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798002144061472918) (lf 8486457142587358347328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 7453223270889304653832) (lf 3178773) (lf 3178773))) (node (node (lf 116558702747780) (lf 15301959780) (lf 104465953521726) (lf 116558702747780)) (node (lf 11732417495893667069982) (lf 918839882200645672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321437) (lf 9150548947436481200212) (lf 15101321437) (lf 15101321437)) (node (lf 3162443) (lf 6493920523659648335884) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 426008) (lf 12819095703) (lf 12819095703)) (node (lf 14430101703) (lf 7084369473998944649260) (lf 14430101703) (lf 14430101703)) (node (lf 66527500738601) (lf 9150666049822886068324) (lf 66527500738601) (lf 66527500738601)) (node (lf 3482023) (lf 7969732111551181389844) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 125353386082344) (lf 828753601236353050) (lf 11074084997)) (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1035953265466703924) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 6051162634893771505672) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394321723526) (lf 12886007872) (lf 101166210678822) (lf 927828394321723526)) (node (lf 3557187605) (lf 1008892085552283676) (lf 3557187605) (lf 3557187605)) (node (lf 12691900407449987498008) (lf 12885639232) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3277083) (lf 6494019600652427411464) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 16644137080) (lf 122058139484240) (lf 819742003734659206)) (node (lf 5033730115) (lf 116554273030184) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 9150621005030519259220) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 675616915288408076) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 1116998268757737496) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8265105209906579554348) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1103475376321282056) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 882806691967041556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 1026915282369413164) (lf 765702103586127908) (lf 1630343)) (node (lf 792728653582860428) (lf 1035913683047710748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 8855301946572114755638) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 828743704423596040) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 1026937269984591883) (lf 999890383721447462) (lf 1812111379)) (node (lf 100617327796375) (lf 94561490010152) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 131954281152576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 101164197216264) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 3489988632) (lf 1071965570347958342) (lf 87421711769747)) (node (lf 55531042086981) (lf 136347495645224) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 8855464093750886432854) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 7969786150348663422988) (lf 3162463) (lf 3162463))) (node (node (lf 29140078370853) (lf 1080980466318344216) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920055308) (lf 918834384642424884) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957436235982) (lf 1103478675661520916) (lf 131957436235982) (lf 131957436235982)) (node (lf 117656804573208) (lf 8191327227616722354196) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 1106053) (lf 963856091224653852) (lf 747680008495218710) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 15301640216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1026932871938015284) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 134701583761450) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 131948911951879) (lf 891802893152731172) (lf 42334217805837)) (node (lf 62125695672361) (lf 8486367050803601473564) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 123157516910646) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 7010456377123196321800) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 1026943867054456843) (lf 7969903263730184568880) (lf 46732801155093)) (node (lf 12752076954) (lf 426024) (lf 12752076954) (lf 12752076954)) (node (lf 123160269340878) (lf 1035940071595622476) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 74773770665992) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 100059182432280) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 819749693805723692) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 8855473106447699329120) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359083) (lf 6125012668180596998164) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 100064886702120) (lf 7305766419586253045782) (lf 1089541)) (node (lf 26940786647049) (lf 1008892084880736284) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716465226540220432) (lf 1035945568885194804) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007253) (lf 134702925938750) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 1080963973643681803) (lf 792724799251415078) (lf 647199)) (node (lf 131954281685136) (lf 963856088204754972) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526426882133) (lf 116561118134336) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326229) (lf 738665112659066888) (lf 3326229) (lf 3326229))) (node (node (lf 30238650343447) (lf 15435874315) (lf 999906881764573252) (lf 30238650343447)) (node (lf 106115691372703) (lf 1026926274868150312) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 8412724220483030745172) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 7305577262904345001996) (lf 3342667) (lf 3342667))) (node (node (lf 15100797085) (lf 963870381587218456) (lf 15100797085) (lf 15100797085)) (node (lf 8486466157489704943750) (lf 7896071249239915102252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 15435907174) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506547) (lf 828753600833699860) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 101165405372442) (lf 13221601413)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1080990361923141684) (lf 1744981) (lf 1744981)) (node (lf 1693419988264484952) (lf 828739306377019400) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 1026932871938015243) (lf 891803991053746214) (lf 5435957261)) (node (lf 34638307581975) (lf 8855464061865049227292) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043093) (lf 123158187999296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309861) (lf 765686708812726280) (lf 3309861) (lf 3309861))) (node (node (lf 7896026205551422750854) (lf 864776894657298456) (lf 118759604682840) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 116555346772008) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 9150666041026793046100) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7453223273088327909388) (lf 3359063) (lf 3359063))) (node (node (lf 11208532131) (lf 1008918473160097816) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 8412724198492798189612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929839) (lf 1103489669972656136) (lf 62129856929839) (lf 62129856929839)) (node (lf 85771235328024) (lf 999900282278887444) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9739988966106397196292) (lf 11543085063) (lf 7453277329477995986980) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 10469408796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 8265060179407863906358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 7969660047360073564168) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 792726999885283370) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1026915279751708712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 8486457149184428113996) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 7453340364479616499720) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 6040125464) (lf 999910174930747466) (lf 1286173)) (node (lf 11953940565911115702276) (lf 123152416636968) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029942616103) (lf 14362165334) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 891813890684928012) (lf 3375457) (lf 3375457))) (node (node (lf 55528894275589) (lf 1026938369496236056) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793849485) (lf 1026920777309929524) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 134700241584150) (lf 62129856913457) (lf 62129856913457)) (node (lf 125351036649483) (lf 1071938082557460500) (lf 125351036649483) (lf 125351036649483)))))) (node (node (node (node (node (lf 155653) (lf 131948911722507) (lf 6272631657866327261206) (lf 155653)) (node (lf 125355869642914) (lf 14362001432) (lf 125355869642914) (lf 125355869642914)) (node (lf 990904631520952460) (lf 954868679756480564) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792259289136) (lf 1103489671851704356) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 79174032212100) (lf 116553870114827) (lf 8781442902787499622436) (lf 79174032212100)) (node (lf 3154468903) (lf 819740900128636956) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 7896161326730020814902) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 6272568599774962565128) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 117653784674315) (lf 972870984980430890) (lf 12013756563)) (node (lf 12886417590) (lf 100059182432296) (lf 12886417590) (lf 12886417590)) (node (lf 1008927826794610844) (lf 8486466156383682871372) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522869) (lf 8191237149027105013768) (lf 3522869) (lf 3522869))) (node (node (lf 10537361557) (lf 327704) (lf 130849266532432) (lf 10537361557)) (node (lf 125907840311491) (lf 1117018059967332392) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 123152416637018) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 1071957875780075532) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138823) (lf 1080949679992307723) (lf 792716003158392854) (lf 1138823)) (node (lf 100066766635142) (lf 131948912394264) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 963886874261880884) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 1103500667773452336) (lf 2007251) (lf 2007251))) (node (node (lf 112710479093893) (lf 425991) (lf 90166933454884) (lf 112710479093893)) (node (lf 91882494582086001678942224) (lf 7822338307344378200092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068487) (lf 131953610063926) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326221) (lf 693629116385280008) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 15033171979) (lf 972874283515314224) (lf 117108525670547)) (node (lf 532509) (lf 100061598367784) (lf 532509) (lf 532509)) (node (lf 122609909481630) (lf 131955086458956) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342661) (lf 8781650052977196253192) (lf 3342661) (lf 3342661))) (node (node (lf 1302683) (lf 6040223768) (lf 1302683) (lf 1302683)) (node (lf 12027664488512300269574) (lf 1008900880973856812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 131956428636256) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162479) (lf 6493992585651732906004) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409392645) (lf 112159514787880) (lf 909809593470238742) (lf 1409392645)) (node (lf 10920940888539839889416) (lf 1116978477548240924) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5704933443) (lf 131948912263220) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 134703731245130) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 105559156588555) (lf 855785095410728998) (lf 1302673)) (node (lf 3691405331) (lf 8855401011470265925660) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769429) (lf 8855401031261475225664) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546404981246148614) (lf 868363) (lf 108864000032838) (lf 84023517546404981246148614)) (node (lf 106115691389105) (lf 12885426216) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 123159530176596) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 666609717644263436) (lf 3490125) (lf 3490125))) (node (node (lf 15101075601) (lf 954868679756480536) (lf 15101075601) (lf 15101075601)) (node (lf 14497136836) (lf 8855301941074556616748) (lf 14497136836) (lf 14497136836)) (node (lf 1630363545428901930) (lf 16643981418) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3449251) (lf 8781397857995132813332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 136348770959400) (lf 747687703466000420) (lf 73735)) (node (lf 95119232770189) (lf 819740897712701468) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 16107044916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905708437720) (lf 8190984947447971807240) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187981) (lf 1080976068271767563) (lf 8781559997477323096102) (lf 1187981)) (node (lf 101717107957911) (lf 9150620974244193681436) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 125357211287616) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 7305703361494888349704) (lf 3309863) (lf 3309863))) (node (node (lf 1261056275853262868) (lf 1026906483658555416) (lf 107759119499332) (lf 1261056275853262868)) (node (lf 15235342531) (lf 1008923970718318632) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 8412724221582542372950) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 7305658327697637818380) (lf 3277145) (lf 3277145))) (node (node (lf 12013854883) (lf 1117004865827602456) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 125355869110316) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 1103478675124649996) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9328558104) (lf 882786896194338836) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 155659) (lf 85771235426332) (lf 8191093041535610290198) (lf 155659)) (node (lf 125355869642884) (lf 123152416636952) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062970472097415308) (lf 1035933474257109044) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 1103475378334548006) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 352267) (lf 117653515960331) (lf 101166076461092) (lf 352267)) (node (lf 7449468967) (lf 819740901202378780) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 8486466144289054965814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7305586267904576503816) (lf 3547567) (lf 3547567))) (node (node (lf 29138736029715) (lf 14362402902) (lf 972878686393663536) (lf 29138736029715)) (node (lf 136352328261814) (lf 117653515960360) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034719) (lf 112157300310092) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309885) (lf 8781541966586139164680) (lf 3309885) (lf 3309885))) (node (node (lf 121506572230805) (lf 963864884028997656) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758931077) (lf 1117019159478976552) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 868442) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 6124994653782087483412) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 94567060045864) (lf 891813891356016662) (lf 1204363)) (node (lf 1035927981061849222) (lf 16643981336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 116555346772020) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 134703329247300) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 864791193341919286) (lf 999889284209819684) (lf 7526974222789667537028)) (node (lf 132504104607917) (lf 8265096193911231774748) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191327264458147414166) (lf 7896161332227578953792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 828752500516749320) (lf 3260687) (lf 3260687))) (node (node (lf 116558702747794) (lf 1117018061242564708) (lf 891817192172601406) (lf 116558702747794)) (node (lf 1423172670111186972) (lf 100062672109608) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 193520556818520) (lf 8486466160781729382484) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260743) (lf 6051198665889813790732) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 7113965592) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1080958476085526572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 9150621013826612281444) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408241) (lf 7305649324896429572116) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 117657073008680) (lf 999881587628425238) (lf 4630814725)) (node (lf 10994736874783114616842) (lf 7084324429206577840156) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6107586579) (lf 1080987063388209204) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302663) (lf 1035933476740448320) (lf 101166210482214) (lf 1302663)) (node (lf 1466531) (lf 1080949679992815644) (lf 1466531) (lf 1466531)) (node (lf 12691900407449987498068) (lf 1035933474257322048) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 118208171532435) (lf 16107266160) (lf 111063023288394) (lf 118208171532435)) (node (lf 106115624272048) (lf 1117004865827602472) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181459491) (lf 125358553464916) (lf 7181459491) (lf 7181459491)) (node (lf 3342673) (lf 6493929530858903093260) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880251736208) (lf 1035933474257109016) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14497136776) (lf 8412670155297269645356) (lf 14497136776) (lf 14497136776)) (node (lf 16175177901) (lf 1103466580228128776) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 792714903646765076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 918828887084204043) (lf 6494019616045590200356) (lf 1122439)) (node (lf 130304007577765) (lf 963856087936040988) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 8265006136212335362102) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905573990584) (lf 6051198663690790535176) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1450129) (lf 963886874261880843) (lf 1071947978161913894) (lf 1450129)) (node (lf 135802102669479) (lf 9150666010240467468316) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1116998268758081600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 792708308187611144) (lf 3162411) (lf 3162411))) (node (node (lf 10404098780955983101962) (lf 1116978477548142616) (lf 8781560015069509140550) (lf 10404098780955983101962)) (node (lf 46734412128323) (lf 1117010363385823272) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260036) (lf 9150593984532266614870) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440987) (lf 7969759128750899150860) (lf 3440987) (lf 3440987))) (node (node (lf 8338730055520019054755) (lf 1026937269984591896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 131952938975276) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16108085478) (lf 134699570495500) (lf 16108085478) (lf 16108085478)) (node (lf 116557292929048) (lf 972858889278717972) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548883) (lf 819740903148535836) (lf 747680006884605974) (lf 548883)) (node (lf 56628540153895) (lf 1035953265466703896) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 12885426228) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 134701315325990) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 125353654517812) (lf 882795693897973796) (lf 1400971)) (node (lf 62125695688745) (lf 7896071240443822080028) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881991) (lf 8486511180285328752694) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 8191029983444245594120) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 1106010) (lf 8191210149419573297200) (lf 29139004497941)) (node (lf 12013887643) (lf 126450682724392) (lf 12013887643) (lf 12013887643)) (node (lf 12913148743045081579550) (lf 1026932872340865100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 909801898499457032) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1080958476085461016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 1117024657037197352) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 9150612004428334268512) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 7969669061156398088212) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 9328558120) (lf 999900282413105174) (lf 1597587)) (node (lf 26940786663433) (lf 864776894657396764) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395921) (lf 117653784674356) (lf 53331750395921) (lf 53331750395921)) (node (lf 1108019663920054450) (lf 134705074077790) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 253969) (lf 100061598367755) (lf 8781415882289246978086) (lf 253969)) (node (lf 131954281685164) (lf 8855392004271011168284) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798001593970114710) (lf 954868681233039424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 738665111048454152) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 126453166194790) (lf 1071961177267748926) (lf 1237015)) (node (lf 1432179319744348190) (lf 954868679756480552) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101321433) (lf 117661971955796) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 828743704692031500) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 864791188308672536) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 8412535047308448284716) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 131956697071716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359091) (lf 8191093040436098662420) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 125351036780555) (lf 792718202181648410) (lf 13221568645)) (node (lf 26941055131685) (lf 774704903854850076) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 1080989262411497524) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 6124949611188743929864) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 12885426187) (lf 1071957877524906022) (lf 1187857)) (node (lf 3557072917) (lf 8855446047466539712540) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987481624) (lf 8412724209487914467392) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293467) (lf 828755799051681800) (lf 3293467) (lf 3293467))) (node (node (lf 963857191810515078) (lf 774704900767711256) (lf 12348883024) (lf 963857191810515078)) (node (lf 5033746499) (lf 1008922871206674472) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 126458065109076) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 7969669056758351577100) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 12885426200) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 9150548925446248644652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1103478674856214536) (lf 1957999) (lf 1957999)) (node (lf 100064618266635) (lf 891813891221798932) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1122313) (lf 94565113888779) (lf 828759099465662500) (lf 1122313)) (node (lf 1062946280693907620) (lf 85769020932124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 105565330604086) (lf 121510330671253) (lf 121510330671253)) (node (lf 16376496348) (lf 7010429355525432049672) (lf 16376496348) (lf 16376496348))) (node (node (lf 1812127763) (lf 1026937272601968724) (lf 8781650069469870669862) (lf 1812127763)) (node (lf 105015642742935) (lf 819749693805658152) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 136352327729216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 972878683709308936) (lf 3178801) (lf 3178801))) (node (node (lf 10671595675) (lf 105557411561496) (lf 999907975907491910) (lf 10671595675)) (node (lf 46734412128261) (lf 737320) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008066820014244) (lf 125358687682646) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244383) (lf 8191147079233580695564) (lf 3244383) (lf 3244383))) (node (node (lf 55528357437477) (lf 1117009263874179096) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849541) (lf 954863182198259764) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040902862) (lf 134702523645972) (lf 16040902862) (lf 16040902862)) (node (lf 117653515730955) (lf 972858890352525332) (lf 117653515730955) (lf 117653515730955))))) (node (node (node (node (lf 1138821) (lf 85767946993675) (lf 6494019608349008805910) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 126450951569432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1035940071326974004) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 134702523875376) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 131948911951883) (lf 909817290051633188) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 864776897476165660) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415255) (lf 125356540198966) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 7305604282303086018568) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 1035951068658057312) (lf 972874282441506864) (lf 46732801187861)) (node (lf 11946770586) (lf 864791188308672552) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926440472734) (lf 126457528238156) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 1071931485487497224) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 105557411659800) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 864785690750517292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 126458870415456) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391851) (lf 6493947549655459119124) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 105557411561479) (lf 7969849206241004863510) (lf 872488965)) (node (lf 57727649128485) (lf 1026906483658653724) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396716473473078771728) (lf 1080981565829988404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 134703328591940) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 12214919222) (lf 7969786164642314584102) (lf 647215)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 8265105220901695832128) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 8781388844198808289288) (lf 3162391) (lf 3162391))) (node (node (lf 47830836387863) (lf 15436177510) (lf 107764488405060) (lf 47830836387863)) (node (lf 12819292319) (lf 1035933474257109032) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 8486511196778003169364) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 7453151215494289850380) (lf 3375437) (lf 3375437))) (node (node (lf 15101075615) (lf 1008906378532012056) (lf 15101075615) (lf 15101075615)) (node (lf 14564253893) (lf 864785692495446060) (lf 14564253893) (lf 14564253893)) (node (lf 61030076801067) (lf 9150666050922397696102) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 747678907372978196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 131950455947304) (lf 8191210137324945391642) (lf 11074183301)) (node (lf 26941055082509) (lf 774704904928591900) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1117019159478976564) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161192) (lf 7231754255613330292744) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 1026932874555457612) (lf 8191246172719034187814) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 9150611967044938924060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272279) (lf 8486529200181396406336) (lf 15101272279) (lf 15101272279)) (node (lf 3162407) (lf 7969759126551875895304) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 918820090991050776) (lf 1071975470918910040) (lf 13745439023113)) (node (lf 14161584323) (lf 1080980466318344232) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264549) (lf 131955623329876) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424599) (lf 7969732107153134878732) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 1026932871938015256) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532298) (lf 9150593961442522431532) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856897103) (lf 134699301863432) (lf 62129856897103) (lf 62129856897103)) (node (lf 9060024344) (lf 101165002719252) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 9740061023700435124228) (lf 11543085067) (lf 792723699739787300) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 7084369465202851627036) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 8486421108292781178934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 8191020976244990836744) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 1117009265149542484) (lf 101166479114282) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1035922479140667432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 954875278302806092) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 8191210127429340741640) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 125351036780568) (lf 1071967769371410506) (lf 15944730714125)) (node (lf 13758931139) (lf 1117015860944044072) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 9150666042126304673878) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 909828289194442764) (lf 3408225) (lf 3408225))) (node (node (lf 88255274378863047984037892) (lf 1035945568885194776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886871693) (lf 1035927976698888244) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 134702523695130) (lf 62129856716849) (lf 62129856716849)) (node (lf 125353654517784) (lf 7010456384819777716246) (lf 125353654517784) (lf 125353654517784)))))) (node (node (node (node (node (lf 286725) (lf 1105944) (lf 6493992586751244533782) (lf 286725)) (node (lf 1026915284114751620) (lf 737304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062962225558880396) (lf 963875879145439284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107185) (lf 134701180911652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1138699) (lf 116557561364532) (lf 101166076264484) (lf 1138699)) (node (lf 4228243499) (lf 8264961085922410414108) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 954863183674900534) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6493929528659879837704) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 999892582744703018) (lf 14161240211)) (node (lf 136352328261814) (lf 105557411659816) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 8855401037858544992332) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 7453376393276635529224) (lf 3359031) (lf 3359031))) (node (node (lf 10537361549) (lf 94561490010136) (lf 999917871512141912) (lf 10537361549)) (node (lf 125908377182403) (lf 15301640232) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 15033172058) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 909804097522712588) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 7969786155846221561878) (lf 1204359)) (node (lf 126455045701766) (lf 868376) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 1008922871206674484) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 134701986414640) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 1105972) (lf 1071946878650286116) (lf 112711552835717)) (node (lf 91882494649641645491159056) (lf 112160655638556) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976533143) (lf 136351656640566) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 125351439925259) (lf 8781623053369664536624) (lf 117108525670533)) (node (lf 434221) (lf 1008906378532012072) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 136353133035596) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 1071931485487693832) (lf 3162439) (lf 3162439))) (node (node (lf 1302679) (lf 123151745187864) (lf 1302679) (lf 1302679)) (node (lf 12027736546106338197510) (lf 1026915279751774252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 136354475212896) (lf 57731273498665) (lf 57731273498665)) (node (lf 3285391) (lf 828752501322055700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 116557292929064) (lf 82470352060438) (lf 2483134469)) (node (lf 1400875) (lf 10469310492) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 737332) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 16442523728) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1008911876090232843) (lf 882806693175001126) (lf 1695889)) (node (lf 1499315) (lf 9150548916650155622428) (lf 1499315) (lf 1499315)) (node (lf 53332287332377) (lf 9150548936441364922432) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 7453232278088559411208) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279848181766) (lf 1138794) (lf 1071965575314260038) (lf 84023517546408279848181766)) (node (lf 12953575609) (lf 1026932871938015272) (lf 12953575609) (lf 12953575609)) (node (lf 6913024067) (lf 8486529211176512684116) (lf 6913024067) (lf 6913024067)) (node (lf 3178833) (lf 8781316788803793485836) (lf 3178833) (lf 3178833))) (node (node (lf 105563720745104) (lf 963875879145439256) (lf 105563720745104) (lf 105563720745104)) (node (lf 118760544960648) (lf 9150449846254446313516) (lf 118760544960648) (lf 118760544960648)) (node (lf 1630361895557480490) (lf 136355548954736) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473785) (lf 6494019607249497178132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 327691) (lf 7969741127546529169444) (lf 188423)) (node (lf 130303739125925) (lf 864776894657495068) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 16643981364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437688) (lf 630578721601978376) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456909) (lf 1117004867103031372) (lf 972868784883367974) (lf 11879456909)) (node (lf 105015777091751) (lf 126454307012636) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 1035933474525855808) (lf 16711885013) (lf 16711885013)) (node (lf 3326247) (lf 792708306576998408) (lf 3326247) (lf 3326247))) (node (node (lf 10330573011789929414664) (lf 1035913683047514136) (lf 909835981749305414) (lf 10330573011789929414664)) (node (lf 14161633475) (lf 1026938369496236072) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 8486511197877514797142) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342681) (lf 747674510937079820) (lf 3342681) (lf 3342681))) (node (node (lf 15235080355) (lf 13690830872) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 126455380754476) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 134702523580428) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 100064618266648) (lf 891794095449096212) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 286731) (lf 774704906874748956) (lf 738672809240461334) (lf 286731)) (node (lf 1368103) (lf 1080987063388209176) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 105560230330420) (lf 1695823) (lf 1695823)) (node (lf 16175186096) (lf 1103478676869480486) (lf 16175186096) (lf 16175186096))) (node (node (lf 614411) (lf 117657073008692) (lf 7969849213937586257956) (lf 614411)) (node (lf 7449600047) (lf 8855256896282189807644) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 8855401025763917086774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 7453160220494521352200) (lf 3178761) (lf 3178761))) (node (node (lf 46730922074131) (lf 125351037190155) (lf 101166881767472) (lf 46730922074131)) (node (lf 16644571321) (lf 6040223784) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001999) (lf 13690945612) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162431) (lf 909801896888844296) (lf 3162431) (lf 3162431))) (node (node (lf 10537312397) (lf 1008900880973791256) (lf 10537312397) (lf 10537312397)) (node (lf 15369674949) (lf 15435874344) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941383) (lf 16107044954) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 6493929535256949604372) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335435) (lf 94560953106443) (lf 909828289865531414) (lf 1335435)) (node (lf 26940786663461) (lf 774704900767809564) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 1080980466318344244) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 134703463465030) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 954863185621057590) (lf 1071946878650482724) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 8412670146501176623132) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 8265096213702441074752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 7010501413119470108680) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 15301640199) (lf 104465953325118) (lf 116558232961156)) (node (lf 1564735) (lf 1080963973643681832) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 963886875604074580) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 131948911951896) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 1116987273641361452) (lf 13893165251) (lf 13893165251)) (node (lf 66528037642341) (lf 126459138850916) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441009) (lf 7453223277486374420500) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 123154362794024) (lf 8781650060673777647638) (lf 9463472261)) (node (lf 11611234467) (lf 7527046286976412385308) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 1117015860944044084) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 5534653800828964536328) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 1080969473014235200) (lf 972878685722574886) (lf 1695879)) (node (lf 1466515) (lf 10469720092) (lf 1466515) (lf 1466515)) (node (lf 12691792317210438565912) (lf 1080969471202115648) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195163) (lf 747672311913824264) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 16644104312) (lf 1071967774337515594) (lf 118209782145171)) (node (lf 1597507) (lf 13690830888) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1035944469642133588) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7231799293808627335180) (lf 3375445) (lf 3375445))) (node (node (lf 123158188507280) (lf 105560230330392) (lf 123158188507280) (lf 123158188507280)) (node (lf 14497120392) (lf 8855392013067104190508) (lf 14497120392) (lf 14497120392)) (node (lf 15906676941) (lf 1103472077786349576) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 7969786154746709934100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 1026915282100977708) (lf 7453250307880231714852) (lf 1237127)) (node (lf 130304007577741) (lf 1008892084880834588) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 8412580088802280210486) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 6124985639985762959368) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 116554273030155) (lf 8191327237512327004198) (lf 1204243)) (node (lf 105015642841255) (lf 131951865233436) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 12885770304) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 8781442887394336833544) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 10469212184) (lf 999907975236288582) (lf 85232590831888008332066826)) (node (lf 55530505150531) (lf 14362001448) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 123159664394326) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473755) (lf 765688909446594572) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 1035944469373550616) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 136350985551916) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436235982) (lf 1103472078591655956) (lf 131957436235982) (lf 131957436235982)) (node (lf 116553869885451) (lf 999880487445594132) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 548899) (lf 954848891969896476) (lf 7969741119849947774998) (lf 548899)) (node (lf 56628540203047) (lf 1080989262411497496) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 963882476215304244) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 126452897726516) (lf 891802891542118436) (lf 1663115)) (node (lf 62126769446959) (lf 8265006121918684200988) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881943) (lf 1008906379203444790) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 675614717875765256) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 737291) (lf 855780693203468336) (lf 46731190542357)) (node (lf 12752142506) (lf 131948911951912) (lf 12752142506) (lf 12752142506)) (node (lf 123710025162959) (lf 9150611993433217990732) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506497) (lf 972852292208951304) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 1116987273641295896) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 16107044904) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846534) (lf 125359358771296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309929) (lf 675621314945531924) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 100064618266664) (lf 101165136936982) (lf 1597603)) (node (lf 57727649128487) (lf 954848888546983964) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192721) (lf 1008923970718318644) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040053) (lf 16443179112) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 1008906381149601846) (lf 828759099599880230) (lf 647185)) (node (lf 131953275011216) (lf 9150539909450900865052) (lf 131953275011216) (lf 131953275011216)) (node (lf 1777753) (lf 8855392024062220468288) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 7969732104954111623176) (lf 3227925) (lf 3227925))) (node (node (lf 30238247673875) (lf 1080990363735162982) (lf 909834889216999492) (lf 30238247673875)) (node (lf 12953575607) (lf 963875879145439272) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 1035944469373599828) (lf 15101305049) (lf 15101305049)) (node (lf 3244363) (lf 7010429357724455305228) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 918834384642424856) (lf 14966841503) (lf 14966841503)) (node (lf 15503909063) (lf 100067101294636) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 136354743648356) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391859) (lf 738671709728833556) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 125353654517800) (lf 101165405175834) (lf 10000375941)) (node (lf 26941055131661) (lf 8264916049926136627228) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1117018059967332404) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 6272523563778688778248) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 954875276826345479) (lf 8191237165519779430438) (lf 1140957193)) (node (lf 1387137825643986964) (lf 123155772080156) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 8486511185782886891584) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326235) (lf 7305676339897124077576) (lf 3326235) (lf 3326235))) (node (node (lf 963870385950048390) (lf 85765396856856) (lf 130854232637520) (lf 963870385950048390)) (node (lf 5570617411) (lf 1026937269984591912) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 1080980466318524500) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 6272631652368769122316) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 954875276826345496) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 117659287601196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 134702523547656) (lf 62129856929895) (lf 62129856929895)) (node (lf 85770966892568) (lf 101165002522644) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 22541666164741) (lf 1080958476085461003) (lf 7010555471708161441828) (lf 22541666164741)) (node (lf 1062946280693907596) (lf 1080949679992504348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 7822338321638029361206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 7453151213295266594824) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1035944471588290644) (lf 1071947978162110502) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 864785690750451752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 8265096220299510841420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 101164197412872) (lf 3211569) (lf 3211569))) (node (node (lf 10537361555) (lf 116553870016536) (lf 8781650087062056714310) (lf 10537361555)) (node (lf 11953868503918561476612) (lf 1026943867054456872) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 9150621006130030886998) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 792710507210866700) (lf 3277151) (lf 3277151))) (node (node (lf 55528894308389) (lf 14227767320) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886871749) (lf 963870381587218484) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 134700107366420) (lf 1974385) (lf 1974385)) (node (lf 6039994379) (lf 999880488116797460) (lf 6039994379) (lf 6039994379))))) (node (node (node (node (lf 1204357) (lf 1026906483658555403) (lf 7969759134248457289750) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 1080990361923141656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 1080976068271767604) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 1103489672657010736) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 131950724382772) (lf 8191264186018032074788) (lf 81000833945388945089052676)) (node (lf 62126769446953) (lf 8855301932278463594524) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 8855473083357955145782) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 7453178234893030866952) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122309) (lf 1035951068926492768) (lf 999895880608383024) (lf 46732801122309)) (node (lf 104465551409306) (lf 918834384642424872) (lf 104465551409306) (lf 104465551409306)) (node (lf 123160269340830) (lf 1117004865827848268) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227973) (lf 8191327221019652587528) (lf 3227973) (lf 3227973))) (node (node (lf 4228112407) (lf 112155286732824) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 918828887084269612) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1080987063388291168) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441003) (lf 693635711844433940) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 105557411561483) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 57727112224777) (lf 1035913683047612444) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 1117010363385823284) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 134703462613062) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 8191147093527231856678) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 8412679153700431380508) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 8412679173491640680512) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 6272640657369000624136) (lf 3211543) (lf 3211543))) (node (node (lf 47832447000599) (lf 131948912394251) (lf 1071964475802632260) (lf 47832447000599)) (node (lf 105565935550622) (lf 105560230330408) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181475939) (lf 1008922871877861460) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 666609716033650700) (lf 3391821) (lf 3391821))) (node (node (lf 12953297041) (lf 100062672109592) (lf 12953297041) (lf 12953297041)) (node (lf 13356277897) (lf 8265006130714777223212) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 131956831289446) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 7969741118750436147220) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 131948911853579) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 97318390292645) (lf 8855211860285916020764) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 15435874356) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 7305541231908302716936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 1035940073810214988) (lf 8781541983078813581350) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 125354795368476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 1026926275271098432) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211559) (lf 8191120055436793167880) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346069) (lf 954848888546885656) (lf 122058139566174) (lf 48929945346069)) (node (lf 15235326147) (lf 1117009263874179112) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 136353669906516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 738667311682322444) (lf 3490135) (lf 3490135))) (node (node (lf 12013838499) (lf 1035940071326973976) (lf 12013838499) (lf 12013838499)) (node (lf 112163810721930) (lf 123156845821996) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856897071) (lf 134699302060040) (lf 62129856897071) (lf 62129856897071)) (node (lf 9328459800) (lf 1071957876316946452) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 9740061028098481635332) (lf 11543863340) (lf 7969786163542802956324) (lf 9740061028098481635332)) (node (lf 3288719399) (lf 7527091322972686172188) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 8855355989767643299894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 666607518621007880) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 14227767303) (lf 1071957877793341482) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1080958476085461032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 8855392030659290234956) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 855758702970912776) (lf 3391797) (lf 3391797))) (node (node (lf 1946378261) (lf 126450682626072) (lf 118754235842640) (lf 1946378261)) (node (lf 14295802051) (lf 15033172008) (lf 14295802051) (lf 14295802051)) (node (lf 65428391780423) (lf 131955757547606) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440993) (lf 101164465651724) (lf 3440993) (lf 3440993))) (node (node (lf 125905692565667) (lf 117654858416152) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 1080963973643681844) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1103473179177041956) (lf 62129454063665) (lf 62129454063665)) (node (lf 126452897726488) (lf 7969687076654419230742) (lf 126452897726488) (lf 126452897726488)))))))
set_option maxRecDepth 524288 in
private def p35242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6434086e4a5d700d41ce52e983ee469a973c1a701a54b960ed8208a5c70edc25846ad8856168205fc6ad017d4b86027806d247d4b7e02991b6a5bb014c8ed4d038912340a958c01925621a7a042c0290042021296dd24f01411b063608152a44701bc0aa86c1803e488a35cc7a70d711aae03280bf00ca089435582d90d814b66393868ea5af01940478683256d4b563678728a5a7160c968c7b70f25494692880bea45f0a1491747358f9e1cd2967c09501a50f7604b83dc8d4f019405f86a70f9a1a3c03e800704194b3615780d2a59703b40e452c98a4e0722929c0bf24a6050a1f0c09707c14b1e03880d2a58b149c21c52c38a4e10f2960c0ed01a54afe16d923aa57b031c15d52bb807a028295cc5d715cd4ade208806506aa0e9a95ac0bf0d4e1f343a3843aa5670394069407b80ca002403d46b18d6202fa958c7bd0cf914562768514a55f1a4c3a552ad8912107c34183aa8d831ef436052ab8d4e02fa954c0bf0d4e1f34347807c841b083410d47b78fa21edc30f408180ca0202953c05d02514a960328231008201e2951c6930df148ae9158080a543019403d525d80ca010c03d4333832e03142f383330bee0d0415d523b80ca49743bc86e50432004c003923aa4bb019434b86c524b94946928821e8e231e9c388529fa4aa1b42921c019017e490c33d46f38ef21bca38fc7bd0e3d4a760ee8276a53703dc91847318e2a1cc294cc18f23a5493e92780bea52f0164132929583ba080a354c6a9017d491605f924502d94a4e1a5830ea5230d14180524d83b6493293ac05d24e94a3603280d725194a3e32c830ea51b027403d928b8d261a7a944c4470a1213ca943c5091b2d4a16221846084930234124528380da014491151d980da01448ec52818e9a1c5435246a38de61de4351526f8122039c135926e935b49fc4d68c2d022e29d293fd27f022a046c559527f93e204744b446818ef21a0293ec0c5019a495a90fc4430992487a345c68b0ead1dae3e8876aa4f7495437852798a5a47a432f47c38f8a1f0a357c6af017d1d463e88750a4ef16948d3522981ca48a236ec0e30db949d60ed8202a46301bc0d992308ddb1f3437646e18f7a1b82349c7bd0d2549ce03380bf24a60522938c6ef0dee0a9234ec7cf0d3948d62b1861f246a1e12937c059015549b636f926b8f9e1bba928d2510dc1498e0349262a49f1a9c3e6869a8dbb024402780aa8d0f013c02881948d071cc405f86870d6119e636e86e50cf21a0c347872f249d49a635580bea49f493c03e5267817e0e9c355872b8f7a1caa932c6e50ef21cba931c1d9043549861aa84890759497e1f389e28d831b040a0525d80f200140a0525b813a0a8c92cc69d0def1f3c37b525780a2021292ac7bd0d81494e36092518f7a1aaa37dc6830df5493e00483a6a45302440c792288d7b1f3435e522b817e48ac347524d80e20b9c11246d38f4e1b4a925c1f71ac948de91b86dca49306640a052478f9a1b72367c7cf0d9d1c9e3e68726a48b1b3c921c7cf0d51490606282b2a47f038c042523d81ee054a361c6c30f4e1b8a91dc14100f248e635e92378f9a1a3a35ac7cf0d6948d63e987b4a38b025c8e252338d061b923cec7d10f3948c61748152841b1b9405f86830d5d08161028021041948be0ec8218a45b0a8c05f86f524571f34353522980ae02aa913c07103b608923d8c07103b6089a344c6890f61489601180370405488e07480848e1718ec1c484ff08ed1a36346870aa44307940f386348ccb18dc2738664a43f118c90ec7570cbe1a2e34587c8a4371f0437fc7d10dfd48663278637060619a290bd1c70071485629684410efe484e3a98462a423077402c82068e0f1f4c383520f8ea21f443be4ba786422e9a906c44308c5482e09f82dea413193431b84e10cc9481e15f821505b91ee63dc861e8ea71f143a946c98d161b22902c74f0ed31f4c3b452038ed21f4c3df520181da0aca8ffc6370cc947f630f876d0f8a1ee28fdc74f0eb71f4c3ad51f986320c6c1668250a3ef00cc01a8558a3eb07ac12851f38c92130409f848ca3e3188c8d451ef86ee006438d87cd0ced47b632d91eb8a5647a63e187c50efd479e31c856d0ce611da8f2c44108c1478e0ef81dd0639478618e91df812a077412851d78856475a8eec4a7093e04228edc06d23b303ac04243d986c20f628ebc4952379475604b842506c20f828e9c0f702514746094803304111c3e3e6870ea39f031c06881c88003002400280010826121c1d28143239b1cb48e5c7a70d85472606580cf0071471e0ef81e10c69471621383e0a38701cc332864b0c9a0eea8e0c609237f10bc06951bd83561472335c64b0cd546ee07491b9834e07228dbc0e9236b01b404247738f9a1dca8d9c0f70255074627d840c8397074406281ca8cdb13a433651b18ba619d28d7c6370cd9147e1a582ba896710e439387cd0e8d0f6604b842507b112b6259862b0959146e28f80d10a3546b632184cb0cbd46ae31291a98a0619d22e2c3d30b89469e32e8563234b1f043c3c7d10f0d468e27d8674a3430f4c27b519f8b2608b28cec6410986197a8cdc10702f14666317862b044a16728cbd1971a8212ec6b55197897e131469851958c86197a8c9c32506562f128c8ca9f0646297a8c7c45108a600e2116c1e304594636284844709e1) (ReplayFast.packedGroup 6 0x4f5e22084b908c54f563c88784a46b14f491a53d389f211da9e8c64f0ccd04b6099801f02594f3e317856ca79b15849e5c7890f3d4f262e48610a78f47fc314856ea78b1d443c385610c3211829e1c6390ce94f06054840ca77f195425a53bd8caa0bea9ddc38f2773113c23d53b7871e11fa9dac0ed0a7206ac8e053b3889e11e29d8c3950ae54ebe25b8538a75b1df429551e7871e479a909c08b011e4e4422192130ed94eae1bc93a98e1a1d229d3c7c10cbd4e96093847ca747154c2a8803883831314230836b081906ee0e081bb01a54e862718538a73f0ab4306539d811e02241f7539b811e02349c953998f861e7a1f7c43307dd4e5e944876d272b1f0c32f53938a7e171a9c8c44309ed4e3e034872f0e5648cc934800f04354ace04892b2a71b007c10152d1a5a2161282ec05b015940fe1ee83e106b60742800c05d04113ff67fe8199207d3ff68008ffd03424172800c19f0336068c800503f833a066c81f51158d3a1ca2811c1a30342408a814d115033e40a29c5c0df01ae03747b8538984824e1e1aa9385874e4e0e96c807ca70310ac0d2849f2336070428e537f80ce12243de91cd02914df635e869aa6f718e4104537980860374120807ca6ef13ec0bc801f01594dd602780aca6e703fc97c53718ba6102a9b7c0c70be14db606d804907d60282938c25503ae49c29b5c1a70692073a9b4c5370ce94d9e2428148a2f3010403e5167a2f2105420f9166a2f345e42099168a6cb00d407d80fd07764d8e2c4858f0c694d862ac8634a6bf03b4914818f00ae09bc056813326bb13fc9adc63b0ce94d660488194a6af140433a53558a0602ba9a9c36506c618d29a8c73107494916046828724894d3e91b821aa69b0b6c078922f0d860502983c1a9260d4d2e3d0876d09e14d26076834905654d1e91b8218a68b0c9c090534388560eea9a0c06f0366034a99fc03d07d64a8499ed28b013d4cee34c93398e9a10f299bc1b502a54b9e03792e6a66b09b433a5333851249a2998c5cb0ce94cbe0cd816ca65b0cfc995c2c706394ca615d93278b9a09e2992c33901a54c8e0db91bea6431364227870aa63f0d441d2531d802e0e9a351c03d01ae1a8a98bc6b70d3a4c5a98dc3eb013d4c662fb85baa62f0484193809ca62b050c8e5867ea6271e0c358868f0e6201f4988c00907494c3e31b8674a61b12240a4530b88be048a35cc6b90cfd4c261ac83baa60f063c0e3530584e219d2981d237245d4c06349807ca5ff014c8da52db85b20c1296bc351074d4aee1a38304a55714f48d3528d885a034a938c27d24e2092a932c38b0b9e47c42b6475f8ebe187a351c09d0d46092a1afc1930ce90d761af835d0c69498602c8271080202ba92dc19d0f05495e02891b4a4a30364023825d0fa5474617f8154a387094c3d542ff8caa0be217bc2f70c5a0bfa8c9c21f232349941d346ab80e21aaa199c42306651f4e044925a8fa3022496d420d80d208323e7c06924a11f3620c92d68cf301ac33c47c581be10e23dec41b24c11eee044928c8f7318dc8e147b580ba47423d9c08925751eae02e82028cdb18dc336407d80ca01f203cc06500f101fe032807e82db022c0b6421980d20862050c0890141092e046824a82df022c0b74171811605c21d4c06b07510e9e03583a6813b022404e43d7811e0f5a1d2c06b07490eb603583ac875701ac1d5421d80d20872110c0690441086e034821a843f01a410f414980ce05220a1c067028505160338144828f019c0a3414180ce05021eac08f07a9027e044809e8f5310cc1f6424d811a09323d3d19323211e9603792568f431f143dc475d8f8a1d723c4c7c50f111cfe3e8873e8cfb1ef433e47638f7a1d8a36cc7bd0db11ade3de86b68f071f3495546778f9a19da399c7cd0f491c663e687328e0b1c6438246eb8e321baa365c7190d951e063c187808ee31e0c3b8475f8f061d7a3abc7830ead1d163c187448f371ecc3d047958f661e523a1c7b30e851e2e3d9878a8d0b1f4c34247998fa61e6a3c8c7d30f211c5638a87aa8ef31c543cc47678e2a1d9a3a6c7150e991c9638a8724865b1de419647978ef21ea23bbc7790f2d1b6e3bc86da8ecb1e9c3bb471d8f4e1d9233dc7cf0cf51c363e7871c8c3f1eec30f46858f6a187a196c70d0659006634280188cff19fc00c467d8cfa006233dc67b003119de33b8018a45f01a4917524981ea019c92452fd8c9619928fac09523e9475e29a91d68cd718dc33540b3812202ca057c091015d15be31c856ea33f01c48cf422580e208921edc09707b50f7e04b83de845301c4114422780e2089a115c0710455094604a825088f318ec23c415380de054a0acc06f02b1056e037815a815b024405640ab812202aa058c0910161055e037815682ab01bc0aa456d8c7215b22bac6390ae915c631c85708ae718e42b9447f8c7611fa23dc63b08f511de31d847688fb18ec23e46678c6e199a334c6370cd1466e049919a82f3024c0bc52fb8c9647fa116c071045939de73b817d1cc148f60d3806f24794be603781a702a548fe22f89b88d8301bc0d386c08def013c037923e8ddf1bdc37752f78ba6100a97ac1ab0a6a07221ddc07307754bce0d58524a5e311c409947138ef21c4a39dc7150e754bbe34d86cd8f9a1b32976c02700660892372c08901b20974023809c8d03)) (q (ReplayFast.packedGroup 6 0x85444b516f845e08c477450dda5460a92826c23502c63e9280cce8702be39c248ec1631f19230e039806f089e12c2459c0cf019a193429147e78fce033c06685209097482429147e7a2de4134039807100de12b442588b30fce4124877884f0606534411c91868fcf1f9c42748b78e1a0dda427c0cd0fff030c0e747e780e201bc4619019209a212c8b7830325f61f9c26088b7123a085442747e78fba1ffc3f348c39096121c82688b302c21f74038807321ba08e48ba48b380e601bc0368f1f1d2a121c784484ba09a45bca6e806f00e612b44618303109622cc10a92fb120d230e037904d00e612b44618321111553760378073095a01c403690ef1d9a40640b087f2a2df41348b7806f00e612b40389159228640d486884870cd2192c32794d9920e22cc10a884aa2df033c066943b0a451b0e11086c30291413640380cf019a030c27084e70a4643d48b781cf06960c0ca38904d29b951c6037806d1d2a3c8c775823729a1413687a806f29b208e4826516f900e033406784e10a464f44a39916f019a033c291806f117251c448354dd900e1384273830329b7212c4278847117a531441954d9a1ea0334061815d039e009c00d830329a204bc11c8ff6a1eb01c4037806d004e006c766901902ba04bc7e050f3a9b243cc86e857921e95366a6c91750af645daa6cc57d0b02462a8b7c07300e2460c8b7857d21d1535e4698321114d53560399142a9a708bc776486fa98e47ca3ffc2150ffd205e408881690a7214c43581f303ee21ba8fdcfd11ce208e47dc448d891a47ec23054d18fba212c09f8836a99f08d41189074a99b17442ba54cb80e601c4a64c54f0b394426039806d1de208d488454c78eb61deaa62c441298647ec8f954c382364f5aa60d1b5297f0084112407b8d2a1cb403d83a48cf319e410d54bd8c5e18cc0f654bb858e0c62a55c1ad09360552977c0db033a05f4276931b25de52aaa5cc1d5296f0a3410d54b58a0211da980c43926021d2a39bc71f0e6d52ce06880c7039d52c606385f4a95f0fe4a56c35b07b552ae079817d02dd52a6910822482e313b40b8433583460a3c19a54a7833203d40a454a586d218d2a51c021025152861428220a93f017c1ce8473079952760cf8148a937137429c549988520da41ed4aaf8f361dba4f6c1550601220e44189ed12ca046c55749ed822a04744f64883935229c408b8c28902f1f5c3f6811d0fc5204644188110236205a441c117022a220a429d49910a607cc449549983f207d441954979f5a3ecc2438f8aa92b01bc0aa802d01a5524e3e087870ac1524631f865aa91f113c32a8634a91b186c16b548b8a7e158290dc5af29161e2c2b186130c36197490d82d6a9171c043e382d70c2e1972a44c1a9259d521e0fb82d70e021c0c3c587570ac6186423154858a9e15b2a41c65509554f3629f93cd0b8152062eb85450b8151fe2e980a904ed51f61c0839300714bae00f92ea8167016c059547b8522180a968c5d70a8a4b42a3cd0b1219616fc86a47af8f121ebaa3bc9390b562192a3ac10b05ad4d3e9a7807ca087045ca294f5389c250ea7a7d0431ea60f947a7504387ce0fa482154738c96199aa38c13f206951be0178224a8db137ca1d545589f65152a35c61f28d31d5c2305467812200b400e8093025e0652a32c3d3231910262818408a8ab172ca2a54638122007404a802f041209e2a30c091012a09dc13985d10f95517e2718476a8bb1e2c3805447812202541569446a8b719cc13b52e38ca24b8aa2cc4f909ae4ecaa2bc5e70f2e1abaa2ac097012210227f0c53f0ac5221e2da865c90330f4c2e048138b62158a3f8c3d309e11f96263920c8fb71f6c40987e5023a1fc2409c117022a221a3edc7db1026046c40c4e759cea058416d8fbe9ceb39d40b08fe0a41719249055453888212f423154518c9204fc25e8117091a47ec231544f87a6171aa26c7050eb1512e00e802f040551269bd8278a88f173413b538788324e1aa22c2790f97007401782088d1b16cc2d7886085bf190c16f865f0d1a1f2aa21c03d25424a2c3d954418122024c339923d032950fe01680c902a550f63458462a8771934334543981820adaa1bc1e3044d50d602d80ae83d307a40f58634a867463425f94318a1250be3b5942d8efa14b2a15c08d04fa1abaa14c5350a45509e076834b056550962c083aaa8470904869542181ce0984057541f81da50760d480d287ef0fdc33a541b81da50660d580d2a82f3e0c0228fdca82b14fc8d344f3888613caa09d1a50cb9500e0379402a82314fc2b2540f87ce0f9479c5405a80a0c32a06d3990b85502e30194098d121f1aa02c64d03525012a03cf4102c23ca2a02c1cf09be0c14334540380e612b2a00c0e51e7d4e0e209938307554ffe1a392daa4e316fc93853fd807a0f9c04f529f81e6057494f53fb80ba04ba9fcc19901ea05b29fbd2af08754fd6945809ca617012c98553f381e203d479553f18cf61a42929c06724a54a7e0cc816d253e050a9f7c06100714fb60eb825b04914fae2aa93e98ca618d2377c27d05461bbc12453e7884215e41d35259a4b20a929f2c5fd054d4f8e0d680ff02b54f8613780e7015d4f7e0c88674a7bb0cdc1638316a7b74f6c9ee8b190b62315a9eec5b50b5e2c4a9edcc63162e16cc62a5215897248529ecc53d0ac5) (q (ReplayFast.packedGroup 6 0x1e863d0879eaaab06940e35553834a034aaa8c2ad2739553e148827aaa9b55341948321152d553653783251811552e08d811d12c555261948ab2aa8f1f0432d55458c32171aaa1cc0b064a29c2aa0d54106520c84549554194d60c946024c0f94ea0c94607553f897e27a2a97c79b29012a7619083291539540e3218c00a9570c1c719530181be4c029c4c419271149160cd92448fa703643e9549388520f82a47c5a529255126337944880f7037c03d53e581c24f929c1c0df27054dfe0d0937ea69b067c9a65365885a4d923e6c0df0f9951c63188318a6d703b49b5545f808e51c20b8c19d02e1514631d948ea6cf06849b354258842509298dc0db263550a62209450a6ef06aca14502989fa4dda811d02320514e762e58610a60f0394983533f81b64cfa837c28704911ef603587bc8f7700f43dd4f6b89f2517a7adc1e52a5d3d5e2089502929706c40bc47ed8a061fb248dc1a702a9242607f94aa918f03ac15b48718b464f62421c1b7067d1ece06b87b2905f0ff41348855123602ba40fc81f1152231c4388909105e21dc044808d011e3dac42185d104ce24a47ad939b0f461d141f8855f1f0d20be43889090112023c2e685c9115220bc1028f5a905f17242e6882e921322a440f890910ee1724454881f121221c442183e3011202344a58251006e0f7a4a5c205105e3d5a48dc02104a123262c0867890e322a440f8871118e2324193887c9193210c339866f011e022404685d10b9a4c14134892920de4e6c3d1874507e2157c88148719152207c42183e310e2031c1ee487190860f8c48488c9015d20be41781f703e621c2484c5cd1295231e19388c69193008c1ef4855818e094401b83da905f21540fc882e918f24fc2e68874918b10cc29548c1811e24248c68910903f22a440f894490470ca4411486daa762146345919c905321d42e88926903f210c0478089064e0ca4190887d0ba221b43d18745273a0fc4428881f06e620a433988c727422302428c327064221f42e8886d0f461dc4045808f0a0e214427a88c490db4e6c498485190860c9c194887d0ba21e7c3d187890e8a4e74428482990522492428c829123614fc40988509053070c414481f903e23240e1891a9087210c2e885cf10d9210e42188db0ba60c9c4384843908654fcaa085cb10ef0c9c43b5541aa7e21b6193886caa7f17342e988e490870c9ca9f85d311c64e6c29f879f0f12204c421553f90ea4e6c29f879f0f12204c417553d858e0be2a9dc11b28a5204e0fb8812aa73136423b553788ee54d631591feaa67184c2e346e9848a4f643c386e8aa6300cc00f8208aa5f0b8c114552d83b608a2a95d3990cbd54a632982fd2a4f18c42ce54098c0a5024330552581ba19e2a91c63305f950161a39404aa430d2ca7d46798fce19e2a8fc42f036e1482a50c1d9294154768a691630b7e43f2a08c3732821546e194832b175d546627c8478aa2f19143208dc0aa2b285c4f1837313e5544e329854f0b2d544607582baaa1f0c7412f91e0aa1b195425382fca9ab00f4a6a550b83aa0a2c10c537581c64dd2a84c0512365541e31a835d2a0b155c01c550386a60f941ea550183c60942a6ac0d727ea01e2831d063046a5352a7fc04d0abe0de2918c0ff24612966a7f9501149207dc52c550183e607d453854ff945e28f40fc8a30a9fb0acc2e682baa9f703b40e381cf05660aeca7cc4fd120d53de0d9833ea9eb3f2c73992dd1f4d53ce1f5804901b6104c1a894f3263e1ca4395870d0e960ddc2638438a9e70fac02480db097a13041bb93a90871350e25e84c10986350aa49c63f0a7a524c32e48b991721972a5bc581296d4d56061801b26aa02aa36cc69f0db207f2a78c6250c4212d2a77c187015953b61018572a8570924379942aa9d7116431a47178f021c5aa74c6330601539e1fa8674a9cb06842448142a9b70c8c15254d9864a0a8aa6ac23120f14bbe02592eea66313ec99854d38ada5346317847ca8e30974050542d8f8e19823fcc3ff0ff14f060ea8218a70b190432f526383b2083287ac28527d93c2e1429262920f173433a48f79e1e0fa473148b98d0a1efa459c72d0e56472c934800d028522be2a7856e912f18bc31484b08fff534c767459f85164afa2cdc59f0c52166a3fcc4010ce91fce1ff86748fdb174c9e047e7802e001c9c24063819a1ffca6e84b700e601b403187f909c2139c1e487f30fda0dac22084610ea250b23eac5c90ad9123602192a107430de43868690842714f42b04211827e3a2209bc13b026e490a09cc68f0e4e0e9203bd115013d018ea6e80cf019a138427380630a3a43d2031d4e329ba1384273807300da1f9c1e4836b091a536c3318063019e03341a5852328e1018e0378239046a018c1a5902a80c7009c00d812f00e601b403b80631fd20574785407780e201b47e1815d1d9d018ea688027003604bc036802900c6532c10480771d7608bc1a58eec80ef05741188fb680c7104ca688027003604bc036806329b2225c09f813d02721f5445788b90236084c10883a11cfe037c03b9242891b537425b86670c7a192c45994d521ea12342be915e891b22e447b8907088204fc24654e38c9e0c0c33354e18412537e2e88674a9bb01cc03683cca54b046c2345175a54a1a3c10b8782a007121c8015063a0c608ec85c48979102) (ReplayFast.packedGroup 6 0x5a2b0dc13f2c331d643658164ac2f19441db84aaa923524462f4a4d864e2932b0aca490646299ab09c53f2bf31e6cafc85c0ac2313a48ff55eb8c7e57aab07d60914d529861938a60a94b0d9ca52560d915e166ca899226ac1712ec2628d64a9db00dc01194ecabff0c94aff5609864e2942b03c321064e2ee2b02ca75064e2972b01c42901a55806163833706312eae1958baaabff0cac5ce54ed86d20d6ca7655fd80b202b2afdc29104e952462d29490abf3175430455f78eae11a2aa4d549185957d66158329156157ce197870705b957c604b947d0ada15d41b482010071303e60783daabdf51f42b653d983ee4f62af6c5d50c1557ae2d2865cabd307dc51a55e786e64792af0c2c727d5556e1e2805507992a8e0e095e11546556aaf2c1a503520c6aaf1c2c7067a0c5aaadc1c12ab65786156827504ee55ac1fd930507c2189c01a831d2bbf0c5c0d781789133208c44c55d587f619d2ae6d58307c1168632885a0ab87049401c555d857e0b7a550caa12ab956de4d991ad180156ce068833ea3d314b48f4865aa407480c27b53a5806a0f821cbc4ff072e4e929d6c0f902511e8e3b593ac8f431314adb866083831e84ad995c303821e8cae455bb864232da3d1c1c12b9a56cc12395b50f45551619089d48f470f44ae287a3272657720e0d5d52b9a56cc12383d1038255146ae8b610b6a577c3cf87c30cba18fcadd55dfa90256eead28d54ab531e7c3e18886aa8b091c6ae8d4d0a7e4e4c3cf878910262d820e0d59d038647541e881c12a8a1e8cad494810b8e184cadd84c52b4a3672addc0a90a0656eaad4cda52b52046c515554581520f446c78d8716ea13142da95450cc107061e881c10f464e4c2e386132b96286a0e0c0a91b1e140c6c48d870a7e16bc26285c70f3e1f0c3a9865b0c2a0702aead5d50a064c3c6af55dd86423392aedc32119e557661908ce2abab573412395d12ba9575e08d8a28abab140c98783d12baa1e8c2e3853f1b6d5756281930f1b21574e15f82d6aba30e2c3f655cdab665734ae78d5901523634ae88443098a56dc6e18b930b6a1982adcc02b2b7157460e18da0ab9f0c8467755cd8a064c3c6e255bb888656eaae5c11b243d57261908cbaab8f0c8467a55c58642334aae1d5b10f4157060548db11b421314adb86610b662e4aadfc30f1c0556ceada95b2aa8b1f04adb879d2a8956ce12383d118c2311cad987a3186556ce2e3853f18b11e8e22180a90a060f443cf87a30ea61dc49c8816b032a042cad98466ab6356c430455bd806a008c09755bb8cbe1f043a8876b08c64e44085816b032956e606783e0ab6f140c3e08751038156d628193c2ab670dac3f655b188520f841ad87ecab4313ec987559589f614e245cc5450c7e22e2ac7c7570f1955de55784f6981f0da41ad856c83d707ac0ee856e8f430f44abb87a1181e563cac38c32ab1f18e4ad795a12b1e56348d183292b2a54acad28ae6aa5718fca959480ab1f18e4ad08c612346311c53d8c51098a563ca4095a518bd5686ad08c66ab5f56446325595898a5652ad6c5a9292156a622184c508c61d3c3ab87690f9246346bf95a91b7e153cad5c6510b2d56a6a4885ad172d569e3178629095556961c59484ab470becacdc1ad01fe05e2accc36b29094f5e30e8462a40b463490293d6ab1f110c3cf87a30ea61dc4acc4c0f8f4255dc1e88c0e95430ca41908aa0aabb29e41928c12a75f563caae4c0f848e303cacd958d2b0e0ca49d78acf08862b7c29f85c70f3e1d4cac28462a75f13ec9d755a186522bc2acfc3291569567621485f0ab37303c6308c3318ca29ec63384fb18b24ebcacd4c0fab3a5634ac395952b220ca457884c5181e2b7aacecc61186631446328c67098a316453d959b8a7e16bc2e3879f0f461f0c3a987710cb6311c30a9599a72205fc2314c0f8a7e16bc2e3879f0f8619823d6c7c10cc11e8660780c70c6e55dc8ea867507f60fd43d083c9236a0aec029827a8f4318dc33a83f5181e10a4063957723aa1eb43d0559786522b9aacac32915ad564e1948aceab230ca457747ad879215d402995748f4318dc33a83fb049e47541e8959329c656443d6832915722b7c5778ae7159e2a4429f948108860afc32387a0ab23538cac847ad98ca316462f85a30f59553e1948ade90e314fc40947ad98ca316462f85d729021e7c3ce87890f5a21c430181ef2a9d564e31b867509f6538c63092091b4236346ac8ca31af6289ca62c50929895646112859aab132a8caad4c0faaee18dc33a83fb2b120f84011835b06d2093c8ea856d041209ec15d80eb07912a7654e8c0eab1f0ca41908a9eab130f84011835b23aa56241559574ab1b0ca4575558ba36a0f1aac4c3e106b60da4011824f04f615b4104558786522ae2ac2c11d023625baabbd5772b0710a4304558180720b3cabfc4570c6955f62219391240a1182abdc457029e4efaabcc061041155deabb939c95330ca454c557787c20d6c157802323aa55d68da83c894fb0ca453e52b581c24ad2ab9c53f25d316cc974477b8ed21deaab8c117243d55be011820895470ca41908aa2aadb0ab4308556b88521832ab4d21d08d1559e2eb8d54aacb07742b955638cb61904620556189d214e2aafc0610819557653b83251821556e53d832518290e661cc9559840215caaabc38b0791)))) (q (q (ReplayFast.packedGroup 6 0x2a8c1e9887b176e0afc32193950cbe1f043a887b708c2118c2a5854d10fa1db41ba81130cfe2fa427886d30a1a05b25f4c327088646845f44bcb864e1314221960127ba05ac1238be917960f4c8d0876d0ede4e543cd9532ad6b153c2b856b3876e56aab58c5c9115d5abe2e48574ad5b0edc2ce55cdaa6e5732b55c7430ea95a9e32196a6ad530c9c5e556a7a43a4a128f5d1eb0cbd5a969c88c2307a63182b51c19501ca02bab4ec443234107ae0f58250a81b5a7c8f0856ea7d318e42a793e8a07f503432e4c13a07e304ab03d6072d395a866a284cb13ed5a7e31885532c995a765d0832318095a6e049802517a95a66b3c8316ad2f024c017964cad2b190c31f8ca0ad27055417b5537871e54dab48c323173559ae2a285d70b851dee295877b09e9558e5d18323180d54deab185012a6d59a662385091881558e28096712cd659a49328c672d123194ab1968f8b6a2c6ab46cb0706462bcab44d689134e130c61b556398ce3144ab187c10ed631846238c2328cb5194620568b975a0c8c6085689899612fc4d15687acea06a418c568581ce0adab41c5b50b5a316a5eac31906360254b3c4997932e13045ea56818126025418d567f818203240e7567d82ee5932b3dc0c70a3959e616682cf00714d660499358acef031c15b5675832a03940e7567387a61e8aa9cc44f0a0254e2a9bc4e72a6d59ae8d5838f2ce659dc8f885012cd612dc23b844f064e2f5c2608998acd71404b3a832717d22fbc5f68bcb2cd610cc1e987a317ad59d628085c92ce959deb3985010b9e59d6193930f17dd59ce1c78aa30a0259ccb349265064e2fb45ec8bcb08660f4c3d1967117ad1e8e28487a3231959ce28084b7097e132c23b844f140959c6227953888d718ac23591fe93db0cdc16389ecacdf05ac8d056278ada589c2ba566d8a761702b35c44f09b611dab34c5012ccf17249e155a58b9e5692b32d1c70405598e1938321177d59860b584f6ac3f4f7419b961eacbf1db43ae91f2acbb0d6c1ef565b8eba1db2ae3c16b2c012eae3218ca294eb015c0554a5d94ba29d257cc5cb261d29d65d58a748b4307e40fb8af8838307042d04c13ab8e304ab2cc6530aae18d2b2bc1f903ee2c02b2acbb12ca70cac53d565189b23102b27d501062d5936128831cac9719cc3045649a19a08d477941c183824d762e5935cac8f0b1ca28551baa3629e2530c32914c159160fa8b1aac87469432d5639976e190c9748b02ac6f1724a4255b98ca218d25bbc1f316ed53b62e494ecab6317243045565aaca09420e0d5b103825544adc91d5012e581421483e1006e0da42e585f504a24f7430882b1044a0ce4316859c8673034c1288339062d58162e58608838356c40e083dd186610a49cf95cd864e2f429cfc5cd273d56c60e095cd2c0a58dc2e59541064e56c45dc563787ba10a41938bb92c2b173430456138c1253f4307560586425732affc2c7063d504ea09948aab9b07046195469a8d21e32526ca4d2b9957e60fc81f715ed5736aff9614949b0c841948a4caaeb0dccabe4a5d864e0ca452e41c18382172c2d0c3df07ba47541ad8023018e55d20e0c1c10b4218dcb1c95cd2c0a46a4b1b55cd8b4218dcae655cf8236118a2d0d639038216846308aeb0386573a2d0c1c10b425702ab2c5532ac957066308aa3864e2fa22d0d5b90b420704afc8aa31b1a57046e255f987ba10a49cf95e0ab83110cae055e1ab9e31820e0c1c10c6e475430484290bea0f84325803706ce0da4af082250b39573633a96370a062a8a81fc3212c850706ae681c12b0656e404b83e1207e008c07281bb01555736b1b95b1154507060e095f92b9956d6123831c8b4356d42d055f9838257e4adad5b5154557e6adc85a0abe30c8465545a187be00dc01a95f0838358e40e085a12c894e9e15f87b7274d55761b993c48f3f07d48d345a18b4247c43cf9491864e2fba3cfc44323aa0f44afc94910f3e46ae1938bde8f3f14fc1938a632356140c33a86270c421e7c2629391231a05ac5eb9601063212d45db832f026a5572afcc3d129220c9c5ef8bcb098a584aa48c32717c947c61938bd88b430f4453d8c59188e319c628853f08861314b098c2323e2140c33a86270b421e7eafc876e8b43131462395b923aa0f449c8918d02d631040df831d0632091ca808339259e4e4c214879f0b421f0ca48561386e6584c3aa8460ac8b0704ab55643864e2f1aae3c323175d55ae3d08bc986420c9c5e447a197620c8c60a41c18f420ab4ab583dd15460704a3f47a1ac8a590cae38aa30152591caee832119a62d1422187a0ac870f44ae396432c8f0c8466d5643abba13141908cd31956110cb215645ac720f4453d8c59188e319c6288443098a590c61180a916361e862d987a0ac870dcc23087550f161d0c3cd941107e24e4c0f78099048e09e2b20c023236958fe5db8bd7027e2662b1cc3292c7158f607280aaac77045c4d9563982f658dc551832b17615736a7695ccac6f560c1ee563589123d0ab19c1f316ad29ae5d0832b14d5530607594c0abef57dc3c65631858e4f7419b864f0606540417c562f83ee2c0a527c329149d58b61958a64ac571e443df52778a7a18fc93b5629857e191c34256278c624782b12c65305f9588e29d81ef0add588632691fe97830c9c5e0561faa0254f2b0ec7590d96) (ReplayFast.packedGroup 6 0x4e32788d0e11e2208d488d574d86b600e2ba5c0f102855d26156827aae8f5804185574585fa0be40d98154abe357c46114aa3818a2a8a0b9c173034e04228e8d1d105ed5d0e09281772d0d5d063298bd90c695c9e01f92a0a99f5c9c75694cf20c15cf617e937f820618d25efc6552afd2f66164937e893b1274249863497af2f7c5ec850917ad5c9eb9e9726a6ff0b2c01c50bf8bea183a775c0f126fd3b3677590bf04823b32775c23704723baab9fcd1307a6361ab9ec23b045e3b0ab9dd1af0c9e0c124e9c923122a142448649c5938a274ab9ccef7221e08d486957378caa115c1658634ae6b14048c78039024a11e2b99cb1906422d0ab98c321184510260548408ae5f520c32a863305f15cb64ea811b19755cae50397298a122812b93d0b7299e3b82b92c05f025d5c8e0a893beae3b193cb8e572189fa4c3ab8fc0fb01fa18d2b8ec2cb05f15c5eb8b90b704723b829b8c50326e15c6e18782f891a70c8446957198c7e35e2b8bc23704823b0aaa2d545136532e627e867493a7274c65c49c5938a12ec4e284c9138d331e21583cc93e327c425d84c913fd32b626189f2938b32b426189c493a7331c25e89d2ae2b16cc57f49f19a5e130c4f8571389624cdc2555711879a5c3eaad91b4ae1b19046bf570b8c863292b84c5a50b5e316ab83c4fd07121c2c23f845109fa14e40c791c508095c0e1239702ae0b0974a6a570387a2171ab80c30f05ed5bfe062833eadfb0c3c17e56fb8a7e17026b0c44308823582b7cd6632ad55bde09f903287970edc26e83caad175a2c5e256f58ca61662616cc2d19695bce1828666addb0c8461944df8c9a137c8ff56978c9e5842b31c1c303d530b61908c2cac731cd43a44aaf8c965842551c0c70a49282628084788fc328242618d64867312fc3f041eb867207ac80647e1899627ea3cfc4bf1a550ce619c8aa318c20ce63f082c706721e7c193853f2c711e7e19c87e1058e2ec460086430f3e2c6a27ac5c1155e13d2a83c3b90b2d5416328863523571554a8247e1aa0e1f848d5562f8986284aa83cc510fc30ce4b1784c5099612dcb7683272de2598cb4b87e1131618ec280844f276611dc093836b291e264c3289506ade3132c25f898cac5f58bc55196ecaddf0c841938af6ac5f5bb419c83272c5d5bb619c96ed099626cab76cc61176214fc19c8b1b03ea16cca16479f8a7e1e7aa16d42d0ac54e5e25f9396add713649d9562fadd658bc8d24b0396360c9c581479f8b661e7ab75c5b316050ce619c8bef06720c9c63356e9876e0f12b73c3d30f5150b63c5942ca34b4694330542b84fa50aa9d3c643274d5b9632d91a5a34a3f82b71c4c9097627e2b70c649057e187ab6dc1bf01a55af6ac7941082cf08c40b3567d817e1d94289564f858e593ca9e433986722f7c1938c50acc700ccb3e5631acc630228fed1fd1b49530ea618a06a90f16c4a435441a8825afa19cd20903d60ce4806cbe5064e316219cd56b2c625b6c19c95c10a7e5b84806832717ae2edc4cc8447057e19243af91f2a01b3104611844707a62f44b5e4339adb6146cab581eb2dc2018c31b91a92c625b8c19c8205201a5916b1783272c8958beb178bb08673055c0ac9441037e00cc16780d106715b8eb1f83271882300409f89b2adc31424b3496df864e2f5ab6ec4b92bcd2be62818af8adb72f641938c46a85f1304a17918cadb30574813568b86425a2a5e2cbc518215b5e6c792891afd5b5667296d386423162b68c53f0b855b3e2eb8c5ead9b07d44b94bc5864e2f12b65c5450c8e175cb64c2150b095b1e21494a507c15b1655785c0a51b01cc94643ed87a60fb25d3cba717832f046054ba786462e9a7a9c3051ea5597e22385092cbe4a22b61d35307755b061b992852b1e159ab5fc4af096210ac29056bd988226cc600966923e55aee2b696b980c2080a902c3d324094e5e3209396ab5318fcad49480ad4b16d414f9408acb710bc28e55378206055a437c86f0a552f46b2d918c8f43142450041eb83d62f4463041eb83d62f4462341eb83d62f4462841eba4ca07ac3d08bd12a6e58c490496691866110c6118c41180226cc1e996a48f432f443d056b7884e0f72b56c4550c695aa635a8728a98b0084019812e97a30c9ca9b81eb179246ac90494c517a15a96b2f918ca98b538c5ec8bd7176e53144cc569f888e14248f9562786d64a12af9d2891a125a7469a55cdaa0256de1738316aa670f4ca40552b867e0c62a48c3930ae150360f7836b0ae947f62eb8d9c90f7109c1ed41eb90f607ac62346b98f8e1e542c241eb90f607ac63343758a9e5aca0f5d26510f63144a488c612a6613140f58c2307a6319421987a3188254ac62f83b70ca20dd42a7859d0eda54043e193dd2b6d0dd6262952b18be19441db96a502d65a7cb008c010c86167410795012b6e0c7418d87bf057a57ca0f5c4c5088605ec2e481eb18460f4c45388a5115222ac600940d0c8605acb52957d0eda0dac1ba836d0f861d4c8fe91ad08c60b1416186b9024154cea9b8c32a92321ec3d047e582361f92a06c5c9281a589c16682cf28f94e5632896aca3fb589c2b6816b0a7647f48d041eb83d64f7243dc87b29212fa61db83cc90f721ec8f846f183ae19f4378824890f749940bd95cd10f646aa5e5c6770e360de243dc327098a110c5e48bcb2d52)) (q (ReplayFast.packedGroup 6 0x16cc2d88d5311f623f4bfc8d5a909318e431186210c6e18ec3378625108e2d5c4248b5f0b5e16945ae8b592ff30edcbfbc4b10b2e12ac0da842f01a65fd630880eb07995fce31c863b076e351abf8c6390c7634ac2d98b50934718ec4d18961023a27a24f6c04b13d95caeb958a12aaef194c18044f589ea0f4c2e286192aed13d61e984f4ad93191cb6457efa1a640dc16d9132a07f15142eb85a9207d5fb60d292caaf1b175cbc69480afd70a44bb853578c764d5a1b3c36707c15fa631d82f905fa06ccb9e945102a94f169e29546afcf0c9c4c757e5849e0c72bf1c2ef0449437e2e8856ea18303a40e450b989fe0e5423b4bdf97be00e27b6c42f28353d960d88f6c9d7718e41af84010ba250d23ffcf650ffe3aea7b2cf65046a08c48414f65a0d208ec860424ba1b6437c85c824b1ec95f86271839cafbf0194bef50c385120a1413e90c2afbf019c0358e8c854f037412085ff054d5f760ed9000a3db190428491ecafb713f40bc578b8a025e2a39bc35307ae1cdc1bc40e3809e038abecc26305695a9e26296a6afaf516427c84d72fab017c23b57d38c86221ab32c42f0be1464e2e78574a323140423e4d779aee288425e8d52a2fb0d442be828b2325232621088c88743010c1a983e9074245ae06b807ca1cb091c0b5831aa1c7438c846910f045e434a871d0e3047a08cc85b50e3a0ea08dc83050d989fe11fa6decdad21c645ac2c0917c9b5b36b486c857921c936b62be857b22d92e3621081d506a246425c0cb811b5a2e145ca85a317192e2e5c28b1903f22c025c1c1f303ea315a5c0cdbd17162e0c2d48b80976b59945fd81f3176959960fb81f517352e2e2d285af171536f62d685b30b6a36aa6d9c0532cc936b66de8db30b5636b26dec5a70b6236f236cc04704ba1b64a2f546fa8de034a7b3c2351ecd01e60208078afa3090404057cf80824a82be6c22b044e0bb491057cb806604a2be4c03d01395f1e07a8142af8b16cc52157c3ae3e04a2be0d1c720015efe27c935aaf7b03d40b74f099e1213b47834ff79fee12247f452a3a5460a8a03cc23b00f15eee11c857d0cf15ee61458782af6f0d5420c83a6af6b00f495046ef83ae0954377563fac7e026c64189e7027e3422916c08d04fa095491642a784fa0a9a896d0c905b644b2bd9c7250d495ec62e8856caf5f03a40d381ceaf5b078c1125675834e59d20d6c0ff03595eae02891d2af53014409757a781d2073a1b0c42506c20eeaa5cc57b29721b9c3bc85b8841b004400b820caf4b08fc73757a386b621eabd0c423082e14aa2f4c4230bd15e7e033806905c15e762e68274af3703dc0ab579983660562bcbc7512a754aae31f92aaa1bb037486e807caf2b1424296468ba3ca1a2c9c25793882210eabc8c64d09b647fa9d0c4f927415e3e2aa83b90b395876b0e84688f5f18043d78560af1b0f94300578ba31e11da9cfc5d5273d5e2622b84b0af0f038420a922caee314fc3c5879b2ee2158ab55c0611ee51ea625c87a92d564792a92c5810af6451239cc27f2a491bce3c387510ace093616a8466849716fc141841d07ce093412b8009000e0f5c12586f30e7109361f382570b7e0a0c07080a10d361bb412652a980ca4aa2bc2c095012209cc418575982de5d64950578387ca53fabc0c1a1090a5d2abbfc41f263d5dde2098487263d4e5e20c835507494c360d0930c93db0d4422f8376921b037403e406380c6229a469c38f0ba25212031c84f00c624344698659019a01c4013830f13da0c2a4e9c71f06f1234e06780cd0a4601bc4698807027e274c81a48d391a60334038802713da22f2031c063129d213e9cb884e842f085c2c2539792465ddcbbf9781121a24544038447233a4e5c3df816b0eb647ccb0088bc901f0c9c194880eaf035ddc4e9577f929e5ddc031c9d300c55df67448239206d5dee16c830aaef30e3c3ea5777aeee500e06780cd09b2500a93cc4c524f1500e2909402aeef19344a788a7120218f440395cb1229230e26c88c2aeeb01cc03890c909124342bb9c6310c520bf29f8d3f100f950f6a1e865aaee35b440f7824704e953462e894d10ae55dbe2e4976d871e5212baac593044d1a060ea86812a15558627d956080f7104c03d53e585064f929b8c0a926e10e662e98398a763173c9d8545f81b2517a983c347260d52de2e89754a2eb03dc48d504d80d245d209bc067026d0cce14783329ceb057473a48b380ce22ca203c231209910162038673080946462c09191296d5dae03c800704355da60299216aecf32e40f557658556034abb1c7870acd40ce2fa86089deb3f6477a815d20655d8606885f0aebf024404b840aaebb053c17e4bdf97b22f7abadc62b0c5a0422b4dc093012a0324996969a81c7038c05743878aa20e1c2b657598d9e1a422c8c5910c695d5e329859cae8759e4280974300715d562a981ff0add5d4e2a990f8ae3300e40bb8bd4ad5b1954b565517aa2e5c62a95c1a92a5533de2658cf697bb42347c1825b21f9265e4cb8bdcaea30e54206557f8ca255faba6c093012a0c7287cc5c90add41c6a58860e9ee7025cba64f6d836e0c627aecf5d21f23dcc12d907e9ebb3d7412a825d1ed93d767ae825720e15d3e06082b2ad230c84b4841ad835a0552b5dc0610ad94e3606382b2a637012498d511b8c62077cb5d50e18066) (q (ReplayFast.packedGroup 6 0x209e11c8241047e417a3b2c0cb0192009406080950126145446881c303d61ef418e944728de219449a4515904e0ca4451424b8a2a24f49e48939127a1d9428a89350c9e584441d94e3019617bc06480c10496216c28181cc90b7173c6d6424b805e089c125885b126e233448f88df053e10cc773424b849625247684dad87165d7a125c0951c9e025c6d680910af615e41254e4f9c9e15ec2bc90b29c9f44042be90b4929315f4786493d8eca145431c80c9127a538ca7d493d91a21d94049960092731d9428a80c10126544c49c893d2c020aea49ec515003a00bcb5882030a2a1d94a898939288e18e406494fa9273024404a89390b925ac413b944a9273032c2f848d191460c844684935a8ee25223b2c83b126a5a04064809501260cfc18e87650c5a24e41a38666926b00bc11280950126219418e485790ae24d472982551cb124d612b825b1d551d9606585f5005e08a4c07857d0ec924b604880950ba209da432c62d2a4d212e796855f1e71145628a883b818200748da45158a2a24f449985a710d11ef604a809326551d9606585f5005e08a404b8ec7012a1d94768857912691d9675f85bf1da1145604a80930a2a18b418e4515812a024c28a86310639145628a802f0b3a5f8cba645158aee20ec04b8091010e0254049895310ca50fc496884b1ffa14547278e851d2a3a3c143841f06aa3a4403580db24cd1456432943f125a15dc048802d012a024c28a8e651d463b7c14387650e5249ac36793ed27f23ae40bd817d254e39f23b2c0972f6e3c4a28ac577012e025420f84890a2a3b6414383ab0126025c74f80951db20244730872924d61b3c9f693f91d6605ec3da8e768a2b15dc04880930f7a1ca436785151cae394407a81708a2b1ef439687650912107c0cf80950126145474c4e578aee1ef4395841f033e01ac0438093050e244c93480db1d4124b62bb809701263bec74d884b1d16244c77e484b955e032c064884a922703d4430486581260254aff48618f7a4b540b848579cae3aa412e8ed2909b0e741e4483b907621344a080951dae025c78385bf1e1a032c4898e9d0be1213604880c1003a0254017884d29c608247588857265209ca42bc0911cbe025476b825b2e9e20c411e8ee4909b15dc01782251d8a0074c0480951dae08cc426926d1e15213604a8ed7012243d472f483bb01a219443088570b4e032401692091d3a2134496815b10763a3409f87de925b032406094e3039d215e00e802f3016215a430c92d0b4e168c430492d925616ac42b4865925a169c4324e9d80620074a2a83cd2fc20f22489c0cb019214840498e9d012e3c24489580f9e1a15ec762580d90b60074017980b844e3b14119980984123ac2c03c5cf0ad960162e6930eac87590ca45580184c20c740d780d2aab317441cd9558af5f09e4b96c0e701595c2631c94dea937592c29c470f8c721c3a9dac3732915492e31d89b9933626e408e8958a1cb10b49734c53ae12314c2d48c549bb303c40d081429ba7189cba64dcd868e210a5edc0df01ba388a10ec1d50462087255bcab718512dde1948aa8958f352c0fb8b5e94432b7c0fb8a4693470c9453648fb962231240fa8ba48b4316845bb8bda9093492c5b2470f84d60812198c4b72e5a212419884c91442132c47d870f01d25ebc53c980113464ed45634ab783ea2e8253cc6390c7634ec5aa81f7184d1c3eb9681631092377a198c16302be18dc31d8a793002526c6188119156e0d0431d8637186218e46a58b5f03ee5ebc6eb8dcf06160d1c1a582d91bb20cc40c392971b9a43946e943319baa0a0431c863b0c6e30c46a58b5f03ee373c102825302f6372406c809d0d361c3c19857afa5be382a55bc637061e37e4bd78dd694f329e455b58018c6e070c1878e36ae5b60044d9863b13ee1314509811d12de18ec0e183212e59600e3388538b00318dc5165359a5b24e5a955c2d52555288631d8a2111d52b1e338935901a529e631b84c90236045c53c49a38c76268c56384c91552045461257ff83aa5ff613f821aaff71c9c38d57f9882612ce2599396afef0fe41ce57f581b64e5c1f38076afe7067cba557f181be4972563c637158d30fe0ee96aa958f30fc31b863b1a66047456355d781a219bc8e0549b8c6e131c08d8c4ea76b188431281ab034e12ba9acc5172935354e69e84cb13dd2ade31b863b186227d408a8ab69a9313142648a0a9a8f2adc08d8a7891f7042c338863b11f52b9626284c9141d2886310862500de01cc2584a1995ca168c5764a158ce219bc50a48fd9eda1822424c84911f928569da861091fb286450a88fc943318dc31d97f11a65285631c8637142a30fc08d8a02942b16cc26489fa91fb18dc31d897916a213245b64849896e18e44248a15143213244be85af0b4a260447e897e9433285425b88490c6e2c6408d8982942b12dc42486390c6e28542d385b30b62286447e95d727b523f63108623076e165c31284ab085e12c40da866f2fea23f250cc6371442046c62e4a15896e212431c8637142a315c08d8a18942b351c25b8849099216b431c83b71429351e25b88f491fb01bc08586710c76034c47dd3590fb523d61e688f1aab646da424c6390c46188431b863b0cde189442488fb11ea352c47885ad0b6a351cbf997f71a9123ee31186210c6e18ec33786250b4e) (ReplayFast.packedGroup 6 0x33e44ee811b183505ce49b8df500da05cc1988481123618843138df905f6121c24281a91c5e38d40d7c42b035d24de0b98936958f10b45634b678c724b92563d7550b2600dc1dd49378c765ea2495c637055a0c3c5b38261012224ac0b986370c760abc1568e4f129a38645638df91c72072c49b817b030e38cc6fe84eb09024a7a71cc5f71ca6149c0ae80410ce238c406f8e390a722524a0d841300e638ba729c52702ba01042fb840f129238c2563ce190122019497381a7081e071c0bd81871c6237f499680df01e62b1a71cc0650a6a38d420a8e390d1e5f3a71cce35034203c404686bd0f065d2ca728287050a0a24bba8e2f1c5638e4216941e9c9f063c6d64b67855a379c72782af055a094c3dd817b0c6e18ec187812d16ce2532727ce4f01be24ac0208637055e0ab4129830f1bce394c04e869f0d2601f411f8e369ca718dc187863b02f6071c096894d02ba069c6fc4b6782fa55546fe492b96ce0ab44958de6989f01841ce492b9c9e2d9c627825f125618e43e58173055e0ab412985f71caa394c1f58e2d8c6e38b2729c0df0c6e18eca2187b30d4a0c3c9fd8e529cab037c31c86370c7601841ce83e328861ecc352830f2e4a394e4a6874d02ba10ec6fc840f25cd394606b94429bcf18dc1878de69c9f0ab47274e2d861e38b2727c637061e38c26d6c0570261365602d86390c763652218c1c1086136561ad97f6989f0ab449c4b67855a09ac49cc6372b7d21361f29792835f18e415785cd259a4b3c048944482e718dc156830f127205cc06f8e3082e7009c01681af259a05cc49c86392a62380c02082af055a094c207863b0bee04b49af81cf02f6379c293809d1c624ce435241af927218e4a988e03008205cc07b8df9004e00b401986210c4e18ec12980d1025a05eca0f818f05f638ac6f3822501ae0274708869f04620b6c370950a82e7009c01680330c42189c31b8625055e0ab4187894d189e2d9c0848df9109a034c0b981af05f638ac112924b05b63842426cc4f12720ab431b830f0c7254c47018e3101be21325b3c0ff034e009c01692cd081e0ab431b830f1bfa24e471880df00ca03bc33882af16cd313e49c82ad0c6e0c3c4a68e3101be0194077802d0ce20abc0ae8df901fe4b9c0d38dfd081e2d9e0e3817b032a098470c932d158f4914715484d927201042078075006a007c31c863b0b9a17dc56392a10d321d3421d83e310992b1e216860894f318dca55494d8c6e0c3c6fa494981be10f495792a0926f24dc1984939803e0abc1568938926f18dc31d8949126e12e425f8c30926f252431b893714f1252631c8637129229e425d8d9503ee2df24a4c6390c6e18ec25c84bf158d24f625d8b66927346d449949378976313a49ad281087524ce31b830f1bad24b631b83071c6d24ae01b80232891247e92988b3122700541d248df91ba423486982311ded237646e823904663ab246ed061047e3b0a467c31d035e0c5a466c9671562046c53948cb9196233472c82371ca9233611c82411ec1232e7bb8f671ccd227eb8b973890e75614b1d8a7a908b08cc11c8ebc904f05749a64515a3f6145473f82351f85145628a82371cdd1ffe3ff8873104e21143ff8873104e3aaa44acb072bf22cea439c7ff047a08fc1198ec0908b08dc75343f587ea5e8a125c24b11bd210622795b8906b1734a3147df886614ba346c4410976118a105c38f279e3daa012c0250496082c48940258416009441a868d04161f7c19088ce901b0e3cb3847df804a16d419088408d1b20340e1868d0fbe007401681290fb6208627c84e3276d1f7e012865901265d1c060801d236a00b440681c3025239ccb40834928c23f2c12087de8d1b082c346880d038600942d7832910411a36346892a906b227c2da8834901b203406480c1039e082cb408349125a244a406c0c9018207ac0e4420b8192030410581cf0392511c0f547fd81220254993420b923e082c46680250b66225419088ca8417247ca2a801d005e024ca2381c304161ff4b409601068e2032418c4e32a312036060801d005e46d411294cf0fbd1ff600e802d038604a4a23891f28aa0094048834b0fbe16cc44a87fd1042237449988728fbf00740168129012220d440688450fbe20c4499c11501363cd248fc5c9123e5a041a48610923f172431c80c9018232e40e34913804a25342d789328d1b1a34012c02512a513c61e996c509e1092e04b809107161012012c24b019600c4012920907752346a3082028a2b08e41208fb8804b0094018801d01261454a39834717a9145628a967e9147096c12b8fa48a2b092c06580310a2a137c55783ba90b718ccba647d38ba646a228ac8d1038614523b2c62d0c62165a2ddc03d0b7645ac3bc86988d0700f43e9424b849603243b2863710b61a0ca7d946090d3193c3324683922621a442d80c1056608fc1208065012e0244043801d012a00bc0498203114641d483d905120f23d64836822705d60b9c20c835501ae15dc8039077074e066414386829227216c466c841064220d2434c86910b60c12451c0c1003a00bc1598203104d21a601280c901960304a378097005a024ca3986670c9a056c29285f510d208e486890132196414c86490d50af2244a42dc0250192032c06094e328de007404a802f01265a0418e862d0cce0d14a30820310d2))))) (q (q (q (ReplayFast.packedGroup 6 0x314112802103b646d42f38e4c8dc73d147268de1035608fc7a18f2d1e6a489c17582e705c60b641768f291e6e069479593f324921afc36286cf0e2605c419a8f3d2d8e3d1a0a3c2272eaa3cec11282d90aee065c0d58f43083e3a2c7948489028d179e796823f1e89051e0a386c70e62147a24ccf45034e501c79a8e530baa179c79784991e520bac112822b168e079c24d95aa8bcf15ec11c85e7034e3ca22f3c28d032e06940d581a91e563d0c79b808b05b6087c3e786e30dce0374388871506670ccc79944999e6a04d4a0380670932037c79f451f89120eaa24cc1a91e6e0a3c0d58f4308460694795808b032e1ac438a8f4503523cdc14781ab1e86108c06284990bce17dc2fd851f1e6512660688de10aee15e41138f5b2f9a3cec0f384991d093d660088f31075a15dca1b4f4daf5a02347984f4984be0ada789c0f50116065c3554e9f85b2089274cc073004a034a747c0df25513a3621683ba9bcf03b47994b47844a00cc0ab48f185d6489a3bbc0ed25cd16de1aa83a6810b16dc04288f11e7516de0428f3b1e8a4b7c79687771e7d02162528f45010a3cd496f8f2d078208f479994c106960bb48ff830e810b02142528e8b0d8102167a2806d01d202147a181ab004a10ac06940859e5216dc7a08485094a021411383b716dd212e2ff884c894b3cbc7a280e9168e3d1c6f38f3325ba46d479680550466212c25294b89bcf3a3479d8f450bf608dc96f83bf1e5a212ca5c4b479e5e3d145a38f33046e3a3479d8de71e624b7c1df8f2d109609cc79f82551d3e17fc2ba85c915fd3a367a2823711e316dc4788f408b6f3d1496f8f3f07823cb42db8f3a968f3d145a38f3f07823a6479d4b479e5e3d1401280e91d1a2d1c1a5834905ee43947474b479d1a0b647a0806d1e8a00947b68f4301d248041298f3f1d323cec2168de7283e3afc9738f311e6e069479481d91e5612145a34e8d9e8201b47a280251eda3d0c3608f29090a3a3490082531e7e3a6479d842d1bce507c75f8f311e6e06940ec82db168e3caa747c06d05ee069c8db801d003e3db4b9781548b6f16dc4788e8e9bcf10b4074806d012a522479b80d325ce0a2c0d581a51e523d0c16d93f31e261b149198de703aa08641198f449e274d9c1e08f409e1b14947a14013833e019c16d86c324d249cc370801304411b0e006800f0d853c262fe92b49e0f3ca417a8f369dfb04049bf4efba46e01f276fd2c30a453b660a98f28849309f412a82489daf06840ce8f2926e63caa769c7271cee467c1168f3b1d8f15dc1d54ec19e6a49347964ebf80da03ac06943f5811a0a1c93440b7816e02ec2098411082a105c79d8f3d1e863d1c04b83611eda0fd47994eb386ba4fba756cf3505d63ca2755c3a71d5315f47a24ea781d25004726823b1d47010474d408583b63cb475180849d3f3cc47968f3304e6095474f4ea383ce078c79881ef01d63ccc1398255077e3d142b8884b1d3f08f457d4e9d835253ea746c34b1e6916e60d392228b6f0d4420980250b6e3a6479980e10bfe16e41d28e8d08523cf442693a92f053a36074806d25ce034c79481ab2c6916e62af804d06a21ca4386978329fe3cf41f185b88eef08fc11e8e4d1d323cca2dcc7310d321cbc3bb8e9b1c9a16dc74c84291e6617fc74685b89d37037c03e4e8d8afa3cbc03887310d321cac012841300d603849bc8e8d1c9a03a40698197035249a41408f369d333cd44788f4107863ce496e8f2d0b6e01b40128f6d1e860d4407484131bc20d2c15d94fb034e3ca424483a50e521c34bc181c11e7916de4788f4107863ce41a88f470dea15e49f385f91e661cbc96e8777109616dc32c92931e6923c61cf84b711e13a5602a91b69d2303842ff843c9d1f3d041e18f389d1b023c79e86f51e8e10a41ee4e8b85d63cd2742c6330c5637842bb85792d863cea1b3c42706cd39de1738f349ccf02349314e5f846e3d1272cc0e1051a08d44644e5783563d0a72ad1d51e79394e20b8f3e9c7348c479a4e359e7e15dc13f8e2d0d4e104c20b84151e763d1c1fa8f429c5b000c007934e87eb15dc0d5842b00e6164c7978f4504fe08dc01280d31e7e03a47268e2d07ea3cf2716c08f08221a9a1fac3b701d210ac9bb83f5079d0fde1f183d887eb0d6443d83f51bc20fda70ccf29280e4afa702c6f51e891cce11d8f2c8deb1bd43998e0527c91cce3998e05848208f47268de7a5be3cb2399c6f5050617f407094da8deb15e414185fd08261bd439985e69bc7104c79f4cf9832e4be407f81591e56066c79b83472dfe5012252c5f91e7d126624c84910c69127e24f84a52441306e65d8cdb098a33d25d0ce071c0a0fac6f14b47a0de49eca534a5194a2096c12a8f4c94a33d2412b9006949321cc4fb498b82a224de32a84ae926724cc49b8a510236292249bc115022e2e82499c98b12aa04744c3492da81e3f92495c92b1fd60fa479f492b87d60f9479e473787ca1cda0d7c0db07ce104449a809c82e70ab449589330ce218e431b82ad0b9a05cc18381af14f20f0ca6092df25c224e46f38e2d125a3844718840d0abe08cc1f58b46835f0ab431b8173060e1b046fc89371bea01b41988487090a38bc71a81ab035d05ce31b82ad061e24dc33886390c760ab42e68df525ba380c0b98e3307864b846f38e2d1c6e38c4206855f07d6) (ReplayFast.packedGroup 6 0x10a42178f3d1e8633e61aa848907491f3e0a381d91e8e00b401387ce916707647a38027005a051c20787cfa962034a0ecd05f028a3cec0ec8cf91e6507660b88f2903b23cbc7168f3505b63cdc3e788b29c5b051479d842102e23ca40cc828d0116019c35887310d5e48cc0ec8f2f0b0208823e7c1451e7610840ec8f2f0b0205c479481990116019c14682d920be1d9635786b124661cc4110d31d044107660ec88608d4f042422b8aa28a4b39dc11241d9828a3cec6f18171028a05ac0ec905f1e5206640458f3b00ce0a340778147017e472c786930d294e3d0c240842f0a490766bad87650b2e18bc0844105820a041c2ca41459caa39343e78577028a05c4794828d004e00b47fe8f2f05b63cdc35380b50342066409d8f431e5610ac189941f1e623ccc0ec82350436491c34780808d4f05c479481451ffa3cbc79a82db1e6e0b640a386a71c0b1c4479946a79caa393470287cf0aee0a342f382351c5a1a9a7fecf0d02893b7e1128f2e9cab1f3c013802d028e0ed407480d29c0b3cfc2088e548f9f051416c81711e523cd43e78f2f05b64ffc79b48bb86263cc23e7c033045105160b88f2900ce0a340778145081e10ac212842d1e863cf479f8f470342023c5a386b124e61d342428f41077a3ce47a285f9109905160b8814523961a540428e4d20a23ccc3e79407077a217e7028f388f9f179cbe88f44829308d47428007043105160b88f29028e052405a80bb034206648288f431e563ccc0428105020e39347fe8f2f046a05143e79401074d05160b88f2901de120424a940702891f3e8288f33051a00d40a38de1077615dc9b1821f1e8e1b9c2fe874d1dbd052642f8f3702e23ca414680ef006a009c01681490282120404283bb1c9a15dca0383bd1e6a3ce479f8f45283e010c5a380b71e661f3c2ff82411e5e4aa42c982e70c1e22ea42fc1711e520a340778035004e067ca4e814109020eec2bb80851c9a501c1de8f391e7e3d1405b8043168e41443e78f331e5e17fc12085932552183c42f47cf847238b43e75051804e00b40a392c09ffb00b4013814701a605c479480331bc206840cc8f431e564e040828595044d3c360198e9e9d333934702d3791e8933e67028f3e874f3a647a2417182e23cf41d393a4919302144648e4c82e341bc7a3841d005a009c0a383a701a603547fe8f2f00d203fc795808b02020a340778cf91e763c348ee81711e853c368378f47083a00b40138147074e034c06a8ffd1e5e03fc795828d01de41447864cf9a0de3d1c7fe8f2f0b0233e2837c3a70206040401a8de10bea15dc9b18f3b20f633e667c802d004e051c1d380d301aa3ff4797828d0832021433c8e4ca0a301a4045817099f300b41d38ffd1e5e16de83a8f44874f03fc080905f074e0c720b8c19d017e1b4c0b843a7a0a23cdc1d38f3505d233e21d3c40f1ffa3cbc03480ff1e56022c1468de1017e49a4369872b20de3d1c2db84251e7616041d383511e7200d4019825107be174ca7343a7881e0e9a2dbc0ff1e56022c146840f1ffa3cbc03480bf0da641bc7a392690e5603bc79e81711e8610ac79d85810b6d41be077842f085241bc7a150b3883241ee1f08f3ca0eb051c11b82391e663afc726506f82e23cf2836d4931e79417e5a38f3ea0a303fc197810106313ff674592ec8b2b16342ca863490c300cc113428d851a00cc112828d10c23d1c14781e49d5741440a44861851a03bc0198861085a10bc2148f3b1e863cf4755822905b23ff47948489261a41468e693969ffb00cc1468eab045203fc17a94ba9d5721842168f3b08523cf41aa842f1e860a3405e80ef006a007c013802d1bc215dc1d387290d9e59e40b88591020e3caa430c02d004e0a3401a801f00663784b3c8861044e16462c5859090c300d414680ef028e040c08384571e520f847958f3d0bea15dc2c98f3b10c23c32146c027005a00cc0a38f2f051a09fc1428f471e663cc47558251259a17c2755cf2f051a3d1c2148f3d085a3cec1aa842f1e860a14798828b1e6e02f407783131e5605c4368872b1d5538e60d0819d03463ca47958e391e6d3d9e0a381549ec305547944f5b8b7e3cc2789c417051e49a2742c2351219395e7488f449167051c388c345067d129645983a4828f3cfc0a384151cad051e79f8b470e22051c7978197094a06940d48e4d1e563cdc045828b0dc61a9a5a3c0df0a3d1c462bb81471e5e03447a2857b0e2123c60ee825f04a11c462fa8f468dc708e47a246c58ce618422f3c0dd0a3f02147264147834e051a24cc4151e7d051e042814683cb39dc79b414783ca3d1c7948e4d0932051a199d1cb0d2a02020f2cf2906660894baa82d91e763cd40d281ab03524fcc7a18f3703ca4c32199c0c5004246d47268e5703b63cb402081e31e6202342f3819703523cdc1438f3f063f037c20a92a883cb1afc363926b0e6207940e981db03c63cb4798906f04a60954a138f3283cb089cbaa85771e76107c28f414783523cdc0d58f43034a3cac0f28227044a051c2bb82d91e8e4924211828f0d8a3c4c389879701ba0cca0f2c1a9034a07940f1831e8bcf1b8c79480c50bce39348da80211d1608922f3c6e31e523cd447885e68dc71c4416c80851c9a1b8c24c8f470bce06940d581db0f624fcc7a197550aee3cec9868489083e1b1c39883aa8e23)) (q (ReplayFast.packedGroup 6 0x3540428e4d054e1a5c34c86fb0e9a3d1412085ff08760a941f1825310a90a9e0428e98851b051c794819f000a03540428e4d00ca1e0c3478711051a217c799428d828e3ca40cf80851c9a001406a80c30182004c6f087111e663cd417182ed03ca3cb4020823b255107960ed8eb282e3051c7948f37033e001406a80851c9a05c4371859e83b31a5492e417185b2051c7948f37033e001406a80851c9a501ca0080ed1e6608d40b88f39077a3cec1468003001e4d1c742417180861264954868f001e491c10c4147800a03b429281471e76129c7a1849b1e8202147268f3302e23cbc0ec874b1e7e10542948e56828f3ccc0b88f2f04fe021472682350a4a12040a3868f0e4e491c754821b002e0ea20a3c013028e054c0428e4d1e6605c479782350a4a120400280d5018603040098de105b219541538f430942079403e8f2d00860eb48e38eb31e710a9e13f80851c9a08d4002841f28023a6c0a4800926a21b9a106c00501aa08320b8c013028e3a2c0a94005854e3cec0028171085638e47a14171854e3cec0a383a6800b19e4798809502e20a9c79d807310c20014797827f010a39342f38065028e127c934808f1e7a1094069467982e221840028f2f04fe021472685e700ca0234934849f810a393443080051e5e08d479f869309323ce41538f3b077a076224cc0431d350eb6009814702a60b9479a41719e7e12647a18861000a3cbc13f85e7010a393411a849f02e2051479b82a71e7601cc20b84111e8e3cf404b932282e30eb41538f3b092a3cfc0428e4d01760a9c79d8861000a3cbc2088f3d02e20d8224fc2a71e76004c0a38155094e0eb624c8f4285530b64009814702763b6209ec013028e120409e8f60854f3cfc43080051e5e09fc0428e4d046a179c2098ea90cf10a36032878324d24aa4989868f0dc2001c040813f0431001679f807110c20a440428e4d028e3d14012824101a60a9c1d68f3b0dea3d1c24f842f085208a47a18f3d05b20a3475684891d564e5c0028764854f3d1415383b51e750a9e2bb840f010a393443085ff0482179c0a386f51e8e10a479e92b70e5e1cac37d874b1d22149c0e78341054e0aa479882532a0121863888f328f9b5eb491382788db714a499d8e9a83fb08c40ea80411d3607f436d8696843b08743cbc0411df51d9639886991d351ce691082268e23051c6f095211e691b0e1a4833e8d5701548da46a780a64a522f2c4291d7d14960098f668a3f104c96b449f9e8e10bc7a181d300d62d1c20781db03c63cb4798825528560a3476b43ad9e6617fc2f3842d084a3d1c79e822703b6078c7968f31047a49c2146c1a103463c1a110c42b1bc208841dd849f044d088601b822683cb010406a807d0476379a0adc013028e12042438f2905ea056a0ecc23504fe179c00981470d261b840408149280e0b640a94171846a179c71a41459e52067c70c4013806a051479d8013081e42ca009c1451e760794797802d004e004c7a383ad1e863db47998171010a3934754873882e3004c7a381e51e5e0eb47a18027005a02147b68e4d046a3cca009c51f075a3d0c01382211e6607640b88f2903ca3cbc82f828d028a3cec2c080131e6e00b4042941b069203b47268427271a0aeca1282311e7a17dc3978f2d0f2e097c7ad85e48a3f051479d81e51e5e417c14688c88443051479d81e51e5e02147268e591e7d076682f81451e7605c479484871e8212040f28f2f075a3d0c013802d03b2067c79b80850a6a22cc7268f471e7e3964799941b069252ca0ecc1e51e5e088479a82d90a3e3cdc0a28f3b028e3aa40ec8e5f1c0907660f28f2f03b23cac1468e67117508860a28f3b03ca0884797451f828a3cec0b88f2903ca3cbc16d82218a3e3d1c3538ea902e23ca4146806724d21b8439581e51e5e05141108f3a8a3f079479781451e7605c47948067051a16043b283ad1e8600d404791c51e79079628f81451e7605c479480ef006621842bb83ab0e5a472c11282d9293a079228fcf3f075a3d0c0a28f3b02e23ca414680330902121c7a0851f027a021472685350f9e3cf438887cc8a3f147c0b88f2909023cfc82f828d01de00cc36186ab033e3cdc0198524916710bc9bb47cf884e46f2361c3ad1e8600d40a3808f00063cf4950842707b61a6428e83e30e9a4b121d6c033075a3cbc74f86c302e23ca40d081451e7612240ec8f2b051a03bc82f9273011a22ea388c577044d1b0e79b81451e7603bc0b88f290d864c34363873124aa0eb479781a10912019c146905f24e60fd47ac46c3875a3c3479743ad82e23ca436182db075a3cda361c1451e761f3c7a3858102e23ca40d08489051a03bc82f86c324e50eb61d68f33028e0b643888f348f9f0eb479981711e5206840a28f3b09120764795828d01de051c82f86a724e60b6c79b834901da05dc0e346a7806a023c83643ad8a3e179c0b88f290342051479d8489051a08d4106cea9271e08341d641d9828a3cec0b88f2900ce0a34045819911663ccc3e785e70aee07649568f4283b300b44598f33004e051c2f381d901a605c40b58035003e59e435348b3804e00b40a3905f258207660ec8f4702e23ca40cc808b028a3cec033828d081e10a421786b11e7a3d0c3988cf88f9f07647a381711e52066404581451e76019c1468f330bce22cc35887310f9e) (q (ReplayFast.packedGroup 6 0xddcbd9809e9b9b12fcb724d6d897e4e126a9c2050412173494e4d4988821904a1e4d43a93e0f22303c6070ce934ce31882cb059251f43ea4a93822a046c5494d298dea15648fb94a29a070e2c8c94bbf86560c945df4cf99e060f9c7804c3f9e9e41024d5c09914a2401412e901c80ef036c01e8077256d23364668c3f022e04744d54c3f93de04546154b4781ca02c2508c3e108091a9e12f86a6940703a4a4449eb87b20f1a09cce9b082604e24ebc05d00b206523e1c0f902f11e8e07c877f834a05e23aec0e509e3015c056448b89e21d7424584d91b01122e3ae848b09b60ca4620475d89e2122c23884ff09f212dc240851b0f46343c6938d13088e14244f387c3190647cc3ae877f2f291f0e4f38c23022a072c1818fda8f4713e43d184f10f860f4c2738da704aa28b23e1c4e71b211e8e27884e71b8913c627c84f11b42363451389d70efe1f0c8ce87a293af12dcbca87a389b235ea278c48b09e2275c1e987a289e313e424584f1091627ac194965093d750cc3d149d789fe0ca461147a38652311a278c32918a1122e575848b15be14fc27c84ff154e2b3c1e98ad70ce612dc26c8ac9088e14243d184f1086617543048aee891713e42738af109fe2a9c56783d315ae19cc26c976d15922b9c22385090a8a13c425f8641088e4634284876d0f861d7432d8579091523269d18570917710cc300436986d20f7a459c7870dfe52342b14845908a43dc85782311e4d21164228ed1047e41aa430d60127ba0cdc07f94370601217e2e6956c90ab0dcc2b048438a9e524241cc1f716e91f3e2aa95068f5f361c62383210652334c0e18ace8ecb1854231473b876e5322399c5d304f51cbea8095768e23173430846f5806a008c09446ed8dda045c08d8a768ddb2ad408a8c2e8cf3350c33c84c9099634a2371c09700e2580a36bcd491aa51a8604b842728310956284942e801f003c7bb8f5f04aa3dba33ccd431ada350c2638d328bcf40c47eb815d1de516de2fc85fd2251167e2848d7e8a4b06948604409881228444fa84b91405127e77a849f1f22058c744449f82c2057c739440988125b8c4f54409898a54fa1d6c9d713b613144f243a9a39e148a176d04f1e4a05747fc42a9855a0d32153c5a30a7a1eba0f2c07103c90a961c490d8851b17442b942498c5218ac8f342218d6e048a106c32317a5078e2d98b64836f12ecaf341718c4219d20adc1b903120564bad4147836e148a0a2c5d3081104f6318862905f102de20a81a30f0502160738059015e46a4937407987f25972004c41501b60f9c276816f0dae1b4c39d86a107aa002404f401389da340a007c00f21f6096c841400f84ba095c839400d83b61ec415b82052d7258da003d1d5080900162448fee8007000c00280ed1e660a0479b827d1e620a0c7a3827f1e5e02f40a38f29000e3cec006868f1da612040ad84891e8222cc7a1400d800a03b4799800305023cdc13f8f2f1d4e3b02003c00305023cdc13e8f3105063d1c13f8f2f1cee467a001c147000a035406180851c9a000c6f18f3b001e001ca0080b7082a00347a18f2f092a051479a8dcd1e6d001e3888f33010a393411a8f2f0e223ccc00180851c9a001c399400f800a03b400182d9001e3cbc79f84151e86378c79d80bb028e3ca400280d5018602147268f33046a02dc91d8495280d003e79f800d9bc63cec20a84171e863d1c2c98220800f076c1138e531e7e3d1c20985931e75000e0038f2f00063cd417392ba800f021472680071e5a075400280d500060034007868f248e086400986ed0e223ccc1248f310436051c7948171062641340cc8f2a8027001c79681d5001a003c34792470432000c00280d5010a393403282a902e21e0a007c0071e5a02147268041001a0a9a003c00d000a030c0428e4d0026003ca0080790d1e126479c80070dce1b84398813d011a023c7988c3f1e7904f60428e4d000a051ca0084991e72501c06a806524d204f41de8f3b26223a6a003c00d000a051c79480851c9a003ca0080790d1e126479c8007280e0864154813f041a0ef479d4007810a39340038e9a80f3000c0428e4d028e3ca4007800d000a0354032924702e21e0c1548199245e01e2007c003001e0d1c79a400f801a000c0a38f2902e2003c0cc81a11e563d0c0f1868f248e210c16c922f1175078e00280d5010a0204726400f801a003c0024171811a022c03ccf3106263caa007c0d5010a3934032922a801b001406380c10b6d000e0028de7000a03540428e4d00ca051c7948f37033e003493486e10f061a3c0018f2f05b60522001c003010a39340078041244e3cb2007c003028e3ca479b819f010a3934032800501aa00343c1868f244e0bb4796400d80063cdc0a38f29000a030c009808d011e003c7988f3d001a3cb40ee96ab1e7205c403c868f248e078c9138f2e83c70b6c10c4171810a393411a8ede80f300140428e4d09325002006c003028e3ca479b80851c9a08ec0068f2f05b620e2006cf4d00073cdc0b88f2f051a0a9479c8013011a3cc40f1808f1e7a001406196ab1e5a003400182d9028e3ca40cf80d5010a39343888f3300f2501c176868f0d7a527424083bd1e764c347a183a78a6a1f3a176c0851c9a08ec153c00501aa01f203cc141247201e2152c0051bce0a340478f3d011a3cc40029401000a) (ReplayFast.packedGroup 6 0x5ec09480c300e201b488492d7015a174c33a8dcb046237c296bd4d7221201c403692d727ba098c3ff52d7a9ae01c4037867504f6189c3109290a213535c0bd80c3003619cc88452a7803605eca6b80c30c72174433a910989f602b481dc34b04f540b600d94d7004e203c066802926f608242e886751f735f6cb004e89a9ae01c40378e89066e0bda7d2c02900364dec037806d004e04a4104849f0ba24da2744c44511030ca4440486ba54e01c4a6b806f06920bda407c17b101e0cac435490b80e201b47d08e6d046a3e92475cfb91ce208c47d24445aef601c4037806d25ae13744038535088a242c09f977d2025111627184dd096e01c4037806d232a1114475813f202608e474448eb896e465427184dd00de111440dc13f206d11163e486c90f821d44293807300de23ac97c881b2212111481682db2075442609d81649037535c08b81c31035111629394d7004e006c22292e51fb540eea6b903b0692442297cc07300e201bc036901321923b0c868813b02ba111620f84448fc70ca43f152d7900e535c00d806f00da127c01392d6a5db070ca6b52e5838604aa96bc1c302514b0625e91e4a0235b647e74f8f9d0608bc7404f5d82c605847c749ab8462404242bc8571eba05844d54775a48e1a3c742451388260e92232c5a92581111690685130eea1cac98f83a5088a119296ac5d126ad4b0631f92c0a587175c63052c18bae3a9a95fc50911891cce05487328e2f1744b9043438e2e0d0a95dc0b525411a2e25d868aa56b136427180629e1b01cc038806f1e1a4efa896c4732e4940ee039807100de44b481d52ad8412533a953c07100da533a35cc53d0d714a7e27c8538a503175c3004bcb8a8e2f2a93dc4bb23c941ee11d8eca975b01b4274907a94bf297c1948bac862b0c5431a52738c6218b431994a90b390e562e7839509fe534a938c38b300d49b68ff86290ae149ae280847e8b83175c2e08600a3cf18a431584e723cd499e08b868ca4c718ecb8f846f1e5d49762a981db0add23ee1f387b28b43168447d525b8cde1822893c5f90bfe449a92cd3750dba13ec97b52538126554a925d66918a1247e27c8458894b0fac02483510a3e5fec1bc4011923e00442524e198b6a3862210c4210755225e32a84b1112e18cc5ef4d1787a655d25f5cb4d1a4616c468b429985320a7c5f550518c824142924c41107ce10e494080a0a08b138c27c847e9ea3463c23e4bdfad5a2f7a204c67908113d3e2eb8b929b9b19046e641058762041401c4c3f9e9e30fc7a883eb208948ee2e981d0a47332dc1908c2ea46f12ec2628b6496872e54580829d16850ae6076834905711d963a88764a07f18fc81f523180b20822199c3331dda17f478d43338bf217ec773414382c20ccc0a1522b80fa3d8401f80029b3f47f46cf4cad897632b2911c42907b5212e070884aa22b3fe488a936ca37f02548df52178116496a908c4851e5917061f285c0a3f756b49cc966aa3f301541ce51f3a2c65494869496b8dda25ac08e89ae94a70ca45294f09882e3c22451c8a3000546068c085fb223947766af84c71b4d47369f48226a353023413e92689493174452494b728f9467e1b995f710a9467631686310b3145ae21494aca253114c09450b9a17218bc9d85101898a483287dc4d9025943d62a296c8a16702441394a49a16615b2439c87314922ae408a8c32a1cb18c431790b5829e0422859d3a3040215d2841d4b72bdd41ee03983cc953f28d42da8a9e8ddf03743775075811613b420d967c9a8f066c0cc903c9863107493949b1889e4f4a4b6c96d1a8e045c08a8c3092db27d44b6811d136141ce3188e2c99ef132467b506f84e650dc3ff506d9b46131c6ad428785160a1c858506b861e38b282fcce106423152828c6431921413e3248ca6a09b0c8463050418c82358a80ed68123f1122e280848a90c30b2c43048418c762102802c4e32e0d3ff611a9422940701b45014ff988264c7a7bbc2612d091f3e32887ce84cb099490845e5812e17927b7c0d72f693d9e156979c9ec300f48b54f5b8ca25e3a7acc15f2f013d36241977e9e9713649dd4f3980623ce27a3c6592a2d3d162e697488ebb063c3ae47a3830a1e8a7a1c44f2fad3d062ce842d0be13cfe03697689e7b0b2cb9e4e7580ea39d279dc0dd27113ce600e969a9e6f0b24b2c4f35840a08240ee945a9e67039482e4f3181ca53ba797c05d242d3cb60cc97c6810b09ac0424f2b84ae5f22794c041047e3a6a792c0d924b20272786c62b2a453c1e0d194569e0317242f583b52c193bee093812523553bd61b984c527893b7e2e693569db31f4c0f543978b9e0e541c387d50c5e154c8c883972b852f2e29e854917953b5e11387b10aa615ba769c2b12791354e2e682ad1aa65d22768c64b2992489c4574ec1879e4c241e64eb38902146a1d4c1ab07513ab62a796650b2d14b6263852c9d57088c0f64ea9ab360c62753d40b0cb93a7e1db8651089e12aa74cc53d2d913a2e26196f690a3045c428868c9cef37046e385d71b89399e32884b09cbf47440a94e5987161f5272bcd350992281247ec8fd0c21294627f8476935726ac5288f4a9cab153cadc4e5381da073a726c4b101ee5c4a71cc13f05c138d62d596ca9c5b1ce417e4e19853e443a702c53d10a9379e19089869bc7104c21d4de18092)))) (q (q (ReplayFast.packedGroup 6 0x94bab82f905fa3db49a080830792018446e91f8942b0b1c1db80252c2e12b4ad3862525f2088caad8bde90a30ec49b18103123d0bce62a82f3142a21445638f0d0a6a0bcc1e6955b154646d2786cc55004a28542f581bb10a2162c1118659061e0bcc32982c710663c3419e86730ce2034c3088635055e466cb264f0d804a14e425b8863273a3c32428c2c710a14bae1908b0c90a319641878c55142a17ac1798653004a0be417e9341154621428fccb1b1eb70c845a24851804a4c440dd84b708aa0094431939d10a13c3622a885190a24e142d987c116c22d3c3a881b6942b3154304925b0b9a183c92094fa912f190422acd750b662dba179c025076e13741e683c5142a556c98691f925d600dc7ad8455112e0bcc7864efb8a0218bc77d847890670b1c419532d84ea48c413b532b82e64902994c33d10ba07aa993c62f0b1a12d2992c32116354c8e24d82fca63b053c09447cf84461f3c2278025029e00e4b259312a33b166c8ce950ca6275f5423c531181da1b163628538a61b00942e588fd2b294be631784a32ead4bce797847c9caf395c25d84c313ed4bb697993a090a3286c6a6885115bd4b962f583b50b354b5e96b8d6f0996281296bc4bf2c5d4b3e1bf803898ab31542d785b3172d4b360e280d2a56b10bc06952b3858e0cdcad19600a55b4ab46b584c3141d4ab626584bf14014a9e0928f2ea4f3053c44b4ea99d520c02419c8330631498e1638319035a0c02929c2232ead315662a8db49ea304947a84c558b6a2e1a56dcadb065231528f6c6530b325d5c8e0c3b50be146fe79e9744a35b2b6c2da8a3ca35719cc23b519988aa3c322dbc5b72305463e1948c60a293042c8c8513789f244da4d8c36b09af135c4d8513789ae14e23f1c5030fc54426223934aa107566c180502d9dbe07aa7bec44f1e193de60d381589cc3031c06881c687d30fa447bc8f707ce0f947bc48f7a26e0fac7be4029805223dc1f283eb1cc10fa67bf914907d244e27fbc27504f2039c15d4fb9a38e55e27d7d3732ce93eae05584048163039c05840138026498a7a8c0131ea13e9600991be9f33004c92948978026225a082c01302092f7e0098bde9e5f004c7974a49802629227b9c01321053bee0098efa91fb004c47e439780260e5a464c013119134ce0098d328d43004c3504f6d802646aa786c0132a093bf600996aa9d3b004ca0e4e898026600272ec0132db537c600997409b97004c9d14cf9802656025ecc0132bad2f56009978a975b004cb4c4a1580262852528c01328dd253e00997649247004c7b6491580265c62485c0132e8524060098f729187004c99248bd80265cd2453c01317b1228600996789127004c5ea488b802651f2440c013259d21ae009941a90c7004ca0f485d80264b3242cc013256506ee00981ba90a7004c991484f80264702069c01301a500e60098038908f004c8c74837802646623c9c79d0f2520ce0d682fa905b46c4b7c48179fee3e5a40ac2e92f31204630c88549017174c98746158f820b443db456186e63bd4309861528d21582403d55d2a8d14c626485308fc702a49b8819507a259823eec5d3015209e23ebc6892fd6180a3d6c3d3279914c6aae87ac888b06940c281c68707004c0488dad0072463c1c18a5080e71d740c78129025a03f4385407186923a72037c0ed057501b611196f480c703dc0aa402b9dfa0552014ccf91cb9004e0148bad002500a6009920900c5009ea2695d280370d441bb40138052018c0148013004e006ca01812e8027004c014d2ed0055004e009884f088a0c2a009c9230026218c03180290fba132c03684d9108e535c039807100de0d2417b88370c8646b493c87c10a0e1d444278833096a10fcae7406da9ae01bc036834b093d00ae00987d7106500a600988330a62004ca6b807300da00ac00d8029100e0f341e4885f256a217442387e304120e7439987d68fc712dc3f187570f92197cad6863d29962162403c32710591f8e25b836b08d2046c3ee47d78652202a298c01310c51116a6b807100de0b1c19b830085bf12fc8f640cda1523c7c11890ee80270334009884f1186018a103c235203504ee1178dd0819f472c03d40cd8026081c06780cd0a4204ec45e4207900e253c3218901122a572c453413ba9ae01cc038806f00c63c3432a93bf068e53a2061c13b03460b7a009d4d70186217c061801b0052111433980130406033cb5890328027009c22284fb09f2537426e853109fa4d5406697db003600ac1ce8029040e009c09580cf07b601cc037881710a63e2c7d68fab1f623ebc7cc80031f6a0fac0094445818601cc036802b004e006c014820325da04a4a6e83c909c6205cb3388532fc237bc99840c3888a1f8c3eb807100da00a400d820301860adc3ff47e3a9ae03340138fb88faf535c3eb834b0fc601c403687fe8fc7006c014937b29c11f5e222807100da006c014881511021f5c33a85d110224ab23ebc881088a1f8c27e87d71f4a21aa440c0c300e201b400d8029056e080ca67481580e201bc313862105f92046038806d04da237a222c4450fc64bb440a47e3888a1f8c440480f8992045c8cf47e38fc6203c74494d7205a4a9c00d802702f604a44088dcb0696242a408c17b1022045427184f92766411445093db1126222c1b58641282631826e5c01b004e) (ReplayFast.packedGroup 6 0x153c32c857109d641ae96f83ce9d5b153c3298025076e5324111845511163ab4abd445588aa15c27ecc639004a15b433992f296eb153c329925d00da10b4a64400da6de544a003c007028e1724105800d0c72009452494f920d63f647a38b74a0d7051c2e480070c220034157885f004a292469986592d623c0496f8851061e3a740a54fd98b92137422b814f126e145c8194b759fb22dd42d68d8b1aaa55c45114b7596c22614ab88b749fb3291c2d68ae690a313745f4400d828e17243089201001a477c9ee400d828e001c2e4800d0ade4bb43148860801b3b4c2e486090c22009469986390ca65ac47808a1506760034a649577076e214433a439b803e0e6c7ec9340a0b303e418c4fd9870e18e4012856d0c5e18a49794d6786c25c42249c0c71d81122e012888b1b9615b2003c1470b9218e4012848b000e124c1c79779070e18bc31492a7232134b60bb8a4897cf4d54b88439796720c84588436997ce0c9c62f4007872e19640a38007004a34cc2e486390aea15bc1c7862f0c524bb41b48d671a5a146c993906b061e13ac07b80ff1fb241648ac914b2e56492c276811b1a714c9e2e48575071e3b4c2758f3fa06618246d9c42d2e21359e97685c926ce34f2245c397028e172432c8493071e5de41c396af0c5e18a46b393510915359e0128d330c72359c8354493872e19640a385c91b66031c9bf849309d65c441d793548927009469985c90caa124c1879327029e29249c686108927031c1d997110caa217c87092251ace124c79f537f818e051c2e486590aea4bb41c98381236a4d9c275935507994d9e06880c7004a0ecc427957a9e7f18e401291c71e7e4ce644583c8a5db172401285752ea6222a6d9c147072e34f26b3c0251a66172499c9327068a4f2269ec5c9206534b66b38d2d097e34f26b3c4c50976359c2d68b649a7b34f42d68b549a5b34b42d68b50872f051c2e494850ca65ac496f854f2ede009469986390cb20e5c6d9830f27d24bb48df84eb08120794b8f81032373146c24f972b22b136ce7808ed3037228521cbc1cb028e3c040128d331da6285419d885f0b92521476983932d62080c92e91b92aed0e56055926f20e1001e72c86290c5e0e2c68195a5004a34cc31c8db320d60e541cb83cf078a4b840034397a6ce13aa1cac5c9004a0e541cb9350a6cf39642a886290c5e18e40a7849b1e7e555a6d9ce590c5218bc68195a50b9218e442f8609206636cc2169556a6ab3a34304535181ee04a402e9340a69f443411b90cea69b2c549a3c329147d4ceeafe8276a673009499c87d500c2229c99d8300a67318c499c5341804a15d42b7839b1b95446e318911aa677172476b53398f620c02508ca112b06101288dd11b0add4ca62848d9ca64f3b5c17e52f9818e03440e652ed8a9e194c31c802527d25cdc0f292f92df9038e05980e3079d27be9768d2d098627ba976c4c9097627f2972d1f72e6d46761bf88bca11300942e6885d0c2138cea1b87b104e9051e0a3890b921638ca786c4d907665c42719cb870b5a36ba485c5a50b662e3a0a3cc55028e242c0a38c5510be162269dd283079d285601280d29217217c47ac1c30b1520ce06280c70a411626163833703d616223cfc1ab0a411cbe062967a8b170b1c19b8589ac024f74acd872e8297194c17d814b2929122e23d848b08f915561948b1a87c34784177c1eb2335051e62a814707c217ac32988330b121554111858b05de0cf431d802501a618d4423839101060f222aac589004a31540a386590f3e0f842f592ed10660c3cbab95290aae15540d98155003e242cac4458998aa194c0a386590f3e0f841878ac70b120b1cbf447cf87221f3c1e743e198aa0f84063961287c3196462a81470f3e20cc976833d18aa183c01283e09067051c329865918aa1e7c1878832912f18ec4238df090cb0e441e7805108fd1f3e028847a8f3f00941db844f09b20c3c73381510f3e17ac06980e917d11e7e22784d92c2e0edc73387cf2339115696f83c888630dac8f243e190ba4ca452641e383c60bcc2d9879f1a750bce5a884bf16a9078eb0584bb098a078a0a3cc551e1a0f8417991bd058e0edc0a383e105e6194c62a84310b2e11543298659061e547c17d4455804a0544250849701a628540758be888630f84012814718aa162c435860e828f0f8417986590862051c29181b52e0110c63298659076e5d5c43296fd076e00940a784972ab63db21f0c2f30ca6315432c843109d60f842f583b525ca42242cb43e18862225c17986590812197c3df875b09d60c3c1f082c708aa2b1c47a44558ca638cc62a90890c6a10fc01285970c1e0e7c4318454a11316342c583cd2ab6476c30743e185e6196421884eb061e1024719865307c20b1c8df43e1a19e456432986310aaa04f417e81ad036641641f08155229654c407b84ed24965cac8448fd9023608cc5a94455912e194c17d8135091e1152988c33d06314c3619e80d29e1b031c2f59612886331541798430942b164446ec66f0c2110c61db88dd0bd610c246eca15058e0edcabd86530cb2009418788dd04463c342c5930d05ea0cf425a80d30c4a2f7c04183c900b607940e581eb2652173413d530d858e194c9de84930b2219bc30881732c9d3c361db8653004a56ac31793272e460bd4307885d2c9d237632c830f0ca6)) (q (ReplayFast.packedGroup 6 0x114e0ab979b08a654621f0c4d91d3d09269c29195164506060ba8a43162a290c63083e102ea001c32c93db2b4a153c5e78249065632b42da8b0b16122bcc9e685d1161a521425d836b24f62c3c3aa83d30e8655f40c083f0849318e427184f91042092443297c2948705d41948ad5148616a42da8a3e95ab0ca41f08175277a138c27c886515b62b548d653bd865205d456d91ad195a16d464f4cad82ea001c52d93cd0ba24f9256dc5af2f892b56271863b1042153c12497c2956b35fc2238d8e9303093c0f645ad943e16b44c04897995a34c42648a0087c305d444b85b507c22ad456a8b1511a64ef256acadb156b225c2da85a9268e0f8455a88d326750f861f0968f112d0f860ba83e10652225c2d785b502ea001c56a93ef277e4f348cb53ef82ea46b256ac007112e16d419483271466190c32f87c10ea22ad453185d1290a28dc9e6836b23ca28e255ac8970b5e553a44bc175112e2ad456a8a5b11a62c5256ac897156a05d452d832911a6290a55ac175156a30bc44b800714b60f842e89485279a0dac9f74ab5912e05d40038a5b06522ad456a8a8f098a190c32f87c10ea20f842e89485279a0dac8f28ac4a7df1a2c61e53ed865228da9f3c3292c114cee194832714c5292e194933b1495327e1948a469487290c2d68ae2965f001c64f8b2ea7cb05d49f28c3d185e2c54acc868aa7cb05d4ac852a786522a3a1f0cb1507c216a42da934687c305d458a92a70b5a0f8256dc1750cb24f6a44bc17515b616cc44b4d619ac211827c0cf8119894f5e1928a88a7a719043218c8e993f16b464f53a989f24ea29e6d4b724e7089439d4f81864230f2485c4d92771078e1c796ae82eb05d49d285cd03c618ec65c902c83c74e940ba85cd2f7e217c0e5417582ea4f940ddd3a50fda0df40a281afa38a07020bad3e5274a001c012885f02ea2924a5b801f006a06bc068833f122905d60ba890a835f4f4c0bad3a5004a05d45248f012d624f5c9f34175a7ca4e9401293ed0bd64f9c15781750376078a0bad3a510be19649f285cd27ce05cc65c800727da17ac012885d279a0f740ba83070bee218c0bd8253000e19640128319063649cc13083b1114200ec275914b22a206bc7c053edac2a4e929ebc2cf27ad4f361db93cca7cf1c449d253e5a74a217cac453d790ba097c46753d3a74a173481953cda79a4f3e3139272a79b19447b288cf049e20dc25a81b326e60c629e2c3d31b7912be25783bd09691fc622187f09aab35542648a22939b32cc26489cc92ff13244bf53bf86520c9c51753bba77628bc1938a30a7770ca49dd53bd94624eee1958af2872b01641ca53b78a024ea632883b709b2113c72696eaa74b5be49c053a399361314645539983d64e029bfd2270b353c1e2118f0683c712dc9bf81e2a71f0dcc6555381a7022ec41948a62a7030c9cb29473b8ca21cea9bfc3b72e214cee193962ca26f4cec13a491f923e25e228cc519226d3df631d8f7ca58336242848d7494b7297c52d832b14ed28d6583832914692bde195832515ed46e657d8327162528f6589832914790e161c298069d5b039c2784b6396c62c526dfcb5d0b5a35426a0c0391b965ab258ad68316292f3e51885b514ed2d8e19091b90b6a16b46744ae586522b8a52dc32714bd25ee2e88cb892f32ea419581eb14e5247e193832903d6296a0a3cae51a82132c4f9400d8ad20f3a003c147001a001c410838f09c634ea1e5d28512f64b045b14007800e0f2c2da85ad1b7e0f2c2da8007028e247c2e88c650b6a001c4bc8327179d25e60a380071d5a4dfc0f789792e1a4da408d832713294dfe00381470a9e18e4012937f2d69247e00383cb0b6a31940a388af0a9e15b40308007079616d40068639004a0e047568fd91be256ec33a9601020e247a7ecd70d12f228ac08d8fd8a6d3197c3e087510dfe47069eb82d69fb3197c3e087510ada0dac23443cb800e0f2c7ec4b5d96b216a45ae4b75a99247042cc43cb801a051c9c08b750ad64b7c1e585d121c24894163845927d147b64bc8b51098625da4bcc4bb099225e25bad381028e52140308639004a0e042a780070cb247b41878b751ee637c4083960096eb5214030854f040601b45ba85f0a3db4e040a3948500c2009400391ed11164b7c0a39485004a0e042a78653001a18e46f8971f02064da424f8984a3db153c8f6538981fa5c929c0c1472d6a153c86f80070c7200949bfc843070237c445391ed26cf222c9aac1072c9947b611191eca6a30cdc1874b15962a16a458b525d806e49728d5c5710aea18bc8d551b9a3722d029a0c5d11ee54c9e06282b6a5e725fc2d48980a37316a459e400d801a001c8dc8007001a3f62976c5050ce94a9e571832918b5497601a8023244a174424551b98b6a16b46df4fd9971e16a45cb4897962e0f861948a42801b051c2a7800d071e15c496f8147000e00342a7838f0ca60f241da92a7028e00341c783c90762153c2b8976d0ba2194c01282232a02225c00f8fd90c66578c1f04979940216d44bc400d800e051c92e8393237246d41df800ca373051c003854f1d5a196427583cd076a46e432992a78be216628dcc1470c7249741c980250a9e0e040038ead232e19642758df1079a194c1118039020a5c7c08191b9246f58041875197a32e16d4179d23705e549760a380071d5a) (q (ReplayFast.packedGroup 6 0x3f84a458d6103f6112c59985c1070d271e19083251461256e4ad83291339028e4e380a30b92196418681751782082c308812d1fba1f6c90091550b921844293863904a629a41358a492662505c7c1803501b649241ef914c9783072c4e3c0a30b9218e465c89c6967b049c0928dca938f271c5d94a798a02078c524838f296e08047a849c7814629e4b3f89c694f319640ba830d014629a612996b12ea608a42ad915b2d5e423486983c31dee07f48aa49c7949205dc167950f279123de3f689010289206e19095428d1b0ca452c40c3864e2642051c0a318b20c8406140a3818605d440d80a30d1a190c19081cb064a55044038a6909ba29e4998468d82ea190c32d87c10f0e522c1b584d70395028eb7c80c3138e0c8440d8659061a1a340ba86430cb61f043ce8d610146070661388071831028e0ba86430cb61f043c3879d1ac2522c3e4878123d214bc28381c118460dac1f288f72726028c12395e5039d271e40d81750c86196c3e0878729160daca9c481b8186206c59e864306420c944e38a6d027e255a4e3c659061a072c0ba83252a82271c403933114d12cf631d81cb09f2241c5264a67864a255a40dc0c302ea190c40d832113425be432d87c70b9a53e40b989c9abda5dc24e3cf791bf1268632181750cb61f044e3879d0cb213ac43689a1100e5be46b0899e938f3314612486d8cb20c3462a481b9dbe5be2061c1750c86196c3e087870cb20c340618a991fc221b4096881b14ce26746028895822e3f72436c1750c86196c3e08787036e1734bdf81ca907b299c4ce92671809206e19495e8818705d4321865b0f821e1c0db80c319ca190c32d87c10f0e06dc3ce853f1fc2522c0f7836b152e112c346c4dd14f253e2225d48b06d614fc321953907464ba46048c031dea30121d1cb35100e2cca0dbcbc11fc257e444a81f51739030e2e68643018606dc4e59357089106de2e681750cb61f043ce87510f0e3f846b097bf0746301c60181b718090e8e0fb82d5166a1a3459b40c382ea030c4e3899d139627241d18974818705d432c830d01860922224c86d197d030e32c830d02ea140457b80c30aee206c65f86430cb61efc3e0879d0f0e4e6c7f0948b009a30541c3c53f0e0e190c15f93a725d25e7c1c38b36818705d40618b3d198233746068cd7074707dc6e640c382ea190c32d87c90f02151460a82bf089247a429780c319ca190c32d87c90d920e8c95580df02d1112659c92e919a90e8e3e087871fc2522c026879d27361f1c3ca82170a8a1efc0fb962903e220f459b844b08920e8c9214c7198e231ccad685d723f61f1c123868928f609d2570c325064229924b5c32515c11bb64b586ed13e53a262f6915c999f2744ae58cce999705d4321865b0f821d444e58c0b023648346654e4d8bae22ea6dfc6430cb61f043c385012ce235de1b583212916316254cca9918153586b72853f2c8607bc1b58a96998b1e740ba96e50a7e590caae81ef06d6305c656ca972df121b6658886d181521964328cb698ab3de47454bd9981a0ca454d4bcf8a8a58a24d2c4e31ed611441ef83212296267c1e989a4977f138c7b5845107be0c848a58c1707a630d254acc0706522a522f1cc390bc30ca455f43a38a8a17841d18582842f15142f18216976707ac5264561898a1582416c50310592eb6320904e96c7035c795446f88de4e22036c55700d92c8e0638b22870b15441c24471832211c4096415b8322056a340c0690d012d7603293f08db7037c36d4b5985063c225a9c0911d1101de1f38076829309fc0a4421d84620872004c19d001127be4f78d76965f039475d4b2381962f6258ad68117592c3e09f8adb18792bdebcd8fae95b7305c3ef8c36953f0c9c5d94a978fba5c0c9b84837a82a31823d3cbbf152d16b62e7856e8b531734bdf454b80be0e721e5c651076e113c26c97128737057482543878896152a124c4eb22b506061db8651089e39349dc417582ea2b6c1e594b70ba209240c08b15070e16a459786431b7e0e6c2d645a9962a001c2d485b51656190c5ac92f30737046c2649369281a1e9a1c3c025071e14041c3839b1ea200e23d3c837165e36fc3d385ac906f001c2d485b516564bcc5ac87a78c861324ab4424995b60f2c2e887a702ea001c01286590a9e234c9e69485115e3dcc0c0836b0386465c0bb82cf2a1e489c18584eb269e0924590883723290f2e3d39663030109261e587570f92092241bc7c10f7e1d443ad83cb12ee2d545a9969f16a11e9e56d8175000e1e9c54f85d116c6082ca42854f279a0dac41b92391fb2319241bc00720a22b6c2da88370cbe1f043a883cb16c12a7e0ba968b0b6a28beb77968c8f4f001c56d81750f4e17445b188d3279a5214517923927a64ab41b5921d1ac128be56d80070cb20c343d385b5072e569446993cd05e613ac517843322a128be584832116651e9e0ba81eb0f4e16d457b8a2f06462a7a579d12723012b6e0ba8c54935f274419089ae95ab138c2298e8a8fc70dac3f1497fab6a171a18dd37306351f864e5832113511b7e66a832118910ce619c87e08a971c1c09f920b05c20754145821b0dbe19ec2a584490d0920de2da85a902ea47b441b897f16b9290e4e88e8b198921964328c10925324fc9cd892890cb21b4662483789ba0dd41db936f2e210d8e01b8363106d) (ReplayFast.packedGroup 6 0x13e44068450861320f428087a6858b190c0ba84530cba1f043c387e1072e028c25b87e10986114c296817b0cb20c2480282c48fc306dc5d944538146132c26181b702ea58c4321865d0f821e1c22884d706d6522c5d34451980e0c9c5dd41c192c612fc4b041b788a207040db44518382028c264954108a2028c26181c108a61f84105c5d104151f8632181750cba1f043c3852d09ae0daca45881a8a5b0c844d1445388a2028c26181c108a613e44068a9488a7114405184c3038205d43218a950fc22a62228c0a3099655340e0c45113660c840e044518146070422884c92dd9114605184c3038212dc280845108a61404406852d0642223a296c38f10423dac093862f17aa07fc1464453901a14b2228c5010146130c3218175038219743e087870cb20c240bd84b70fda401416283979aee135a162c64302ea19743e0876b08a60c8461c8c171112223429f83972826469c30e82c505860dac026836f1ed619f42288c350da20f7c1e991a127f240ba3f6c4cb0c8619743e08787096e14b4227847706d60c84a458c488a5b0c84b4441c193aa028c26584c90c8605d432c852d038230144e28caf0cba1f1c3ca9573196218e49e694f9139a38d465b41c18a5a028c26584c30cb20c2432181750c7614043f6865d0f8e1e5441e94f9101a234c0e08e35198120f64068cbc8fdb190c0ba87ed0c863024ab98cd48a5b028c2648b350146132c261864302ea140459c8b07166e0afc406852c8fdb14b415f8c0b180e1f864d894128a5b33941cbc65d0f8214fca0987b706d60e5a05fd04d139d028e0518c61064202fa225c32718c102fe67780a3814602fc224c9b50642266a05fc0bf01465a4454f8bf0817f112405f80a315c1112605f80a314fa2fc205fc0a3017e0e1e1908c00817f028c5f88175070e02fc63785d10cc21f0496a8c6902361d949b481ef115e31c21c3c0a3115a19641868175017e31bc53c8bf118d2198408d87c10eca4da40f78a68817f2c745f8853f03ee50b2051c0a3017e06de1c3895a814702fc5268449014602fc0db81750ba2190c32d87c70d121e5432c830d138e0a7c71a83250c0617542259485115e456c1de937e88970c845394449817e293405180bf036e05d4321865b0f8e1e5422486430cb61f1c3ca87c10ea228d471a8bd9025a196418693cd1fba2a54549883c889328d471a88d317b110fe2a78840838313e4271880d08a6290a051c0a3275e02fe05f83a3038110d61918de687470c844d9421793120c9c4ce41c193aa02fe0518659061a070410b80bf056a386405f8a2e842f11240e0c1c1014605d432c830d017e0ad45e2821707462e7414d910e8747070405f8b07042f190c1938bb92b962ef205fc1b7017e043e31c897a817f07041d1843f02ea028c0db8bb3017e190c32d87c90f021f1c3448795021e0a7c71a96a50c06175410b95d106ea312c2198c1c842f1964275886d15b6569461d410f96221f7cae88b08817f05ec321865b0f921e043e387950f821dac6178c4d113a226c296852f082a112c62296a7243e14341b5810f0fda307c21a969d02da4f343698c5b042e02fa225c65909d621b461e443f874607040db80a302ea2ecc321865b0f8e1e546088b071c6a10fc9e68c0c887f1964275886d180d0e8e19083a3038206dc0ba8bb30c86196c3e387950f821d445a28e35089610fa2e0c06f0e65112e9e68cb319ae1f94666443f8cb20c3412443a3814607041908643199e32da0e0c0a30cb20c341d181c1087e112c14f85c1056a138c88645c182ea190c32d81b7074610fc22583210f8e1e5471a88d318bd112e1d1844981460c84632443fa64a0e8e60a81b70a02196418681c1064e0e8c4068ad517750e8e96a81b6838306dc96a8bb2836f56240db96d302ea190c32d87c1036e1e7419081c12df235840ba86431866201c61141c1836e05d4321865b0f821e1ca45836b03821964186843f0746269221fc1750c86196c3e0879d1ac25be21d1c1750c86196c32c830d038206dc3e0878729160dac26b8ad5177d06de0e080a302ea190c32d87c70f2a06dc6708b3b1c6a337443289cb0cb20c349d48ad5197d06de05181750c86196c3e08787036e112c4ba41b782ea0704321865b0f821e1ca45836b1fc207bc29f84fd0f3a196418681b7152e0e8c0fb8c032aba3014b388ad5180d0e8e321865b0f821e1ca45836b0a7e2c1c1d193a7072f10fc7b543878642299a0e0c1cb01460e1c0e081750c86196c3e0879d072e05d41908bb3135e1f844d38d612d4a10cc4cf4397864225ca0e0c397070e196405181750c860c341908bb308921704b528c590cb61f043ce8d61038220fe2198c228b8305d4321865b0f821e7491c905f100e358460f44498642190c32d87c90f0214046df8af7107e2c3c81b4397870e028c0ba86430cb61f243c087c10f3a05d41908bb3072e2c5c5898d610fbe2c221c3c0a302ea190c32d87c10f0e0e1c224844b93962744438899c889305d405185c102ea190c32d87c10f0e06dc3ce844910ca35842254865999632c2224c17501460e1c321865b0f821e1c432844910e226822e0c6430cb61f043c383870cb20c342e0483f87121fb22e0c50122b6136457b9037027e3e0465f8871180d0e1e321865b0f821e1c0db87c70d121e743df8975168220fc59d8b070a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e3458b7312f21a2c4b4959f185d25a63458c650d160ca45748a77057e05d452d85d1159a110c45c88af15c51a2e345896906522c145f98c610652295c5fc83d3174a56a45fe4969951a299453f8a3314962a141e98ba52b522a2a345c68b065225e44b481750c8625fa4b4c68b0652291c34586430652293c56595cb12d1293e34581750c86197419487c70f2a38d4573868b064e0ca42a790df14c525fe32e87c70f2a2accb078ba515611a2e53d8c6102ea190c32e8b9b12fe2c2455e832b0d160dacb5a8c5e8d17318455e868b149e29cc5cf8c1d279a305a527cc6114de293c9e68c3694e71f243c08a7296131f243c08b11161229ce26287de92ff2e6c630864316862c6c55e897f2d6a29ca4bfcc6102ea19743e0879d0ed60cacb5a8c1d17520a3429d863118865a741e9816b12fd2e962e888ae96872e6c6308b1b157a29ec1b5868b0656317c45786730ba22e8c26e8375168617c25cdc97918c22c2c4ab8abd0ba222bc6154b73a54e2ffa52fc3291501295e1958b9a94ab255c1948327250a29524bcc38f12f212dc8d54979871e53344bc4a4f989a2af4625497982ea2dcc1c781e3149e4eecb5a865912f20c2c11590e2949f292cb168b9a92f30a44321865b0f8e1a2452b8979064e297c3028433149d25e66308a5b157a25e2588cb9116212e7618594ce97230ca451d4b7d8616237a5b9c38f09c646aa5adc5d10c7219d479981bd038a0d1c146902928e129be5ad8a6e94d725542648957a7ce29aa4aac95706520c9c4aa4957930e0cac4ab4a5796b6295c1938a6e96b70cac1948ba4968b0cac1948c612f1a2ea25a1c42f0a712d063288cf8939713144e54b3ba86e3fda59cc5f510ba183a2e1ca430b86321c6a796c916b52cd633087c10ea21e742348a430b863562599cabd176d2c5e2648a26901f50dcadb4807901e13243098806904f237c413429985322d0a587c095004a02445874b13a5060f32587c00f0ffe5e12576c02f006215624cbc5b115d9263e4c78996960f4b8496e827695ef28345058a0f157a26f256cd0631d8a08bc7724299853233c414c8ad895e7471c9b049d793ae5a8a570cb5f1a9616c46ad475f8c921d7a56dcd3f086633f2558ca37156238d4540479387a61e4a56cc29b178d2aee5938433163d2aae55d8aa9088e2aaa3c9d4810f2638d255ed7d32c5638d20e0c1c109962af255dc44308822aea3afc75f2d3d2af62618abc931f5bc44c784c317a50bce1798b7d16da12e45af4ad585363a9a413d0fd1fba40dc8698ef7104e44ca569cd690986283254fccc71d812a663aa83d32a5d274606389d0952b228c7d14a9386ba53aa4adc95b0631233e12888ce950f279c4fb8561142529f618b88cf067d29e6495802902ba30fa2dbc5b7231518362fa860c94d35b5c6d24a678a7a160c9ea8562949b031c2f94a439aba559c6ac49af935e367251ad1fd1b4128a6bd7827493a30eec1e349cfa50e36224d3c9a70b3d273606983b50799271628d89c49397132450949c78bae36ba4e2c9a522b126d68ee8a2c936341b451449a7934e26bc2d192c0935f362c2848d78934f36742d18d96934b369c6c885091b01268e2848d0893435a5432e499fa24243ac11790a4933b128c17e499ba06244bc16d90cc87730ee49e7439b9fea0e6c79047e18fc22e424c4c4ed1e2925ee10a8966925b55fc8cc8038925724ac4968fe292eb08d47c649739cda08bc737496b88ee19cc2b94963a09205747f9495b835a0bda456d0cf02c2404a44dce8f2552035c7bf488f911e15ec2be9146911f43242bc90d4911b455489e83eb1f0522261a28251062d21b6436916f1d6e08d483f486da17a41ec833486590ca08d480848659f7e057480b4841a26240d416d90d0907b037413f82a30df21a4c370976a903700fc01e80028b7f3c7478785bf1db520468c591070b7e45ea3f6caf3231244942fe917e8fc712248a3459f8b3e36923f0cb4d07a62dca2cfc59f1b1d1f0ea63969e8f4f451c86a857d22c51bce73b8e888de3089c17e46db8b4614f48cf452d9aea130c50d4453a7d63db46f844519df6591a224c4150db510de30c8466886b1314297439790221bca192d20d250a042c3f14323812a024413c4309a7365bec9c982890de10b360bf969c858b10dc35441b7859a093c05fc31d119e1f0a051c1b7017e06dc05184c906460b1465a832515650b1619182c50146132c0db8309072e135c1b584f9275220344b5948f064a2b621cbd18f15a50c260db8cd9275213e426b8ce7101a0dac1844323836e028c2648c2d058a028c26581b718c20c8405184b70a02113c23b836b036e33649d4880d19ce0c26a478cde858b028c26181b7041b413466141b7841a06dc224420d836e028c264820d058a31a41928a80858b083405184cb098606dc1918435058a0e5c184443598d631b41cbc4f910190c8e10680a3099606dc0ba8c75058a0c2426b836b27525a54a0993d686130c9454342c589860c94541420d814605d40db84c309920e1c106421786d6042c935420d98d631a49db95392d2a0dac1c7941318dd06de10b80a3099208340db9606841b083410bc1b7086a085a106c1b70146130c26582c50612083427c880d014606dc261830906420c8c5d1420d841a0e3ca9c83250646295a184c2c50146132c26181b70612) (ReplayFast.packedGroup 6 0x1e649d193dd048e171c54384cb2e7d15866d085611ab127264bc85b30162365c6a684c50cc21f043a880b114361f946c4497f92f216cc64f80b12a9e07dc1948ad715d614fca1684cb12dd25e60e189790b66221c4bf8c9f09f218ec48381f706522bac577853f2436469c085864128b22b224bfc9790b661b5c1948ab90a6225ba4bcc5b3038602c4aa74807896e12fc2658a1d08a24eda1cbc787072d16ce44380b118b22c6c61185b3100e25e46288561186626cc26586610f821f243c387811dbe31944628c6129160daca9c924a92f3070c403c0b118b2308c58d85b3110e201c62889b3099619843e387c90f021f7c4bc8c64900f308c0588c6118b22c6c2d98a7b1366201c619897f09c6293a4bfc9b3163616cc32c950318020c2ca09836b09ae310482284e32f363a2a25fcad3097e132c4ff497998c217344adc2ad1391221e443895b064e0ca40f58a6292b7070c99d88879762221c19581eb14f5221e0e196548daf0ca455345c38b8616bcb8a45c395f616d45f043f396c22dfc2b08b4e872f0dcc1cb428d876e1374733424986e6159a09ecadf06523162084cc6103ee2e22058c0b1174a27ba058c95b016225fc4f78109071e59fc1464109849202c4084897f02ea19642f681470dae0c3c09e410993de17442ba897f13de256c058865904920fcc3de82c702ea0dac4bc803302ee11a418e824721be18bc29d8b350216439408484eb05d2456a124c9ef12fe02c41f986390cb243e43fe8a490c5209244438408849325fc4f787fd149243e405883f302ea18e432c86290b860c3c0a7824893df25fc0588bb29303053c716497f92b613f4058863929be55aa4bcc5d1058e0e4c4458dcb167626024b5c0db249125a668091e51a11256e0589588910f053c2e1c30f0b85203e3178b3d232102c61f98337101e174405883f30f7a4f7412784690ae9203eb3180b187e60cdc05845c38c5e41ca058c0b1071e5ad41f9895b071e5ad41639601101e170c26c81ad060218ac31485730ce61e8c23e45c3ab360c04315862912d5162e9ee9601286e221a09ed1631486175c58b40b1827a02c44448a6a827b0fcc2c5813d0b85256e16393dd286e54f444bc65512b5170e0ba80b107e6170c444c5d10c724bb2345d58d18c1170e33087c10f3a4f7452d8a5d048e59ac48f413d81620fcc2e490f912f25d4c09e86311e8a22242e1413da1f25d4c113813c81630fcc19b868b07e602c42c5c54f21be162a058c3f3016225a432c82c727ba091ca1b8ea90caa27c444b903f13dd02c6058868b871e3dac31596b514aa0fca058c3f3066e02c2059d59718bd02c61f980b10ba222bc16393dd286e3aa431490de816302cc53780b081670fcc87c91f527b902c605980b107e605d434587bd2cee4c9c966468ba1f247d434540b387e625fc9e480b314df13741f981750b163d1c52d895714ba255433093dd0f821f1c123903f0ea21e7434488cd28a655a45608b451a0902ce1f9897f07e60cdc9e48175025a29bcb5a80b3224a42ac7fa8f8904ba24ca537c3f305b205d41a68661058e4f744078b470f92091c364812d14b629744aa903f119a000c7e78fb31f7e05a406c821c94ab580443081bd02f1293e27c9601037a466ca8c9313275925fe2e8827b066e2d6c1a64887ab360bda345c12d220a42ac7c48ff504b624ca306c2c91d5517167db8fd1047639fa2e1d1cf0c190fce34583f325aa29521f9c3f3149e4e8c1f98a4f12fe32940ba86610f921e0464d87df190511a61c9838112290fce443868b08d217142e180a302ea190c2e883f32d6a29bc1488275048e2e4c81f8b8e94df19743e386890c0a3a9c52b85d7171d295e5bd843316950fce0ba865d0f821cfc1b58a5701320fcc5a7843307e22dec1e98b7087e70fcc5a74a578ba209e413d8095049e0e4c1c083491229221e23485c30146217c5cb45c58d1618e427e94df0b872c0c234ca4f0d1611a496a81ea851b14041468b3d29a111a6234897f0d1629542e886390b8632e40ba88af0c86221c3e386890f821e745218ea70c020a4456d8275157a091c67d85c51a6d11a652a85d1115e1a2c52a85d10c7232e423484c5099225fc57b45c392fe11a452a85d10d1618e465c814688d32954234828d0a9e14ec53781750c86196c3e387950f821e742e8897f14ae170c52182472bf63a9a52bc1750c86196c3e08a57057e2954234828d0a761edc2a786390ba21a2c5378cb9088629dc5588d0d157a342a558c64302ea2a1632d8a7f8f921e043ef4a779b0a2af46c1446986d629bc3458a550ba218e452b81750c8632e44bf88af296e17b4114846914863a9c857822f21ed11a6321865b0f8e1e543e0875108d24a1453b8d0b1c6a343253bc6430cb61f243c082d520d208543ef8d8294df295452b897f02ea190c32d87c1057e29bc1b5828d0a761edc6c784431ab929be0ba86430cb61f043a88d8f250a357252bc97f14aa174463088af18ca2af462f4a558d1607ac527c68b0386028a4bfc0a310be1a2c2e486392ecd25e6769905d2d5d1a2e4bf89790d165ac4ba982290146196452782ad1e8a4dd41948b9d1465293e4bf8a4b12f325e44bfc0a30d163b4cb57905d1e8a59524bcc68b12fe028c4bc868b02ea190c32d87c10ea25abc42f836b14a925fe0518969896e5ac42e48ed31e7d)) (q (ReplayFast.packedGroup 6 0xf141ec8b8d025a250c14880ed055a0f3c03a9375236a008401197550f7225b4187892b29ea3f747e98ae91f751c5629c8881171a19cc30883cf01da0acc0de871523692e3621683c4910322040638db2910314e433986112b2a14e427e8f33253e04b43628943300603b4b888359077e1ee44b68b8d29f6034c440952110be00945ee8878971b06f40d3830f093e3e9c7ee8e73047e260a362d8030d8a03b45c6806125ba0f341ac842d1f3201c44494b8d8d8a4b741e74b8b937a26dc21989c09707279c515843314252a5626f84e9153e5582452c8a518ad1ae631f86b92bd5228e4518a9496e70084be54b71811a4cca5b2c5f908752d6e1f38f8296a70814705889796a62e2a2a0c337058e225c2a04b5396a62e0cb2b8bae96ab5de42754b53970a2e0c5f14a6194c2546a3f0c1190fc10ee601883b912592d2e31c8d40968b52141de8ed095ab16d456a4b438c36204a2d6c5ad01612cfe241848920952cf685690991d72427c79d908096775de42044b37840207fc01c4b35860a193c187481b90364a824dac10d13692c7607295fc962f0f641e44b1187ca21341a993aa961301ac047841924d12bde13f822f27812ba6119855f170a464c5a64ae384662e3256fc4e115952b6e5e6963318512b6619081f7167d2b4e10281192ad5114e3de8452939f273c6ba4a6b8c7229aa2c3c5a70a7a161a568c9132c723d5a566c0dd04fe5eea489c41107ca1f1220fc6bd0e4e122420f891329c9275e98289d69597055c0ac801f018a46d24d5c9ab15962b341178ad9090e3a0a566ceb1090e3a02565d063047608d4801440782c6101c0b08f8c956742a4891822f21dd298e25e84c116a926ae5318487200e26ac7434ab1818a0aea553c26d0569270e4e19091222e08ec77f49c393863b8c11f9076950f3f2476e815d203d270e11e82411d5d1ff6060974f0ffa0aea4bdc97b12b106564e18194873714541cd8a8702be058c74382371d052a1e4328ecb046e3ba21cdc39b02be058c74b4a77aa560c62537cb27027e2d9223dd53508f5233e46781792c9929ae2e791a294c72b6483c4a55963a04fc59b46698c9e19a2527c06500d63bc246bc62b11ad1ab621786ac948b432420f90d09453009404b8941812a54744a04a218ae6211c7b5460d849e18324e5c9cb111528761c7880f0ad927fe42c827a93e318e431785511303195445389810071272e113897e8ae717442a981ff0ae5211e3179559108d270e0d28e5292ff19544bf4561859615824cbc56d0ade01845ef4987932e29124b8d4312511162e19b858b0ca64aca451c003114609747e345d98bb225c40fb898692ff0b2cbae4979805647dc0aa4965a94a0f7a4adc4d9075a251e093839123212366b8e969291af18bc31991be914b318c2d18c5c906f33c41908c628faf349c1b98d5e8cf752f423b45db83d228a22ecc1f92d99114e16384528ac3115c85a4543812a024413b40a7814e0e3491d4541866e54f2279c09521650eb68ce8bd487131c2c89482a486cf006405140a58a060294aaf4217a7b60c9c2e1411182ee0c72086c9cb2d4100660ba81110032043432c830b1c6e1f4a086c38903d6044200cc11903de044400c84b7021a0d9c0e183ad0c2619743e088b3042e5d8a1d6d1a70c8625fc64d436780320e241b3811903de25e429f8560821b20dc08c4019823207bc1c486610f821e1c7f083ad021a348400c8110886b00dcab7410d823207bc1c486610f820eb445987871fc210d4a1685670a82150c4f0804b021a046c46c88d723dd10d608c81ef0cc21f043c38fe10ac10eb608c81ef12c90e260e1811086cf196467b83ac858b081408c42c3898a325a088c0a302ea04420bfc38927423dac822836724521012088c947022213fc31d91b12701044634589f1128e1a2c4e193810ba614fc6288c3314f6540c60088a51152469c32e9413009a1f043e387c906e21d443b5895b0f0231943eb85d90bb6311c22191010f6e05fc08882c309e619ec21a850d058927c61948a910a7e190c2ad8a21234d270e4a384fb0cb24e042e98675025a21cc4e149ef86522a424e4c4ff0ba64d6a4e1c30b1be9256e2e9895a92ff469ca1686430996270a4bcd1a7285a190c9d1494782ea251c1948943106f07bca81883692cb4694630494782ea250c0f78a910c86469c29f8aea92870464ac4446786e6119a050c0a126fa529a474c9a906522592403cad1065231223a2cba3065629b204dc1f901363d7a38ac01d01a51c3e2d38e988c1b155c3064617a3ce19920a5c2cb0295041604981048bd3031c786438380ae0e0a2d9c19d20e911461478f0687e707ac52d4295859e4162039c05700e50216387808481cf039c5a9411982ea16cc058897912fe0fcc4f78019169e23a46898d2103ee14fc6e6927725d250b46848d1d0c8612dc2288c82803340b400c8b7f172e27242658984803340b428081f7003214fc7f0942d234e1e343c784b70c2e19043a2870505ae042c93593b306d641046bf96e71add006681681f724ee36846e1894712862514219921b100e289c330942d2812043408c87c70c2615042a182950d1247ac00c88bb0e2a17a24f7cd191b2e40b46da8a1b0996272653f866087e725e42d989c907e607dc4f78d131a02348426291a493df07dc2b0853f1fc250b48d387850c86) (q (ReplayFast.packedGroup 6 0x15446f8ec32706223c372c42925cd15060d380630a82071a36cc3d5218e017c4bf81431c22434c01286d9006e11248e983ad2e491b6602f807105fd050e0a1817b1ec6018c1ea90c70d563b0c01e90b70db24184a6786e525163a6a36cc14302f63d8c03183d5218e1aac761803d216e036c0308bd90d221a745b1809d2162094c94a4143a16e2f8c0a1444981ee44b20a1d0d300c60f5486386ab216e0f548638f630112018c7619717007a3a6c0a1869925ea0ef43a68a451d22149c0e481970352226c14090c482873b0c86788ad079a058c2248fbb21a2050c8ba46b1828e46bc4d846a981b624d404f44a5807a3a6c348869d01b6027c980817b25910f567b18e11094a0f5435480712d011aa62508ec300ca0fac06d80891c2201c486286b104a64db4352869d0e9a1f1421d85270bee01bc36c92cb032e069c3549013115a0a1c0ae82631f7611c433a46d984a64db434d90c5094238440dc894f0db20a1c147826321aa19d49ef8923085206247dd90d121964bbc82946d9a18a036c0448783033e066c809905301fe4dcc1638e5e8d6312841f580db00c61ac40bd931b0d4a1d3436c46b19c2201c486284a11d8601941f580db00c61b643a487470e9a1a7498d86b1056e128406d80891c221c6c86a828f0f06067c0cd90132b36414a38dc9230c0e14dc36246b19c2201c48628ec300ca022496597ed032e069c99390530d6222b40be828f1f76435423886068db310ec2fb82b687ab129476190b71ec60f541f5869f177e1eca1ead0b707aa3b0a252cf6307d6012418a801d003e014c02890611f76434c2af84a5216e438ca2f86d90d3e005c4e944a587d6012425084a50e36432438f83c106f6117c867471b87d6036c34f874b263610e40bd817d0a4e149482944a587d601241cf8351094a0de4447871b12461c9c8688ff909121204435c91b2025128620b841521aa248c868431580c646d2188c3eb1bc10bc69708f62816f0fac866406380c602da149d28b26d904e6080849b1235018e0318aa281830f048644063a19a120406090c700c603a476197f10d1e1c9c35e8ff92192129c80984a11e5a431482997f30f463eea031c0e90182431c8668ec3028643240318497219e53cc5ea40638902030486390cd1d86050c8648ff90e521a7402183510272018c3168633018e031425888591ec60fac6014143892a129c45640c18902433414980bd0176104c86483bd094e433c80983bf21a6018c318862d0c66433406a80c7018a03047088ec310b221ac7b190b7113e00f42ff814321ba03d412b9053062a42c2149c48100c6433414982f1219e125424b90c920262d941e18ec300f6472c1884b658786018c761815d1f7603ec89642f18526018c25b8bbd1d862d94456816305e248f47dd4bbd896e018c3168633177a0efc2584bbd80c618b431982f10202129cb894b6585263b0c250c48100c6031c06288591ec63dbc34786bd0942404c188cf2d0622414a250c06305e2040499b429380c6031c06090c501ca3d8c074886b216e0a04149819b033e414c80982c726e50a4e761803d216e022406a8ffd2551018e5ea80e91d860a4c86780b7219a031425090c716ca22b40b194f31f764324253806296cb2d9406080c7016e21ac85b80e9177a3b0a250cb650182031c05b886b216e03a476184a1177b2ef472844a98822432a250cb650182031c05b886b01d23b0c14990cf219a031470888ad02c63eec03180f7095212841ae8f2f17e52d9605b90cd07c62d925dcce110ce923ee1df90c8852703a40728f63219a23ec8648413016e031c0608ec310d642dc5dc829298070304063886b216e433406a87b30536378c3a5872b26ee2fe62408ff897e742dc8308be12516517a5dcc3e3016e03947b190cd16cb0f9c86583eb2f46431a4b5c41716c923ee05b80c7092a4dda05bd0cd018e0314868841501d221640768ec31ec642dc05b8293a19a03548698bd90bfe4fda05bc0b70526432406280c7219a434442c8f630a52433c1f583bd218d0a4e06280c7219a434442c8f630526432c5f980c5018e21647b180ed216e2ef406280c710b23d8c0748ec301da42dc3d9869f07ab1a4c5ec4293a19a03b485b80c5018e21647b180e91d8610541aa83e7177a23ec34f869b0e561c649cb850907a902de86690d1082a03947b180e901da3b0c85b803d1772432c1f380b712d60a4c9804bb981d23b0c01e80ed216e433420a80d517f210e49808749299e1a743d9825304ae2ee25fcd0cd018e2fce1f183eb295a431a5f8c43907c652b25f1c5ff21a52f8676194cf1d4641825efd22321a92f761df8ec297b33ff47b04bd581ca3d8a5e9c3bd219d2f360b18fba816f3b0c01e8065216e0224866841501aa0f9c4b5843904ae1d1c8589217016e414c18990c4977b094c12e8bbc978f0f8c1f38bc587b2432a5e0ce51177f517c1298bbd84ae41845dcd1df21612ede24b9012975f37dc33a4ba98d4205125cfc5ed22c52e767a08598946f06ac7294977946e2c2c08a897697373edc73f82311f852e4e376896d119a40fc4d642ff914e0bfa21bc5650eae10da5c6cb8122c52ba60c4890692e313044b847e3a2c21f8c81c49ab91060d9c4b6492bab4a303a440d0e7223a08d478b4715935621b2362c5390ce6184438a85392b2a4a7c27e86c51102) (ReplayFast.packedGroup 6 0x2403180b50f4a3b0a0e7c18520a601240bd80b7013e1a6c067c6cd27f102d67b780d72679006e0678b13003643440d5806308562854869401b80360c5480980f7039e02d218ad0cd019e433c1a78ec3063e0c521a7c0cf219e121409a90cd0a52141c0e790c700120efc25689f8862b1214004831521a50c7e00486bd24221e8c829431581be1054294868f0e8e1d84040843d0b6a134a0e7c2a9019e0dac03a83ce8257018c1f183eb09e23d8a067d0cd0036002403181cf218e017c1e183bd1d86432418a92f5025646cc86880ef2026122406794e4862b433476180df219200240bd818f1ec600f47b7868f0d221a7404f93fd07c6432c2249013083e0bfebd190d0839f073c154d2831d85073e00d812d001205ec0c7933f1ec504ce29490d1085646f203bc40525ee1b7200dc0b9003650ec09982a9071e434c866800900ee0f345f482ff07b2432c1f381ce80ef006c099807705510bfe4ee89e50b4a277a154d0cf219a002486383cf078a0f6486583e513b614a486881ab08561474a9c90c082674c8405c401ba19a116c031847308da431c26c813307c6006c0aad2571d85006e0048e1101be010cbf886910d321c343a6801b06ee0dec864834f06a6432c869809706c225ac2af90d520c24d942c78f2e826711cc86390cd08b600240aa90c906a20aa41648ec3008604ccbf842c980c6495a154c473218e0fac0e7c75d1ec505562738473218e434c0aa83e517890556004817513c9052ebf883e506a604ce45b86908173002428d972b21a102d6b9290c680ab04b409480fd08ed0026866800900aa4b84761405580aa04cc0048063016a072429b84fb219e13c45e640b5826600240d481a70552404c0e5815d069a4d7c7dd40558266015486484130012018c708814b0a4e0aa40e38197039e3b0c05a815500c604cc0a582a9038e073c05a80b906823844004819704a619d4982826f216e533c9518be08553002497081a7202604cc76188ad02ba3eec143c4e30259073e0a58527026601548648413001238440de81971d86037c0e78155a4522d1cb1e8fbb07c6007c02d815d0872431c809874b06a2055439584810749073e70880090266065c76180df06820154864841300d64c1433a906104d209bc1434197a6ea46c436e414b80124b8402a90c900c604cc0e481a7202606ac8688489034a414c04581a9218a065c8e781cb082601ac0048ec301be05747dd875d24524d7c1f182a9216e2d6414090d524d217cc3958ec682670154864841300d60024031818f030e064c7dd905302663b0c0ae81632026433c0d3814b039e0bfc16483c885ff067486884970a350b261a08ec301be384433a805b00c649842009061286a4f841348287a16e533c91690b0829700240c78fbb02663b0c0b190cf01be061c829819300aa4324209806b00c6384429a90d10cea06740a590c700b6498420093e1015e2f8485b82690d2646a4858414b8012061c829818f1f7604cc7618163219e14d4868819d0a4e057480981a7007e0154079808b2192052c14390cb09da2b42143c0090326384433a81331d86037c0c78fbb030e414c079817b00aa4324209806b07fa20bc4eb90b1299e491403890c482970d4406f841300fa4aa49808b5d0d320f943f3874d10b2432c21e84290bbe4352099d2e10011015600492e100123844761805502663eec3ae92290ba6052c02b9298829722b4aea813882870a1c18f4139a452015c0c7875d25e24bda099cec300aa431c06f815d02c6404c867849b123606b401a905321a604cc9a183611d1a434486590d509da0f947ab963912d504ce761815d2026069c0b190cf0936056409c891b21a6001c70888d70012024403183b502964d8c43190d50c1e227c2fc93d1172901560048e1100aa3eec0b18bd280ab1fe43ae400987aa431c02a82c91d8622b41de8f63001206ac86882c900aa404c1ea90c71d8622b40ae8fbb08e606a4862814300ce036c0448e1121a604cc09681910372181c03742c987aa431c03bc0630d55002602a901302860f548638f6300ee002486788ad1d86434c1df82c90d864312164d0c9090e0094250806701b602240cf82c921a2248c86a888f1e261cac21042c9a192036c04485290266179486583e7096504ce86a888f0bf21142004c3d5218e050c02a90131ec6018c70883c31d8605747dd805f00e204cc0e38e53088a05ec29a905321a203d400490cb06b6224a099c3d5218e015480983c31d8605747dd847300be0b240e181328593050c02a90131c22018c1ea90c707863b0c0ae8fbb00e243140cf80671ec6036c0e4817b030a4f7c82980f50592434420a92452162098c0f542c981b6022403183bd2192104c92290b11f4a1a8486a90cb051e493c9fe40779c2201c417b405580aa0b2403b8ec28593069c0aa801f062901de16490c900aa45d47dd8f63035a414c0be8143034e055401684a1008a056403190d3000e01dc86586e5111e166c6e0866d26d6236203bc3e700ee12942d586a8859301548ba8fbb07aa431c1de90cf02c62f7202ac0550286069c9b98153006a007c44981a702a600b41a495b310c501560a18e1100e2434c0128f6307aa431c36c854102f63eec022897f0902069c72f82c90e360d6409c82ff219e01540b18ec28e37434c012806321925fd486589011dfa)))) (q (q (ReplayFast.packedGroup 6 0x13c0bd809f0182414c07c90d100363eec07980b51ec6433c004930b02421aca027c0f7016a3d8c04f804f01f24344867801b1f76002403180ad07f2436486690c70a52117c09584cf090a02048dd90128257006c7dd876102431af47ac812081ef02d47b1809f009e03e486890cf00363eec03190c9090603dc05683e307f243348638ff92ff627b207bc0f921a2433c864801b1f76030482980f3016a3d8c004817b01ee01e4863409f81f243441e8809f2199048637b901281f35adc05a8f6307fa0fec5dc40c18182434407c817b129600d48e240f9a19a433c05a8f630182434421394af218e006c7dd800901f2404c078930b0d661c9cbbb80ffa3aa432207cc0c121a206c4213809700c603fc99b82c7261a4742060c0b51ec6061c06080b51ec60f44866809f219e14a4283801b1f764dd41fc83fb218e436422f85391559030686680b51ec605ec1e8809f26ea0fec36e85d31771027e76180df013d02d600d8fbb0306002a04fd0cf2196006c7dd8ec3007e019400490cd0a52105495089490d1e1a5434c87270e3a1d3421c83e3018202d404f40c18ee61c9c20a85292196002421284292192435424185f9084215fc28984d30bbe19742888357242e480a05ad0cf219a14a476184150012006c7dd803f25421a643a68bf0813f431c7a683d9219101169ac92a0802b097411e82830bf63c92005c009002a03e403081211d86002c85b889f29aa094c0aa400b824203041298ec3002a03e4030801b1f76027c0799053012603c4809800b01de04ac86680db008a002403180b51ede0f8c1f3869321960d6c480887b03ba434485884150dca0ae486a90c503462dc2090c01501f201848db40f9802a3a54095812101833b0c00487ba813f030404f83cd00363eec022800901f2027c18f8ec282ab095c94a90b08243094c03182b7050d027e00a83bf219a005406090cf01f2006c7dd80450012432404f83e30242048c35d87672f4643442418529099d0486866812b018203e400a835b013e0f8c09090d302aa17e45ef4155a19a432420980db00363eec0228009087a1d2c98b87488243116c867852708661ac204fd0cd2192104c06090cf01f2036c00d8fbb008a018c04f86a50e9a10e4294815481f3030486680db00363eec022800921960f9c04f869f0d6e048c00a800900363eec02290cd219e432c1f380b51d86036c04f86a50e9a104421c84b92fea23ea060c0c11d86433406d801b1f76011404c8009103603e43dd40c18786005686690c726361a7c35b872b00124cfc761801b1f76011411090cf002a1174188812101824c6c34f871f0e561a6c1f5808900d60bfc1a88ff90a3e0de433b864503e2168c16092348623006c7dd80f101e6404c8298909035a2fe48644015a6361a7c35b80db008a0c4400a812284434c6c34f86b701b6117c9858015062104ae86680db00363eec02280090256433c18a90c708be4c6c188869f002a088218ac5f7219a006c7dd8045062a432c1f384110d510c5618a8bdd00363eec0228009063f0fdc05a4315825617dc866801b1f76011486484130d520f8c1f390cb06b621ec86690c90826433c2fb800900c6434429489490d563b0a17fc413062904ae09580c10bee433400d8fbb008a104c17f90c7062b0fac35442ff878604ae866801b1f7601140048ec3267e431c7b780b50d1e0f8c1f390cb00f60ef486482ff0012107c809891b01fe04aa164c01b1f760024240849b1bb2404a143cec320c2002485b94cf2e0901ee24080970012018c1de83c321923b0c86690d31ede104c3478727074a0eac00a888f00f610a4973901280f7002403d91cb039f018ca7281558d424342095c3eb218e036c00d8fbb20a605f407980450012018c3558ec30f764a8407cc6910d6a4d1207bcf4d2d524c2a040c081077e02048668ec301be006c7dd803f0a4e002403183bd2542434c3478699004a1af43a680f701f2103c06940f9804a018c21e85f9251a435207bd0cf00363eec0d590d11eb2069c8094081a19a431c04083c101ee105429a90d081ef00248668ec32fe21a643a68527016e432c1fb87c4816f5fc495789128103431c867801b1f76117c00490d3235e05d44fa401b803602dc04090c701f2404c07b90cd02560554a848ec3039e0d3a0aac4d722e903e686682c91d86055407c9053063e432404090c70012384418a97f1082e1a3c86a86bd26ca120479641558102431c14380b70036018c708815521a206ac29990cd02564a0c76181cf062a3d8c20b8a7509e243549828fa51c9e19ec1c141558f46414c14390cf0036149c0048063090a484436391cb0ece1a54267845b02aa02dc0048f6f069f36b47b1431f80c60a1c040839f24ae0f1a040c081050e0b241e6408197ba43340408f63178e073e0048f6f0d321d34348869d01ae006c29384390822432c04b8bc1094242da040c0b7001243341df8ec301be073c3a586932f9e0204830926f113d073e05b90cd00c613c400d852701be073a143c01b016e0a1a18ac0b70036149c004812b2fe24abc3e240b7816e063c7b141cf87c60fe42548438816f4a0c05b90c702f6006c7618527219a073c86942a98d1e3dba0e7c03d01ae002405a8f6f07c60f9c34c90cb0e9a52b48b5840f21aa17e421e40b7816e035c15440b7839e404c0bd80b70092) (ReplayFast.packedGroup 6 0x416c06b82850102027c81b9163033203d461840b5a6063d82040c06b00f21cec0408001012a009487e82851dee02447c180d70126416c04b914d00d24824240809f003628a4a8e849b094e20048ad915f099616ca04fc0cb00f21cec2fa4081812e00948a680911f06092c1f3915480f30024035848103b601e42bb83b724e60b645278081012602540488097004a3e0c77b90fd229a451482d80d72f6e1064396872b2396529c81b82f52266066c1fa40818c7201e42a7800903b649cc0359737076e4ce203cc7b1001301e403596b12412020487c8553001208a45be400980f25abc1c990f91a0602c490489531b96349c6e296b11b82154c314862f029e027c1d98227096a5e8c2178008813f01e4b588d3c8103340c058920901022c0403c885f2e65020668180b124120c9c58c4079a412340c0588b99013e5ad46818639241202c403c86511086153c39d8375070202b4040950100d65d84428863305de0c72056cdf12951027e68180b1241239dc035809f0bda026204fc08100d60ad4b3b85f3108a54049ee822a8133026404f8f27047642ba04fc241047a3af204cd12b1dde08fc8424081a412340c03594b721be153c11380b1173239dc2f6884480f30254048800f0ba209e2007c02501220254a1c800f10f101ae0358393236d01ae0359209061e4b7ca6685710aa618c407491b5003e598c467406ba5be01ac74a85712d6a154c113406ba5c201ac96f8d030162482439d8079236a1aac2b88575299a19cc4068051056e438c4c18b5f16022c6408d91f5114501e66e080c701d617bc871800b169a0efc1ec83e880d74b7cb578393236a03ac9e44063805a00cc93c400b8036002a027d0eb230a16048b84045a1da15f48b9401baa4a1e9a004d3c51b21000602283e300c6431c00090cd009e432c1f38f631e660d6402d800900163b0c00d8fbb007e037c95086910d6a05ec798905301e6048c22d8b2f07390116004800b1d86006c7dd803f219a037c95086990e9a013c865841121a601148678439087614a486881ab00f1018e02290cf00363eec0058ec3007e013c865800908be052c866404580363eec0058ec3007e000402790cb011e002403183bd219a434c86380df2fe202dc1f2802506a6123434786990abe1c643a690611eae2134425896b0b6242dc86a88f123ae10b474e90d1218a14340a1400b80020efc00590cf219a000402790cb00363eec00490c700960d4c1f2845f06ee1c8438e90d302ea13542688527090204ca005c3c1000301140bd800b1ec64334000806b01be0202035c04f219601ac86493970e621a64022817b00163d8c000801b1f760024b9380818dee3b0a022c06b0002432402790cb00363eec00490cd010246ec761803f01be0112040d0cd00d6432402790cb1c22149c04080991ec6036c1f397f881334dd40cb83ff24b10206866804f2196432420c80991d8501ae03584810102000204cc04f2196006c7dd8009007e037c05b92a1218e1a643a6843907c60f9c7998f628103069c03181c702b206b4b00406b8902000402790cb00363eec004817b00d63b0c01f8081015a06b482980b90a6a4344866819d09da037cbac4081879a01ae24085b900034324031901300d60004244848721a2433c97a817b25c2002c7b140018002404c02790cb21924e5c00d8fbb01e2013c86583550832002403187290e5a1cd48e583d729ca3cb4bf990d120a643140498853062651e2035d0132192013c865801b1f760024761803f010201ac9cb40819d86000480990c90902122424390d1219e14d40d5801b1f7600fc02790cb21920d5420c8009219a037c950868f0d321c9c38c874d2f6e0f5c21d85d72cb64352000d01300024332035c72d0e62472c34c92bb2e9500061f1801b1f7603c402790cb21920d54035808f0012018c1f383e51ec6431c02d8f33286a3cc40bd90530332020406f80e11d8642dc1e1826104d6433c8589061090e00040eb93148103066400d8fbb01e2432402790cb01021afc92a86cf161205bc27690d10356216421790d505060a2485b8261216102060cc801b1f764324004974b090e433c1e18ec3007e4a8403dc0cf0d1d01e601280630bf24ad486a404fa19a03fc0048079218e026476197f10d321d3434787270d26037c032809f00f63d8c027851f016a404c48d81ad034e007c829808b0176067404040bb8826025c031926901a610a486a8b710bbe0a0c8588de3216e0f8ca1040b5813e02b40048079218e026476197f10d1e1af40e740ad80363eec07780f110d5027e03c90c70012027c34797f101323b0a04fc48100f2431c02787270d7a3fe486484950592434204cc2f100f701e4863801b1f7601ec2408099013e4324866800b01b60fac7fc841302f605f439590530e964b14292409f81320f04027409980f6026403c90c7009e002476180d7013e125486882c92396076204fcec3090201e4863804f00363eec00490c910361a3c39386bd263e02ec522974b176d01ee00d8fbb00f6414c0be800a80f7013c0d69013074e434400d8fbb01e201e4863800900c6433403d90c9084a3e6203dc41329ca12243638731263d01e6027801b1f76002403c8f6300f60ef486490cd0016036c0be905307863b0c40d868f035a404c20f8081874e4342027c09f01ee013c1df90c6809f)) (q (ReplayFast.packedGroup 6 0xd2c3ff4011936626ec4fe89fb00222802034c0692f710286001825307c6202c79a803b087639bc7388e69042a0364050443b9ca210ec432816112e912760b1886481ef26e407b8a810236299223fcecb02be3de4741443788fe2fda1fdcc3b02b60fea203c1f706e60b5c38087030f1610da16ec16102c63e2a150c40710d9056eb10815a848b0c9c4c9415b82b647fc3258d7882b7056c24e92092dbd090eb3b8ec082b712842bb921902b608ac90491ff0c564a0c0e18a090965004610a82bf0c8e14f40fb88130f0a1e3c38387910dd61c1416e82e10b0a161c12182452ba6067c14785dd05420574008415b8942127490c920902b617446bf8c911aea35ec29e881327aa38d20add1af0696056a259cd7f1922281469a8d6f0b56085426390f082b747fc31b930f26ae1f4c31492090aee48642a1819320de12ac0ad9340895710d462783ce89534b8497f827a894b031c15890be894315dc0df9711075f46bc90481bf0942008c1d784a3a36a3b02250ce8d0696183a24ed6211881126e878901b02be05847e192831d9d125ea9893fa892b0ca451c448d864e2bd223fc329150511ce1a6825f062d0fee1948ac08673047408d8960841b4b840298d52838f1d141938a528383395c10681c706725a2425b83fb071e19641938329131e07040ff82010a020eb442d8476838f395c239820b096e0fec0e3848d098611fc0e1956288ff0c9c190847e891b26cc193899888e714b4106c473097e08342618a26841b0834630832903862b0a239d2d70a7e05d42468c4106520c8456481c308e5123626186411366281c32e91a7088e185223fc1c3177511ce4ea84c3199111b65eb832b08bf2b5c5648509159d117629b97088893597c10b84ef0ebd074697080e90d56074221dc43b20323ba221dcf5d10c9101e22484070876057c7c7444991d625cc11d82351f4111167cd8e6b046a3e7221dc407203110e683e90bb0466267a212d73b0cc91086260886e883f31840ba8fe0883b47f46cc441babb2315a20ad38b01c2036473143d587aa061c7304401800e197202ac05508fd0ff6194895e87f742e405843f992ee045c08d8a30878b340c96f83c487ef18a493843f58eae5b821f3c3d3042d0f5e1e9934a87ab069442c4063803e018a1e2caaf15290ee696f88ae874f0e3c51043a5a4ba10d20c1c6c52935040608081828743155c929438383325ef21bdc4bb1a910bfe11a883c830313640c0404980920bfa1bbc54f0c721744a5b817d168224b416383b886b701043ba8af686af54c40bc435584be18421a7c54510310c960ae9046816f1d443b580b6863f0e04a424315889e256a188c30528e50bde19b816e85e340ac776815d1fa10bbe7a78b96859316c40fb856728ba0b5a013c11b004e4a92160cf791f210ae610a828984560002143d6cf0c0500167f380051f250a1618786f084af035c9fa922a84974b0c63142218f865e5210bcbd12d3d07d69d880b083af075c4b041d98b9228720ebc3291365073e27d91b0838f0e3c27c882109c6017402a41a3805e0074468419d91864c34051419ba5220c2a0cbc1970836108c8b64197a2d210748bb418385ca055a0bed6bb0add05be1638ea882ab0b6477b8f8321fa02d4000414b8b9218249e185370a661b1200dc3070035050e44791f2826718e472a412b976a2c1457a81f91651048eb228b8717ca07cc62c4121912e380a03fc5d900fd006e00d800081ff0edc32883cb09b25e2207ccc830866329207bc117022a2fd207ac0d1018e032ca7e884f0575036e807823b2055033e63081752825030610a80008177483c46240b99f6a3f041188e7c816f110c192409f98a6229204bd3530955024e6528ca10bae328a041c1a9218101e603c8083040a0c3c8464083ac8a2e9a040cb0d03ea2e8a03fc991135207cc4be4079842e304a038c98715b9006e00d8dc080d71a1c0418f9880b334ac4fd84c71ac9005e03c873b001201ac904863905b225fc000808100b2005c003925d1b8215f404b809f1632024c7b48e5b1ef648bc038924700721a3c01d805d00fe3d2c001811b16bd027e00b80790002482439d80071b8215f42bd808100d61954004863904723bc477c83b300e2272c2f98d3326460f3a04bc07912fe0024040801724ba2cdc8ef409380f201ac39d8017000e48240008dc10afa15ec16c855b01263bc476a8ef9076648bc3738779263217ca049c01700f20004904873b000e37042bd82d90ab616ec05a85f70bda43fa038c65503be26748e3401780b201e400082d900d63bdc03880171f0602d487e405980d601e4004808112fe195431c80591b964d049128203114e471c04f82fc802f01c40358ef700f21cec004808100020b642ad81dd252e272c7c1913d007a3d8447883a10d1e1a44887914d248e1c3413f8219002e0de41f18b1680e3024c0a8807900d6227c040897f0c72025c69980711cbd025e049806b0caa002431c809703c2077c8e3809f893a128c1e64097810201e44bf873b0012025c10089f12681025e03c873b0102272c89e8093000201ac44f800904060ad4b3b805d0be63d2c7ee916310e6290c0e1845f22b6126c00d891e812701e4035889f010225fc32a977305fa0bdc9a08d330571020603c800105b201ac2408093012a021c0488097004a3e0c77b90fd229a) (q (ReplayFast.packedGroup 6 0x2be97f926c815708ccbd240a7955e00dc8d79219069602acb8480b9015e029c11592250ffd02be8d780ab017247fc0b8834b243200442408f79155e02ba05cce9525be49b2057c037002248641e7856b04561c52055c0ab038a5c42055d1af06962abc01b92190456029c0118435236e1ffa053c12b0a7101de01b80110902486405389b3017202ec27d80af1ef206ac0e180ab1d2a43641e28aaf2ac2141c03b836103e629645da9429156d07ce4399496815706ac8d780a713664864008848101763de40e2834b006e02e405782a12f5a070c5578229176200840558856835702e405d81ab02fe04b20d5c1c3017503760d590c081770044240851b0c6e3b6405d40cda5f608aa05dc011235e029c4d98c51098202e401b921901762dcc3d583890696089443640bb814e02ec00891af136631442608037090248641a592df236e492ca5f8ab28177004405389b318a2130405c80370902486405d82a503e502ee0ab803321c2492c11280cc8173029c0088481243202e4405850309fe02ec06e8f7903e704b400889b318a2130424092192496258c13840dda35e174c97092df207502ee05c8eb3002102e62e995a0814f029c27d880b2432004424080a71ef200dc05780b901762abcab08507038a05fc06e81f306c24d0c011837d1f5507ce0968057292d03760fb8a5900fe2ed4a148ada8177070c05340b9878a029a057c3c50409029e05c80af014e0812057d2fb017202ec06e80af0022120414081f30536172cb0282b12e222f9c216802309450a6e90c91af04560d14008868d09024c9c0ac829b1f66423c833900b05b603da0f9c0b901760374057939d002207cc14dc27712a90a062e793c683e700dc14081f312663f3c11e8ff485033ecc83f893305361bb2080d537020218d2138c4810a363c7c73d8e932e5604fc07b40b9901602e496f91af23fe18a493883cf07fe0e341a58f348173174c00880b925c209ec07586ab090247fc3258d6725c2101205cc5d30176037405780110902146c9e38037002248648ff864b0172220c13885a7119902e632580370022120490c828103ee08ac4e780b8850300442408fb51f665cac13bc4bd09823512138c481110603dc4d681f70c920afc29f8fe106521e145558684825710ac3dc40dd815e04b405dc6371db102bea9a870a806f2c6c64f8985002202bc01b81c314c500de280803708f211ac9354037a35e049c1a381852d020eb401b8892815f02bc30b8b1b16c204ac8d79219002202bc97d8271130a110405d953b057e1d3c1158b2b01ba1d6c13b848f202e15f48254277802226140959219015e4bec13880bb057e046c24684810e2e29bc5929205165909c63228649165502ee08d953b0eb21c1416b81ef064e1d5c220861f0a7643e45cb8269027e02ecb848af484d3046cb0c953a825704ac5a74187aa6a52d205dc50109fa2c945908b270a1202ec3f240dd890220549f18101063102be8d7812b002248641a08347069606e40df81c3015e00442409219235e26141a08637068e0d2c7bc80dd027e2cc206ec25302f640f4813828101ba402c96f8e9302b61a0c7aa415b84e20d7a06ec28102f626149288f5525c2063c1af82691d261bbc54340af89023de40bd8985040a056c805903d204e168414092511eaa4b840c380af1d263ffc01d80dd0116351c954840f0a1e1474824415b827e1234582412b8c6e20b208ac2051f2a3ecc071c13f02550046008962116dd026e42a861908cd004697d801080af0c9c499401182b646bc90c920901c6026c0f787b52a5a54c40ab8115086e085400889b318720d1c1a581c71cea24744324011822a48648d7815b2412038c04d8437042a09dca9881572a5a1ed416e801108fe0d2c24e401185ba038c04d820502b61ed402b920924322584008811d1aa627a41c8847a85bb045490c815b2412038c04d81ef086e085413b953102ae0814a9687b52ba639bc7df8f8d0e0205843ca89fb00224e7c387427783de01d421b8215038e178a08ad20907f5026e04d9283235e48640ad809b16e6028611480d8813748648d7815b2412015c05080e301363de41a3811504ee2fdc61c82150b4e4864115849a84ef48648d7815b2412015c05080e31ef2026c1a381150bc207dc2d38329150608540e382dd215504565608c3b191a35c408a81f71f163ea416d822b1f41071e2d386e8813726cc4b089fd13b227ec00885a71e8a026c4c640e3a3fe18a40e3920921be038a0ebc14b0a09071e904815b03ae46bc90c952d02b6185c096920906963de496f839a81430284053c3f723fd02868d792092432071ca988157040a174c129815b0f6a0a9421a805704560f8c1a592df04ee0774104838d014e27448e78873237a3e640018445087602844d78e7c871304b40288388838f46bc02b81c70ba640ea0e3d20901c7056c0e34057a412056c90c92e101c608ac02b40e3a3fe18a493880e321be124cafe4057a5c2056c02b87b52a6249bc58e92092432055c9ce839b002327f44fd85a70021015e970920902b6128425984bb054a015c1c444bba412056c8d79219025a0a844d989bb12c227f44fd89e9042a07dc08e8fa085430d2c15044b3a5c2486431b815702b2007c01a80c501a202ac1dd85d30fe60f1a250d2e102b6128402d972d0ffd128697083ce81b3) (ReplayFast.packedGroup 6 0x54e40958ead04f208b40aa84d90dea03041ec887b07b627ac07384ac81833ab44a180c082ab04ac48584d90556495c1e7412bace219cc990890b0eba09ea060c3071b820fa45a680c11901039e06387a481b300e445097e481875d3405cc1df0071029e0e1830e80e701cc31d82c70266029c32a844f1f71029e485953900ba514469484d9089e4c74971409780e604cc1638655089e18ec21a8af280e704cc1638655089e18ec053807315da18d2039c0972a720dfc22789470186049432a863b007248842278097128e54e41bf80c3024a00e4053817109b204cc09582c70caa18ec05c948313160ecc1df81e9061e5c6c46f807310ba039c5c0815480e701cc13940b982e204ac16386552dfa4c8404b9539089e251c1bf80c3024a00e40b88133058e195431d84a703d20c740c5827904e61734a88949e814f025ca9c837f089e251c06181250172029c01c40b982e21ff4279409781861364227809708ee4c4c05c40978186136409982c70caa113c31d84f908ea51440db80d90ab2008c1b280971066562a06cc4d9089e4b8c1db97ab078d030e26c932102660b1c32a844f0c765bac06c890b28a22824339839101860c8c7be815882e313649908133058e1954227863b036251440b896eb01b22824339815882e3113c32a81b102660b1ca288aed1a520c540f384d902e20c04258893706760ecc0e341718c76195499082c712ca113c0d8813328a22bb4694831503d23d9c0f3812b02a206fc3d281710766034a0b8d321023205c20d8c4d9089e4b8c0a782c70c764fac79b81b103da0c54acd960083db136422792e302a2053c1f0801d019604a40e3c1c30a4106c6b75890b0ce60e441918038830f19540a7856106260c020b8c5ed1b8239dc0a18dbd108a1f841874133871e54e400b82c728a2154c227813302561954113935102dd02e605c812882b3156457980210bb504ae26d865523fd045609496eb0ce6082419140d986fe242a066d67f0071030e06684dd0186072a066c14f0186115c97180cd0c6e02ea066c14f08ae02e432a80c3095e00b400f8457006a053c97180331302033426f830e819b053c22b856103621954b5f40c38caa115c0a784af0186137405c85610362473c29040c38caa115c0a792e310c102ee0a782cb0066195414240b9829e43ec22b92e3025a18ec1c792e4815f0e4c1c088a70c720edc2a783a11259029e1db83a0814304b401287db1fb901fe6fa867480ef2eb46c04011a5f6004201bc1db246100468d7834b014202bc8da8011004604acaad4011a432028405791b5004208a40118011006e029c03b805504ee4bfc03f8481156602ec74680b881770284057970e81731fb42cf40afa432004401b80a700ee015413b807f09021cbc526822b0fda167c8c390ef046e448a03fc0b900fe028497080af1e8a0044053805500ee09dc90c8481159600dc2529257022a02ec2d39663119902ee05080b9094a486400880a700aa01dc13b92e1015e3d142408acb24ae0454b31888280ff0044053805500ee09dc90c848101422b2c03f813f209501fe050807f015f0834102407f8022029c02a807704ee0284970803724323d145da90aa80ef0284970807500aa00dc90c89b300ee129492b86ab25fe02bc7a2807f018609142d381c7215642547db8215247d01de0538077170602ea057c6ab015d02ee90c80110902028456580a7006e02ec8bf9047090a121c8c1917102561cbcb2040bb944616ac51540a1a43246bc03b80550142033401b84ab01b1028690c80cd0022120403b80a10176090c0ac8055006e1ffc0b884810ffe48941e783cd1d820d8474689f7018e12e4a1a88810fda3c4492f88ca82b302ec0538055006e46bc90c8c512fce05c411581eb02b204b415040bb80aa17448ff930f243218a486f952d02b202ec4d9863d0142029c03b8037002212041e68ec1073e031c0c381ed13ee12e45c1888083db35144de8a0d141e282c22082bf23fa15142d592d2830f46bc8ff862d01420d147a4831682b30044240921902b2034476040bb80aa02ec0c8812c82e301540088481243254b4870815727f602ea050c0a1017347fc31487d50b92004424083811da62f9a050c3cf01420d641e640a1a35e01dc02a83cf0956486401b839d0042028202ac0b9030e015205cc05508d62824941805508d62824092850126260dfc02a850123fe05c432586290c5a02e401b80110902486476083cd018e472406681ed0ffe098c1d782b68173015428080b92a6a11dc2b5930e8173015405c818683573c1486b8235223102e621a807700c24bec10481db03ba074c02a85010c6e081412981ef243200442408f7902f6029c01b91ff08d618f40b88a091dbe4c1413692df11962a7c2f6810b06d612041ef80b9035620448838f2321861a8a0d5c4810b3e26bc59f924b139e0b2453382bf012502e64d38ecc80ab02e40d592e100a64b7430b8f350f6a0154235847883bf077c0ee95df23c506ae1e780a7002212048ff864b079a473c98440bb806e46bc1a5839a817302e469d847a817346bc1a580b92432033205cce950175029e0de80a70ce606ac8d780b925c20d1c1a591b704f6007cbed901c83574b7c05cc0b9155e486411591af069602ee3ff8036817346bc05384f909fa04b45578037243254b41a588730a29))))) (q (q (q (ReplayFast.packedGroup 6 0x3de411592df2506437c273866d0782020c05f800101ba473c2f9800b011e23347d38fd515c63f4a05fc349000200940dc8ebf0a36269c20788412262422c89d9143046645f2041c0e9236a4b7c1a684a904e6020c33983130d0d027e04f91110bfe455a04fc5f90bf6442a047c7e3227e3e148ab9115228d023697094e328e608ac04688df04d6227a046c85f28e6199c0348b97017218a432694e30c6e3de44c2808d037206a41a6826b21be2e1c2d1934c811b03940e4819306be063cb84826f005e17b428d89a70bf60bb2034c0550cce1934a71801128e6094c1a08f79206e019c047822b000201a4072808d25ea457c04f81a10692227c887827f2f0e455204fc06928e6538c047822b0cce19347bc834d26be09ac1308826811b01a4047808d28e6538c115863710be056c46f82ef173d01a602a947329c6023c1158001011a3bdc333864d1ef240dc033801110be094c1a08f83007a035c04f82ab069244ccb40828b033e19b405f817b0372027472e869b081e01a205fcf8325ea473c8af85f30286458c1de8423111a1f4204fcef701ae00f4000889f221e09fc15186f90d263a12047c05500220f0c89e94e30cce19347bc903700ce51cc129822b25be4a0c9708001211a3f74a0b8f83078245540ea80f1228a4db41a892b0811b0234a3994e30456199c316864d1ef20d24bf78b2b08e6237a046cef728e6538c11580010cce19341298341113e443c5958b6905fe04fc7bc90368113169c9ec4087934a43cc6e0405581860154043808d1152015432188bf00aa18fc49d8087000e198404782c70112202449884c9087e240a047c1c100a9023632e817500a9022e0e086608113219c4a281f701b1021e46a87c10f3a021c05f89290f821dac02a808b011e027c04680890032039c4874089811e02249ee960104ca0814a988435035e06946f48ae902f102363e0876b0f3a0154046811500310236045808d121e249c9ae88db23421864a27411580aa027c0f7879d0f0e4e6c20f83272c0221d4a988edf0efd027e3ce876b00aa022c047809f2736244408c939126ba23e204fc0550116023c487939111e64d7404f8942817f1f043ce873f017e217c02a8115025204ac8ef80b0825718e42e4867500aa04540948175011e02247c385c907fe5592094c05502ea023c0469102822b53b40d740bf913a21dc2e8808f0112023419488252ba2239449f83f10b8e0dac2a280be810f235404387c10252015400c892700aa006408a82530f8204a44148c610c7204ac65c882282571f0439f808f011224841f788232ba2238a094c79d011e02342e386190ed6022c04784f7122d045643e83271151021e3e0879d11aa021c9cd844b0f821e7446a808727361dac045808f10ea0454488939111f2070c01688c11241045646a87c1010e1e749cd8898810f1f0449889450ed60154043808b011e023481f893b11520c9c43e82c727ba093c9f4884712064e4448b40d99fc24f2c9cd405580aa036207fc11b1a89039e9c888f281b32354061c3211151030627488fd0305015602a8951017313a40084055924a254402a881f0172030406187ef26ae0ca43ec40c38172004404784e709c223b4a7182171161030600884e7110902e605c88a8817f521449d40b9811e022c9c8876f0e861db43a98011096e55f41b587712426110c31b80890fca04743ec94e31db21fa43f5957507de1fec40284e10faa1fd429d96e080ab004402a84e11209015644887f700aa23bc194881d013f207c9ab4055802212dc08d953b0eb21b2ca7188b5027e0592019c3f9130900be7e5902102ba3b82016c073005a0f849d483cb01fe05342f48520805b00b4b7580c10722039c09480fb00e6015409580c300320e3c1b5863b017e241c1238e77005e00646e087850426027c1948a18805f1e64b688dc4805b00b407380c107220dfc019802f017100ce339807300aa04ac061801901ce03041c7932100663ccc13d4033855a0362017c03301820e3c1c88208805b039c0608391071e00bc016811481cf3b7c02a80730256030c00c80c1071e036673b85ed06162e32061c12b10be03041c7812b00aa0e441bf84d92642113c0aa80d92dd628243398db711d205d44a188070996039c2a188a12a62030a073c0e722b503662f6812b00aa03041c7932100e618ec23a80d906162e048b18e77266a046206cc05501820e3c6db80c102b20554095839106fe13649908073089e18ec06c8181117a0324a2085428303471c08c4171a53a09ea06cc1590c5a0494060839106fe5d343d180d882b3030402a838f264205646db4155818204ac1c884d928b213e429c85190a2e0554094802d259905560e1812b80aa03041c7807302aa04ac2d4805500e60c3406084d92642116c293848101461bcc73b85ed1b8213343b087630e4e1d2cb2e914f272e451c1df916322ae3be42d180df082210f20acc7b512850556051841a825703041c7812b106a01cc1c8837f02aa0c54450824f14f9055602a8aa100e6028a095c05501820e3c1b5932100e604ac1908c5102aa028c62b415598ca028c6e08c210866092c153412b80e603041c7805506d64c840518ced1b8220dc6548ce319a2175c2d187ac80ab136403980551ea5039e12f83451629030626c906b00e605547a98073030259c433993211216) (ReplayFast.packedGroup 6 0x3c04387bd058e265c2a8854f00122cdc90480ba801300240074087801e002400780870ba20d54a30885f14fa03161678a48810f0804a5b885f0c72097c53e86330c5a18c4bd8801b06b212d4a7b831a803729f4318862d19f22c54064833e801f174400d817d2f6215bca5b8381010e003cb408893162a29244508107286e4fa4bd6400f844e489c926800e810f021c00d814b2ef2396431c8505120d021e00d97b1010e031432592fb077a1672062d7b110be3ce4a5b84691e02052c08180c5067a06741838b3b16aa2712081c85f02060cfa043c01b2f620e042e8817d0ade217c0438f39149222840bb83550639021e00d97b107025de472c85d102fa52dc42f814b029e050cad983bb067e03244508137010d050e2e8801b0ade052c42f8e59058e05540ac82af02850566838913682ab0b1c12f860f2962050a0a8c3292495053ebd883810ba205f42b78b1504be4f2200dc5d10c62006c18b83550c52006c0a786390a9e18bc39c815110be078c68181371541054642f816f0145053e318801b06325d34696414d810636846ce834f1a25006e42f801b029652ca00dc6310a9e18a431c96c30035021e2fa974d018a0cf40ce8229010d006e2a786310bea5d34314885f0ba2182c1578ed7261a0674b79801a8293018c4d04143a5f23e640e6931114ed05064f78c00826f075cc02412b8a121082094c84703fe183208ac633057a51d423e410d8ca6003c082928f058e0cdc08641058f7a17442a7831f020a003c31c8df12682041c32c9236821b57349314103861e003a045c29f1829018e04584010c7e040c03983690206018c7a1844f051a053c31d8452820b08041cc80b08207001c0818661020a1324aa2410598665724081c103000e100431f86611aaa23d43de8007080218fc3308d55096e041408c81c5037a4b7c4e641058ba60744428408b800e022a031c10300e6001c33084b7080218fc48f844f0c760f841db92e30742018c0a8810501961482082c44f0f9e4b3cb744103800e0434330405580aa4c52073c05508a1039602a8bca81bf01545ac40af80aa1a02056c055026d021602a867e808701543c1402f80aa1aba00bc0550cf9003e2a780430faa5ec4329964f001e0bd45ba400f8a9e010c2b680170faa194cbd8961f001e2a9c16391e128e6001c31c82fd04464b7c017805d020a1152017c299005e28b2021c6530cce010c1c983a1002e080c1c0800f004a0e4c45386530c72153c02183a1000e005c96f80af27d215ac24580e5071e11742754043876a003c01286530c72153c00383bd0cd6005c96f83810726229c9f480e5111601b40f282f92c4a06cc0698b370be23b4c6094017801e001c012854f0c72194c87c94732d6a210c1c08df1002e0ef41df80e51116088c5ce4017801e0094b5a83810c72153c4218df1114e437c1d09366801f153c31c8043010a0e8400b90f928e65ad442190df0702003c44588a726aa37c200bc08525be451405680170791021605683b50a9e02141de87d50be1021602180ad2b4a0f648a691550ca6153c31c85931e7a19ac042934101222d6c473408581ce15dc1df8ef7015a164c00082d922aa037c10e908d0ad60e3c8ad866b076e0ed42f8814b0cf20bcc8ef889f21fa0214a508f83248e0aa2073c66b008602b4ad283d9229a45542c983b70762153c31c86532d6a44f41e783e500a6239c45391be815b010c329951300da45541d8854f0b3256941ec80e7077a0efc05640e7a29a56942a797b1227a54041f2951d28e6347a056c54f0b3218e433583cf07262504056888b01cb040cb8f849f1459010e021837501c9010e021854f0b5a451422a8017a5be3bdc2b58017229a10a44954017802e15dcbdb872d23960b1c1c7854f0c72194c9f48a9305b203bc08181072e3e40dc82d8fdd033205740a04043802e03942ea95a5076a0ec42c9800122aa07042ad82d922b60ef41e0913d1dee0f6c02180df229a2c441a983e50cc20de43e387230e4a1a2491986990292180a072c54f0b5a56942ad865322c61664a8992df076a0ec477b9155082e07048ad83bd2f6244f4a8083db0086547439b914c81b3194c2f8859681870dcc0fb84070c3618742b2958f08cd02fe672938f197502d62728010813f5af4b6e408f82364da2046c3572c01020e623808f1b22023462380831926023c6c884b709c2139c6b18a071a7204fc1344083988e023c0418d90811f311c8f88175013e36240479593013e362405a8d0f1a72174431c8d8d0642334c65c8d87098a19843e38689017e358c42f8d8f086622ec94085d506ea362a05fc7c10ea218e42e88cb92986361a05ac09f1b12246446983a7005a362c6c38d631ada1f1c344808f1a1e0ca456781d91b1e39346c6409f9072571400c809f0f82198432e87af208213140398d38813f1e1c7f08d8c811f5744ac9408d80225712041d4e32b8901a64b680071355002e03494e328e6217c005822b0106227c5cb85ed013d020e33380690016020ca39885f05563d242f6834929c608ac000808d0c9a3de4047857b1df240e487f91351f0a08e416d80b4811f51cc333864d001601a4a718f79045600045c78ca11af2288c11c8210810751cca71822b0cce18a442f88df21be2e5c5c385a3171d002e04680690cce18a432694e3002251cc42f82530786)) (q (ReplayFast.packedGroup 6 0x3804707804103aa16740328e2704a609ec09b8f2903fa0ec434785af0abe491c5708b6d1c3e086c02d83bd017a0e7471283e309724c0203fc03700f22e5c03f80919bba17fc6ef407f806e01e45cb807f1c2617fc70a407f80e200dc03c8b9700fe01042bb87752ffd01fe70385ff1c1501e603c807f1b9e08d46ff407f847604ea03cc01f1baa38041188e0e80cb01c42bb8037003e188c31085990b3a1ffc5cb806500f217fc6ee8e131c0e2f6c3cb97fe80f318dc31c8b9700f2007c338866f1c02225c16285af2b3a100c07683bd1c49019631c806480e300dc31c86371702377c70a86370c722e04723801f1c4e08d45cb85fd0bda392a01bc01f0c7218dc337820f006e2e04a1b8ddf1c4e391c038807f1c1609d411d889715fe2bf457d85fd0d7101fe00f86390cde076c04840718c72094c102807e806f01c401b80d30c720814032c1231c1500de07780710c72164c6ef8e471c9601942fe8b97047638dc7058139006e49340648e3d1bda38ec06f8dfa81a701c46ef807101a6390206fc3eb033e037a069c0ef00e215dc00f866f1c8e0f2409c827b1c16365402080d31c8a4b6495b40ef80e2007c7134071803e19c431c866f0206388c03881db027200dc1028e1f081a3794077932c80e301c400f81031baa380411f8b9680e3007c0818dd51c4615dc2fc8e290b2638841e483cd0212007c09c8e011e5218dc31c93db082618ec347872707561204185830f09d6001c0e180708213007c70e81038aee040c08485fb0bfe39242c98e3f0792048409cc06116cd0486120801f17b618e431b866f1c0e01049c38e431b2a37ac13d825d0b86225a084c10304822e5a081cddd0bfe007c33886390cde2e5c11e8dcf03b62d9c01b820500c210346e4932d1bb603bebd683eb000e01a2076c6390c6e18ec5c08b8516ae0edc49e40d384762432038c32900e1032e00f8239046e3752064c01f0c7219bc0ed82eb2f5a0246996820480ff386c12c8e0a803f374c31b9293003e05d471b401f8c42189c00f80d101920d2c1a4877703720bec0a1401f8c6e03b431c8091112e05cc06982bb02e618dc516801f0ce218e431186210c4e18ec337834b069238dc5c093db15c20ed408d859d00fe4d7c8ba82fb0f99024631b8a2d01da19c431c863b0cde02440b982bb069638dc70193db15c254c408440918c720814065834b127101c631c863700e101a631c863717d5007e0348137003d01a6048834b003e01a404886710c72188c31b863b0cde38dc00380cb02e60aac9ed8ae1076e5acc516811b00fe04b4ade81b90dc605149418d42819718e431b8205024101a603480cb2cee4c9c04888c7020603b45284069803e188c03494c1272901a60a7840f01a2007c1db806901220aac2bb84810ce218e431186210c6e18ec3378625061628b47178dd702860eac39486cf069238ac0778df925c653c40ae86ad084e2ea403f87cd2b7a152c09c40ef828605ec9b981531bfa03bc997414f8122374c31b894f061606e40a1c6710c7218dc31d866f025a053a034c01f012200640a181190c6e04dcbd687dd061601a20a1c01f244e04de311939482134fec08d807e819718e40b982050c6e032c71b8e0302ea225a065c637061503269958ab0812304dc03740698ce218e431d866f110604b403f401f803e18e431b8b8100d2007c04840958c7218dc5a940918c6e17b473b8e4a80d318ec00f863902ea17b47258a4300d223c47058091012a0d9c03187c10f0e1e7470280c918c207dc17740c98a7a091c338866f0bae171ca458c651a4a0f441b581f9081609845f640959b62175c6da409182ea17b47258639012202546d4409182ea23c470582470c7617b47258a430ce219bc1b380630f821e1c3ce810929164ed49c9836b1a3a0f447bb840a80d3007c31d81750bda392c52182911c3601a46dd8639012202564e38daa812318ec521817506ce018c3e087c70f0e1a249da8d1d012a02441438c64812b05d42de836700c61f043c3856303de522c1b5879d195902465728329257101a631c80690bae36d4632836700c61f043c38089172d01a631c8db11b1a110c630863f02ea0d9c29e80630f7e1a1416891a6803f18e40b9801f012a024401287cb1c16386c6f6825b10fd007e0658069003e3afc591814329e1007e06580eb00d205cc8ed8021003e0acc12893dd02a501ae44b8dee80d3034406586710c7218dc31d866f0192476c93e807f00d601a471b40c982e6069c92080c90c42189c31b819a829f26ac03f40cb819604da0a1c42d24b504de0b99200819718dc31c8173040a032c0b980c9020618e410280071c1605cc31c8122820718dc31c82050616375c7018001112e08c400c91b881931ec411581730206001c064410382e618e431b80cb912e24e41a58e028193509c71b40c58aee0ae2043c2151f85013e1fe89b2808b13f4a3340318a2a057410382f0803b0c9478d400f801e013a00dc0092792006c87c8629284e199a00dd3c900124d2400485c923be446c18b400f808a15ec2bc90da801352dc42f814b0c72002400780c5296e18e40a5885f0012003c00d83771eca2ce421795b0803718e40a5885f296e002400785d10e5e006c7b2884e803700240a5863910be52dc062800f812a007401887bd003603240658522801352dc42f85d10c72) (q (ReplayFast.packedGroup 6 0x5640b58d4d2d3a02dc68c404b800e403200bc01709fa040c0dd8ad2802f05ec00381eb04a601cc0dd809b01460d0476f8083193a24bc6d88d191a9a190c26284430cbe1f043a8876b22024a143f8969d01e6012c1b6850d02da1b4436a8017065a15349d3409b83d6026c067c0072da9026e2e68079011b0624b00407383d6217c00386de809b02544a14019960601cc0268009172e05d400c8b611636131464f86612ba229fc5a74073809a00245cb81750032149c04a802d00e6295c5b582df010501ce0268009172e05d42e880192eda025401681c10cc21f1c3448b4f08664a045c7404d800e2e1a00cc555148e2dfc0e191f8800f0d9c00380630f821e1c0be8019128607bc7f0958d083d00661b380630f921e043e08787000e01340398083089e05e406780191fc2159c1b5841f11660c8408590450136023413393dc803301cc31981ef0c5605f40a88367000e020c00c8659031657841e9830f2299033e9ab804c811b0704046409b80e6013422781c106ce018c3e487810f821e1c00380831fc2159c20f836b11660c84085904503160236664979519b101ce1b3808d00c61f043c38007009a05f408c894302a6049c0928073296a0daca458213013501ce04680cf00e607dc7ad4073809a05e4039817d0232250c0a98125225a018c3e0876b003231847b58c5128ca020a0a9c0cf009a05f408c8943011a018c3e08787000e46441b5948b15b2318208cc1ef019f001c03187c10f0e159c1b5804d1fc2023420f88b322922a72046c0630f821e1c003804d02fa04640f7856706d602348c8841f021622ca046c17d0232156cb0081a50119026e630832102a6339a00cc09b032e006204dc17d2be101361b3817d009a026c06797310301033e03187c10f0e001c42a861302fd026e02680630f821d443c38007032e026c1b988550492184c16a80ce832f05f408c817d000e018c3e0878703de3f84690418b82fa04620c0c04d000e05f4655853113a905fe03187c1000e0dcc1cb80ce809b01340be8d00809b020c16380630f821e743b58787000e05e4129817f11fe356429f948b07a6513c026836f048e0c2418e844d2cdd05fe03187c10f0e001c7f08d5882fb05e4090809502fa01940bc417d90e605f41b380630f82001c45981f7172205f41b380630f82001c45981f727da0d9c03187c10ea2440404140b7898a02da0bec36702f2174c0be84fb00f105f60318c6102f2001c3e0878729160dac20f81ef0f3a14fc54b8c51012a30cc03187c10ea2020c439910082f355ac00c80630f821e1c00395c12c8a3f820b9c1a910c627fa0a6ca35029905c68b38419032d05be08b9043097a586a0aec4e10021056e0ba8c9d1a32190c54284cb1435029605485d302e209ec052953111ed056662c845b02b20574039815b29c657720aec15d29c61b7a0aec0731b2e056e6db8d751a3207043208433139e47aa0acc9c91a9904a66da8dc31aba04a496a93ae82531ef41d38617012a04a409993dd2c02091c0b580830b3e05646918e7709e9056603187c10ed629a2094c7bd058e04a49f44155a5d63322080caaf1af1007e00f810082a7007c2294151803e25920a7c01f12f100ae00f802a828b007c4164143803e53e209dc01f0b2904e600f8590826f007cbe6412f803e5f02090c01f0fa5042600f971e8207007c48340ef803e53ea076c01f2951038600f935281bf007c9b240d3803e0d72065c01f0c6903263248e38817b007c76c40a78616457a04ac9c902fe4e62048c11b00ff1d949b44079803e19d2038c15108bd01ae22083f52a7501a60ee90e1119d019600f81ce80b7172468195a507160e141ca8a1080a7174401fcb45002100de070852e803f00dc31c866f003e014c102937b03ba2c1a00fc065006e007c33886390c6e19bc01f83c30c224b8413d840d012a225c5d08068807f016c03583310902019401f86370c7625b42048637014d01ae0328037003e18e431b866f1c12225c970827a80b700dc941866f003e016c13d80650c7218dc0354065807e00dc074801f0ce218e431b866f09524b84355830f081a0b1202dd2e1006d01066a2954b18a100fe00f8e1d1c6e237471885ff1c6e007c70e8037172e08f496f8e02806f00dc00f88dc806f00dc00f80710aee010402d80651baa385c7078bdb1e16491c347801f0c7218ec8bc807d1c0200ec01f9531025e37ca032c05b008201c42bb8037003e18e4337807f040a54c4129932d0042074c0328bdb0122384c13f97fd0dc2491c37c868f05460d0403c4091803e2f6c3378639040a4cb40e9802104a654c45cb85770ce218ec2ff8091068202f403e803f025e2eba05ec68f0d2e491c37d97fd054609f470640918c6e19bc00f8639040a4cb40e980212a6215dc03c868f248e5ff4187800080f318ec03e803f025e2532032c05b01222e5a02dc03700ca01e402d4065803e00dc05e4041806e007c0208065017b383c0658e2680cb010401b806500f3090411a8e1480cb010401b805b9ba2032c6ef404180824a5c0ee937b00c2017401d8639040a094c01b801f172e016c20a809100ca384c6f5827f00fa095c34b86fb29b101962ff8e3d09321a4434e936d1bd9016e00f8e231baa379470f8293093101060388577006e007c31c86230c4218dc31d866f00f22e5c03f8e231baa) (ReplayFast.packedGroup 6 0x5be200cc00701150026223812a800f001c0e180b0800f033c041805b017a01a404a8009000e006429f83d300e201ccb00804d002e0afc031802d0096026c22183ed0e821e243a9824d2821018e079806300ee442202dc08302d602f40348009000e00641e98095014e016c016804b136a345a02dc05b01e6018c260877a80e30c8400b40098162020c96a970900fe023400480192ba201a4038808f0f26013203fc1c300125744051808d00fe01a404ac0710866016a03fc1c32ba200642e89485279a0dac03483d307da1cf43b4807f00b6012c3d4806280470eec984803500462322015c0b9038600ac04a40b59e462624752402b821a042c418862f0c5602d482284e3072251640e281bd0056029c8da849e821b070c08581bd068e41141c8837f1062466c44940919efe442c12e908680ff01fc8c68090820b139c00840f380b614240314053a9c6014a023c647240d0056023801480ab019c02a40e59cda08e47d040cf90be02c205dc2cf022102de2f586088163005c1908072808b0ca40224007800e36da053c007145901de00380768147001c6e0409b800e1f5a04bc00714c10256003896c8123001c6be408f800e2e62045c00717dd01fe0038da280e7001c67a4071800e371a034c0071a4d018e0038d8080b7001c6d3404d800e329a025c0071abd01160038af08033001c6e2401798ce001e0258017000e016c099810c800f005c02580070a020114b8481ea800f016c03187c90f021f043ce804b08b6022c02280170032001c9ee8069012e174442f81290382013494b80730136053403888c480e713fcba8406980b6012c0458017058e4f74b0083370b165734acd83010c5201a40fa405b8096022c022801702ea006432c838f012a02c40f7805b016e217c016807f0cae05243e086ff011e0ca45758ae700e62bba047c501022a5d342b9880f108e032a02dc01700960254058804502ea1964469809100b611b428d80a680b7011400b804b11a607aa025c0450096351400b805b016e17440ba808f038219843e08751024e5664230408f80b6005c05193cd016d012e05d8017008a022c051805b016e012c2e888af03de217c067970b028e35740478a2a819f17440ba93cd2b4a52140e0836b0cc21f0439f875112d210cc1f680828177005c02280a300b602dc0ba8c511866131433087c10ea217449e6948508623102025c175175619743e087511ab2012c0414091a4e6076c39d407f82ea05243e3868918a2319463080cf020a307202dc05b002e03ccae880b103de05d4022800902921f0437f80bb014600640488c6101ca574c161807e81cb011405180bb002e016c00480f32ba202c40f780190122370c02280a30176005c02d800902ea052407995d1016207bc00c809118c20464b4a82d30f82049c3db8113023e36840ba81490f821d44262846114fe238407241199b72346c5398d98812305d40a487c70f2a1f04b4a811918ca0494262809126d20b4c09388b9143d049e2218082824b366c6cf90f51931046608c8d9d157a326a08cc1490f8e1a2408284c502921f243c087df1a39041655e80f9250103ce00b805b0012028c00c868b2b5e02cc039cabd0281016e0518045003207ac02d9695123e297452d80731665016e02281eb002e172402d850500f102ee02280bb03d6255a05dc175008a05243e386890f2a35140518017003200245218c8b0176574407988bb1aae43d46a840f399f643d467e40bb8032028c6458a4302ea05243e387952a9243d4afa40a3808a022c00b81750032001c32c80630f8e1f2434486c90176028c9ee8247020a17b4a1b80f3025a2e4c6a28a431f8a4e64094804f0c06132c11a8168820b04142c440f381164f74163974d066e580405180bb008a005ca1b80f30b5a18a484140f38cb2091c5c9812d00c61f040f781dd273208040798187169503ce0ba837b038201fc62040a3808a02ec04580a3002d033eb6788ba8147018c3e0879d0ed607ac16393dd2c025d34ae881050106093c0b58177016208045a580a3029902ee045885f016f01149cc40a3a51257cc6bd408b8116011400b80091765022e0228017003202dc05d95890ba24d5c05180630f8e1a240ba80cf18c204140458286819f57440518321020a028c03187c90f021f043ce8659029a026c60d87de8177576c63240b7976601160228a6b002d011600b814b0032020c9d28045016e02ec6328c0118c222ac55e837718bd02ee00b814b0146070c00c832915de20ac5758a91157a0ddc57340b78146070c10580b70dae308a05bc1750382414432d87c10f3a1dac3a880a303860d040a580bb06522bbc55c804b016d02ee6308a7b18660b349064045802e020c0a5801900c61f043ce8045021a026c05d8c6518c254cc62f40bb8106018c3e0879d0ed60c8405b8cf31b862ad4ae391a0816f0ca405b81c319d654cc67740b795d654cc573409b80c61f043ce8d211a4a3474232966b053e091c9ee8caa808b005c05893a5040207fc0228655002e5624082822705ed011600b81330cb2070c02282c7020a02ec5a540738bae2b52025c5d1279a52140e09626802f005c003813c802f033c00b8019000e36d402581c31b2e020c0398c9d2fa61f0404d80b7012a353204dc00702b6365a039c0070386365c0418db51b62018c3e0876b2c02)))) (q (q (ReplayFast.packedGroup 6 0x2c040811b01160474181812101ee020c2218033110649fc00b8081130a110c15f853f10e21e14342815d0c922582019c0170102002c181808b024203dc15f898500a626b44bd89670b56191c968401f802e020400884b70652221c019801f0ba200dc03581210106110c0e1920d0eaa1d3c3ac87510f361a24382877d010e00fc04788c50a12024c0ae8d788127005c2e885f700160c0c2d58035012622ea047c5d10bee023c00b800b0606020464a8d992ba60f4c0f790df083a59b2047c01700160c0c01a9533192d021e00b8011096e48343ac87050e9e110c2e8800b0606021c63d8053006a3442043c017088602043f2874f0eb21d44382877d02ba005c3ad85d10bee002c1818011096e00fc043803518f2142407c852a810f35e4b4f8c7c807f005c0058303007d01ae00b85d100160c0c008806b02ba2d1400b800b060602045458d79057e0284a9d406b802e002c045812d296e17dc18185770b5608a40438a8d0bae17b47fd4037802e020401b808f00d6025c041805314821f942218a3f179e1d3a04bc0170ba2020409080830fca110c029874f0eb2025c5a4408f802e174400884b7011e070c0418443241a014c3a7875916f2025e3828034811f025c005406b806e10cc04185d101021f9422187550e9e1d643a187052ba600d40f78575174a0dac1f68b88806f005c0058303010228cc0e181210106014c5938b1f165a1f9454c8b2a803f005c01988870102002c1818011096e049cae7801f0386048404780371576005c0908081002212dcae78b8702ba1d6438295d300d610cc5a7406b83860204424806b0a7e2dea01bc017110e007c0e18121010200cc00884b7024e573c04787510efa2e1c3aa8689006e005c0ae8033024e002c1818b31002e020400884b72b9e1d6438295d30aba01ac5b74037802e057400583030022020425b808b1fe21804302979b2b7a125c14190470a964294537916503f607c43ef97a1006e0dc40568b1e811f005c3aa878b0022020425b8077011e02ac0ae8d750143005c3ac870501020b5c365874f0e0e004425b80a08157005c00583031939023e00b800b0606020415f8c9c803f005c0408011096e00cc09395cf0eaa1e2c194800b0606007c15f8a3300ee2a2200fc0170102004425b8033024e573c3ac87050d961d3c38382d702ba005c005808b025a020419480110606198c04780ab146628f4035813f0aba14ec00f8f968157005c00583030102004425b94871512028609f81670191023e00b80810652004425b8a39290e2afa019c0170102004425b89850066023c231861d0882521c0ae89fa811f005c0408985002212dc3aa878b00ee286a019c017110e00cc09080230016004418184b70ba2020c221920d0e9e1d643a887050efa023c5a28a22811f005c0058303002212dc01a89bd0fbe26da01ac0812ba6588cb144033802e002c040898506520c0c00884b7011604b44ac82bf290e23a4029822b12f6259c2d58fc2804702e400b400b802e538c039808f0116002c4668033018a03da005c01701561204047808b025a01cc04080dd130a03cc07280010142002c7ee93470afa15ec7ea8fdf1d1a10b401a83a502ae3e9c01180e31f2103cea71801681bb005c06e94e301e5037600b808f011604b406e8fd5017202ac240848907523f6a079c08f011604b4055848105810396039822a81bb005c0088073011e022c09683c11ce6538c7ee8239051102ae00b808b01ba028c5a894e30155037600b808f0102057419c80810652005c039815d1af20374047808b025a0394562801b157e169c7ee40e5802e057404780731af2022c06e812d0b563f7206ec017011e02040ae8494819f0ca404040ab80e6022c6bc80c51909023e00b800b2cc5020604780811845023e00b80ab011e006c62c408f802e318404780b918a2004425b8c65086659cc04140ab811630cc00b808f136602e46288011096e579c3a7875b015602c6b4f80828157005ca718c00811f028c6204081802e02e405e80170146022c04089b3025a023c62c801b29c649c4681853b2a5a31840558c2514da30f46bc8b0d17ee045c2d58086815726cc051808b015630ac5858c2f17ea16ac09f82151ef2406a055ca7b002e26cc05c8c51002212dc58d904302de1d545fe8bff0f2a19142d585d70162160a047c01713660204051808b2b4a538c61c8c2914e205bc5fd4081802e023c0459551273a538c4d9812d12ae29ec2ad82050146045c055808106963e9a055c16f1801023e63289b3011604b4055808f163616c444a8a7a8163045c8218759242a1b2c2448164811f005c4d980a30606023c5868a3102de2c12047c9b3014629ec00b85b106060044045812d017212dc08b808f00ea4b8456583c101ba0cacb0e80031fd23fc440b91148157022c61940a7802e004425b92850105028e0ae8016813703fc6284097802e00443319611147502565cd80ab01c9023e00b808b025a0c0c2d88e7f011e0ca44d9815d06963de49138030811f0d2c2e2408d90e6022e082801680ff1e8450740779686521a039d473002d01c6b948a1280d306140e540638d4e2c1a022d2fb002d006628d9152802f005c00c804480b7041c22c404d8a765ec2016d3291af1001e0169791000d012e78784ed1e31001e003809680330c9c00c4007800e) (ReplayFast.packedGroup 6 0x13c2d38d7480b701547e68003146d0166008801700b648247f8805500ce01642748d6e80b3005c7f8805b2412006c283801d1fda4bec0c180590b4e35e2033c003002e149c7e6920900360074a598e53039606949208f9f0242020c6ba84ed1a6a34247f58373295a3f9202dcff100a6015e001805500de3f3202ac241047a39e496f8fb080a7005c904800302a9013e00b84df0201013600b801b0093000c037404780065722020c4e1002d00fe9048016806f08dc8324035800601a2015c02b21d608fc11e8ec90067476421c402b846608c41178f1b23b24482013d611002d008eb4b80168033000c1828001802e48248d784e90106000403880188003005c0008ef327a2008a000c00100434f4400b4001802e000c07492830d824b7c8da86ab1fae40c48438021007644e40af80f122a213a41e097a722aa450411281a906a20004897899b046602ba011c003002e01d401181cb02f600cc7bf8027007a17dc00d94730456000401b910b005600d201bc003002e48040779805034e06442f340359efe442c13f8f2504a608140484027800601d401180331efe01bc885802b004d00ce00181cb0326063c7d785e6804f005c01390311ef248f47eb816309c24542013c003002e072c01e80d700ea04d40b085e722a2061482b84e1004d00ae03a96490476489c8434027800601bc8858199039605eca59806714de29545cb8297053a027434d86cd00860e0c28591bd22a5008e00b84e9002e51b48a8866900463f5cbcd903102c24a0c779402382c6057c77986c12061007e0019588803b005c00184e70849004600191f880174bf400b4009860a000e0408329006a005c019800b01020024001801f002212dc013896e8017005c00d885f0045002600b800b0606007c00480810652292c42f8a8e800700ac00b8011003a0f04005830315be4b840ae808b003e04b400488730066000c00d939d10be048c1028f8b1f623eb4b1f8048806b022c00f95870101007600e8017001600d431983032f5a0574045822b063a0d8c02d4035802e004400583030cc603b200ec02b003900ce00f80092b220202015c34b00150076045801f025a007404685148047007c3468080803f005c05c8017003e048457c800907e5007eb7c885f002e007c00e80090102022c01189f3141e00ac50b81f702ba280404f8a248057008c01586fd0e061d5c0f5801700160c0c00489c1011627cc04085d1010600fc0538443143e0dac02696288057005c040800b0606002401189c1057e200c507808b13e6007c0bd8327132a1744041803f0886287c323802b0e9e029c1b5815d2f6201fc512853b07ad00ae323801d042a110c2e88081057e1da438380352c52011c1708113023e151c2a4819f010a015436993f92511008e00b800900160c0c65280230eb21c1400f801d0012020404582bf0056351404d8407006e364a015c01700461d64382874f0eb600240458033005600de00b801d0012004400583030102046cae981ef07e65c24a6690df174a0f0c318822b012a1ffc0c68345063100ce00b801d0102008c15f801f001200dc08d8407014200ca01bc01700461d3c3ad8009011600ae0ae80b11a61008e011802a806705746b9402b802e002400583030102022c644811b28a605746474023802e007c041815d011600240118d451ad6026ca2940238012020404587e51aae0f9c698401f802e022c0048081003e33fc4f1811b0056514c011402b802e0204004800b060631fc15f89e3011633fc08d801d0142008e0ae8d06803f217c0f5401d80122e5c00e885f277500760048b9710be598a004c01f01162d84019801d24ca007c0458d01002e00cc00e802303d6174401f8083006e00ac00f808b1a8a10cc004815d1a5e1e4c6bc4037802e007c04580231a8a00440058033003a49941818c77086612dc041815d190e59cc6424033802e007c045800b0606020452f801701020afc019808b0056007400f80231a8a033c552808302ba49c4554853b089100ce00f808b12ae0f8c011808b1112007600f808b003a00cc020804e8067005c051801d003e022c0118d4500160c0c0408037008200cc1948a81057e020c224853f2a91010601180bc806f007c0458d4c803b007c0458d01002e00740ae801f011634d2019c01f01162ddc040401d803e022c6a6801f0116008c6a28433003a00ae00f808b13ed007601585b1010207dc2408033214a022c09a84971fe24b7c00e4033802e00ac2d8808103ee002c18190a52a62055c823402b803e022c5b0401f802e002c18180810116007c015811d02362614019803700a6174401f822b00ae01044ae897b12ce10cc2d590ea80af00dc0298033003e020408d808300ae021c1b5806a810f005c0058303136e174401f89df0c8e020415f8443002212dca35854513c1015e00b803700a61744041803f0102007c08d89850056004425b805700d60dac94287510efa288c3c987df141901ae2e8800b296e15d42b682010c621544ba683471229015e00b80330016020400f811b005617dc1818011096e26f45c5815d137e59cc4dd405380a6007c040811b1435014e00b8081003e046c4c281f70b6200cc00884b713ce5b040414037803e00ac0f580528067020400f811b006600da029c08b00ae020201bc02b017a2552019c017003e)) (q (ReplayFast.packedGroup 6 0x4c340b983dd140618449b78435189e00fc0088515008206ac766803b2a2a00c405a4005800e0114040805300120b1c01b807d024205ec042802b00d6040c03c807f013e17c40d28f9902ee020c036808d01aa006c1ee800b002a038401c802f000a00443ff851500c2099c18b82e9007e01040d58ecd007654540188f22808301c404d8a79134500ee76685b6805f124422c4015800e002416382d904a615dc06c859b1eda0b9c175803b062e099c00897df02e202644e1802f00820ccc0738b3d1e460054732402f851e408c01780430e261a6c19a809d1ee90106120823b0b8a036c85090ad1dd6426a01bc18f012e064c03f402b800e011404080850a9e005c004802b077a0362015c0810a9e5ec49cc4029aba2125c0484021aba2029200dc0850f3d0066004800680270c8402d40078042001a007d3a52ba2007a006c319010605ac4b8400780e6004403a80690082001c02f805d009e016402d82bf0c9204fcbcb870905c208540164007870e0c8415c8c5e800b0b8c09d4001802200740008005000e00340078001000a001c006849700563ad2007d1d9092e003c01590a4801f10e4015803680030014000800f00a220ec009812d001256f4a6282e71229004e04a8018801f0014003800f012a002c115400f801a003c00d806b010e000400d82e3044604b4ade808b0052063c0094029aeaa04e423783c8802702040098673031a020c2818609007e3a8428d804b01260f6a009c00105ce0b8c78d97dd1d6a004c78183c90abe0484081807907b2023c01485bf1a29006ea628226802f006c00b4003800602fa04fc0030329025e00183d4812b21a400b409380064af2048c0030b81023e00197d8811b000cbd3408b80064802043c01700065bca042c00329650206557801680ff000cb43407d800659fa03dc003179101d68d7801680df193c00b406b8c96005a034c4e7002d019e0018caa80c7000c54d405f8006332202ec0031975016e00189d480b3000c60a4057800633a202ac0031785013e0018c74809b000c679403d80063392019c00319dd00b60018cea804b000c66d400f801a5f7475a8ee7047a3c6a006c0170c2e0034007805d03b649d496f85d11e36122c07e80fb0f624fa4913400f8006005c00d800f1e363ad411e8ee7056a52dc5d28226801f000400197a9060a531407e80fb23990036006802b20ca429475a82370065003600b80030c2e006c00682b521c25ea401e400d802e174400d800d2412185c38b8025007a495c93e95bd0106031c1dc851d0bde0eec007802d223e460c11b90e8807b3c6c76482371dcd00968ec804c801b013c00b4007802e001403a800d000e0044012803d009a1ed4027c61702590136001801704be000459a804d092e04bc273846f079d013600b861701764fea01ec02b20ca08e48524025802e000c003807524824e3401284e91ca5009600b920925f63b02003c019002e001c00690bb224208e400280010c9e5844029817b007a0ba48129307030a009403d9054807b42ec889828b05b205ec0c7938b1ee2009401e868f0d22491c34e950b0432027483e81d3238500969c58f71007a01f2006c01700ea0014000800d026e089c23794c509ce0f3a006c005001a000403a80170c9e0b9c1718013079e0f2427084e70762163409d810908b1004e00b80030446193cb08805f01a60a54066400d802e000c188822a800f0094003835b05b20062003c017000e009411a827f00ea001400c82d92b7a04b400684e10026125c852804d21260f249bc868f248e087c2bb857b1d1a429a026c003052201542a54013802e003427095bd046a193c107829100ea006c5cb804d214a2c3c68185fb214e004c02f846f077a229c065909729322b3420c909c80270f24b5a8e8c801b005c11a8985025a193c03a8013092e4fec0068108802700048518161030a402494d82e50631001e0128235000a004c4c280170006139c0038001009e4b6c1ad404fa14605848ba90088027005c00184e70c2e01d4002800120021f2c21a81e1166a004c1e74025802e0014012800709ce185c02797dd00ae261400b86172fba09048754057a1ce05848ba901480ab1ccc5174025804a013e008824104764292012c005004a125c03a83cf009b53143d584712e11009600b8005009a00041488075009e43ac01283a500aa006c9048569172e17ec87680571116042406f86630799015e00181ff145d015602e9001040a54c41ce81dd28fe04c2026c29104820134875804f802e076cbee85690f62192c08481a31115013687597dd24ea1744a428e32800b005c7f88005009a006c00880551cf208fc0274055802e000c0028ff1009a004402a8fcd271a490400d802501d64b1c7de8233009f08147d84005800a01367f88057002100160018017009a1204000801b0b9a1844304800501a202dc02780f5085a3fbc7f384831fda198c0a74005802e17347f880250182001404180170022006c02684811fe2146c7f785091b2e169c0164005802e3fc4844804d09022abc0298121000a020c1ee81ad036a3fac7cf84ed1fdd014e00181ca800b005c55785cd0c121844008804d1fe200147de823304723ec40318e78800b1204563851b0009013e001804d0e22173407a8609085a0012026c01724123fc402980551f9a013402c8fef00b6) (q (ReplayFast.packedGroup 4 0x402380010016046c009400b8002004c00080110016131c061832100f600940328066801707dc044878d0f1e1d5c38291c0800300049d280190016173404290328017318401f808118a226cc9cc8c41003e020c090825507a6308a004c0170001001e2fb80018002016c1d18001803a001c000811b008d001e01f800700323144000800918820cbc163800c8013002c6008c41001e3142003c0070011002e00e800b04ee3092007c22101050026632801d000221cc9d2801d00020024628810b1866016400884c7053e00542198c230a0602a404f80208013008c6004001803a00149d28027001e00440048c5f18b216ac63085ed0bae3fec096810f2ba2000441f8c508013007400485270022009c2d88005274a003c62f8c3300b2131c14f86db1846012402980291fa1002600780090035009e0078c648037009c628401980460062007c03f06420074003805d009e013402f806f097a0044013802528a61d543a8878b0efa01dc01e800f00ce4afc0414015868614ba005c4c7013500260378018800f001c16c8008800b00140409398800b001c040805300120b1c0028191006a4a0c081807929760c7402482e704ce1ffc0084005800e02040298009058e00dc03e8121010a00ac00286730a02020c0c4801b29760c7417382e910c6) (ReplayFast.packedGroup 2 0x900020c84002800b01660514003800d0016020c001802d003a00fc02f805d008a12dc8f2874f0ed200948c6806707a600ca001c01d0005003600580010102015c0068143064e0152006c00b00020ca4031400b80160034004803c801b0c84000400b803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35242 : (runProg 6 (evenMask 217) (s35242,get4 s35242 0) p35242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4036 u76 76) u117 117),Z7185,(R u1 Z3 1)⟩,⟨Z909,(R Z4873 u76 76),Z909,Z909⟩,⟨Z1969,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1969,Z1969⟩,⟨(R (R Z2899 u54 54) u64 64),Z6358,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4254 u90 90),Z7519,(R Z166 u36 36)⟩,⟨(R u7 Z1137 7),Z4956,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5462,Z2189,Z2189⟩,⟨Z3325,Z6750,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4586 u63 63) u127 127),Z7672,(R u65 Z427 65)⟩,⟨Z1393,(R Z5071 u84 84),Z1393,Z1393⟩,⟨(R u126 Z2393 126),(R (R Z5716 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z6857,Z3568,Z3568⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4765 u76 76) u84 84),(R Z7845 u104 104),(R u30 Z660 30)⟩,⟨(R u100 Z1741 100),(R Z5178 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2632,(R (R Z5816 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3762,(R Z6997 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4100,(R Z7238 u28 28),(R u65 Z22 65)⟩,⟨Z943,(R Z4896 u76 76),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z5371 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6506,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z270,(R Z4306 u90 90),(R Z7555 u116 116),Z270⟩,⟨Z1201,Z4989,Z1201,Z1201⟩,⟨Z2228,(R (R Z5502 u63 63) u127 127),Z2228,Z2228⟩,⟨Z3376,(R Z6774 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z461,(R Z4659 u117 117),(R (R Z7725 u104 104) u116 116),Z461⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5092 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3637,(R Z6879 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4789 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,(R Z5198 u90 90),Z1779,Z1779⟩,⟨Z2665,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2665,Z2665⟩,⟨Z3806,Z7082,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u84 84),Z7266,(R u1 Z38 1)⟩,⟨Z989,(R (R Z4917 u84 84) u117 117),Z989,Z989⟩,⟨(R u57 Z2086 57),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z6646 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,(R Z7586 u116 116),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),Z5024,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2249,Z5620,Z2249,Z2249⟩,⟨Z3425,Z6807,Z3425,Z3425⟩⟩,⟨⟨Z514,(R Z4716 u117 117),(R (R Z7749 u28 28) u104 104),Z514⟩,⟨Z1606,(R Z5124 u84 84),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z5771,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3674,Z6897,Z3674,Z3674⟩⟩,⟨⟨(R u80 Z799 80),(R Z4810 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1853 100),Z5241,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5868 u63 63) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,Z7104,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4180 u84 84),(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6725,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4537 u117 117),Z7619,(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R Z5047 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2276 100),Z5640,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3501,(R Z6829 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z555,(R Z4742 u76 76),(R Z7767 u28 28),Z555⟩,⟨(R u65 Z1698 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5793 u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3725,Z6960,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4855 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5300,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2837,Z6030,Z2837,Z2837⟩,⟨(R Z3982 u76 76),Z7141,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7210 u104 104),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4883 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R Z5345 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6386,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4277 u90 90),(R Z7527 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z4960,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5470,Z2207,Z2207⟩,⟨Z3335,(R Z6754 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z436,(R Z4607 u117 117),(R Z7690 u28 28),Z436⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2402,(R (R Z5724 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3574,Z6866,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z682 80),(R Z4771 u76 76),(R Z7851 u116 116),(R u80 Z682 80)⟩,⟨(R u100 Z1749 100),(R (R Z5183 u84 84) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2651,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2651,Z2651⟩,⟨Z3778,(R Z7032 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4119 u63 63) u127 127),Z7245,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4901 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5376 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6530,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R (R Z4311 u63 63) u90 90) u127 127),Z7561,Z293⟩,⟨Z1208,Z5012,Z1208,Z1208⟩,⟨Z2234,Z5606,Z2234,Z2234⟩,⟨Z3384,Z6794,Z3384,Z3384⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4683,(R Z7730 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5096 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,Z5754,Z2459,Z2459⟩,⟨Z3644,Z6884,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4793 u76 76) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1789 u36 36),(R Z5203 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2671,(R Z5853 u117 117),Z2671,Z2671⟩,⟨Z3824,Z7086,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4152 u84 84),Z7287,(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R Z4921 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2097 57),(R Z5397 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R Z6686 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4447,(R Z7590 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5028 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R (R Z5624 u63 63) u127 127),Z2258,Z2258⟩,⟨Z3437,(R Z6813 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z519,Z4724,(R (R Z7754 u28 28) u104 104),Z519⟩,⟨(R u80 Z1640 80),(R Z5143 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2522 57),Z5776,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3690,Z6903,Z3690,Z3690⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4831 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5246 u63 63) u127 127),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2809 126),Z5954,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3863,Z7114,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7499 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z4941 u90 90),Z1112,Z1112⟩,⟨(R (R Z2162 u46 46) u58 58),Z5433,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6731,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4552 u63 63) u127 127),(R Z7624 u104 104),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1373,(R Z5051 u117 117),Z1373,Z1373⟩,⟨(R u100 Z2285 100),Z5644,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3509,Z6835,Z3509,Z3509⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4747 u76 76) u117 117),Z7820,(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1704 65),(R Z5160 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z5798 u117 117),Z2596,Z2596⟩,⟨Z3733,(R Z6972 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z854 65),(R Z4859 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1931,Z1931⟩,⟨(R Z2851 u63 63),Z6078,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3991 u76 76),(R Z7156 u116 116),(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4058 u90 90),Z7216,(R u1 Z14 1)⟩,⟨Z921,(R Z4887 u76 76),Z921,Z921⟩,⟨(R u7 Z1981 7),(R Z5349 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6410 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4283 u90 90) u109 109),(R Z7537 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R Z4965 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2217,(R (R Z5480 u63 63) u127 127),Z2217,Z2217⟩,⟨Z3352,(R Z6759 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z447,(R (R Z4635 u109 109) u117 117),(R Z7696 u28 28),Z447⟩,⟨(R u93 Z1485 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2422 u63 63),Z5733,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3610,Z6870,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z691 80),(R Z4778 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1753 100),(R (R Z5188 u84 84) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2657,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2657,Z2657⟩,⟨Z3784,(R Z7043 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),(R (R Z7252 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z973,(R (R Z4905 u84 84) u90 90),Z973,Z973⟩,⟨(R Z2024 u104 104),(R Z5380 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2962 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z4331,(R Z7568 u28 28),Z297⟩,⟨Z1228,Z5016,Z1228,Z1228⟩,⟨Z2239,Z5611,Z2239,Z2239⟩,⟨Z3390,Z6799,Z3390,Z3390⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4691 u63 63) u127 127),(R Z7738 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1575 u29 29) u63 63),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z1575 u29 29) u63 63),(R (R Z1575 u29 29) u63 63)⟩,⟨Z2481,Z5758,Z2481,Z2481⟩,⟨Z3651,Z6889,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4797 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1794 100),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2679,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2679,Z2679⟩,⟨Z3829,(R Z7090 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4163 u84 84),Z7309,(R u65 Z63 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4927,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6715,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4464,(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨(R u30 Z1293 30),Z5036,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2266 u36 36),(R Z5630 u109 109),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3445,Z6817,Z3445,Z3445⟩⟩,⟨⟨Z538,(R (R Z4731 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),Z538⟩,⟨(R u1 Z1663 1),(R Z5148 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5780,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z6911,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4835 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1871,(R (R Z5276 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z5978,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7126 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,Z7508,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z4946 u90 90),Z1121,Z1121⟩,⟨Z2175,Z5438,Z2175,Z2175⟩,⟨(R u126 Z3205 126),Z6737,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4566,(R Z7628 u116 116),(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5056 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z5650,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R Z6841 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4751 u76 76) u84 84),(R (R Z7825 u104 104) u116 116),(R Z625 u29 29)⟩,⟨Z1720,(R (R Z5165 u84 84) u109 109),Z1720,Z1720⟩,⟨(R Z2610 u116 116),Z5802,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3739,(R Z6987 u104 104),Z3739,Z3739⟩⟩,⟨⟨Z873,(R (R Z4864 u76 76) u117 117),Z873,Z873⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5314 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6118,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z4012 u76 76),(R (R Z7165 u104 104) u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,Z7224,(R u1 Z18 1)⟩,⟨Z938,(R Z4892 u76 76),Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z5366 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6454 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R (R Z4299 u90 90) u117 117),Z7549,Z247⟩,⟨Z1193,Z4985,Z1193,Z1193⟩,⟨Z2223,Z5491,Z2223,Z2223⟩,⟨Z3359,Z6767,Z3359,Z3359⟩⟩,⟨⟨Z454,(R (R (R Z4648 u63 63) u109 109) u127 127),Z7709,Z454⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5086 u84 84) u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2434,(R (R Z5742 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3620,(R Z6875 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1757,Z1757⟩,⟨(R Z2661 u116 116),(R Z5843 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3800,Z7054,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4131 u84 84),(R Z7256 u28 28),(R u65 Z34 65)⟩,⟨Z980,(R Z4912 u84 84),Z980,Z980⟩,⟨(R Z2052 u36 36),(R Z5384 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4350,Z7581,(R u7 Z314 7)⟩,⟨(R Z1232 u87 87),(R (R Z5020 u63 63) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2243,Z5615,Z2243,Z2243⟩,⟨Z3417,Z6803,Z3417,Z3417⟩⟩,⟨⟨Z497,Z4704,(R (R Z7743 u28 28) u104 104),Z497⟩,⟨(R u93 Z1582 93),(R Z5120 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3668,Z6893,Z3668,Z3668⟩⟩,⟨⟨(R u80 Z787 80),(R Z4803 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1805,Z5237,Z1805,Z1805⟩,⟨(R Z2689 u36 36),(R Z5863 u117 117),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3837,Z7096,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4170 u84 84),(R Z7358 u28 28),(R u65 Z67 65)⟩,⟨(R u30 Z1081 30),Z4931,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2131 u109 109),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4515,Z7612,(R u7 Z337 7)⟩,⟨Z1341,(R Z5043 u117 117),Z1341,Z1341⟩,⟨(R u100 Z2270 100),(R Z5634 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3491,Z6823,Z3491,Z3491⟩⟩,⟨⟨(R Z544 u76 76),(R Z4736 u76 76),(R Z7763 u28 28),(R Z544 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5152 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,Z6948,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z823 1),(R Z4850 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u109 109),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2828,Z5994,Z2828,Z2828⟩,⟨(R Z3975 u76 76),(R Z7133 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨Z162,Z4248,Z7515,Z162⟩,⟨(R Z1127 u94 94),(R Z4950 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z5455,Z2185,Z2185⟩,⟨Z3318,(R Z6743 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u117 117),Z7639,(R u65 Z418 65)⟩,⟨Z1389,(R Z5066 u84 84),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z5711,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z6847 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4759 u76 76) u84 84),(R Z7834 u104 104),(R Z647 u109 109)⟩,⟨(R Z1735 u36 36),(R Z5173 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2619,(R (R Z5810 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3756,(R Z6993 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z882,(R Z4869 u76 76),Z882,Z882⟩,⟨Z1957,(R (R Z5319 u90 90) u109 109),Z1957,Z1957⟩,⟨Z2884,(R Z6194 u28 28),Z2884,Z2884⟩,⟨(R Z4022 u76 76),Z7171,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4037 u76 76),Z7202,(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4874 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),(R Z5341 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6362 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4274 u90 90),(R Z7520 u116 116),(R u100 Z180 100)⟩,⟨(R u7 Z1139 7),Z4957,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R (R Z5463 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3326,Z6751,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4587 u63 63) u127 127),(R Z7676 u116 116),(R u65 Z428 65)⟩,⟨Z1427,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R Z5717 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,(R Z6858 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4766 u76 76) u84 84),(R (R Z7846 u104 104) u116 116),(R u30 Z669 30)⟩,⟨Z1743,(R Z5180 u84 84),Z1743,Z1743⟩,⟨Z2634,(R Z5818 u109 109),Z2634,Z2634⟩,⟨Z3763,(R (R Z6999 u28 28) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4107 u117 117),Z7239,(R u65 Z23 65)⟩,⟨Z958,(R (R (R Z4897 u63 63) u76 76) u127 127),Z958,Z958⟩,⟨(R u7 Z1997 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6514 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R Z4308 u90 90),(R Z7557 u104 104),Z287⟩,⟨Z1203,(R (R Z4990 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2230,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2230,Z2230⟩,⟨Z3378,Z6776,Z3378,Z3378⟩⟩,⟨⟨Z462,(R (R Z4670 u63 63) u127 127),Z7727,Z462⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5093 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u127 127),Z5750,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3639,(R Z6881 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4790 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1782,(R Z5199 u90 90),Z1782,Z1782⟩,⟨Z2667,Z5850,Z2667,Z2667⟩,⟨Z3808,Z7083,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4147 u84 84),(R Z7267 u104 104),(R u1 Z39 1)⟩,⟨(R Z992 u28 28),(R Z4918 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2089 57),(R (R Z5392 u90 90) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6654 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4434,Z7587,(R u71 Z319 71)⟩,⟨(R u57 Z1250 57),(R Z5025 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,(R Z5621 u117 117),Z2252,Z2252⟩,⟨Z3427,(R Z6808 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z515,(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7751 u28 28),Z515⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5125 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2516 57),Z5772,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3675,Z6898,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1859 100),Z5242,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3860,(R Z7105 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u84 84),Z7494,Z88⟩,⟨Z1106,(R (R Z4936 u63 63) u127 127),Z1106,Z1106⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5415 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3107,(R Z6726 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z361 71),(R Z4539 u117 117),(R Z7621 u116 116),(R u71 Z361 71)⟩,⟨Z1369,Z5048,Z1369,Z1369⟩,⟨(R u100 Z2279 100),Z5641,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3503,Z6830,Z3503,Z3503⟩⟩,⟨⟨Z561,(R Z4744 u76 76),(R (R Z7768 u28 28) u116 116),Z561⟩,⟨(R u65 Z1700 65),(R (R Z5157 u84 84) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3727,(R Z6961 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z849 65),(R Z4856 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5301,Z1924,Z1924⟩,⟨Z2838,Z6046,Z2838,Z2838⟩,⟨(R (R Z3986 u76 76) u90 90),Z7146,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4050 u84 84),Z7211,(R u1 Z9 1)⟩,⟨(R Z915 u90 90),(R Z4884 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,(R Z5346 u90 90),Z1975,Z1975⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6394 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4278 u90 90),(R Z7528 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z4961,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R (R Z5472 u63 63) u127 127),Z2210,Z2210⟩,⟨Z3337,Z6755,Z3337,Z3337⟩⟩,⟨⟨Z440,Z4614,(R (R Z7692 u28 28) u104 104),Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2403,(R Z5727 u109 109),Z2403,Z2403⟩,⟨Z3579,(R Z6867 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z683,(R Z4774 u76 76),(R Z7852 u116 116),Z683⟩,⟨(R u100 Z1750 100),(R Z5184 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2652,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2652,Z2652⟩,⟨Z3780,Z7039,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4120 u63 63) u127 127),(R Z7246 u116 116),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R Z5377 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6534 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7562 u116 116),Z294⟩,⟨Z1222,(R Z5013 u109 109),Z1222,Z1222⟩,⟨Z2236,(R (R Z5607 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3385,Z6795,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u76 76),Z4684,(R Z7732 u116 116),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5097 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5755,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,Z6885,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4794 u76 76) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1790 u36 36),(R (R Z5204 u90 90) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2673,Z5854,Z2673,Z2673⟩,⟨Z3825,Z7087,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4154 u84 84),(R Z7288 u116 116),(R u1 Z44 1)⟩,⟨Z1046,Z4922,Z1046,Z1046⟩,⟨(R u57 Z2099 57),(R Z5398 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z6710 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4448,(R Z7591 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R Z5032 u109 109) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z5626 u109 109),Z2261,Z2261⟩,⟨Z3439,Z6814,Z3439,Z3439⟩⟩,⟨⟨Z531,(R (R Z4727 u63 63) u127 127),(R Z7755 u28 28),Z531⟩,⟨(R u80 Z1649 80),(R (R Z5144 u84 84) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2524 57),Z5777,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3691,Z6905,Z3691,Z3691⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4832 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5267 u63 63) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2812 126),Z5958,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3864,(R Z7118 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4190 u90 90),Z7500,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z4942 u90 90),Z1114,Z1114⟩,⟨Z2164,Z5434,Z2164,Z2164⟩,⟨(R Z3121 u116 116),Z6732,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4554,(R (R Z7625 u104 104) u116 116),(R u71 Z366 71)⟩,⟨Z1375,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1375,Z1375⟩,⟨(R Z2291 u76 76),(R (R Z5646 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3515,Z6836,Z3515,Z3515⟩⟩,⟨⟨Z599,(R Z4748 u76 76),(R Z7821 u116 116),Z599⟩,⟨Z1712,(R (R Z5161 u84 84) u117 117),Z1712,Z1712⟩,⟨Z2605,Z5799,Z2605,Z2605⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z856 65),(R Z4861 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z5310,Z1937,Z1937⟩,⟨Z2857,(R Z6082 u104 104),Z2857,Z2857⟩,⟨(R Z4007 u76 76),(R Z7158 u104 104),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨Z924,(R (R (R Z4888 u63 63) u76 76) u127 127),Z924,Z924⟩,⟨(R u7 Z1984 7),(R Z5350 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R Z6430 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4290 u90 90),(R Z7541 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1183,Z4981,Z1183,Z1183⟩,⟨Z2219,(R (R (R Z5487 u63 63) u109 109) u127 127),Z2219,Z2219⟩,⟨Z3353,Z6760,Z3353,Z3353⟩⟩,⟨⟨Z450,(R Z4644 u109 109),(R Z7700 u104 104),Z450⟩,⟨(R u93 Z1487 93),(R (R Z5082 u84 84) u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2423,(R (R Z5737 u63 63) u127 127),Z2423,Z2423⟩,⟨Z3611,Z6871,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z693 80),(R Z4779 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1754 100),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2658,Z5840,Z2658,Z2658⟩,⟨Z3786,(R Z7048 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u84 84) u90 90),(R Z7253 u28 28),(R u65 Z31 65)⟩,⟨Z974,(R Z4906 u84 84),Z974,Z974⟩,⟨Z2044,(R (R (R Z5381 u63 63) u90 90) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2963 121),(R Z6554 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,Z4334,Z7571,Z298⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5017 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2240,Z5612,Z2240,Z2240⟩,⟨Z3412,Z6800,Z3412,Z3412⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4692 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1578 u63 63),(R Z5116 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u80 Z2484 80),Z5759,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3661,Z6890,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1796 100),Z5209,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2681,Z5860,Z2681,Z2681⟩,⟨Z3830,Z7091,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u84 84),(R Z7322 u28 28),(R u65 Z64 65)⟩,⟨Z1076,Z4928,Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5403 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6717,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4466 u63 63) u127 127),(R (R Z7595 u28 28) u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨(R u30 Z1294 30),(R Z5038 u117 117),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2267 u36 36),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3446,Z6818,Z3446,Z3446⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4732 u63 63) u127 127),(R (R Z7760 u28 28) u104 104),(R Z540 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5149 u84 84) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z5781,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z6912 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z811,(R Z4836 u76 76),Z811,Z811⟩,⟨Z1879,Z5278,Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z5982,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7129 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4232,(R Z7510 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4947 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z5440,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z6738 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4567,(R Z7630 u116 116),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5057 u84 84) u90 90),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5651 u63 63) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R (R Z6843 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z626,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7826 u104 104),Z626⟩,⟨Z1729,(R (R Z5170 u84 84) u109 109),Z1729,Z1729⟩,⟨Z2611,Z5804,Z2611,Z2611⟩,⟨Z3750,Z6988,Z3750,Z3750⟩⟩,⟨⟨Z875,(R Z4865 u76 76),Z875,Z875⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5316 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6126,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4014 u76 76),Z7167,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R Z7225 u116 116),(R u65 Z19 65)⟩,⟨Z940,(R (R (R Z4893 u63 63) u76 76) u127 127),Z940,Z940⟩,⟨(R u7 Z1992 7),(R Z5367 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R Z4301 u90 90),(R Z7550 u116 116),Z267⟩,⟨Z1195,Z4986,Z1195,Z1195⟩,⟨Z2224,(R (R Z5493 u63 63) u127 127),Z2224,Z2224⟩,⟨Z3372,Z6770,Z3372,Z3372⟩⟩,⟨⟨Z456,Z4651,Z7719,Z456⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5743 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3632,(R (R Z6876 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4784 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5193 u90 90),Z1758,Z1758⟩,⟨(R Z2662 u116 116),Z5844,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3801,Z7055,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,(R Z4132 u84 84),Z7258,Z35⟩,⟨Z982,(R Z4914 u84 84),Z982,Z982⟩,⟨(R Z2053 u36 36),(R Z5385 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6594 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4359,(R Z7583 u104 104),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5021 u109 109),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2245,(R (R Z5616 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3420,(R Z6804 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z499,(R (R Z4707 u63 63) u127 127),(R Z7745 u28 28),Z499⟩,⟨Z1585,(R Z5121 u84 84),Z1585,Z1585⟩,⟨Z2507,Z5768,Z2507,Z2507⟩,⟨Z3670,Z6894,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z788 80),(R Z4804 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1817,Z5238,Z1817,Z1817⟩,⟨(R Z2692 u36 36),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3840,(R Z7097 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R (R Z7360 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨Z2136,(R Z5409 u90 90),Z2136,Z2136⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6721 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4531,(R Z7613 u104 104),(R u7 Z338 7)⟩,⟨Z1358,Z5044,Z1358,Z1358⟩,⟨Z2271,(R (R Z5637 u63 63) u127 127),Z2271,Z2271⟩,⟨Z3495,(R Z6824 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z545,(R Z4738 u76 76),(R (R Z7764 u28 28) u116 116),Z545⟩,⟨(R u65 Z1692 65),(R (R Z5153 u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5786,Z2560,Z2560⟩,⟨Z3716,Z6953,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z840 65),(R Z4852 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z5292,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2829,Z5998,Z2829,Z2829⟩,⟨(R Z3976 u76 76),(R Z7134 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4249 u63 63) u127 127),Z7516,(R Z163 u36 36)⟩,⟨(R Z1128 u94 94),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z5457,Z2186,Z2186⟩,⟨Z3319,Z6744,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z4582,(R Z7641 u116 116),(R u65 Z421 65)⟩,⟨Z1390,(R Z5067 u84 84),Z1390,Z1390⟩,⟨(R u126 Z2388 126),Z5712,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z6850,Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z7840 u116 116),Z652⟩,⟨(R Z1738 u36 36),(R (R Z5174 u84 84) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2620,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2620,Z2620⟩,⟨Z3758,(R Z6994 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z884,(R Z4870 u76 76),Z884,Z884⟩,⟨Z1959,(R Z5321 u90 90),Z1959,Z1959⟩,⟨Z2885,(R Z6226 u116 116),Z2885,Z2885⟩,⟨(R Z4027 u76 76),(R Z7172 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4039 u76 76),Z7203,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R Z5342 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6370,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4275 u90 90),Z7521,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z4958 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5464,Z2196,Z2196⟩,⟨Z3327,Z6752,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R Z4591 u109 109),(R Z7683 u116 116),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2396 u109 109),Z5720,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3570,Z6860,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R (R Z7848 u104 104) u116 116),(R u80 Z679 80)⟩,⟨Z1744,(R Z5181 u84 84),Z1744,Z1744⟩,⟨Z2635,(R (R Z5819 u109 109) u117 117),Z2635,Z2635⟩,⟨Z3775,(R Z7000 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4111,(R Z7243 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4898 u76 76) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),(R Z5373 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6518,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z291,(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7559 u104 104) u116 116),Z291⟩,⟨Z1205,Z5002,Z1205,Z1205⟩,⟨Z2232,(R (R Z5507 u63 63) u127 127),Z2232,Z2232⟩,⟨Z3380,(R Z6777 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z473,(R (R Z4671 u63 63) u127 127),(R Z7728 u116 116),Z473⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5094 u84 84) u109 109),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5751 u63 63) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3641,Z6882,Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1787 u36 36),(R Z5201 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2668,(R (R Z5851 u63 63) u127 127),Z2668,Z2668⟩,⟨Z3818,Z7084,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4148 u84 84),(R Z7278 u104 104),(R u1 Z40 1)⟩,⟨(R Z994 u28 28),(R Z4919 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2091 57),(R (R Z5394 u90 90) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),(R Z6666 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4439 u109 109),(R Z7588 u28 28),(R u71 Z320 71)⟩,⟨(R u57 Z1251 57),Z5026,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2254,Z5622,Z2254,Z2254⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨Z517,(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7752 u28 28) u116 116),Z517⟩,⟨Z1637,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,(R Z6899 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u80 Z804 80),(R Z4828 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5244,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3861,Z7106,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4184 u84 84),(R Z7496 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z4937 u90 90),Z1108,Z1108⟩,⟨(R Z2160 u58 58),(R (R (R Z5416 u63 63) u90 90) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6728,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4543,Z7622,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1370,Z5049,Z1370,Z1370⟩,⟨Z2280,(R (R Z5642 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3505,Z6832,Z3505,Z3505⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4745 u76 76),(R (R Z7810 u104 104) u116 116),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1701 65),(R Z5158 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5796,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3729,Z6964,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z851 65),(R Z4857 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R (R Z5302 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2848,Z6058,Z2848,Z2848⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7147 u104 104),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u84 84),Z7212,(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4885 u76 76) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1976 u104 104),(R Z5347 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6402,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4279 u90 90),(R (R Z7529 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4962 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z5476,Z2212,Z2212⟩,⟨Z3339,Z6757,Z3339,Z3339⟩⟩,⟨⟨Z443,(R (R Z4618 u63 63) u127 127),(R Z7693 u28 28),Z443⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5079 u84 84) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2405,(R (R Z5728 u109 109) u117 117),Z2405,Z2405⟩,⟨Z3603,Z6868,Z3603,Z3603⟩⟩,⟨⟨Z685,(R Z4775 u76 76),Z685,Z685⟩,⟨(R u100 Z1751 100),(R Z5185 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2655,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2655,Z2655⟩,⟨Z3782,Z7040,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4122 u84 84),(R Z7250 u28 28),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),(R (R Z5378 u90 90) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6538 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4320,(R Z7564 u116 116),Z295⟩,⟨Z1223,Z5014,Z1223,Z1223⟩,⟨Z2237,Z5608,Z2237,Z2237⟩,⟨Z3386,(R Z6796 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4688,(R Z7734 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 (R Z1521 u29 29) 30),(R (R Z5098 u84 84) u117 117),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5756,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3647,Z6887,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5205 u90 90),Z1791,Z1791⟩,⟨Z2675,Z5855,Z2675,Z2675⟩,⟨Z3827,Z7088,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u84 84),(R Z7290 u116 116),(R u1 Z45 1)⟩,⟨(R Z1047 u29 29),Z4924,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2102 57),(R Z5400 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3047 121),Z6713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4452,(R (R Z7592 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5033 u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2263 u36 36),(R Z5627 u109 109),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨Z532,(R (R Z4728 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),Z532⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5146 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2525 57),(R (R Z5778 u63 63) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3696,Z6906,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z808 80),(R Z4833 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5271,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u126 Z2813 126),Z5966,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R Z7123 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4211,Z7501,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R Z4943 u90 90),Z1115,Z1115⟩,⟨Z2166,Z5436,Z2166,Z2166⟩,⟨(R (R Z3123 u116 116) u128 128),Z6734,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4555,(R Z7626 u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1376,Z5054,Z1376,Z1376⟩,⟨Z2310,(R Z5648 u117 117),Z2310,Z2310⟩,⟨Z3517,(R Z6837 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z620 u29 29),(R Z4749 u76 76),Z7822,(R Z620 u29 29)⟩,⟨Z1717,(R Z5163 u84 84),Z1717,Z1717⟩,⟨(R Z2607 u116 116),Z5800,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3737,Z6978,Z3737,Z3737⟩⟩,⟨⟨Z859,(R Z4862 u76 76),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5311 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6094 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4010 u76 76),(R Z7163 u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R Z7222 u104 104),(R u1 Z16 1)⟩,⟨Z926,(R Z4889 u76 76),Z926,Z926⟩,⟨(R u7 Z1986 7),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z6442 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4292 u90 90),(R Z7544 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1189,Z4982,Z1189,Z1189⟩,⟨Z2220,Z5489,Z2220,Z2220⟩,⟨Z3355,Z6761,Z3355,Z3355⟩⟩,⟨⟨Z452,(R (R (R Z4646 u63 63) u109 109) u127 127),Z7702,Z452⟩,⟨(R u93 Z1490 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2427 u63 63),(R Z5739 u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3613,(R Z6872 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z703 u94 94),(R Z4781 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,(R Z5190 u84 84),Z1755,Z1755⟩,⟨Z2659,Z5841,Z2659,Z2659⟩,⟨Z3789,Z7049,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u84 84) u90 90),(R Z7254 u28 28),(R u65 Z32 65)⟩,⟨Z976,(R Z4908 u84 84),Z976,Z976⟩,⟨Z2045,(R (R Z5382 u90 90) u109 109),Z2045,Z2045⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6558 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4339 u109 109),Z7577,(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5018,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2241,(R Z5613 u117 117),Z2241,Z2241⟩,⟨Z3413,(R Z6801 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z4696 u117 117),(R Z7740 u28 28),Z493⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5117 u84 84),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u80 Z2487 80),(R (R Z5760 u63 63) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3663,(R Z6891 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R Z4800 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1797 100),Z5216,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2684,(R (R Z5861 u63 63) u127 127),Z2684,Z2684⟩,⟨Z3833,Z7092,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4167 u84 84),(R Z7348 u104 104),(R u65 Z65 65)⟩,⟨Z1077,(R Z4929 u109 109),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z5405 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6718,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R (R Z4467 u63 63) u127 127),(R Z7596 u28 28),Z334⟩,⟨(R u30 Z1305 30),Z5039,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2268 u36 36),Z5632,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3447,(R Z6819 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z541 u76 76),(R Z4734 u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z541 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5150 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z6913,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5283,Z1893,Z1893⟩,⟨Z2825,Z5986,Z2825,Z2825⟩,⟨Z3915,(R Z7130 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z141,(R Z4239 u117 117),(R Z7512 u28 28),Z141⟩,⟨(R Z1124 u94 94),(R (R Z4948 u90 90) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,(R (R Z5442 u63 63) u127 127),Z2180,Z2180⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6739,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4568,Z7631,(R u1 Z398 1)⟩,⟨Z1384,(R Z5058 u84 84),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5652 u63 63) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,(R Z6844 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4755 u76 76) u84 84),(R Z7830 u116 116),(R u93 Z628 93)⟩,⟨Z1730,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1730,Z1730⟩,⟨(R Z2612 u116 116),(R (R Z5806 u63 63) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3753,Z6989,Z3753,Z3753⟩⟩,⟨⟨Z877,(R Z4866 u76 76),Z877,Z877⟩,⟨Z1955,(R Z5317 u90 90),Z1955,Z1955⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6130 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4015 u76 76),(R Z7168 u116 116),(R Z4015 u76 76),(R Z4015 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4091 u109 109),Z7227,(R u65 Z20 65)⟩,⟨Z941,(R (R Z4894 u76 76) u117 117),Z941,Z941⟩,⟨(R u7 Z1993 7),(R Z5368 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6494 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4303 u90 90),(R Z7552 u104 104),Z268⟩,⟨Z1197,(R Z4987 u117 117),Z1197,Z1197⟩,⟨Z2225,(R (R Z5498 u63 63) u127 127),Z2225,Z2225⟩,⟨Z3373,Z6772,Z3373,Z3373⟩⟩,⟨⟨Z459,Z4654,(R Z7723 u104 104),Z459⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5089 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2449 u109 109),(R (R Z5746 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3633,(R Z6877 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4786 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5195 u90 90),Z1763,Z1763⟩,⟨(R Z2663 u116 116),(R (R Z5846 u63 63) u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3803,Z7057,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4137 u84 84),Z7261,(R u1 Z36 1)⟩,⟨Z983,(R Z4915 u84 84),Z983,Z983⟩,⟨(R Z2055 u36 36),(R Z5387 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3018,(R Z6622 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4366 u63 63) u127 127),Z7584,(R u7 Z316 7)⟩,⟨Z1235,Z5022,Z1235,Z1235⟩,⟨Z2246,Z5618,Z2246,Z2246⟩,⟨Z3422,Z6805,Z3422,Z3422⟩⟩,⟨⟨Z500,(R (R Z4708 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),Z500⟩,⟨(R u93 Z1591 93),(R Z5122 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2509 57),Z5769,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,Z6895,Z3671,Z3671⟩⟩,⟨⟨(R u80 Z794 80),(R Z4806 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1846 100),(R Z5239 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2732,Z5866,Z2732,Z2732⟩,⟨Z3854,(R Z7102 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4178 u84 84),Z7367,(R u65 Z69 65)⟩,⟨Z1088,(R Z4933 u117 117),Z1088,Z1088⟩,⟨Z2145,(R Z5410 u90 90),Z2145,Z2145⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6723,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4532,Z7615,(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5045,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2273 100),Z5638,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3498,Z6825,Z3498,Z3498⟩⟩,⟨⟨Z548,(R Z4740 u76 76),(R Z7765 u28 28),Z548⟩,⟨(R u65 Z1694 65),(R Z5154 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2564,(R (R Z5787 u63 63) u127 127),Z2564,Z2564⟩,⟨Z3719,Z6955,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),(R Z4853 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5296,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2831,(R Z6010 u104 104),Z2831,Z2831⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7135 u28 28) u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4251 u63 63) u127 127),(R Z7517 u104 104),(R Z164 u36 36)⟩,⟨(R u7 Z1132 7),Z4953,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z5459,Z2187,Z2187⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),Z4584,(R (R Z7650 u28 28) u116 116),(R u65 Z422 65)⟩,⟨Z1391,(R Z5068 u84 84),Z1391,Z1391⟩,⟨(R u126 Z2390 126),(R Z5713 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z6853,Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R Z4762 u76 76) u84 84),(R Z7842 u116 116),Z657⟩,⟨(R u100 Z1739 100),(R Z5176 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2623,Z5814,Z2623,Z2623⟩,⟨Z3759,(R Z6995 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z887,(R Z4871 u76 76),Z887,Z887⟩,⟨Z1960,(R Z5322 u90 90),Z1960,Z1960⟩,⟨Z2888,(R Z6254 u28 28),Z2888,Z2888⟩,⟨(R Z4028 u76 76),Z7179,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4046 u63 63) u76 76) u127 127),Z7204,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1973 u104 104),(R Z5343 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2908,(R Z6382 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z194,(R Z4276 u90 90),(R (R Z7526 u28 28) u104 104),Z194⟩,⟨(R u7 Z1143 7),Z4959,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z5469 u117 117),Z2198,Z2198⟩,⟨Z3328,Z6753,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R Z7685 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z5722,Z2401,Z2401⟩,⟨Z3572,Z6863,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4768 u76 76) u90 90),(R Z7849 u116 116),(R u80 Z680 80)⟩,⟨Z1746,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1746,Z1746⟩,⟨Z2637,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2637,Z2637⟩,⟨Z3776,(R Z7025 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4116,Z7244,(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),(R Z5375 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6526 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7560 u104 104),Z292⟩,⟨Z1207,(R (R Z5011 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2233,(R (R Z5508 u63 63) u127 127),Z2233,Z2233⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨Z484,(R Z4679 u117 117),Z7729,Z484⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5095 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R (R Z5752 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3642,(R Z6883 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4792 u76 76) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1788 u36 36),(R Z5202 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2670,(R (R Z5852 u63 63) u127 127),Z2670,Z2670⟩,⟨Z3823,(R Z7085 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u84 84),(R (R Z7285 u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R (R Z6682 u104 104) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4443,(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5027,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2255,Z5623,Z2255,Z2255⟩,⟨Z3430,Z6812,Z3430,Z3430⟩⟩,⟨⟨Z518,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7753 u28 28),Z518⟩,⟨(R u80 Z1638 80),(R Z5142 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2521 57),Z5774,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3689,Z6900,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4829 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5245,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5872 u63 63) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3862,Z7107,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7497,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R Z4939 u90 90),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6729 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4548,(R Z7623 u104 104),(R u71 Z363 71)⟩,⟨Z1372,(R (R Z5050 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u100 Z2282 100),(R Z5643 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3506,(R Z6834 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z570 u28 28),(R Z4746 u76 76),(R Z7818 u104 104),(R Z570 u28 28)⟩,⟨(R u65 Z1703 65),(R Z5159 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5797,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3732,(R Z6969 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R (R Z5306 u63 63) u127 127),Z1928,Z1928⟩,⟨(R Z2850 u63 63),(R Z6062 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z3990 u76 76),(R Z7153 u104 104),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4054,(R Z7213 u116 116),(R u1 Z13 1)⟩,⟨Z917,(R Z4886 u76 76),Z917,Z917⟩,⟨Z1977,(R (R Z5348 u90 90) u117 117),Z1977,Z1977⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6406,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4280 u90 90),Z7535,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z4963,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z5478,Z2213,Z2213⟩,⟨Z3351,Z6758,Z3351,Z3351⟩⟩,⟨⟨Z444,(R Z4627 u109 109),(R (R Z7695 u28 28) u116 116),Z444⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2406,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2406,Z2406⟩,⟨Z3606,(R Z6869 u104 104),Z3606,Z3606⟩⟩,⟨⟨(R u80 Z689 80),(R Z4777 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1752 100),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2656,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2656,Z2656⟩,⟨Z3783,Z7042,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4123 u84 84),(R Z7251 u28 28),(R u65 Z29 65)⟩,⟨Z971,(R Z4904 u84 84),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5379 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6542 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4330,(R Z7566 u116 116),Z296⟩,⟨Z1224,Z5015,Z1224,Z1224⟩,⟨Z2238,Z5610,Z2238,Z2238⟩,⟨Z3388,Z6797,Z3388,Z3388⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4689 u63 63) u127 127),(R (R Z7736 u28 28) u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1553,(R Z5099 u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5757 u117 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4796 u76 76) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1792 100),(R Z5206 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2677,(R (R Z5856 u63 63) u127 127),Z2677,Z2677⟩,⟨Z3828,Z7089,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u84 84),Z7291,(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),Z4926,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2112 121),(R Z5401 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4460,(R Z7593 u28 28),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2264 u36 36),(R Z5629 u109 109),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3443,(R Z6816 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z535,(R (R Z4730 u63 63) u127 127),(R Z7758 u28 28),Z535⟩,⟨Z1659,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z5779 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z6909,Z3707,Z3707⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4834 u76 76) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5274,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z5974,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,Z7124,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4230,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z4945 u90 90),Z1118,Z1118⟩,⟨Z2171,Z5437,Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z6735,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,(R Z4559 u109 109),Z7627,Z387⟩,⟨Z1378,(R (R Z5055 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2313,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2313,Z2313⟩,⟨Z3519,Z6838,Z3519,Z3519⟩⟩,⟨⟨Z621,(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7824 u104 104),Z621⟩,⟨Z1718,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1718,Z1718⟩,⟨(R Z2608 u116 116),(R (R Z5801 u63 63) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3738,(R Z6980 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z864,(R Z4863 u76 76),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5312 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6114,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4011 u76 76),(R Z7164 u104 104),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4082,Z7223,(R u1 Z17 1)⟩,⟨Z935,(R Z4891 u76 76),Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z5364 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4294 u90 90),(R Z7547 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1191,Z4984,Z1191,Z1191⟩,⟨Z2222,(R Z5490 u117 117),Z2222,Z2222⟩,⟨Z3357,(R Z6762 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z453,(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7703 u116 116),Z453⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5085 u84 84) u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2432,Z5741,Z2432,Z2432⟩,⟨Z3618,(R Z6874 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z705,(R Z4782 u76 76),Z705,Z705⟩,⟨Z1756,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1756,Z1756⟩,⟨(R Z2660 u116 116),(R (R Z5842 u63 63) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3799,(R Z7051 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u84 84),(R (R Z7255 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z977,(R Z4911 u84 84),Z977,Z977⟩,⟨Z2050,(R Z5383 u90 90),Z2050,Z2050⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4342,(R Z7578 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5019,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2242,Z5614,Z2242,Z2242⟩,⟨Z3415,Z6802,Z3415,Z3415⟩⟩,⟨⟨Z496,Z4700,(R Z7742 u28 28),Z496⟩,⟨(R u93 Z1580 93),(R Z5118 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2493 80),(R Z5763 u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3665,Z6892,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R Z4802 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1799 100),(R (R Z5221 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2687 u36 36),(R (R Z5862 u63 63) u127 127),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3835,(R Z7093 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4168 u84 84),(R (R Z7357 u28 28) u104 104),(R u65 Z66 65)⟩,⟨Z1079,Z4930,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z5406 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z6719,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4513,Z7609,(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5041 u63 63) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2269,Z5633,Z2269,Z2269⟩,⟨Z3449,Z6822,Z3449,Z3449⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4735 u76 76) u90 90),(R (R Z7762 u28 28) u104 104),(R Z543 u76 76)⟩,⟨(R u1 Z1674 1),(R Z5151 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z5783 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z6947,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R Z4849 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R Z5284 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2826,(R Z5990 u28 28),Z2826,Z2826⟩,⟨(R Z3974 u76 76),(R (R Z7132 u28 28) u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z155,Z4243,Z7513,Z155⟩,⟨(R Z1126 u94 94),(R Z4949 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z5454,Z2183,Z2183⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),Z4570,(R Z7632 u116 116),(R u65 Z415 65)⟩,⟨Z1388,(R Z5060 u84 84),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z5710,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R (R Z6846 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4758 u76 76) u84 84),Z7831,(R u93 Z631 93)⟩,⟨(R Z1734 u36 36),(R Z5172 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2613,Z5809,Z2613,Z2613⟩,⟨Z3754,(R Z6990 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z879,(R (R (R Z4867 u63 63) u76 76) u127 127),Z879,Z879⟩,⟨Z1956,(R Z5318 u90 90),Z1956,Z1956⟩,⟨Z2878,(R Z6162 u116 116),Z2878,Z2878⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z7170 u116 116),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,Z7234,(R u65 Z21 65)⟩,⟨Z942,(R Z4895 u76 76),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z5370 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6502,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R Z4304 u90 90),Z7554,Z269⟩,⟨Z1200,Z4988,Z1200,Z1200⟩,⟨Z2226,Z5500,Z2226,Z2226⟩,⟨Z3375,Z6773,Z3375,Z3375⟩⟩,⟨⟨Z460,Z4656,(R Z7724 u104 104),Z460⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5091 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5748 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3635,Z6878,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4788 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5197 u90 90),Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R Z5847 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3805,(R Z7063 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4139 u84 84),Z7262,(R u1 Z37 1)⟩,⟨Z986,(R Z4916 u84 84),Z986,Z986⟩,⟨Z2083,(R Z5388 u90 90),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6634 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4367 u63 63) u127 127),Z7585,(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z5023,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z5619,Z2248,Z2248⟩,⟨Z3424,Z6806,Z3424,Z3424⟩⟩,⟨⟨Z503,(R Z4711 u117 117),(R Z7747 u28 28),Z503⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5123 u84 84) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2512 57),(R Z5770 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,(R Z6896 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4809 u76 76) u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1848 100),Z5240,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,(R (R Z5867 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3858,Z7103,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4179 u84 84),Z7490,(R u65 Z70 65)⟩,⟨Z1103,Z4934,Z1103,Z1103⟩,⟨Z2151,(R (R (R Z5411 u63 63) u90 90) u127 127),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6724,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4536,Z7617,(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5046 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,(R Z5639 u117 117),Z2274,Z2274⟩,⟨Z3500,Z6826,Z3500,Z3500⟩⟩,⟨⟨Z550,(R Z4741 u76 76),(R (R Z7766 u28 28) u116 116),Z550⟩,⟨(R u65 Z1695 65),(R Z5155 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R (R Z5788 u63 63) u127 127),Z2576,Z2576⟩,⟨Z3722,(R Z6957 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z845 65),(R Z4854 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5297 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2832,(R Z6022 u116 116),Z2832,Z2832⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7136 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4252 u63 63) u127 127),Z7518,(R Z165 u36 36)⟩,⟨(R u7 Z1135 7),Z4955,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z5461,Z2188,Z2188⟩,⟨Z3323,(R Z6746 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4585 u63 63) u127 127),(R Z7651 u28 28),(R u65 Z424 65)⟩,⟨Z1392,(R Z5070 u84 84),Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z5714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,(R Z6854 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4763 u76 76) u84 84),(R (R Z7844 u104 104) u116 116),(R u30 Z658 30)⟩,⟨(R u100 Z1740 100),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2630,(R (R Z5815 u63 63) u127 127),Z2630,Z2630⟩,⟨Z3760,(R (R Z6996 u28 28) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z897,(R (R Z4872 u76 76) u117 117),Z897,Z897⟩,⟨Z1968,(R Z5324 u90 90),Z1968,Z1968⟩,⟨Z2897,Z6350,Z2897,Z2897⟩,⟨(R Z4030 u76 76),Z7184,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35242 ok35242)
