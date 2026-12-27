import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 7453205263087864905748) (lf 90117)) (node (lf 3691372583) (lf 900805692213133336) (lf 972874283515314224) (lf 3691372583)) (node (lf 57730333745223) (lf 7527136373262611120182) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 101166881923120) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 9060384792) (lf 101165136740374) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1026938369496236056) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 688186) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 747685501624123400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182728842672787832836) (lf 100064887128118) (lf 8781442900588476366880) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 963880277192114248) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007677) (lf 999903577189629960) (lf 1007677) (lf 1007677))) (node (node (lf 121506572181645) (lf 117656804573268) (lf 828755801064947750) (lf 121506572181645)) (node (lf 6644359235) (lf 864785692092792876) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1035951066443415636) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 972854491231846412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3391851) (lf 792714905257377812) (lf 1335435)) (node (lf 7046750217) (lf 1080958476085461016) (lf 130854232637544) (lf 7046750217)) (node (lf 13490503876) (lf 1080963973643927606) (lf 13490503876) (lf 13490503876)) (node (lf 66528037642313) (lf 792710503452475400) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139275) (lf 1138712) (lf 972859988790345750) (lf 139275)) (node (lf 4362477585) (lf 1080990361923141656) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192721) (lf 868410) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 108856349065224) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 1138746) (lf 8191327234213792120864) (lf 118209782145171)) (node (lf 34638576050203) (lf 112160655638556) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 125357748158536) (lf 66526963769369) (lf 66526963769369)) (node (lf 1157561459784024256) (lf 999910174259494920) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10805829783) (lf 1035945571099918422) (lf 101166210678822) (lf 10805829783)) (node (lf 55531042054213) (lf 109962706092076) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 16107044948) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391803) (lf 8191120057635816423436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 972858890352525332) (lf 13221601413)) (node (lf 95669055742090) (lf 475160) (lf 972885277557784644) (lf 95669055742090)) (node (lf 42336231399437) (lf 9150620988537844842550) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 855765297221763080) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 1080949681804935196) (lf 7305676349792728727578) (lf 1695903)) (node (lf 1080969475564863632) (lf 774704904928591900) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 9150503900445091135552) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 1071947978161569800) (lf 958549) (lf 958549))) (node (node (lf 10330573015638421454868) (lf 12886040640) (lf 972870983906312228) (lf 10330573015638421454868)) (node (lf 11732412989545260630046) (lf 125354795368476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14161633435) (lf 13690896460) (lf 14161633435) (lf 14161633435)) (node (lf 3260685) (lf 666609716033650700) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293657) (lf 15033491552) (lf 972868785957175334) (lf 53330676293657)) (node (lf 1026930679425286276) (lf 9150548925446248644652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139264581) (lf 125359358771296) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227975) (lf 8191246158425383026700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 82470351699990) (lf 79791760533807327459983364)) (node (lf 96768634470540) (lf 1117002666804314136) (lf 122052770775120) (lf 96768634470540)) (node (lf 1062970472097464516) (lf 1116998268757737530) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143398363182) (lf 82468740972552) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 11543085067) (lf 747685501624156192) (lf 1543675923)) (node (lf 65424633159703) (lf 918820090991296540) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 9150593972437638709312) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164312) (lf 972874282441244680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236557) (lf 13422362631) (lf 972881979022753828) (lf 18143888236557)) (node (lf 141300197744825) (lf 9150404810258172526636) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810589) (lf 9150621000632472748108) (lf 1810589) (lf 1810589)) (node (lf 3408153) (lf 6272586616372495335436) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453062800) (lf 131950455947370) (lf 93465468338218) (lf 1008911880453062800)) (node (lf 127008023060679) (lf 11543593004) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 1080990361923174502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 7969669061156398088212) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3539297) (lf 792714901499183124) (lf 548883)) (node (lf 127005875298467) (lf 1026906483658555416) (lf 104465953521726) (lf 127005875298467)) (node (lf 57729796874309) (lf 8855301946572114755638) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 972874284790382640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 123154362794008) (lf 7969849206241004863510) (lf 95118293082253)) (node (lf 12819226795) (lf 14362001432) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1026943867054456890) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488242360368) (lf 855771894291628040) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10537312389) (lf 12214255627) (lf 855771895499833376) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 7896107269240841109532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 1117002666804412488) (lf 53332287348761) (lf 53332287348761)) (node (lf 761917) (lf 909834881834975240) (lf 761917) (lf 761917))) (node (node (lf 990878240020267148) (lf 125353654517844) (lf 828759099599880230) (lf 990878240020267148)) (node (lf 15235326147) (lf 8486367059599694495788) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1035953265466703956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 7305658327697637818380) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3309935) (lf 855765300040679444) (lf 1597603)) (node (lf 7046832137) (lf 963870381587218456) (lf 882809987549134910) (lf 7046832137)) (node (lf 12175202411205714526218) (lf 9150548930943806783542) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61030076604459) (lf 909804095508938760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 864776899690758172) (lf 999881587628425238) (lf 1187979)) (node (lf 106114751783085) (lf 868376) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 900825484228100160) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 122052099211272) (lf 811091) (lf 811091))) (node (node (lf 963870385950048390) (lf 105562445086784) (lf 765703198936973348) (lf 963870385950048390)) (node (lf 4362575931) (lf 1035913683047972892) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930391) (lf 1080973869248757832) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260675) (lf 6979977224) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 1080981565829988363) (lf 882796793409601574) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 918828889097732140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 8855464093750886432854) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7231916387398939181068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3449251) (lf 8191048005539336503318) (lf 73735)) (node (lf 26941055131685) (lf 963875879145439256) (lf 1071964470836527172) (lf 26941055131685)) (node (lf 51132727140365) (lf 12214681654) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177933) (lf 972858889278226440) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 10470121500) (lf 8781415875692177211418) (lf 1140957193)) (node (lf 1499315) (lf 819740897981153308) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 1026926274868314176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 882798990016725000) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 109960223162440) (lf 855780690384781348) (lf 1269787)) (node (lf 105565935550638) (lf 10469851164) (lf 105565935550638) (lf 105565935550638)) (node (lf 120960373571738) (lf 117661435084876) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211535) (lf 675616912335618060) (lf 3211535) (lf 3211535))) (node (node (lf 106113677910173) (lf 1080989263955099748) (lf 7010555475006696325162) (lf 106113677910173)) (node (lf 47834058006599) (lf 1008900881645305900) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076771388835266596) (lf 9150666047623862812768) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 8781559983183671934988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 1105931) (lf 7010510428015306260502) (lf 352267)) (node (lf 129754184654988) (lf 1080976068271767576) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854107422429315212) (lf 112155823800378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235982) (lf 720660604922314760) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10134659219) (lf 864791193341919286) (lf 972865486348124192) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1035913683047759900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 125357211287616) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956299961) (lf 104465953177608) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 33537319477269) (lf 112159514853452) (lf 107757508788260) (lf 33537319477269)) (node (lf 141300197695649) (lf 918828887084318764) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826911) (lf 13691076684) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7305604284502109274124) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 1138794) (lf 972878686393663536) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 864791188308705334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 131956831289446) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 6125012668180596998164) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 6494001592850987663380) (lf 1204357)) (node (lf 1035927981061849222) (lf 10469212184) (lf 999907981276201030) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 918834385179476022) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 8255242320) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479093893) (lf 126453166161944) (lf 7453367393773962166294) (lf 112710479093893)) (node (lf 16040583343) (lf 1080987063388209176) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 1117015860944044090) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541484) (lf 972865486348091400) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 30238650343447) (lf 9328820282) (lf 7969876233336327274528) (lf 30238650343447)) (node (lf 12953526455) (lf 9150485866255372320796) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 9150548940839411433544) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 107759119400968) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 131950455947348) (lf 8191147093527231856678) (lf 4228128799)) (node (lf 14161633475) (lf 105564659515436) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 15301640276) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391789) (lf 747674510937079820) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 891794095449096212) (lf 2483101701)) (node (lf 1333122667527831560) (lf 105557411708952) (lf 972881979022901310) (lf 1333122667527831560)) (node (lf 13893214411) (lf 9150593966940080570422) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 76972793364488) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 85771235786780) (lf 7010483408616565243930) (lf 1695889)) (node (lf 132504104607917) (lf 6715389547731715719196) (lf 132504104607917) (lf 132504104607917)) (node (lf 12470386349580669698066) (lf 900825485704495168) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2023635) (lf 792724797103849480) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 1026926274868150283) (lf 891803990382395428) (lf 13745439023113)) (node (lf 4362575901) (lf 10469670940) (lf 4362575901) (lf 4362575901)) (node (lf 136354476007638) (lf 131954818023496) (lf 136354476007638) (lf 136354476007638)) (node (lf 3482023) (lf 130849266532360) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 14362001419) (lf 8191246172719034187814) (lf 14966841503)) (node (lf 125907840311491) (lf 963864884029325356) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 126458199326806) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 792710507210866700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3187075) (lf 7010483406417541988374) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1080969471201902616) (lf 108858631127110) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 900825483422728250) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 82465788182536) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 900814488306286603) (lf 101165405372442) (lf 2214731785)) (node (lf 12282388627) (lf 819740899725983772) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1116998268757901376) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 972870983906312200) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 1008916276754251848) (lf 96764002959396) (lf 10404098780955983101962)) (node (lf 105015575691422) (lf 819749694074175532) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321741) (lf 123158993305676) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 7231799293808627335180) (lf 3326223) (lf 3326223))) (node (node (lf 123705863938193) (lf 15301640203) (lf 792726999885283370) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 1026915280154820652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369781444) (lf 9150621013826612281444) (lf 15369781444) (lf 15369781444)) (node (lf 3342667) (lf 5903633724897170210836) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 100059182202891) (lf 747680008495218710) (lf 1400971)) (node (lf 7449485359) (lf 123151745450008) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1080976068271767610) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 882790193923571720) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 100064618512438) (lf 7969741125347505913888) (lf 10403111059)) (node (lf 101717107957911) (lf 10469457948) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 131954281152576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754200477880) (lf 118759604551688) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127663781805736280076) (lf 1035940073810214988) (lf 108858631045156) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 1026915279751823404) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321431) (lf 1008923970718318676) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 6125039685380314759180) (lf 3391773) (lf 3391773))) (node (node (lf 15235080355) (lf 16107266160) (lf 7969849220534656024624) (lf 15235080355)) (node (lf 1646665) (lf 1008906378532044854) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 16643981418) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 7969687075554907602964) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 828755799856988180) (lf 1204359)) (node (lf 2617548809) (lf 94563637493784) (lf 122058139484240) (lf 2617548809)) (node (lf 57730333745161) (lf 112162400469046) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161893) (lf 720652908340805640) (lf 7584161893) (lf 7584161893))) (node (node (lf 7526974222789667537028) (lf 136348502523928) (lf 7969885235038023893014) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 125351439925272) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 1117018059967332410) (lf 62127843418185) (lf 62127843418185)) (node (lf 140753663541424) (lf 93461307228168) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 84023517438318590189256710) (lf 131950724382778) (lf 891800694129475616) (lf 84023517438318590189256710)) (node (lf 136352328261814) (lf 8412634117704157593628) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 8486529204579442917448) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018049) (lf 999907975236206600) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112407) (lf 688139) (lf 891813892429758502) (lf 4228112407)) (node (lf 55530505150531) (lf 8486403088396713525292) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961569) (lf 131948912394324) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408183) (lf 7231889365801174908940) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 909808493958610964) (lf 2483200005)) (node (lf 58827831861283) (lf 125351036928024) (lf 1071961172301643838) (lf 58827831861283)) (node (lf 1679437) (lf 8855464076158700388406) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 81366276538376) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 6272640667264605274138) (lf 1302663)) (node (lf 1080969475564880044) (lf 7527046286976412385308) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728707) (lf 8412634137495366893632) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 91264834125832) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346057) (lf 1080969473014235200) (lf 91266444738596) (lf 48929945346057)) (node (lf 35738356244527) (lf 1008892085552283676) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967087307) (lf 1035940071327039564) (lf 14967087307) (lf 14967087307)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777241) (lf 1035951068926492768) (lf 972868784883367974) (lf 53328528777241)) (node (lf 125907840311429) (lf 94565114216492) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 131955757547606) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 855760901994168332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677860873) (lf 3416479) (lf 747680004066017302) (lf 1677860873)) (node (lf 97318390292621) (lf 963880277192015896) (lf 972888577166475338) (lf 97318390292621)) (node (lf 121509793849485) (lf 1026926274868150330) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929871) (lf 101165136265224) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 1080958477897957420) (lf 882790196339834906) (lf 10805715085)) (node (lf 1458324) (lf 9150404801462079504412) (lf 1458324) (lf 1458324)) (node (lf 103367511405016791359471638) (lf 117660629778496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 101166881308680) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 1035937874518523976) (lf 12348686372) (lf 10671579283)) (node (lf 1441187619047604256) (lf 8264961094718503436332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241755165) (lf 9150611993433217990732) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 675616916899020812) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821505680) (lf 1117019160754192486) (lf 7305766430581369323562) (lf 1008894837821505680)) (node (lf 118210990497987) (lf 9150620983040286703660) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616135) (lf 15301689444) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 828744804740546580) (lf 3178833) (lf 3178833)))) (node (node (node (lf 42334217707533) (lf 109960223064088) (lf 828759098526138390) (lf 42334217707533)) (node (lf 4228243495) (lf 131948912214040) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 125351037141050) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 972862187813158920) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 8781415878990712094752) (lf 14161240211)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8486421118188385828936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007723) (lf 891817184522125320) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397517) (lf 13690830855) (lf 118754235842596) (lf 88521223397517)) (node (lf 5033730115) (lf 1116987273641410604) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 1080981565829988436) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178785) (lf 7969714092754625363980) (lf 3178785) (lf 3178785))) (node (node (lf 6778298403) (lf 16644137080) (lf 891809488611885104) (lf 6778298403)) (node (lf 40136939708425) (lf 1080963973643714614) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 8255242248) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 6493974571253223391252) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 720657309608706068) (lf 286725)) (node (lf 6912663591) (lf 918820090991050776) (lf 8781623053369664536624) (lf 6912663591)) (node (lf 48933166964745) (lf 864791189650931766) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 855780694075883568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 9328820248) (lf 972878684648833046) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1035945568885194776) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1026938369496236090) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992464) (lf 765699900402040840) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980732527781374738436) (lf 1080963975456096310) (lf 101165807829024) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 105563585773596) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 1008916274136907848) (lf 48934106603545) (lf 48934106603545)) (node (lf 958557) (lf 104460584468488) (lf 958557) (lf 958557))) (node (node (lf 720662262378037388) (lf 117653516222475) (lf 7305676356389798494246) (lf 720662262378037388)) (node (lf 13356277955) (lf 7896071249239915102252) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1080987063388209236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 76972793561100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3441003) (lf 101165002522644) (lf 1597579)) (node (lf 3288637449) (lf 1116987273641295896) (lf 7305793463174249873470) (lf 3288637449)) (node (lf 14497161414) (lf 1116992771199762486) (lf 14497161414) (lf 14497161414)) (node (lf 8121098345) (lf 855760899175186440) (lf 8121098345) (lf 8121098345))) (node (node (lf 253963) (lf 774704907143184412) (lf 999881586957221910) (lf 253963)) (node (lf 7583834161) (lf 1117019159478976536) (lf 7583834161) (lf 7583834161)) (node (lf 101553310987325458780586000) (lf 16107044922) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 111055640756232) (lf 974899) (lf 974899))) (node (node (lf 118209782210711) (lf 900825487650652224) (lf 972865487422292000) (lf 118209782210711)) (node (lf 94905178124558541550665770) (lf 963856087936303132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426767385) (lf 8855473093253559795784) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 111057654333448) (lf 3162371) (lf 3162371))) (node (node (lf 12819112095) (lf 1035945571368353878) (lf 855775195645329446) (lf 12819112095)) (node (lf 55531042086981) (lf 918828887621337132) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564941984) (lf 16643981396) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 765688909446594572) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 5903651740395191353366) (lf 13221666949)) (node (lf 94569476931722) (lf 900825483422728216) (lf 107759119499332) (lf 94569476931722)) (node (lf 51132727140421) (lf 126456051843126) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 891794094777597960) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 7453250302382673575962) (lf 1695919)) (node (lf 1466419) (lf 8855211860285916020764) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 112163071557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 792726996127137800) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 918844284206678088) (lf 93465468026916) (lf 10330573011789929414664)) (node (lf 106115691372719) (lf 8855473069064303984668) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060556353738) (lf 8412679180088710447180) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293453) (lf 7969660049559096819724) (lf 3293453) (lf 3293453))) (node (node (lf 87045020344130017658339344) (lf 15033171979) (lf 999890383721447462) (lf 87045020344130017658339344)) (node (lf 1026932878448541828) (lf 117659287601196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 126458870415456) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 8781541968785162420236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3383707) (lf 6272640665065582018582) (lf 1138699)) (node (lf 129754184655018) (lf 13422362648) (lf 130849266532432) (lf 129754184655018)) (node (lf 990904631520952460) (lf 12885426234) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 972859988789870600) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 11543863340) (lf 765699900402073632) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 85767544586268) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881943) (lf 123158187999296) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583272) (lf 999895880608120840) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 51129505521691) (lf 13422878792) (lf 104460584468516) (lf 51129505521691)) (node (lf 141300197744801) (lf 100067101294636) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305037) (lf 126457528238156) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 6493947545257412608012) (lf 3490073) (lf 3490073))) (node (node (lf 2617548835) (lf 131950724382826) (lf 972870984980430890) (lf 2617548835)) (node (lf 127008023044291) (lf 9150666019036560490540) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1117019159479009382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 675621314945531924) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 891794094777729044) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 85769020735512) (lf 107764488208452) (lf 127005875364007)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 104465953628222) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479126669) (lf 123154631229464) (lf 8191210135125922136086) (lf 112710479126669)) (node (lf 16040452267) (lf 1026943867054456856) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1035951066443415610) (lf 16040714439) (lf 16040714439)) (node (lf 13577312604388730732592) (lf 882793492458504200) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85771907383428) (lf 12214951990) (lf 7969849211738563002400) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 8265042150715703230492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 13422461000) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020074998952721350716) (lf 107757508788232) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 990879889489035404) (lf 126452897726548) (lf 7010555472807673069606) (lf 990879889489035404)) (node (lf 13624729795) (lf 864785693569187884) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 125351439925332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522857) (lf 7453232280287582666764) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7453367392674450538516) (lf 7158066364012550996100)) (node (lf 1333122667527847972) (lf 1026920777309929496) (lf 7969885257028256448574) (lf 1333122667527847972)) (node (lf 99740291179273090748661770) (lf 117659958689846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 76971182751752) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187975) (lf 900805696441352220) (lf 720660605190799386) (lf 1187975)) (node (lf 132503030849709) (lf 1117024657037197336) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 6979616776) (lf 811059) (lf 811059))) (node (node (lf 963870386419851398) (lf 963875882433953856) (lf 792724797103849508) (lf 963870386419851398)) (node (lf 4094124077) (lf 85769021194268) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043081) (lf 1117002666804592712) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326211) (lf 999917870841004040) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 1080981567642140758) (lf 7453376409769309945894) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 8855355984270085161004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 9150611998930776129622) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 7305703363693911605260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3473785) (lf 6125039690877872898070) (lf 188423)) (node (lf 26941055131661) (lf 1008911876090232856) (lf 8781560015069509140550) (lf 26941055131661)) (node (lf 51132458639373) (lf 9150666024534118629430) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177901) (lf 999880487445102600) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 94567328596012) (lf 828759098794573850) (lf 2214731789)) (node (lf 1466531) (lf 7084369465202851627036) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 1035933474257272896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 891806189405683720) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673631771) (lf 109956800512011) (lf 891809487940616228) (lf 32437673631771)) (node (lf 105565935550622) (lf 9150666010240467468316) (lf 105565935550622) (lf 105565935550622)) (node (lf 122059885199514) (lf 8486511192379956658252) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244303) (lf 6124994649384040972300) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 1080989264223535204) (lf 7305703380186586021930) (lf 123705863954589)) (node (lf 56630687899719) (lf 8855446056262632734764) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304034852) (lf 131956428636256) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195211) (lf 8781623033578455236620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 85771235328024) (lf 747680006884605974) (lf 614411)) (node (lf 1433647) (lf 1117004865827602456) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 1026932871938015290) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957436235950) (lf 747682203089190920) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 87967909838880) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 85769020981276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 126456722931776) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 107764488110088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521685) (lf 963882476215304203) (lf 107759119400996) (lf 51129505521685)) (node (lf 141300197630113) (lf 94563637608492) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690001951) (lf 9150666036628746534988) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 87650737709102135901454371) (lf 1117024658043895920) (lf 101166881767472) (lf 87650737709102135901454371)) (node (lf 8486466154191170060422) (lf 918834384642457654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 127008828350631) (lf 136354877866086) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 6272586620770541846548) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 7010510426915794632724) (lf 1335429)) (node (lf 1035927981531652230) (lf 94561892663320) (lf 108864000032838) (lf 1035927981531652230)) (node (lf 57730333810761) (lf 8265060179407863906358) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 666609712007053320) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552835717) (lf 9329000472) (lf 882787995705966614) (lf 112711552835717)) (node (lf 1450033) (lf 1117015860944044056) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 15033172026) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837104) (lf 999887084514967560) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47830836387863) (lf 117653516009483) (lf 882793494874718240) (lf 47830836387863)) (node (lf 16711622839) (lf 109961632350236) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 117661166649416) (lf 66526963769429) (lf 66526963769429)) (node (lf 17181802716) (lf 909835981346619400) (lf 17181802716) (lf 17181802716))) (node (node (lf 2080595991) (lf 131950724382804) (lf 792724800862027814) (lf 2080595991)) (node (lf 15235375299) (lf 7527172396562072010796) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490649) (lf 1080990361923141716) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 6494019602851450667020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 7969885233938512265236) (lf 4630585349)) (node (lf 1400875) (lf 112155286781976) (lf 104460584615998) (lf 1400875)) (node (lf 13758980291) (lf 123157516910646) (lf 13758980291) (lf 13758980291)) (node (lf 7584194667) (lf 675621309442588680) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302667) (lf 963856091224653852) (lf 7969714100451206758426) (lf 1302667)) (node (lf 132503030833297) (lf 774704901707366428) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761491) (lf 9150485886046581620800) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 101166210138120) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346069) (lf 1026926277485690944) (lf 91264834125860) (lf 48929945346069)) (node (lf 4094009373) (lf 9150548916650155622428) (lf 4094009373) (lf 4094009373)) (node (lf 136354006221000) (lf 136352864600136) (lf 136354006221000) (lf 136354006221000)) (node (lf 3514795) (lf 666609713080860684) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 14362435670) (lf 891803992664358950) (lf 1318945)) (node (lf 125907840344261) (lf 1008900880974118956) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 1117010363385987158) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 101164465651724) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3219847) (lf 7969714098252183502870) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 12885426200) (lf 8191327255104513048646) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 918839882200645690) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994217999302828) (lf 747680004065902600) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 8191210137324945391642) (lf 5435957257)) (node (lf 12416606357) (lf 8264961085922410414108) (lf 12416606357) (lf 12416606357)) (node (lf 52232641372183) (lf 12885590080) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 999892582073188360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404224882845061103626) (lf 1026930675263766600) (lf 1071953475719790628) (lf 10404224882845061103626)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 8486529206778466173004) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 7305586270103599759372) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454621) (lf 15301959780) (lf 972878685991010346) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 8855464070661142249516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741859012) (lf 126459138850916) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391821) (lf 675621310382129172) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1663115) (lf 9328607256) (lf 6494019608349008805910) (lf 1663115)) (node (lf 3154468903) (lf 125351037141016) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 1117004865827602490) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 891797393312530440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 100064886947894) (lf 8191102054232423186464) (lf 12013723795)) (node (lf 105015777091751) (lf 7379562406379015110684) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 136352327729216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 122058139484168) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663780156267462668) (lf 112159515033676) (lf 118753162035236) (lf 85837127663780156267462668)) (node (lf 1153027620231053472) (lf 1035922479140782124) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321423) (lf 1026938369496236116) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 6272613637970259607564) (lf 3440925) (lf 3440925))) (node (node (lf 12013887651) (lf 16643981319) (lf 855780693203468336) (lf 12013887651)) (node (lf 44535120453701) (lf 1026920777309962294) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 136355548954736) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342681) (lf 720657306655916052) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 828759098391920660) (lf 1335431)) (node (lf 7046750245) (lf 963864884028997656) (lf 12348883024) (lf 7046750245)) (node (lf 99135754527527676485861384) (lf 963870381587464246) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 76968229961736) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 136348770959384) (lf 8191246163922941165590) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 1080989262411497496) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192781) (lf 15301640250) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753663525040) (lf 96760244764680) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 84023517546408279848181766) (lf 136348770959418) (lf 972865486348484640) (lf 84023517546408279848181766)) (node (lf 34638710399019) (lf 918820093004709916) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865689) (lf 1026930673317609544) (lf 66526426865689) (lf 66526426865689)) (node (lf 17248952545) (lf 108858631045128) (lf 17248952545) (lf 17248952545))) (node (node (lf 6375596055) (lf 1138772) (lf 909828290939273254) (lf 6375596055)) (node (lf 55531042021443) (lf 900814490588217388) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345441441) (lf 136347495776340) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424567) (lf 7305676342096147333132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 972858889278717972) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 7114014744) (lf 891820483728162884) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150611981338590085174) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194661) (lf 747678904554258440) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433735) (lf 1035913685531148316) (lf 828753601236353050) (lf 1433735)) (node (lf 1080961229026328720) (lf 774704903452196892) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728659) (lf 8486421113790339317824) (lf 1728659) (lf 1728659)) (node (lf 135255098540210) (lf 972868784883023880) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619751945) (lf 1116998270033264704) (lf 1071947978161569828) (lf 18143619751945)) (node (lf 35738356244511) (lf 8855446047466539712540) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967087259) (lf 112157300260940) (lf 14967087259) (lf 14967087259)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293661) (lf 123154631311456) (lf 999890383050244134) (lf 53330676293661)) (node (lf 1026932878649893058) (lf 1080958476085788716) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15504007331) (lf 136353804124246) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 7305793435686459179020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 765694402843934742) (lf 40133852274697)) (node (lf 130304007577771) (lf 1008916274136809496) (lf 999917870841004112) (lf 130304007577771)) (node (lf 130305886871693) (lf 1035933474257109050) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929839) (lf 855766396733407240) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 891797393983979546) (lf 11879456909)) (node (lf 1507476) (lf 100066027552796) (lf 1507476) (lf 1507476)) (node (lf 122610110882003) (lf 8412724209487914467392) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 855780690384781320) (lf 16577650871) (lf 16577650871))) (node (node (lf 711654513434574986) (lf 1035937874786959432) (lf 12348882980) (lf 711654513434574986)) (node (lf 1441187618913386528) (lf 8412535047308448284716) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12839366271999003951132) (lf 125358016593996) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3227927) (lf 8781325796003048243212) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453079196) (lf 15436144742) (lf 855777394668585002) (lf 1008911880453079196)) (node (lf 127007083520195) (lf 126455380754476) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 9150666049822886068324) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 7010438369321756573716) (lf 3342673) (lf 3342673)))) (node (node (node (lf 42333143932933) (lf 109955994812427) (lf 7010555464011580047382) (lf 42333143932933)) (node (lf 7449468967) (lf 136347495596056) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 7114227770) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 999883785980035080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1026920779927552054) (lf 7010555469509138186272) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8412580074508629049372) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 918844282260521032) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 909831583300042760) (lf 1007675) (lf 1007675))) (node (node (lf 86322065875085) (lf 13691314252) (lf 122052770775076) (lf 86322065875085)) (node (lf 5570601027) (lf 11543199788) (lf 5570601027) (lf 5570601027)) (node (lf 14967038159) (lf 1117010363385823316) (lf 14967038159) (lf 14967038159)) (node (lf 3211553) (lf 765688905285795852) (lf 3211553) (lf 3211553))) (node (node (lf 6778363941) (lf 774704900767711256) (lf 7969885249331675054128) (lf 6778363941)) (node (lf 48933703852103) (lf 1116992771199549494) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108012517094375590) (lf 792714906532446228) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7969714097152671875092) (lf 548869)) (node (lf 88859811120685952352403462) (lf 85767544340504) (lf 1071953475720249392) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 855780694478536752) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136196747268) (lf 117656804573208) (lf 999900282413105174) (lf 81000834017453136196747268)) (node (lf 16040468655) (lf 1080981565829988376) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1117010363385823290) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992432) (lf 792721498568917000) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981046451145187332) (lf 1116992772475125814) (lf 972878685319921696) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 7527172387765978988572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1026930672914825288) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 1071961172301299720) (lf 893021) (lf 893021))) (node (node (lf 990879889489084564) (lf 123154362794068) (lf 765703203097755686) (lf 990879889489084564)) (node (lf 13624713411) (lf 8265006130714777223212) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 1117015860944044116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 828753600296828940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3457387) (lf 972878684514615316) (lf 1335443)) (node (lf 7046832165) (lf 11543085080) (lf 882809985938522174) (lf 7046832165)) (node (lf 14497161412) (lf 12214501430) (lf 14497161412) (lf 14497161412)) (node (lf 7584161865) (lf 882782497342062600) (lf 7584161865) (lf 7584161865))) (node (node (lf 647179) (lf 819740903416971292) (lf 82470352060438) (lf 647179)) (node (lf 7583703057) (lf 15435874328) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 16643981370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007715) (lf 5369004040) (lf 1007715) (lf 1007715))) (node (node (lf 819742003734659206) (lf 900825483422728203) (lf 999887085186564128) (lf 819742003734659206)) (node (lf 94905178124558541550665754) (lf 1008892084881096732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297449857048) (lf 9150620998433449492552) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195139) (lf 118753162035208) (lf 3195139) (lf 3195139))) (node (node (lf 14966595743) (lf 117654858416139) (lf 7305793449980110340134) (lf 14966595743)) (node (lf 55530505150469) (lf 8265060173910305767468) (lf 55530505150469) (lf 55530505150469)) (node (lf 1153045214564909216) (lf 9150593984532266614870) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 828759097855049740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 107762072780933) (lf 3408249) (lf 6272586621870053474326) (lf 107762072780933)) (node (lf 95668988559498) (lf 918839882200645656) (lf 972885278631592004) (lf 95668988559498)) (node (lf 59928820162629) (lf 1080963973644107830) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 909808493555515400) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581133446) (lf 10470088732) (lf 765696604417376282) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 9150359765465805717532) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 963875879145603136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 101166478606344) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421454856) (lf 918844280247222283) (lf 1071950177184858148) (lf 10330573015638421454856)) (node (lf 106115691372703) (lf 126454307012636) (lf 106115691372703) (lf 106115691372703)) (node (lf 122060556353690) (lf 8855401037858544992332) (lf 122060556353690) (lf 122060556353690)) (node (lf 3326221) (lf 666609717644263436) (lf 3326221) (lf 3326221))) (node (node (lf 87046200935750735069642768) (lf 1035953267949748324) (lf 1071947978162110502) (lf 87046200935750735069642768)) (node (lf 1026932878649892996) (lf 8412724198492798189612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 1080987063388291168) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342663) (lf 909804095912099852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 9059893259) (lf 6494001593950499291158) (lf 106507)) (node (lf 1062946280693907596) (lf 112155823800344) (lf 999917871512141912) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 963880277192015930) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058063) (lf 999881586956746760) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5570224147) (lf 100064886734902) (lf 101165807468576) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 1008892084880883740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 1026926275271098432) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264583256) (lf 96764002959368) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15944730714125) (lf 13422362635) (lf 1071961172301299748) (lf 15944730714125)) (node (lf 106115288670369) (lf 864785690750566444) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 1080976068272013388) (lf 15101304989) (lf 15101304989)) (node (lf 3522841) (lf 7010456379322219577356) (lf 3522841) (lf 3522841))) (node (node (lf 2885984291) (lf 136348770959466) (lf 1071950177185366058) (lf 2885984291)) (node (lf 127008023109831) (lf 131952938975276) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214755541699262988326) (lf 15435907174) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 5903651739295679725588) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 81369229459476) (lf 1106053)) (node (lf 819750800901554310) (lf 1080949679992307736) (lf 108863999836230) (lf 819750800901554310)) (node (lf 57730333745221) (lf 9150485880549023481910) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 104461859881022) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552868493) (lf 125353654517784) (lf 855766399552307222) (lf 112711552868493)) (node (lf 12819226791) (lf 1035951066443415576) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 123152416636986) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 891800691847462920) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 105562444922938) (lf 855771897110446112) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8412616103305648078876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 8265105225299742343240) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105581) (lf 972885277557686280) (lf 2105581) (lf 2105581))) (node (node (lf 2214846491) (lf 126453166162004) (lf 7305703377987562766374) (lf 2214846491)) (node (lf 14161600707) (lf 8855301941074556616748) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 1080989262411497556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195179) (lf 7969741114352389636108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3375473) (lf 882786896194338836) (lf 872488965)) (node (lf 1333122666856742920) (lf 1116992771199516696) (lf 891817186803892286) (lf 1333122666856742920)) (node (lf 12175328513094859710474) (lf 8412724203990356328502) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 109412288176133265261609002) (lf 972854491231649800) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 900805696709787676) (lf 6125039693076896153626) (lf 1302673)) (node (lf 132504104607919) (lf 16107044888) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933443) (lf 8265042170506912530496) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 130849265975304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7896026205551422750854) (lf 963875879145439243) (lf 101166210138148) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 1080949679992766492) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930377) (lf 13422641224) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 118754235842568) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 891803991053746214) (lf 12819095703)) (node (lf 112713432342723) (lf 9150503889449974857772) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 125358687682646) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 7453277316283856453644) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3506553) (lf 6493974572352735019030) (lf 319495)) (node (lf 24741897609229) (lf 1026926274868150296) (lf 972886377069412422) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 131953610063926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 81370839941128) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 864785695783780396) (lf 909828290133966874) (lf 3288473613)) (node (lf 1466515) (lf 7379517370382741323804) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 105560230494272) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 909820588183601160) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397651) (lf 109960491597896) (lf 96762392346660) (lf 32437539397651)) (node (lf 105565935485086) (lf 131951865233436) (lf 105565935485086) (lf 105565935485086)) (node (lf 1810525) (lf 8855446073854818779212) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 6272568601973985820684) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 1117018061242564708) (lf 7453277332776530870314) (lf 123708011454623)) (node (lf 56630687883331) (lf 9150593961442522431532) (lf 56630687883331) (lf 56630687883331)) (node (lf 129757741859012) (lf 136354475212896) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244363) (lf 8781650055176219508748) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155211) (lf 94560952975371) (lf 7969741119849947774998) (lf 1155211)) (node (lf 3288719399) (lf 13690830872) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1035940071326974010) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 765696601867108360) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 900819990360948790) (lf 6494001599448057430048) (lf 12013707411)) (node (lf 105015777091763) (lf 1080949679992553500) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068487) (lf 12885770304) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956054201) (lf 108863999754248) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129505521677) (lf 1008918476045942860) (lf 108857020432420) (lf 51129505521677)) (node (lf 869299194036617376) (lf 963864884029112364) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913153249393488019486) (lf 131955086458956) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277083) (lf 7969687071156861091852) (lf 3277083) (lf 3277083))) (node (node (lf 11476983971) (lf 1117024658312331376) (lf 7305766433879904206896) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 100061195747382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726941383) (lf 1117024657037197418) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408215) (lf 7010456383720266088468) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 7305658332095684329492) (lf 1597573)) (node (lf 8486322024707295297670) (lf 864785690750451736) (lf 111063023288394) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 8412634131997808754742) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642341) (lf 675616911396012040) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552966797) (lf 131950455947288) (lf 882787997316579350) (lf 112711552966797)) (node (lf 3288719405) (lf 15033171992) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 125351439925306) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990128) (lf 87967909806088) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47832447000599) (lf 125353654517818) (lf 891800692518862880) (lf 47832447000599)) (node (lf 136902151184567) (lf 918820091528314908) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332377) (lf 9150593976835685220424) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018097) (lf 108857020432392) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228112411) (lf 136348502523988) (lf 8781442903887011250214) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 900814489111822380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1117019159478976596) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 828755799320117260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 8191246162823429537812) (lf 1409392645)) (node (lf 58827831877675) (lf 5637619736) (lf 972881980096708670) (lf 58827831877675)) (node (lf 13893198019) (lf 8486529194683838267446) (lf 13893198019) (lf 13893198019)) (node (lf 7315742821) (lf 693635708220506120) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 765696601867190298) (lf 1433739)) (node (lf 132504104607889) (lf 7084324429206577840156) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 109964048269376) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 855775192826560520) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 1035933476740448320) (lf 972868784883023908) (lf 18143619768329)) (node (lf 1564735) (lf 117658213859356) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570696) (lf 1008918473160163404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 1026943869671735392) (lf 8781541983078813581350) (lf 53328528793625)) (node (lf 112713432342661) (lf 1026915279752036396) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 14362165334) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 7231979437793722482700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3375485) (lf 8191075027137100775446) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 918844280247222296) (lf 972886378143219782) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 105558753935418) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 765694402843820040) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 7305793443383040573466) (lf 5436088337)) (node (lf 1507506) (lf 8412535038512355262492) (lf 1507506) (lf 1507506)) (node (lf 103367511432038939215151174) (lf 8265105220901695832128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 93465468026888) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671595675) (lf 1026930672914726923) (lf 104465953177636) (lf 10671595675)) (node (lf 1441187619047702576) (lf 7527091331768779194412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 1026932872340865100) (lf 6241820749) (lf 6241820749)) (node (lf 3227925) (lf 7453160222693544607756) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454609) (lf 126453166194790) (lf 101166479114282) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 9150611975841031946284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15839568068) (lf 1080989262411546724) (lf 15839568068) (lf 15839568068)) (node (lf 3457357) (lf 6124994653782087483412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 105562176487448) (lf 828755799991205910) (lf 1155085)) (node (lf 4228243499) (lf 126450682986520) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 13690830906) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 909811792090447880) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 747685506053357600) (lf 14161207443)) (node (lf 105015777091735) (lf 7527136358968959959068) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 918844280784126024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708208312) (lf 12348882952) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85837127663781805736230924) (lf 1080976069815566412) (lf 122052099571748) (lf 85837127663781805736230924)) (node (lf 1153027619828400288) (lf 94565114003500) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321375) (lf 1035945568885194836) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 7010483400919983849484) (lf 3490077) (lf 3490077))) (node (node (lf 15235113123) (lf 16644104312) (lf 8781505959779352690736) (lf 15235113123)) (node (lf 48933166964805) (lf 1035927976698921014) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846534) (lf 87969184874504) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178845) (lf 6125039689778361270292) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 7010555462912068419604) (lf 1597575)) (node (lf 3288653833) (lf 1008900880973791256) (lf 118759604682840) (lf 3288653833)) (node (lf 119310502125765) (lf 1008906378532257846) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032805) (lf 747674506507681800) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980976582794) (lf 1105944) (lf 891795196571336726) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 1117018059967332376) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192777) (lf 1117019159478976570) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007735) (lf 12348325896) (lf 1007735) (lf 1007735))) (node (node (lf 84023517546408279781031942) (lf 1105978) (lf 87967910199328) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 8855355975473992138780) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 8855464086054305038408) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952513) (lf 1071965570347876360) (lf 17248952513) (lf 17248952513))) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 101166210482214) (lf 6375858207)) (node (lf 46734412161093) (lf 8855337969871575646252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 868436) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522871) (lf 7453250294686092181516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 999880487445594132) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 131948912001048) (lf 7969885260326791331908) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 125356540198966) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 792714901499052040) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 85771235967004) (lf 828755800259641370) (lf 1695879)) (node (lf 8855301943827497320592) (lf 8412490002516081475612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972369477) (lf 918839884214009920) (lf 48933972369477) (lf 48933972369477)) (node (lf 991349) (lf 999890383049900040) (lf 991349) (lf 991349))) (node (node (lf 48929945329673) (lf 12886007872) (lf 792726996127137828) (lf 48929945329673)) (node (lf 34638576148527) (lf 9150593952646429409308) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967005339) (lf 1080976068271833164) (lf 14967005339) (lf 14967005339)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765))) (node (node (lf 35736342700049) (lf 1080987064931844192) (lf 91266445082662) (lf 35736342700049)) (node (lf 918844288368394372) (lf 1116987273641623596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1035953273856082082) (lf 8855464099248444571744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 7453367388276404027404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899086345) (lf 3473789) (lf 792716001010810902) (lf 4899086345)) (node (lf 130303739125901) (lf 109958276907032) (lf 118754235842640) (lf 130303739125901)) (node (lf 121509793800333) (lf 105560230330426) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833871) (lf 891795194289242120) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879587985) (lf 11543085063) (lf 7969903251635556663322) (lf 11879587985)) (node (lf 1499191) (lf 864776894657544220) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1008911876761583680) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117028512710705334) (lf 891809487940616200) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1286173) (lf 1080973871060746312) (lf 882809985133166628) (lf 1286173)) (node (lf 106115691389105) (lf 819749697295401004) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 1035940071595622476) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 693631310845132812) (lf 3277079) (lf 3277079))) (node (node (lf 8265006124671624773776) (lf 15435874315) (lf 8781505956480817807402) (lf 8265006124671624773776)) (node (lf 118211393167559) (lf 1080958476085968940) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 131956697071716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342675) (lf 7305586274501646270484) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 112159246352408) (lf 7969786155846221561878) (lf 42334217805837)) (node (lf 7449600047) (lf 688152) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 131948912214074) (lf 6375989319) (lf 6375989319)) (node (lf 62129722695761) (lf 84669374873608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 792721500716531744) (lf 1220629)) (node (lf 135802102669463) (lf 864776897476165660) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 9150503904843137646664) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007725) (lf 104458973855752) (lf 1007725) (lf 1007725))) (node (node (lf 88521223348365) (lf 13690830859) (lf 130849266532388) (lf 88521223348365)) (node (lf 5033746499) (lf 7379562415175108132908) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 14362001492) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 855760899175383052) (lf 3244321) (lf 3244321))) (node (node (lf 6778298373) (lf 85765799510040) (lf 972874282441506864) (lf 6778298373)) (node (lf 57729796874311) (lf 12214288438) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 792716006044074006) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 7010483405318030360596) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 720657311219318804) (lf 155659)) (node (lf 100617059360931) (lf 1008892084880637976) (lf 972881985465417790) (lf 100617059360931)) (node (lf 48933703852101) (lf 8412580088802280210486) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274597) (lf 972874284387729456) (lf 7047274597) (lf 7047274597))) (node (node (lf 86321394720901) (lf 117657073008664) (lf 101165136936982) (lf 86321394720901)) (node (lf 11745452199) (lf 1117010363385823256) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 14362001466) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510795824) (lf 101165807435784) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537312403) (lf 12214919222) (lf 101165808025632) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 900805693018800156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 109958277005384) (lf 66526963769431) (lf 66526963769431)) (node (lf 892989) (lf 891820483057057800) (lf 892989) (lf 892989))) (node (node (lf 990879889489084556) (lf 123154631229524) (lf 8781415882289246978086) (lf 990879889489084556)) (node (lf 14161584323) (lf 8412580083304722071596) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 15033172052) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 7231871351402665394188) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3285391) (lf 7969849205141493235732) (lf 1597587)) (node (lf 7046733833) (lf 100061195714584) (lf 7969876249829001691198) (lf 7046733833)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 891789696731021320) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723245044590002182) (lf 85771235573788) (lf 972859989864153110) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 131948912394264) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298487312) (lf 7527172407557188288576) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007699) (lf 118753161674760) (lf 1007699) (lf 1007699))) (node (node (lf 963857191810515078) (lf 105562176651328) (lf 1071944679627227168) (lf 963857191810515078)) (node (lf 94905178115550791936065562) (lf 1026906483659014172) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509769) (lf 126457259802696) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 122052099571720) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 1080981567373705302) (lf 882796791798988838) (lf 10671579287)) (node (lf 55531042021381) (lf 8412634126500250615852) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214430691488) (lf 123159664394326) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3424633) (lf 7010456384819777716246) (lf 1105927)) (node (lf 1417261) (lf 105558753935384) (lf 999906876395864132) (lf 1417261)) (node (lf 44535388872717) (lf 1116992771199942710) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 81369229328392) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 10469212171) (lf 7969759136447480545306) (lf 1187857)) (node (lf 3959840787) (lf 94568469331996) (lf 3959840787) (lf 3959840787)) (node (lf 102762974708232082422267924) (lf 1008911876090396736) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147479) (lf 855777391849848840) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421438472) (lf 918844284475113544) (lf 101166881308708) (lf 10330573015638421438472)) (node (lf 864796144030826654) (lf 1080949679992946716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122060556288154) (lf 9150548943038434689100) (lf 122060556288154) (lf 122060556288154)) (node (lf 3162383) (lf 5682272791614206427148) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919787536) (lf 125353654567012) (lf 828759099868315690) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 8486511174787770613804) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 15033253984) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457353) (lf 7969903243938975268876) (lf 3457353) (lf 3457353)))) (node (node (node (lf 221195) (lf 136348770959367) (lf 828753600967917590) (lf 221195)) (node (lf 129753983303820) (lf 1008918473160097816) (lf 1071975465952804952) (lf 129753983303820)) (node (lf 1062970472097464460) (lf 13422362682) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 82470351585288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570256915) (lf 864791193073483830) (lf 855771894291660832) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 1026906483658801180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 8855464081656258527296) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988130267224) (lf 1071953475719790600) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143888187405) (lf 13422911560) (lf 891820483057057828) (lf 18143888187405)) (node (lf 141300197695665) (lf 900814488306401324) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832738461) (lf 1117004865827848268) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 7231817308207136849932) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 868363) (lf 855785096081817648) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 136350985551916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 9150666050922397696102) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 693635708891643924) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 81370840072212) (lf 1138821)) (node (lf 1035923583015338118) (lf 1116978477548142616) (lf 972886383511928902) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 7852589136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 126452897726488) (lf 7305793441184017317910) (lf 95118293049477)) (node (lf 16040452263) (lf 123152416636952) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412365) (lf 1080987063388209210) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363505) (lf 87966299193352) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 30238247673875) (lf 109960491499578) (lf 882793493264105504) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 8486403079600620503068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 963880278534307912) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105565) (lf 999906875724562440) (lf 2105565) (lf 2105565))) (node (node (lf 2214846487) (lf 9329000532) (lf 7969786164642314584102) (lf 2214846487)) (node (lf 15235342531) (lf 9150449846254446313516) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 1117018059967332436) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309867) (lf 8191102043237306908684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 882786897804951572) (lf 1409359877)) (node (lf 1333122667527847944) (lf 12214255640) (lf 909831585313407038) (lf 1333122667527847944)) (node (lf 12175328513094792527882) (lf 8855446061760190873654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288167125515646877738) (lf 999876089398525960) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433745) (lf 918820095219302428) (lf 6272613645666841002010) (lf 1433745)) (node (lf 106114751766673) (lf 16643981336) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 8412616123096857378880) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 765703198936973320) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 1026926274868150279) (lf 855775192826560548) (lf 18143619768341)) (node (lf 4362575917) (lf 1116978477548601372) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687688) (lf 9150666034429723279432) (lf 123159866687688) (lf 123159866687688)) (node (lf 3449251) (lf 122052770775048) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 14362402902) (lf 7969885243834116915238) (lf 14966579351)) (node (lf 125907571876035) (lf 112161729380396) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778806307) (lf 9150621006130030886998) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 7969786150348663422988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3539321) (lf 828750302432985110) (lf 581639)) (node (lf 26941055082509) (lf 105560230330392) (lf 999907975236288582) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 136351656640566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 720658405899026440) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 900814492534374444) (lf 101165405175834) (lf 5435957261)) (node (lf 12282388643) (lf 7527091322972686172188) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1080969471202066496) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 93463857414152) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 963880280480464968) (lf 972874282441244708) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 136349911810076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 9150593979034708475980) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 6493929530858903093260) (lf 3293455) (lf 3293455))) (node (node (lf 106113677893777) (lf 15301640199) (lf 7969786166841337839658) (lf 106113677893777)) (node (lf 56630687948871) (lf 123156845821996) (lf 56630687948871) (lf 56630687948871)) (node (lf 15839568098) (lf 8855473108646722584676) (lf 15839568098) (lf 15839568098)) (node (lf 3293515) (lf 5682272796012252938260) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1269899) (lf 94567328481304) (lf 8191102048734865047574) (lf 1269899)) (node (lf 4228259887) (lf 117653516222488) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 112157300195386) (lf 5436465227) (lf 5436465227)) (node (lf 131957436039342) (lf 855768595756695560) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161191059) (lf 918834388870463542) (lf 747685504442744864) (lf 14161191059)) (node (lf 101717107957927) (lf 1116978477548388380) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 9150666030031676768320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477912) (lf 12348686344) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85837127663781805736280084) (lf 1026932874287022156) (lf 999907975236206628) (lf 85837127663781805736280084)) (node (lf 1153027620231119024) (lf 1008900880973905964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1576312102153994270) (lf 136353133035596) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375389) (lf 720652908609404940) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 16107233392) (lf 855780691592855600) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 963870381587251254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 16107044970) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 7453178241490100633620) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 747678908983590932) (lf 1138823)) (node (lf 3288653861) (lf 900814488306286616) (lf 118759604551760) (lf 3288653861)) (node (lf 57729796874249) (lf 9150503894947532996662) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 693631310173929480) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 6346382602072256233604) (lf 131950724382744) (lf 891795194960723990) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 1035953265466703896) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395977) (lf 1080989262411497530) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011731837104) (lf 91262015537160) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84022336846697872777953286) (lf 9329000506) (lf 7969885240535582031904) (lf 84022336846697872777953286)) (node (lf 16711688377) (lf 8265060165114212745244) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 123158724870216) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 972886377069330440) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 1106004) (lf 855785095410728998) (lf 6375596059)) (node (lf 1613893) (lf 8412616112101741101100) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 15435874388) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 7010528436916257636364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 891794097059708948) (lf 2483134469)) (node (lf 58827831894059) (lf 123151745237016) (lf 8781623061066245931070) (lf 58827831894059)) (node (lf 927853687049044106) (lf 1026920777712959542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742797) (lf 720657306387382280) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 792718200034066458) (lf 1695883)) (node (lf 864788446912544912) (lf 7379472334386467536924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 918839882737614912) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 891803990382395400) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 105562445267008) (lf 999890383049900068) (lf 48930482233367)) (node (lf 35738356244535) (lf 8412724189696705167388) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007624) (lf 1026932871938080844) (lf 136354476007624) (lf 136354476007624)) (node (lf 3383707) (lf 6272559594774731063308) (lf 3383707) (lf 3383707))) (node (node (lf 35736342732825) (lf 1035951068658057312) (lf 8781559997477323096102) (lf 35736342732825)) (node (lf 125907571875973) (lf 1035922479140995116) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 9150666042126304673878) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7453340366678639755276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795333) (lf 3391869) (lf 720658410730946582) (lf 1677795333)) (node (lf 90673421238059478307602444) (lf 109956800512024) (lf 999907975907491910) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 963875879145439290) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 792716001010696200) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 94567328989228) (lf 7453367395972985421850) (lf 5436219409)) (node (lf 12349489300) (lf 8855256896282189807644) (lf 12349489300) (lf 12349489300)) (node (lf 103367511432038939215151126) (lf 8486466149786613104704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 1071950177184858120) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 1026930675532202056) (lf 108863999754276) (lf 10537361555)) (node (lf 1441187619047702560) (lf 819749695819005996) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820701) (lf 8855464088253328293964) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 675616915288408076) (lf 3326229) (lf 3326229))) (node (node (lf 864779649745649808) (lf 1080990363735162982) (lf 7231979454286396899370) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 125355869110316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1117018059967381604) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 6493929535256949604372) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42333143965709) (lf 105557411430411) (lf 8781415873493153955862) (lf 42333143965709)) (node (lf 7449468971) (lf 7114227736) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 123151745450042) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 84667764260872) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 7969759139746015428640) (lf 12013756563)) (node (lf 135802505339063) (lf 864776895999770652) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 8412634141893413404744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200232120) (lf 882809985133166600) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 88521223397525) (lf 1080976070084001868) (lf 6979977252) (lf 88521223397525)) (node (lf 4765294659) (lf 1080958476085575724) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 117654858416212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522845) (lf 7453205258689818394636) (lf 3522845) (lf 3522845))) (node (node (lf 1017911383730471075) (lf 16643981323) (lf 882802290967740464) (lf 1017911383730471075)) (node (lf 57729259987013) (lf 100062672142390) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846502) (lf 7852589064) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 6272613642368306118676) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 7969786154746709934100) (lf 1204363)) (node (lf 7046832167) (lf 1026915279751708696) (lf 122058139566174) (lf 7046832167)) (node (lf 118760746303684) (lf 1026920777310175286) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047258185) (lf 765688905285599240) (lf 7047258185) (lf 7047258185))) (node (node (lf 7527046286980775231620) (lf 196619) (lf 909809593470238742) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 15301640216) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 15435874362) (lf 53331750363153) (lf 53331750363153)) (node (lf 974947) (lf 104457765683208) (lf 974947) (lf 974947))) (node (node (lf 100615985488019) (lf 475147) (lf 1071944679627030560) (lf 100615985488019)) (node (lf 34638576115755) (lf 9150503880653881835548) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287234073) (lf 9150611991234194735176) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 111056043720712) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805829787) (lf 1026938369496236043) (lf 999900283486847014) (lf 10805829787)) (node (lf 55530505183301) (lf 9150485875051465343020) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764448) (lf 1117024657037197396) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359035) (lf 7969759128750899150860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 81370840432660) (lf 10000375941)) (node (lf 783720904639398026) (lf 136347495383064) (lf 891820485338775620) (lf 783720904639398026)) (node (lf 51132458688581) (lf 8855473083357955145782) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194605) (lf 101165002031112) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 1080949681536499740) (lf 7231889373497756303386) (lf 1433759)) (node (lf 1080969475564880016) (lf 8486276978811053899804) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 51132995625029) (lf 8855355995265201438784) (lf 51132995625029) (lf 51132995625029)) (node (lf 958565) (lf 91266444738568) (lf 958565) (lf 958565))) (node (node (lf 48930482233353) (lf 12885426187) (lf 855777391849848868) (lf 48930482233353)) (node (lf 34638576148511) (lf 123155772080156) (lf 34638576148511) (lf 34638576148511)) (node (lf 14966939803) (lf 1117004865827668044) (lf 14966939803) (lf 14966939803)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 53328528744465) (lf 1080987065200279648) (lf 8191327237512327004198) (lf 53328528744465)) (node (lf 8412634141899923931268) (lf 11543412780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9150612004428334268512) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7969885229540465754124) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 972859988789985302) (lf 4899151881)) (node (lf 130304007577741) (lf 1080973869248479256) (lf 1071975465952673872) (lf 130304007577741)) (node (lf 130305886822541) (lf 1080969471201902650) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833839) (lf 909809593067159560) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 96767761850508) (lf 11543830572) (lf 84669375315994) (lf 96767761850508)) (node (lf 34638307581975) (lf 900805692213379100) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 8855446067257749012544) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 96762392346632) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 1117002667811340360) (lf 104458973855780) (lf 18143888236565)) (node (lf 106115691389089) (lf 8855256905078282829868) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 8855473095452583051340) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 6125012663782550487052) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079184) (lf 15436177510) (lf 8781541985277836836906) (lf 1008911880453079184)) (node (lf 127007486189767) (lf 1116987273641803820) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 136354743648356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 675621313334919188) (lf 3375445) (lf 3375445)))) (node (node (node (lf 80999653353768227677749252) (lf 112159514787864) (lf 792716004769005590) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1008923970718318616) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 136347495596090) (lf 7449731143) (lf 7449731143)) (node (lf 62129722695729) (lf 87963346403336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 1035927979182309430) (lf 792721502327144480) (lf 46731190542357)) (node (lf 105015642841255) (lf 8855301932278463594524) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 112163608428616) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007709) (lf 972881979022753800) (lf 1007709) (lf 1007709))) (node (node (lf 121506840682645) (lf 13691347020) (lf 6494019617145101828134) (lf 121506840682645)) (node (lf 5570617411) (lf 7527136367765052981292) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926440472734) (lf 1026943867054456916) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359011) (lf 909804095509135372) (lf 3359011) (lf 3359011))) (node (node (lf 1368103) (lf 864776894657298456) (lf 96764003221552) (lf 1368103)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 765696606900404250) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 7305631310497920057364) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p31720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f23e4c8590fa51e4642c87908ee321643b8472790821c9a3aac8410ea91d1e42887468e47214439147b790a21f223dac7b70f691e963db87a48f2b1edc3ca478b8f6e1e2a3bbc7b70eed1d963db8764900b201c40247ef900e1fba3f3c8070fcd1f5e40387d68eeb201c3ba481f906a209240ec83510391f5641a87d48f8f20d43e34811906a2042395c8630e5507ae43181ea902f218c40f47a990c6205a258c7a90961209e3d4882a8ffb1ea43fe47f38f521fca3edc7a90fb51fee3fd88288ff3209c3fc472590a61c92385c8610e1520fe42f870a907b215c385483b90aa1c2a41bc85d0e151fd642d870a8d5b20fc35647dd907a1ab23bfc83b0d591cae41b86ac8ab71fd42ad44b18fba12c20f5c77f03d5002e395800a8e531ca400547278e4e002a392c72500151c8e391800aa633014c98c52b980e24ae204fc06d013d026e036809a841b014c106443780e610da10ac053042908460298210841f014c107421380a6084a122c071048908fe038823e848301c4120424380e2090a1f4c05507d10496028812482570144095412d80a204b204cc06d0131025e0368096813b01b404e412980a204a2093c051024d056e037815a87d701541f543ed80aa0fb21f3c05507cd4c8e0389322a6f31b4496f52a587164a929bbc64d0e254dd60d092f580a24bd23c9c8350f254dce38d869aa6e303640368099012e07649b381d6a6df1c7c93d536d80a20684092536b8ca2098a9b4c52b0da61bba800d00102c2057c79f50019eee059480053678e3e49f29b2c65108c14d8e2cc859b0e254d860d2859503b10fbe02a83eea6bf15fc9aec4b30a911f463d487d08ecf21443b3535b81c204bc08b5359804e0f0a9abc1a101894d561fe9300a50f01c4943474d81d20b62053c74d014d4c169828082a6a70c844904749814e1f2c3a453518f7e1f2e42987caa69f01c413f80c4a69b0acc06252fd814e4bf408c534b81b64d26029828101894d160ca806726894d1e16f88e4a68b038c16f930ca68702c415f5341805a020a99fc7d909491d463a880a6a67b0ec42e94839853633c23a3c747014d1e1642c88390d591d0e3a18784a6770cdc52047a7904e1e9a987c283261d1dae3ad876aa5f3002c05392f90e494ce607482d68f1f1fec3c75337850a19ba99ac2850ce54cce07e82d88f7721043dd47c58f521f12982d305014d4bee3a480a6829f0c8405392fb029d4cc61428690a63701c498d532fa63a0d6a996c2f306e508ee190823aa65706a4994c28306994c9e034823aa64b0cbc14d835aa64709fc12247a190b21e82990c7db0f521d1298fc78f0e871fec3a1531d908e1eba396c72d0fb54c6e0f6828704894c66140820ca62f1b8c98ac70b108a216442b4789906a1e22399c7330fcd4c4e95a858c8f570a8c1aa479f8f3e218c3d548479092211a3a7c74f014d1f8642c87e08e6f0d5439b879ea623074c1b9530f83520d42977c60325091d4e06c92ee8e771d4c429873a8f0321043c041c3826a070a986c04b014e4bf408e530b90c61e7a984c0c106a11cfe429873ea5e71ab4979880a8f1b214c3c6530783a60dd2982c74710a21cf2981c7c50e5b029c39687508e971d2c0535301814e0f4c3a587c190821f0297fc37d09a60f5a3adc8410eb54bf63ad88410e954bbe036817d25dd1d6642887588edb209c3b6476990a61da23dec8510f794bee3b492f990a61d2297bc0ad056d4bd607481248ebb1d744138782a5e7218c41b52f180e24bc2451c1611145208642c8820a5e30a2412052ef807e025a976c0ad106702bc1a8473186261bc21a5c73110650d261a580bf06911e76060834c8e6b1cd43ce52eb83de07c435d52bf8ace4afa974c1ff05c91cce399884ca5cf154c0dc858c8f571eac1ab52cfa59e1e7a397c8470e5e1ebc1aa52e585920b5a971c6d506261bca970c8050e661ecc1ab52df8e2a1bba39bc7370f554b761518bd2a5b70d5c17392d98f561e5e4318796a5af1f8442c88008dcb1af437252d58abe1c4a969c11505cd1f8e42487e28ec71ccc3b152d180be143473152cf90c6210a966c0dd056d4b2e0e985a6a5931f7c3f5c8630fd54b1e96186baa58b0ad415680c4a587009401385bca583159c04581d1030d4afe0e7808b030d4af636785092577045426b42a7854e06f41ad52b9850e08fa95bc58b256b211c4248802a567004401383bc8803100479283fd1e2d10069578f2908023c52958c0b101820762957c41307f63c6a956c7c32557209c3ae52a9816e02f401552a78e16203c424885a89e31b5c278805509060fa2952c05509060f9a951c0550dde1b4436983eea5431a4434d8285253f1234062529d8ac6119a94dc6af0d6a13ca94cc7190ded4a5e36886f48fef21443fb41e18ac611aa0edc1e1015a076a94ac52d0ded4a4e06e8365057d4a46142867089ef13dc35884f0a51f1ae416a528d8e160d5442b88590f594a2e36485210dc94a262b38712a50f0a2c12052858d7a1b8c2e39283908a203642c880ca503094493fc70b0f2620d442e527d8ca249ee2b18712a4f31af4363850f0dc949de35a86b10bf617d4147820ca4eb1af436486e4a4e749cc194833115d949ce57f832d18bd49c61988333171949be57f832f158549b631f829f0d1549ae37d82c5066e0ca41915269840608aa370c6bd0dc1) (ReplayFast.packedGroup 6 0xd7c1b480fd0e2618c432688f311de23e44b689b491e702d4010820d11e626244b6c1fb216d23be2a793c691171584477864506561bec35e806d00de062407e896d278e222c47c851b27761fd29e3c6bd0a2620fc3fa87e7278d25b635e888311e6261c98a928a91df15542a8898690ff0cac37d86bd10fe23bc4b6928b108e516c3fa854f12d1516e31c8972a16f01c485b9459064244bc74f821d2291516689f905b05be44a2a2bc6a109894b4e36792d2a8ab12ac28184c4a8a7155c36781150a0603fc26b9451a5921312a27c01f001e042a85bc06d00e201bc7ae90b5049642daa26c06d00e201bc130826706ca512e3888186a17339b410c90b89f9f4bfc16f8fcf2086059c7a352ff80da01bc8568fe902ce3d7a6ffc6fb00e201bc1938dff25fd51263258264a88f20dc40885c4a15f01b4038806f1ec242bc0b38feaa88b511448553c184ca02d405482bea6bb08d49e0862c9ffb1adc16c4fed80da01bc79dcf3b1fd93dd6364935c9e773cec7fe81651ee9511619b89409fdb3fb4858535d85ce1b9439a884e937701cc037935c931f263c28989baa8870ca436482c5066e4b6aa20c733098950fe36986f2a87b007c0598124a87702d405482baa8730d2c41b53cba7961fd2a1bd3e5098550d640687d30d4a171a7f6cfed02ce3d9279dc15f02c23ceaa19c1651ef14d4614381ed041d07ce0f981f50d7510be23b837d07ae4d442174723809a078c391543181ba0d9415b542f81c64bf27dbc43b088e3edaa16c0dd03460312a15c56308aa1c4aa14c0dd034a0312a13c48b07d947b61b2835f23d95096013810aa847186c30a8d22a843182430786031a39507e94186e285d70144175496f8b5a17224a1c95312860e844b7495387460e744a94f3d887a10ec79e541da76618b2a0dc6850d470d2c42542eb80aa13da171c2e30d460baa7a9c5df1ea51d063a08080a8330a0c15b442d8e7a1edc2165417900a20fa39dc28d0419040e20784c100c21cec08152fd80964bf2993c1e5049a4c9aa0ac5b928271b6435d541188fe17641e9412d834e03c4096540f89be503624483eca7e3120c9f8540b8a4e0ef2160c25f01b6026a15cc2c1015e0ae2a04c17d05b1501e2b38095031550161418350a8071234948540195c60cc462a53ff8b56171a9fec4ab09fa13129fdc7a910154fe638c8712a7ef1c5437853f5896615129f9c0eb02b54fc61c583e8a7df1c5438943c58c8e1a6a1ddc3bb002a0f129f6c83706961a2a9f5c04108ae0e141de53e98dde1abc2e753e78d6e174a9f2c7e7107d4f8e38b8712a76b18d49da53e18fc220342e286a909854f7e36d84f8a7bb1c7c2ce53db8e36169a9ecc837103e18ba9ebc71b0e254f5638f81d306e14f4e400858aa7a316dc01553cf8fce4f3642686e4a7971f8c26253c98e3a1c4a401c80110061f849e3c847098a1a8437253c58382163a9e1c5b70b6a00aa9e0c81710754efe28984c3072e11aa9a6c2ab26994c7698e8356a77b07440e580c4a777211c93a53b9853e094a9dbd3150dc14ed6035806927594ece4238822a76306ec0b853af908e1b929d6c5ad0c5d4eae38f8712a57f159c95f80c500da061a9d3c55f0a91434e1c1841d07cd1dfe2f1881d0efd422e0208098a09341240c9908aa0934124823819b21a541260cc8195033a4122845c197032a422a956c04b09a620d4956811c905700d402580cb274e20ac9d4c7590e794e9e0b3807ea74b15940c545a58ca211a22cfc5a50e1e167a07bc0f702b54e8e0d38124822f066416f8116a74312cc2ae85710a854e7e075819f02ee056a07cc15b01f2150a9cec1a303bd4e6e0d8857e8bdb179c2f686baa7331a3415e539780da06229cac38f071a1aea0a7c06904ea053a9c9c56308c14e4642983bca71f0dac389538d86ce1c4a9c5c2c905a94e2615d871d06e14e1e0d78124a70b4b641aa52fb88ea4bea9c1c285056d4d5e0289356a70302fc0eb427784ee1d2a9bfc6490e254df615f937b8c96099a9b8c64925114a7e0d8929ea6b7042c07682d48ef70ddc1e8473f838a020439f877aa68b214c1e053418aaa1c2a94fc291253d4cfe3d68354a60b02bc056834ca5ff4c2c41d52af87060ef2938c747267d1dae08c876b02a149be1c183ee90c7122c1c183e890c306b497a485f8f6a1c2a42ec63b0fa5216e148834c90b34a9c2e446ad8e6a1ab242bc3830781215638587b506ad214e1c483870d752146148834e861b0c3409347d78fae20fa424c03f02fa4dc2186c6db060d0c1618286b306192106032930489e313c4279423b80d208ea41ec279268920d623c92fe9057063c9ad482980ca4d02412c415255d018602480608c5f1be4317462d8df218b2315c6f90c55172635f85c881070194041408580ca021211ec06904790546033815082a7019c0a943d3809e0f4a03fc06500fd10ae035842a87a3013c1e843d7809e0f5a1eac04f07a908160268204823b012c08e41198096046208dc04b0235045e0258116885301ac214442d80d610b2040c0650101131e36084c689971b0426544c98d821322262c6c1098910be035842e8dc71af437143238df60c8a193c6fb064d0c9637d83248dcf1af437344c38d82130a40dd27124dd172e35f85ca8b8b1afc2e245c78d7e171a407c84910351e6e424879a900f212440747d390b2)) (q (ReplayFast.packedGroup 6 0x5f40bb935f293e0f04777920d21023ecc867920b005a0324071819307f205444a4876d12a61d02a4fc719017a0074a4f8436a9530144777813121014af690c9085113a4af47938317297a04d4a5454bd80aa0144854909b20aa101449152bd817202aca605085913a02f405c80ab0a5615fc84294bd29824af2a5ec317062602e405e857f298602ec1a788e7297a52fe0288e6505be3c02a5ed4c300a2531411090a8a57b014474994c520a9421644e80b9017a14ac2bf92bd297a52fc05c80bd0afe014447e90851341531605c80ab026a0c5c0ef94a8a98702e4055805300a23af48378135233e43cca60c31703bd52fe02a805324c2493c2ee91baa97b02f405d805500a61b4437885fd0e2a19baa5dc05524214af605d80b900a6014418286d522520d32473c8f70382239a3ffc7ff2579248e4a888790382248aa5cc2df22193f7e09a813b1fbd52de8878411223952d64ce81c1125552ce84b94b1880a4292a57ce81043e3a12a56c053295a523474a54ad80a652ae8768e81043639fa876c221045243b2a54c05321e63a4c1109124a94f158438954a5a04238f41109010924f22044c281c1124d4b2626b92c90985528e89982211d49451e10e8219228d528632793e705a9527e00c800d0c9a1c4c2b39092a93b014c02882c90615440e02890811dde04d4881549b8c9e1752a4cc2191e51525e02a8053292b16cc2fd515780aa3bb410c91568fff1fac3ff52db8326065496d52d9a5b20d5aa49c6b50d7207da3ddc56103150ea6237843b08520ea43dd87cca9234aa41f4548f89160fa2a46d0ff043a43d2a45c0c10162077aa44c0b1015e19caa43d2eb041904760c980e3023952161c986ba8d3309cc10246958d2a1c3434c5483833204723b5c19301c6057c097876aa9030704a3fd31d0dcd51f62438393086d51ee9de946ca8f3014c1078021018951de422880d0b8951d636286e0a8e71b6c35d546b8c8251aaa38c3a128df16b42e2546d8aca168aa35c39f0c361712a34c3a127c1519e0c38185007e026aa32c5b30b99518e36d84eea8c3195c2d8862aa8bf194404a8264a8bb0ebc1db802aa6b300449ac545b8c860cbc0fd829b04ad5166020809ea42b1b4c89449d5902a1e2c115490193e202d4010820d13d225cc18e8901120651644eb490193e227a44b9831d016e02d403980711202475490a866d13aa18a4910490193e202d44f48973063a02dc33680b500420834a2c92210cae2402a2cc2032341513e30689d893e327a44b989f1289e18344ef544f93d225cca2786d113e2188c4fc544f93d225cc18e9129289e27b430e89931395513e311831d225227a430c899313995136368912893d327a449054498fbe50fe3f584d6a78f155c07f9454a77742e42e753af83f6172a849c10b05b53d5e8498f5708763d42849c43d0882424a98ac6d10de14afe1be92f8a10b045484251858042083289ec07300da193423351298e321bc280cc0b7016601cc03786b10afe152a800c1d906e13e56a0b858c9bff14a4a1f49e993d2242a46bc56311ad27a6471831d200223244f4899b046a18e4162832b00da007c00780710aae37fc7ca81650216406285cc6b705a940062b090008fbb1f7485ac7e7098540063a790b69f6f191c3894f738ace119a7b2c64528b5245e2b0807300de151a472c647111716cc2e747fb888e132a18ed43d062e27e43fd888b063a238a46bc6491ee522f631b88d6863b242c4728917016a0084106836506ba0a4c4c9944d1f4e18c4328831d289e25da18ec6c90df601cc036806f116e22bc45e861511de16b4422884b101a0d2c2e2868b0886111c7db88f3063a3d927d3c06d00e2099a4c9c06d00e2263a48bc06d00e2245c4c7c64f04cd245e4b9806d00e2272c48b826692ef25b47f68321131d245e4b9861d06ca1bec036806f0c621c44328818712ee278c46085ad065a156448b88110b8a0e8c4c949178d7a20da472c06d00e20982445c7fb119625cc48c888b287a0c5c4fc88e50d9202d4010820d11de212c1a5891692e701b403882b12891245ea2688a700e601b4038826104ce0a4c1ae8365056218c44b6898f1232245c80086230c521a12445c7fb11965134a27487f8e2209923fdc87f12411d3e036806f1115198633087fb0e9d23e67f981611e6521fe18b89f9287a21fc4b98fa7016a0084106824700e244a447c92bf227923e60378071216a02d4010820d06ba50c447c4fa7816a0084106824700e242e47d38eaf044e46127d3c0b500da01c410c8fa71caa387c1ae94311d8e3a0c16f8161114942e6038806f21714afe10e8e989efb18744e949739efa0c5c4fc823512e53f3e7dc824d22c53d967a38f5f05be3d924c7c06d00de3f3c7f649738a9a0cac37d86bd12021b242ae855f131e25cc32290e3a75e1fd27d3c219042e3b0a7bdcf7b049a09247d34f7da87a0c5c4fc887f1ef923e6a2c88f9114942de05b80b300e601bc4dd90af8afe151a7bec07300de152435c944f05b13dee7be824b22913dce039806d08cd23ce35e88f2936b16b42e3496d80e242bc4b6816102ca3fda4b6d0af00da01c479b815f1ee523e603680711ef6058487148f3a62a23be31186e290ff01b4037887f111715940e9818690ff02d4010820d06561bec05b80b3002e01b4037888b10fe159c95f818906ca) (ReplayFast.packedGroup 6 0x3ffe02a80531ffe46c410c916e9fff0ffc7ff500b803a00341e0937707793ffe02991bb043245d27eec21922b1386670c89c091eb015402991af11ea46b2721ce43082a105c92a4e43a49a106492848519fba214402a8e431c3240f27eec85100aa390c818841500aa390c0288fdd206a40cc2ca89c91ffd400e02a8e4300a6405410c900a90a3214470c9003207b017c444500390a2100c1ff8051207a40ec2ca90031fbe2272428c8511c8d38662c08e18a0ab0fdc7854ef38b5a18d42e34e199c323bca811c6b50d5e13d27d9c019001a4a240854ef3893e0b847d98ef31e49386670c8fb387e20b8429b4e938b56171270cce190806127c0299173043246e270cc2e11de6127c02a924c93d70fe492149c9826a22724bad3c9111d17f6202903e8bf317f435785f8911f02e405581de893f0fc417080551c32127c77684150a6e483a24fc49f1d2610541f882e1017a02e429a857f2205127e749840b082e105470c8491092e127c24e83f105c2133444e89c9111e14dc84c488f85c202e4055805500a6014400e800d03b2077c0bb817f06d20d7c4ba8713111e0efc84791a5244620f486a49758e26193432389749393227474984171c32015402889c9026242724e4ce191d26105c02a9036911f18c4324888f13d627242d694770dcd3a4e1708e931de7147428f88989d270fc417080551c3214dc78b4e8b8ca202542354e1987fe0ff41fd83f105c214dc79649e18e26253e00e800d0c92191c1df47498e9210a2495c1c11d15249e05e801d0d8523de0c9942e91cf014c75e8ea9042e3b8a43cc7411c6e384c0b08e348e831d0470c81651cd11d060b3815f1c2d1b0e324843685c31b0c43c8741113a0b842958963017202ac0ef89e1136e3cac097885111ce23c602a8eed07fa3bd2473c019001a042c05d80ab00aa014c00e86ed11ce3c6c75f8eab07e6085c7888ee5077a4dc415f48e780aa014c1fe8ea104363ada428c0551c9a0ff472142e190a22274473811505c204c409a887909f601542978421072e23dc49390cf11e1249e25584c70fc2200449148f7a19e23da491c54f0b19239e170889d10a204c409a8ef310f213ec02a894f133a10844c083970a9e163496b84ca90a30b8477980b90d8602ac44e81df10f213ec02a88e710a2248c09d8421124e0e5ca5a88fd8d9e12aca2484c690a302f405c805110a1239e05c86c3015622740ef80bd00a2239c428c57f20a90b861708051017202f42bf8e6485c33bcc05c86c3015622740ef887909f601540298e9305ba04544a7892b133a52d421090851d2a3a0474683971f66177416f82e111fa21447444e9381721b0c05581df017a408c2bf8e92a0471b0c44e88e7a19e239a779c0b90e8202f42bf8ef29e5701540288e6707fa39724f0c05500a2105c1ff909d026a44624dbc0551d2a0ff4746495980aa184c1e58f1a911f19244f046c3862e1b0c38c86f10da23ecc44794bb00a625648cf49a18c8e17324a1c643275d23ae0288942821f044408792f88d871c6443c8055062a23ac2958421072e0c5c43c84fb0de21b0c3688fb32976530c47e89598bba487a47ec8fd131626dc4d0854f0956045496443158daa0c5489448eb92b223aa779c0551de6495c20b8f189de70ffc1fe8f2e92b31c643a08055062e1bc47d98ef307fe4842475c71900aa014c02888eb1e560c5c37886d11f662564837909b0bba42a2795c115129e1b4c18b91289cb3086410e902306ca453a43cce591e5621e402991bf04424992795c8791cb23caa881c0551e560ffc929509980aa01441ff9099026a445a877c4ab0985433e36a8313293921e602a842310f1428e151835a9c7f01540298eb7129344c4111918c91eb015402983fb082a3ada440c21704323b8243cc94910f11d0647a8fb30e8238fa43cc88910f214444404e3f817a02e402a80511c7e15fa428c8510bf9408e028905f1d4e04d48744fd99cae04cc71e495180a6014475d906d026a43c2442c88512a2267428f894e92a314242868950910b222443c8505110925264a485190a2a25424a4c9850a3e25227d9c0bd01721b4c2bf48f58e82496c02890a300aa23d4268924e91eb01443a0805509ee3ecc4ce8fd920463cac47a892b110a421605c80ab0382077c74948f580a2399418a888511ea04dca5f835f1d25408e3a08fb31fb2014402a84f7017a02ec0299023062a23d410189a126f21b44840c66f0bf9408e028874100aa13dc4ce892b2046221405c80ab00a207040ef9054a04701443a0805509ee24ac4ce80b90156077c44281c1027244827ecc05100aa13dc02991bf1d7a41bc09c88849f671d0490c8e59817a02e402a80510afe1b4c71fc4b309e9254e77881371cb11d0644e90850e824af24a1c94312a638fc028812f1cb1254e0288e871287250c09a813b1fb1250e7fd8131209d22e694488b88e8302f405c857f09c2136c3a091030dda0c5c4a1855f12a61c4a4a1c05500a6007400683bd1f66408c88e9115221e43bca5b85dd12922564a4b8942a047015402881352966248a7d9c0551f65254e05e80bb00aa014c00e800d0036192432683c10cde17f42de86bb12a63ece7478f291e2a3c2c1fb892292a702ec32480ab0ca20af402882d31fbe52b23a0c0bd017202ac02a8051003a00340ef81d902ba158418b94a92046))) (q (q (ReplayFast.packedGroup 6 0x3fc45c41178bba3ae201cc8510bf900d61f885fd077e04bc24888891e1e00d443e8499112a253c9eb403587e217f41df812f09222224787886501aa063c00d83fd07fe014c21c80351c623afc22b845f1e4605a408b80391d5505a6097826d038d045e00d837d07fe0ff46fc8df700a63afc2fe812f031e0354248886508e2038447880471dca4e3443a8eab03c61c8c00587290ef21f643e892ab038a129c215811702d205ac319928c806b00d439f43bf80360ffc1f888f107920efc4db80b901560074006888f03b2114c1de836500a6159c389845f1c3a388410b8e1a877f0f2400d83fd07fe272439683bf1c6214d422f81d309250efe4e483f100360ff41ff801d001a0efc71880ab001a14d404d81d30c9e124a1e4c01b13920f24478483d9d7e3b9410b8eaa8e5b0ffc4db445386d2223a1e4c3f107fe40c400e8075079200341de84530e5a26dc2cd942a8e5b0fc47ee43c987e240c400e800d077a02e405583c9253a159c0ec89b68793007400683bd2062119a0e3c0d5031e11c4070804707921cb415181c68e5f1cbc373475ba82e163a1e4c77d0ef21d6c3a383c902311ece0b3815f1ed91d7e1ad858f100a1eca2b6c64d251114e635c830e8a6b02e4055800d03ae076404c859908be4eaa26ac29f065e0d6a24fd035081610449284493a6c6223a248c5810925006e00d805500a6124484291ac8923006c20b805500a646cc00d841700aa08648b842798d8e13543f793cc822708648a5401b80aa17f4776801b02263c5c13c8e8d09223c542c0805500a239740c780e1025e04643ad877d0ebe1ff4055800d01aa07140ae81671c4e026404b855d0ca21c4c2c98f1908e615b2248c05500a239742fe8eed003609e4746818f01c204bc08c875b0efa3c5406a8493038a05740b384911c4d124e2c3849e8923015424884931d95124606a805500a239740c780e1025e04643ad877d00a63adc05c801900d209cc97e8491038a056c0af8e72892702ac006809700a6015475b8259057b3ffc750427980aa044c78b80511cba038415e8f15111e01540288e5d06be3be40cc80531d6e0d9476e826d05be09e406b8493261a20f40328e7302f2389a249c05508e6124423784931e323c4c4de8539124e25d215ec05502263c5c2cd82790aca221213cc05300aa3adc0288e5d017202ac00c936103ae3c641b2835f1dba3be478a80d708e620f40ad8e72822701544128f148037015478a801b104a3c5a00dc0551e2a14d42fe80511cba3bb41f8801d001a227408a812f02263a342cc859b0b2a3c64389801b0ca2193c1df90a8803711cc02980551d6e02ec05582bd003609b413c827b1dba47b49cc8f1c8037435402980551d6e02ec023801b0e961e044ac900aa1ab02ec02a801b00d2402e11f8eca857b02ec0558055001a033c06b8e271dba026c3248365057925660f3827312b20812442c3f1201642a239fc1670e7d2146097889c8a6b01542fe8eed099a01540288e5d07e202e405588851e2e14d41708f1510a253047464851825e161c44445fd8bfa2144854c055213a3c1c78a84091e35427682a8f1107e63ca284dc4091e29425e02a8053211f1b5c2fd505587fa4152428c05500a62144847840b235a423c205885100aa42124bad3d712e9423e42885fd00aa40d691d8417247d400e42586e690a30ffc1fc90350bfb0fc400e800d077a23c44e488510ad20fc400e800d0bfa40c484783c08bfb400c84b85fd1c8d425e80183ff07fa3932396c72d094d400e84b9002a13308d4935509791e22724006801d07e20f0481888510ad20ef4847d0990dda14cc80a85cea07b1ccc373501580aa014435a86af09f13f7638986ed0a6d23c602988f11dde3f748ce48f1a02a0ffc478501580aa483402a903d1dd93ece35c86b309f1272602a89c91c86100478d49c980aa23d42008fb31391386670c923d083248fa70cc40f082249524f0c3f9080a100c92248f5880623d24e4c05508023cb247ac3ff080a4972428c3f10176386442889c911ea40541ff83f90806425c8479241242e169c4f09292a12f3c3c920508f93924054428840307fe014c8dc821d23f9405642890151391421610c916ca02b015472148f58e3e1c6c47a901500aa423c8fc841523f5405638d871f07fe100c84791fc91eb014c47a83ff080608748dc48f5843a23d24e4c8511c3201542008f1b13920fc405d8053202a3aec79283f31e1a3c3c75390970b4e1c4c4a792932109425e0298ebb0e3e1c6c8479085842e3b8280ac05508023ece1fd8f289e1f007400685630779272602a8eed1de20fec77748e78c961c4a428c9c91c3221441f8801d001a40548428f2707e63c3c1de90311f661c7c38d88e7211f02ec05582bea10b214470c89c9202a42141f885910b26423c1f99096a13340c47d950978e2640c4788508fa02a27244288e19210a3ca278fcf1f088238aa842c3f1003a00341fe83f71e163c9c1de90310b263eca80ac9c91c3221441f88055003a003478a8f190b26421420490151e0d42164e480551e353ffe10b8edc9393386402a80511ffe102c1fc924f212e16544e49114a07b015402983ff22ae46627ffce191ffe164c2c883f100aa014c3899031206a0ffc8d2821922cd40d602991a7043245a2818c01d001a0f0432683bca02b0f041de864d1f65) (ReplayFast.packedGroup 6 0x14766c3851d1a15539e6c3852114f953962d885e2a07b40f426354e385360d52a70c43108c1537e242857ea2db153c8b654dda4ba448c2c39264a9b70f9c2fc54d98d921b1462154d78b62195c31654d58d7a438aa69c27f01b60aea9cbc06f272d301636486c7180953460ef8186a99f030c05882baa99b06140c480d903bd08fe13f823ea9970e1421b54bfa97e18dc31c8baea97f2f843228d68a97b52fc31c863317c92eaea5e86370c7218cc5d554c98e1a1bba0e7c1cf06e5531e32393eea98b17ec2fb94c389160f9a908c64d242153063e987ad06b552fe6f7863f17c152f6a5e8d650c8a2f72a5ec63d0c7e2ea2a5bd4b70c7e18ec5e854bb8d923122a5bcdd50c862f7204bc03f012d52d609284f8a9671b642dd86baa96300fc06d8096a95b017c0a353b78d7a4eda989d3130dc952a694186e0a93f1b5c35d54518c6a5142a4bcdc10aa2356aa46c64727b117f632585fca83f18d4a0f946ea90b190c3e950b5902651ba818c3a12062204e85a8812a90319041d19416a8ef201c3d7547187464f82a31c1ff0bf551860fd9284a8a72d8c5e181151449514631c8b86a8934cc496b5437846649529ccd399102550ce2aa8836a85f0adc34a4ad38a9e2b4aa16c7a910854bbe2d586c525dd4f462ea85cf07724f42998d3310d354cd699a869aa8571ed499254238966518aa10c0dd27020adaa0bc6c1286d500603a8174a7ff1fa43b28146a7fb04543f4876502814fb630d9030a7cb14b496f53618d8a4d821c8c39129094f6638a8690a77f18d49df53cf85261a6a9e6c487018935566aa86430c822ea26aacbd10c8a35529dfc6390c6e2e9a58bc4a909892c5658b93bf162a154459253bf8aa6156469a4b178aaa153c2ab8b16a7672cbc2ac8d3ea75f32dc2ac8af6a75b06ec42a53a38526098a9ccc7e709954dde1c985bca6c706cc0a053618c061b8a997d3e509954c3636b85f4a5fb0e2c2418436a5af121c33952d1a54e171a964c6d10bfd4af60dd81b715154ae636b85fea16742cc57d4a0b8376282a95ac58d256a1b82956d39f0b414a4e19b912092c7006c4b1495f8036257a945c1a9069946fe31d91bea4b712d40155257a65e1b9292ac6352759494e2b388450fc24efa927c5290da613ba911c4c9243f1f9c409521983ea173a4c5c6c513163c4a908c3b328c9482e28090e2a3f7185434251f9890e19ba8dfc61523771f4c8dcc8450dcd46ce2d991aea36316ac300863b288d46be36885f4a34b045496850a98a2a42a2412c4b70d7510062008824a33f12dc09093dea33b4f8442251758c6a336a8b8c71b0b4545be9e784caa2db144c2655167817e077a8acd2b50dcd455e32b8d96a29714b42ce5033879640ca898c3b508d5448698e9274a2330ee42e95117833e03122fec2b10bf9445637c93d8a21f18ec385510385464fb2876c27f057d435642286e0a16706e452648ab803622aa842c6bf210942a628884fd14b142762838a6ea10b1be431a85ad27b14156145866e910f1484a40414f832a053a1d4c6c7110d0de61bc83a8a06b43b4a464e1983364ab247ac63511e927862029054832f278470c4153832e054a818c63528e140663019422a0170a0ca164fff8956514a7eec6490d3508ee13a823a906b013c41a42ef83de0bba2cdc46f0b353a2e2b38e8a9e571b4c80c4f198342049a4b7c63512dd3c4e31994609e1f153c9fe4edd81e24e8a414c0c910513a8635e928a9bff1c5c6ff48bd8c8a22f2746c6fb1241390e22d825d1c86026c0098015047e030c21b4e43815e02c411f8029086d387624484df21a537e624d858a8e671ccc93c4df783a651b24aac52d12aa0e8c4a54d61a4fe094a4dec9bd28c127261cb8420937b20844178684936f181c0fd864327fd1e1e1408212845b181c0fd8643045a4ffc406878685df0bbc108499d8c7617124c5d3b30dc9261635b85fa8d471a2c35186e686171ae4185497586ca124a34cc1e70d31221e255888692b35004194832d15ed253e59a832d190d221e443850128a125263f084c491eb0e8c4b748f1917223c431e863b1aa923c645c8dd50c82359245cc6330c6e18d46ab489b977218fc6cc48878a0212ac26c47b38f6650cc85948839136220c2808886912b1b2c3638dea8c432a6c53483a314f1185e36d86d907d5182e30b860b0c423742447c3ff093d222669386571a59221636c85b30be921f6311860d1a49100643e8400904b21f479488251e5921f647a8e4290eb18943118d1e90cb349c1cf8d6290a336541d18d608ef3180430b86151a491cfe68f94211a311cb655c8abd07462aea394c05f155d1c8e0d593f28cd71aec42986698b7600aa2fec71d0d2d166e1bc843b085114d60f692b88227252410e8112894f0adc32582be892703740eb81df056e0afc248c5650e36239a229c669018619aa1e4c281041d0efe020809684db019c071819325f1078e28185090a1e36120e3c6410b8907160e289850a0e26020e2c5130a02267201ac5670315006e028803500363cac73041698632045e16482d88037006c01a805107fe52c201ac01b022e0fe41ff8405006a490a08bc01b006a427201cc6b305b100d601a83f1139223c400d85fd00722274098801d001a0f041de903102d2045c2d99497212e1bac29941698dda14dc2cd8e8e822f014c79481171316)) (q (ReplayFast.packedGroup 6 0x1ccafe93d0abff02ac05d82b6abfb041c0ab8188ab6356c421b558f82ae563a120c27f048151ce2599472abef030cafb50538e1e414c1e241a7834e049a118c29b04614bde05f92f6a0a71c3cafa864711164e0c82955fb865e57e61948b7aa8334c14a0c5383a9124e0aafbc0b1056d57d638e8647294d57ce1c2802aa0a7191c3484e49a0a6401472481351fc157c61588268abdf144c51a542fa85e191caf3818105b257b635b85ceab4f569c6b75053abda398c09d9052abdb04bc0988e90abd71c74158826306e657a61448244abcf191c9e454e3865e538aa6fd4df0a9157961488672abb712241f455c7ab8e2f9aae1cca5066e313aa17c647285e174c2db86b72bb601b44b1950d2b85578e35e91baabc30b24a3955df88661182186c30d060957761fb8f16ab37158425d81572b3612142a4559b8ac2566c2a2843702ae4aa2aedd42f0c8e16d42e955d982aa1512aebc611173150be323888b285d42a68549026abab0cac1978c62ab671b64add86baa85f56cc123806d008250baae9c337194150be32395c5015602ec05e8673285d57463088d26ab9f0e0cadf55cd83824c928c4cc63046a33b28a3d1891d3a451c89640f581ea1aeaae5d5031b7637c42558639282d571e6f88235194953b6a7695c6ab930ff420b8eec904b1b6c41255b38c8e56cc020806d00365712ae3c61317b157162e786b70b6a16dcae1c2d92b83041c01555bf85960b3401550e38d7a536487155bb859e56eaadec0c107d156ae259959aa31356ac8c455bb85a200aaadcc6730d2956de8f98f03043a468a8c8ce6709a63c6a771cee3232208a475e4ee3843e088477155b5851e083a691cd23299956ce02080950c8e0ef4ad8c5b50b9d56be0ab8548ab5b153c2a88d40ab57088c10b8eb2ab530cdc1949120ab4b486412254e98db612dc16886baa7af15949eb451dab4a53a428e416982d20b6aad3cd33073a368aad2cd331b4614446e650a9a11204c477f4505a15214128c4d189228e3b62ad0c0432b420ef2ad1c0951ee556861648852ab3f15949f140ed81da03bc35d559d834a15fa691c1a5030916962b385a490fb21f469186111a5d566e2b08542ab33077c0c1559793ea18444ed55958ac24fbaac9cc4d066e328aac8c0f309e9563e25d8544ab1b18f49db558b8d8e1b146d855898c7a23ca655c09504cd29262b293aa89ff5624655851909fe2922ac4ccc5195214345235583ab061404ac1851b149132ae52185031955561e2448422ab0b143c53c5583998a143c5235581ab02145c28d8a16ab032e542918a18aafb2efc28d8a249aef35dc28b957b8a36298a6bbcd0b0a4629f2537c51b1551142e2858d770a2e148c5374d778a16342c28d8a588a1714042858d0a943735dc280851b143535de5d8850f1431343e36b85f69a0f55f4ac0957a94ef29dc55485190a06343a53bcd7714ee1434683557faafe560453184ff1511560628c85031a2555fe6858d7d0a1a29f2abecd7b14f61434684557b94c213fc5435387977a2f042818a2289df13d49c384eea8d716b4a3548cf8d92313200dc01b119d55e611984270c5d55de1c183eaaaeb16b431546058c0a379aab9d4d90dc155c608a9082aadf1b642fb556d8df23672ab5c569257712ac95d51bf8d7e46faaacc3a32ab155a629385a6a7b7149c9ed55678aca169aab2c1fb11e9558e18c82d4aac30c5c1b8555f8da2557638b852d0ddd556e38b852d0b4d55661d08cfcaaaf1c749628374aaab1b5c35d86698b7219a2aa9d4b30055554628d8a94aa9f1b24a30c5ad0c6a5182801d0030b8d50fea1f8842a50718d494154618c3a5182aa6c64908d5552e25a85b9293d1ede1d1939911e91cf63db873ca007204480149b583f626d437352838dc226d694189b494ff146c2808a7eaa931b3c6d35547a43e23d2aa2c31305a95416a828dcaaa87159ca9c554187423502a9fc7150daa1cc2a9ec6d30a564b7aa9dc2a32a751bd629586f4aa77186434254b7865e1f925e9d4b70c6618e431a8bd2aa7319249f7462d8b5a18b2a9bc6f9254e51ba12ac2550f2a2052a9ac11500be05142c788098eca20225eec2a317b954ce2d886cd0cae54c610185e2aa5f132490f946ea77f03f42654d55a77e3552a96cc1f14e604546b9550fa72a0fba85ac3a32169340614794868a0b1414680850914ad3436a878d0d0a06296aa95c0b10afd54a631182a30d451ffe3ff858aaa4f0a8c5be5525884e12d41ec8394aa4719341d985d4a8570cbc0e0942b0e155486369951f86261bd2a8ec6470b9d546e14e8684aa3312d435d55178936188ca8ac29d0d454cce3f093330989544e2138460aa230c4c972550f89fe146453f45058a0a147c537550d82120b62a85c6f10dee1b4c2975509a9de01040c45507853e1a12416c3b70ba11ea63d4882c9a9b15546a655058cae370aa81c6f91be112162428436aa031be43e954ff909620742f154fd8b6653d2a78c6d729e153ee147820ca9f30f8421154f78b661742a7ac3e12619482e363920aa9e7191c2ea54f187c217ea3f2c1c106b51f56288839d092e130c22687d50fc94ade95b86e49a7734ec3228637177134ee69d8639174553be0c2818901b2026aa76c60f17b553ae00980290779504e2d99412a9d3144c28b851b14b55076a0e86e29137226c31986391775) (q (ReplayFast.packedGroup 6 0x5352b58c3330aa61f4ab57c59d0e221a42b56c3a328dd47ee31d91faad5715c42ce45a183a61682b54c4b100155a9e97985c49a8718ec31e8d42aa6f18d4a9b531d8d924c72b52cd810a4229d2546c5130a362a32b51c5130a362a42b50c48b08455a7e28d8a80ad3b1b641874327846a0c9aa98c6cd2a615a6eb2887870d2550762d886570c1250729d1c329066e49ac1aa823327455a661519697866e5a5637d832925195646ac884eead27010c0b45691851a5a3e10681ef05a95a360fd8ef2ad170a34a434723a74e1c8c2a1514186564502b44d3e121a90bfe35d85ff25d60a3417f820cad0f00fc04f5685865e0d52b41c28d05e6521ab40d3192cff0b2c16a563d857246d6327888aa35b193c2e7519381fa05a289cc3292c212096412802a9f13080cb1e483d907a3e2410e821922a13e2689c82232325000e8d691b5231a000c7c4567d85462eea9f6d3ed0a2e52a2b3dc6c911dd59e62468290acef19342ea567581d603bc2a2567382ce057c7af56719b5e2a8c2818d94a49710cc1ca51b7832203543a851ab85160912802c6cd040658c27fad26b066e1cda7f8c6c10aae1f4a7f4cfe9235617648db4fe98bba176c9254f359fd23cd27a1cf431fe205848024fe99fd205847fa4de79bce184430e86231b9d379e6f38ddb0c1a37426f3c6070c32379ab37c61f1bb546168c280c485230a44337495392a604fc09a9082acdb59b409f813520f959b6b378e56ac8f59b409f9646acdf04dc770566d9d4e04dc728566b8426083c17d92eaacd300b401b8eaaa06f40fc1ff9036a08f06448234325858a0c92b33c1ab02b559260d7812aac1f5924b078e3caccb01a40338f60acc71c5c2d3566183da0a1c10654cd842602fc09541a7a99a06840c240f181e2069a241c48307160fbab2fd65f19c6294c0dc8b02acbf597c59f81b71529597e0e081bb1421597614293432521596e9d885490a8a17441c2c3850909162e24084750b155966025804d05d1166e341859b2ae9595e1b7870d04c5180e30185e4acab192c131565381d204a2b28c28f0425593e0d6812aac9b15cc2ce564b8a36155ca6a561b8e2e586a37ac6d30de94fde2ab80ff09954f3e18993f6a7631ad42a28549072612129c3c7e90f6a4f3c1ad52e5a7fe132a279c6b90d6613ca50ed2e5143a144c50c4bcd977a2f3428a8a22a5cb148428d8bb2a377286c9c347cf868a0db23c7c6550bf91dbe18892e48e930cb43e9462d86224e2a23dc81f0c5910b61628553065a4ec419b876f26160c92215c6bd0ab20cc48dd419f833e056a11ec37d08ee013c03581930e91001632486510571000e314827108f610f4216824b000a000c215823d0f1e1f3a216c43d049618a406b847b085a020aa87d2eb0421040e17783ef2a1e00a417d8210805f00bc081436386c61c4ab24c13b026a3f5ab23c13520bd591619c8354a41f483c2699082ac8715443e956418db626ba317c2350c5d37e62a88df8ac7f039407084c4ac7b0b14172563b8f0a1e6417452a7a54e071a989c54f0a264c4ab1cc131025e3a52b1bc557276d4fee9fd85e4ac6b0b0c395563389565106a2086e0ac630b1419b82e48c5b18b41198262ac5f1b64a4e562d821e0ba2b15c64b0d1e09a2b14c1f30489589e2f895b4a297158c8a5561b8da6586aafec5612bf9169604a85a4aab7158caad55758c6a55d2316c6350c59589638f8df6a233194488c56238e2a3f72a37c63528dd414e2ae9052ab1f1584ac752db8c9e582a78cc0e91e31043e025810e88cb063496d446388ca1c4423148f780ce23daa42c6bf290950d635f9434ac430abc15480c4ac3f010c959810aac3b16e41f3561b8a521bbab0cc2a32519585e02183bcac2b0b3416b531da63a1b8aac6c6092b194cd699a8690ac2709a413382a90489577605f80c10cdd5346037806d29a111a6036807308d1065e0cb8f0d2bba3cb2addc12109ea576c2794825ab762092accc06f00da02a40599598ac230cdc1aa560f827604bc72b56078ac2581a2f7c5ef0d7558360e993a4a85f06c41a652198db217ea00dd42f2432006ab05c5b70b9d58260579166ac0f26ecacd802aab87570c67952198c8e099c90c95a6abeb16dca8e55f3896a0e52a8cc6db2a31572e8bc8f2d04324702ad8d4890d2d569e1338269055609123ebc18b030e041c3eb53d38592505200dcd4f0a3a006a69ac5211a69450611a8250a0a715c49fa401b8036353e32393d692bf1bec37c8ca0889b57dc34a401b8036257cafa8dcd13f2414ca17844d0c8e11ac32383b92b8911366d1854f0d822f9c679832f1a6635bcad38645092e113421395032b961f4cad5856927a51f5e037802a8fab1f546c285511a7d1f562a785551a9d113624b854f0faa113435387d6803750bcad8801a9f5f522434a401b8c8e222c2e786b70b6a16dca86853705b23ebc083801b228200ac79688d390de017c469513f9ef647247cb824f227d534605480b329a1575ead68d870aaa3542a76c0732be53ebe7d785cea28353b4aeb4faf8b6e090c7c0cf81239e3ebc126914e9f033e04124824f1f3d3e067c0824b22815806add9472abff153c2c755b1a0a657d4a1786472bee57fcad8960508ce57fcb0080152b89581605480b5056d580e06e81deac03173c2ea86b72a1a0ef2ad8c6472b6258042da933cac03) (ReplayFast.packedGroup 6 0x229c452886b066e41a4098901282a708dc05a80b3069e005c05b80a9230a01cc00f800f004201bca1e826d085e0c544ef92771232054c9bc85490e2a16442b0857f03ba4da408587bf0c3e23b4487897711590c56a1e80b501660d3c00b80b701524614039801f001e01bc2eb86070c26183418a85490e1e15742b0857f03ba4da4476890f1122042c4bb4315885e02dc05a80b3096615fc339955d12ae52344ae426d8452088400b80b3016e02a405a9185046e01cc010806f0a96151c93b87110ce6277c13691950bb24632136c0a9016a01b401082bf2b4e0ada11bc315063a5134480414b844208a4113912a805b246c001822113ca052c3168049016e02d40598017015201cc036807100de4614a1e831d23363e1485d91992302419c064802d08ee0df411c823704d908f623b92be829724ec4f280030452088402480b5015201cc036806300e200840a6891b02960adc46d823522fe47348e58f932392083c202847706fa032419d83390bae4c020a5c0b5015201b4010814b057e129cad3414d816a02cc1a6414b80da01c4132864f0c96273203dc553065a1bec0dd94c080ef052c0a692f8800702dc05a8071004201dc03d83d7041e000ca9f89e513b2246c4c988db046a19cc2ee400387ae1db403d8077047a1b5400187170e61000e36a8315016e02d43368003227a1c3c3984003804202d4107800313ae24d44dc89710546126c76f4003800623ec760400380e217740398fe900da176c2ec80028bbb17742ed85d9230517768ef85dd230d23ee2ee8f1c8edb0f5c03d876d2a7e27e2442d2ff1e6a057c433c1651ee11db605a80a9057e0c5411e43d780f601dc05a80a9110a1db41eb88e500ed1db63b6899300e254fc4f2891b11b608d4761829b12760c44762476d816e02d433743d793260aea03dc07700f61db41eb483593260ada3b6c0b7016a02cc00b80a90eda27a44b991850cde17e23b6c9932c0908f6a2789ec80f701ec05a80b306a10336036807112b6033470d82491c410336125824d1d3501ee03b807300da018c038806f106a23fc433890513ca24eca1e891b11f60cdc7378ec71c463bec76d8e5b046e08e4066847706fa064c071823d014e4be43b6807b02a123fe03b891907af277c05a80b70ce6008410a83d711fd246605b80b52366222c323866e91f701c40378ecb134639ca1ebc5dd07ad224645d8613115920d6036807113d2193c13247cb8d6626123dfc06d00de060c47d88b712ee24523c6c06d00e23cdc79982491e7110be039806f0d623cac2ae854887a7129c348407787a601dc21789c513b254fc30c89d68ed33ad410d8e9e885f181c4e943d380ee22441e983d7816a008410a80b300e201bc7578e6b06a24d4c75a43d38bba277a0a9c0b7016a420203bc077016a02cc1a8862d069901de2eb889100e601b4031807100de27e448c943d00ee054c82483d31c2a39547328e5f04ea11f41be8e61009e033c9aa4153923250f403b80b7004602cc039806d001e01c4037842f07ae387c766876926be15fc387855f26d20f0c0a98ece8ed301c40398ecd00da387c011800f2abe0f043b48ec887af175c039806d0046003c03782750642385c73a83d72abe0f04738876988c627843b443d780de01cc73a837d08ee013c05b80b30152018c9af857f0ac213340ec83d71cee39a43e291b6885f02dc01180b300e6003c037878d26be15fc387855f26d20f0c217478d8046003caaf83c1085f278448743d3923250f403b85d700da01c4037842f1c5e39ec769832104ea0f4c3df878d264e3aa21e9c0731e420df423b83d307fa3c9a217c5d700e6008c007807100de11f4269842f1cea3b3419082750f960f5c1ea837707e20f0478447cb80e601c4766806d1c521efc3c693271d4510be2eb88350f861fe4269847d033215ba03bc5d700e601b4031807100de388c77d8e6f1d8e10bc72d80771e0110be0398efb00da388c011800f085e557c1e089e11dee118c3b4c441128d10be0398efb00da388c05b80230166003c037935f0afe1c3c2af936907863bf40a9c9e1087a251a03bc19301c60df423b84d31c3220d421787bf0f861da43e592ab02a605442148119046e08e403b807b021d246636880b7016a0c4c37887150cde42e48d749038e1a099244bc0b3003e049430c861f1272240c44b891912ba0cdc9b48e5b022a26aa4e6ce5d1399271e036807104c2236430c89c711aa08d448a48d991b2278c11a89189cbb18644f6495b9c3e3a641278ec2912322444ad89f893470c8477c495b80de01cc05b80b30da2268c189831d016a00841068eb700de39cc0388ecb0166007c09283471cba3be4190934691232244b63860712b602d4010820f1d6e080c18988faad8f181c4e656c587861082b61c4b30a95256e0378073016e02cc4ad89a38de21c3c38b935f0a8d256e05b80b500421b54339821511ff3c742ed8eb69123276444889c50c3e108c4ad4891938a02cc00f861f0c32256c4eb953d024e268c4488eed1cba045437593cf11fd4f4632693d0ad831acc16a45cd8c9a1732b5fc64b27dd5af637c86370ab21f4ab33d66715ca153c57156678aa6155c63b53a7804e12e49d38cc7acce150a57bccc70aa62bdaa54d4a928dd5aee597854f16795ae62a9854f164d5ade13396b581b60262b59c6f90c66))))) (q (q (q (ReplayFast.packedGroup 6 0x1de4697490587060f9a481d66104cd2406316878691ff4bac10748f98ff215ba476c4370abe15122f9c5eb0be61aea2f7c5e90bdd238e3ed84a28ef70fcc3bd48d986523fd23aecf450eba384a46bc1b106a10fbe24583ee8ebb089c799411d840a1d7408e48d581e603d2469c48d0cdd232e0d78126919302bc058867085170a2c96b48c191823c341ff924091830fcc1fc8f24917b28145038513141d22ee28d85211afd22de114822322f122d66758c9f066e310a458cc3d19d20cdc64d48af89ca137435d48ad97222d8c19b8b7a915313a427692ea914f28bc99d8a52914b44147438139209d180e2d58602914704e409e813f1fa1070e06881c2914318445ed4897912e09341248f4e912f3d24125905c912728745e648918ac25762446c56708c1221679e902c8883221481c84411e812216223843b1e7d0dde1bb94108be3122cb1385f100520fba428c8511ba1220e0098098894b4c84252487390e6456c8d082191de921ce439822104363a72439d12d044e3aca437d035295e3a52435c21b04423ab241ec741106b43841108e7e8edb415ca5c90f48e83089c10d8e8088ef529423b8e4d043a405a23bc477043e38ea0a5c83d0eda052c3a0883d0eda052c74d47d7841e0c3a3dfc7bf1646146458447bf8a1a140c58347b3984a320419b8cd28f27321c615833719b11db641e8225044e086c7584741843e3a5a2eeccb506620ca456f449f8df6319a217c16d28b50d3e8de821922ed0d1e1ff83f31e2108de0098029078107763c98252803f126c2c74017895614042624003803e005c11b899303ba007c001862300da01bc0c188c111b225b20eec01f00da01bc0ee80170305077600f80170bba000c746834f0f6610bc3df81dd0c3a22344c98893046a21ba0eec7bf0006007c00b876d068e077435e806d00de06dc3eb88350e8218743138611045226244a6898d06b6264c908849e906b007c00b806d00de3fec7f283211e7638dc11082f31e691f5e00b80b5016601b403780ff1fca0c841a68f3a8f7f000c00f80170eda02d4054891110e603fc0db8e370c3a08a448a88351ff10d1e4908017016a02cc1a394451fd910be001801f002e0d3c3b685dd016a02cc43588a711620ca428d842f114a0d1c16283371eea448409781351c811ece001801f002e0d3c2ee896d10d6229c45883290a3610bc452878da4ea4b3c935442f91620b2474680030c3a189c30888b7115a22ec32389932826519490884a9072e10bca0b434f8eda22a41a7896c8edb1dbc4f8434f921a0d3c4c98937046a23321a7c90d069e1db411a8936869f000c4b9834e8edb000c30e88d483bb0cc4199832d121a0774465466d8f663d0a2eec06d00de005c0c185dd0aae15642a9896911ae261a2eec8b10aaa153c45788d71169165e036807126f5127e3d687d3085f3d9445e8bae869f187449942379efa000a0eec00312e6264c0ee86231395077630e8002803f02cc0548073003e003c03781dd03b2075c085855d0a921ae43b7831d05ad077600181dd03a615844dd81b3046e2504490890b114226cc08a9442846f08dc2b080b5016607740e98023001e0d3448b85970b2a01bc03985490d721ac400f89bb024e00841878493069e235c34a83c50786589c212840112cd0d3e001834f0c4623621a7c0030dbe01c41a7842f04523b42217c6df1436220cac1850f053e36e21a7c0b3003e049c03891cf20e63b0c09c8882846f077405a80b303a601b4038849304c107762b090b6802f005c0368023003e003c010810b0ac21f5a001c00313f1053e039806d0766118a066c6490d21000e007801f085e000c05b8023019a0fbc010949126d20d3c05a80b30a561c6403880a903ba01cca9e806f0e1e4d7c37a8313093e083c0a789df0c1a08dc77188d9137e3b442c28e82869f1c6423c40cd8bba10bc00180a9019a02cc39880b700460f9c0ef806d004201bc1a7944b016a01c433644798e1e5342066c5dd0e6202dc011800307ce03341a7c6d105920c4c0a6830909ce4a5a066c0b501661cc4010820d019a02a421781dd00da01bc11b87411191053e05480b5057e003c00f810b016601b40388021132609941a7870d024a08341a387bf046e225a066c00f003e042c2ee80a90e6202cc21781dd016e008c00183e7016a1db40668993069e053c15f89c6829f02d405983470042083400f8125001e042c9bc84df046e053a066c0a9016a0adc066414f80e601b40378e451c6a38dc7098e331c96390423c80cb02c2012c071814e88ef08841149010819b01b40388261019a234c23b878c8edb02cc05481dd00e225b47fb886b1152070445a40cd80e201b4130806f1c6a38dc06688a31c2517762ee8731862e51322eec6d1016a02a4036807100421774388870f0de20c4c336c20d04ce0adc471814b01991776001842f07c202cc05b807300de42ba11bc221046d127e05a80a9057e129c9f74477849a092c804442f800602dc01189f92c360f9caaf83ee87af1574389437d8ca24a220a9c6b30d6e17d2016c405093d000e001815300590d3e36a80b5015201b403893cf06260afc48186f082a7054c19dc2c92a890c5647c8fe682cb3dbc85581651fe509b6036806f030602cc05481df0aca4e5a11bc01f001e042c05980a903ae01b40378885016a02cc1a3943d1152) (ReplayFast.packedGroup 6 0x15742b98546a30b02fc05681ad03424e2497b4f9b80d201947cd43bf8e36158c34d846701b60efa8c1c64f0baa4b6ca2e51818aaa0e8c9cc89a2a2ff1acc35b85f6877f119c1df8460a2f71afc31d8748a2eb0cdc9c29004a2b71afca9b479f866e1e7c87051598a3e52b28a5c6c50c221b8a8a1c61d168145062d895309fb7390409c8fdaa27718f431d8d5aa26f083c9a8828104c144b609080faa257576c81150bba1762c0a420c43d08de210288fc5532759444619b8854a20337cc1518cf2a1fb0afc13050e1866e0c92868cb310aa6361a85dc33715b5401e803963920ad42e685c90fd0cf2447a85cc6810cee440257cc0f7258e056a57bcaf70aae153c57c50b59b42153c6e54d358a3634d2857ca8b0c6a2a3a855c6351ad133768ba8cdca13b07040db8ae4a12337bc31a8ddca10330e431a8c44a0e741cc54d8635154d41ce31d86331531282e5058cdd167206dc5475069952229440dd8a0c96173ba48aa82230432479c3c3919695e72bcc0e08b0aa0cf0bb41a4505ba0a615c40cf85a2a09f414c2b892aca0931acc35c9628a073331c2a450358d9230aa816c6cf189d406631f95069d971904765426d862e09b21a3c3fd068d404e21993a6a02318e48a046038d8a180a0e1c18f03853fee2ae964c9ee300947b845a18e3e16823bdc4710ef53fde32892d484b30964a694ff580da4d2a7f9c64927253fb61589654890f121c82a4fe98c9657c27f3c64927b13f9638b914a93e305f44f84fd180ca59927d8c6c52b193e8e32595ea9f271b0490547dd8d821f727c4c64b2b4d1b0e36195949f0b18d485a4f7d8c8a545a7b8c0112b351ede2aa87b69edf157caef4d078a16341a49bc5632ad1230616794b28cc30a04a14430b8d620c2a1fdc19d0cc10fd649b88c108060fec1fa8f0a926f24dc7b7840f080e3c527b7d23b082a3c1a49bc93724793d962b1864d07661182379c7190de53d3e14682129417282c0dc81c115f9282e5058a4e9e8b15441d185132d113d0e290915925cd3d0630e8d8a9e7f4674373401f8aa2007a79ec3371e2d3cee08a90a09e731b347c44f378e3a0ad41e24f338c22080c11740898112037a795c42524de108a793c9b728ee4c924e5c63d1395234e2d9949511a617d2790c1c10a2a248a469c28f11a53c7616187849e2f0b149694f098d824f2a780c71f2acd3bee14288d29df350fc3704ee3a8361b8a769c56525953b361cb93be9d971554a3849538d82254a764c1150a063f82763c0ff288116862b285a09d8b16aca984ec38a1e55c275ec3312c313ace19887f49d5f192c9d547338aae03fc3998016926f24dc9264ea99bd637cc32b8df09d4718d43218b8a912315f44484d71866601f42ac927f04ad341635f86c11a0934362dd82449a070ecc4d0450d9afa146c54445058a0a34346818a710a1a35c244bc0430781093e12788971e993a762d9949e89eb13d407484ee9d3704541744e998c1a54ca74bc11521113a3614182bb015a5012379c31705aa1acc3794e87854647aa741d2eb2b6939fe37d82c50f0939ee025804902890dde02783769ce706bc2bf4e7189fa246a737c219044e46a2735c4e301e139a663a849918cd399625586c72881032e72e814a8193032c0648e829cbf08240fb4e5d8d1e1a343894e5589c65922725c6b705a20b3ca2e89a095bb1c64ab04ab395ba2ad41948ab295bb0cbc1958adc9c8b0ccc1968b789c6b0154ae74e2f8d824cba0e2c1e3038a2262711cf0b087a3c2270fcf572121093e03a889720b6093c8394e1ba72a0f9a70cc013004a042a70ac0af2701384e012802929d64f441e04ddb8212041c3344bcd80864d1206cc0d901391d2637d874896470cdc65a41058982041256fc187007e061211ec06b0479248611a8920951b1fd435285c494ff0e8ca974a6581de496a50dc2c927a6554a503c6410c6e37624f8c0d913db00fc04c473fa72a0faa30dc61d1a41183e9f382d88c1756fc35d46058e7e182c302861b0c1e373a302c60b0c0a376a4f2c575112118162df860b0c09278e28993b686ef0ddc23f930293bf1bec19694d493b343a42e1911093af4f0c2e849cb89361a0a435c6490e3649ea41ac835238a45f410c8f30906b21ac760822722751d064e58741106a275c2c394a293af44dc1108ea88e831d04113821b139b3af42c38eb89397272c875917b0b0e45da4e5c9c71396086487a85872385272e74a85871e5d271ea4c91bc938b0cdc0db931c937f1c7432582b10d3526e6367861d0a0258ca4d9d5bf05b126ae7fe85d093470e8c0e3498d8d4a4a12416c5b3105926260db947e930f1a8434e85572795261637381410ec621324bbc52729f125ce90491d5064243424b8c3e12929254e2ab895292db0a7cb4249698a4e13da4a9c0ff2795078e0f189530a3614846b8495d80e6014c14793cc92b72a34b5247798ef23ec47c182491f45255e386836e92a7078c6d281e30a2a35ea4a6cdc10c76372a4a3c947152629ec27e8a86928f251c53f8a70928f144c84e494194ca299c2898a6a92771ac435c8308926f23042058f16914b254c4524933859a041c16c49218c66535a48dc4ab074615542614919865e521248ac61d1b812446008810729dd243eb5d85570aa63612485c6512b451de63bc91d1049a45423bcc24f0496450a39fc73f2032)) (q (ReplayFast.packedGroup 6 0x1d0200ec017017202ac02381d9002e00742988017003a0714023805100320034085886e80a7124c05c938b280a0dc200ec0470032003400e810b05b201540288fb2803b011c2498019001a22ac00b80b90966011c05d801906a240e400e80530032011c0068017021602ac05c81d909264e34475889c80a715a405c8047002e2704055805303b223144fa889d037252ac7a1401d892602ec05c80ab0e1a249c00e82bb03b20dca00ec0bd003a194421b4047913a265c00b89f50226011c4e0854f0a4206cc249890705d6163440180fd0edd0bae249805500a601442b482eb06161b6c9ef835f0a710bae249805500a214c44d78311241d011e00b89c10a9e27d4290811303661b2493a9313108a212c421884d0fc21e243cb88050b1e2474162820105d6011c088c111033a3dd2175c9c10a9e015429889af083e0e5c7644047899a21a4239856900aa0144023856f09661fe427c80a70dae016406b8f3313b5044e917801711660bac29884cd09f627041f8805500a6014444e8113202a27d4483899724ea1b242a788451096210c42687e1103a1e5c4028495091e19542c592b913b6080c23885e50986412c879858f02220dfc47c87c28987014c26181351399130e029805120de161c8354495a12e565a247d27510861e5c425881d108a153c36486bd202a0154029848f0406423c4ed448f8fc2015402884712a62276c36b84f9095239fc48e447180a61aa435584c505d204bc0988e808227005c4e088b305d613ec298889d0ad227d426683f10226241a1b0c3610e25044e36489970a9e4adc2389313036a06fc4349275109a20144218797108a1f8424980bb0172011c1a8891d04021d2c3e0837f091e4e34089448f8df6124c318870d29aa0dcc19588df05620df44f78df912f511c6249848f092a25ec4f7833d8c924f22100c2c504020cf4172437f8ef611c41bf84c290df392444e42eb80a2229444e801713820bac290851513290bae43782eb120d22ce00b849300a20c44a4e86db0a622296452889c802f005c249871f117e1c4445980bd11ca4cd2459c8bf0ac622ca45fc01709261c7c4358fb71167015400e800d2d89005e2498017062248ba455c10b0edd005e00b8906857b146c07f9180822701540298113057a38fa00bc0171139226608582d8802f005c2b491cd09f6149c4fa86c924ea210c3f589af2576265a437c05300a221bcb368ebb2c8d0bae249805106ca0d744a88e591cc60b7c77f4017a45e005c17588ab113226b2455c2eb0926014c02889af0a1e04547318e5920d9005e27d852711561b2400b89a70c46260424980b900325894459855701fe5104254855d02b6151200bc4fb24ea21143f08115002e0154029805120e2063c10c9060802f124c38f86231322005c6fb88be9157149c91789ad022a2654249805300a200640068e3311565894461810b01fe3f52719c9950926014400c800d2c4a230c08580ff1c6522ae10e88ab09260d94249871f247b15742d1522f80a621ca905c4ab0fb9480e3038e929d93140c8774899892616844618051003200344ca8899021603fc76451fb854647ea455c05300a2417410c9064892702ec055805309260adc0a544938176480c05c84931156014c49ec83d21d63a5410c90f4915724f444e81c1138206dc905864b003200349eb810b115647342968168a407482c32593732405482e05d80ab00a60afc0a55203913a24f405c80ab00a627040ef81c110dd448632b901888e311c41e846098c12480a0c1c09b0305393e0db91209c6f393c0998e369d77014c11182171d75480e36286330cae3b8a8efc0950ca209a28eac64f2b3d3d163208f44a3a319042d592a6a39f0ca487051cd80aa108a185c05500a6014418593dea39716aca7f51c984463aea8d8c5ab0c021712692c6bf236134062a993b6958b0cac1968ac493d727ac6e8861f1a4927ae30986071a3d0d1e1a38f2913d649420a9c6b70d661ae42fd8d0102a5223e4df8874868f223c1a38f1aa22f2d441998ac8a1b3181c93447a99d321ea4342502f8dde1abc2e844458cae111434140178aae03fc00b4681a47248bc31491da862b4c6c130416582ca0c5233bc6770d02480a0afd11321b2057c817416780de445a0b2c16502ce057c7ae51c583f634763ca901090eb471430e88750c4e34728e2d1c52cde34ba8e2c61910e94496892858924c1470e1e083bd0c9a222a7b5c06500d63daa743c6231d0d11fe41c8be487ab11fc1ea51a185360a8c5f151918d7e1b046c750358d8e40d2858c06900ca01ac7ce4f79819e03547bc49478c964dca412d5191049078e0f18946a13f1aec7abc4bb097200aa70fcf571c3e3d54223909ea08f19440f050438b4e06942ce467988ba422a0cac6c52839064e0c98ee50cf63ca20c9c6770cf23b7a0c7d1911e5d06360c68193031e0664858418da08606340ca9050a087411c82143078a6a4bc4183512b8a0256126a9c6bd262d33e667c8d390742354a85dd0bb15e11116222843b0c551616895929a8b0716142c1911c8097012c02690708b07160ca6e45858b0a53728cec1590afa4fd28cdc5590aaa2c1a302c605243946669d985570aaa2c7a514c33316d5289e5139199145a140451451998a06146c6144a27944e306c2878c22a32f497c33c91fca32b368c28a8dcca31b) (ReplayFast.packedGroup 6 0x17dc97e86b520dd436616482f52672049a837d32920de1522488c91119ed25ee30e8ce89223187486c41d7859225ec06e934903ae0c3c0788911024d198634a871b0db2000cb5785a70cc225ec2fc85f7061e4bf435a80f10a9147363638cf78c3a36b245fccf7117e346a8dcc5f90bee1224b0e519b8d2202c4253518386622aca30dc6270c3543ce30e8d5aa1db11c40c550cf8662433a872c6b50bd613e2870c71b019933de45f863719ed143628685010a1e29f286cca9f1b221ccc5a050d58cca0f7c2fc50cf81fe261a80ac61d202938fe37d8e3ea13f15c4a114d718c8a35c284bc50f0a0229ca086c6d909521ad435c9219061e0f1c08684d8a11f042458280b9001942262b99624a0df03c4187475f8412486233fc10d2d3919f633e867f0ebd41ae6ed8a1aa0971be46ec4345868a031280ac6231bb9402eb5c8557166d3f561988ff09f672994a4f44b5896a32a2763c0eb021533d679695cb116e4c6490048139026466c67a4e4f8a363b1a46fd2d3066a1682419c1511a651e7e0d1883303b117762ae93aa82a3303c0a885dd11be319c5898d210d921c7468585570f3e14744ef86310c824b5467f479f9a163484abd8b131a161b2472785570fc2298c07f84cb07461e7a727c8450c3a1b823cfc86b19fd177646f81511646303c2ee86bd093e319c6908b13196a1e7c68b8fd5223d1e7e65a8b130d92127c72784fb0f3e06cc8058cff0c82156430e8d528f3f0d5c3cf87af1f66211c689927914c5402e38d8fb09fab18d46964fb38292414a7d8c5630b4d393e5898cb51c9e298a7bac01d27aa50140d896249c7f0caca4248df91be054460786c91a42342c531851b0e3a18744528cff1a0b192496a48df981e2c8c46f815089e312cc9fa95ab0a6e3b7427b84f107c64fc246fc6c9093e319c6908d0b196a0ca446f851d1a2e49d4949854f108a06cca6a87a1290a19041928ba119fe05245ffc0950ace061a46fc71b0652127c696863511be18743e148df8aaa4dc467f46158e424a222d0c71f26210546699887502a218547ba849f1a42303c6988d0b16261b2431d963682a321d40a885a102a2319c30a8c0f1a1632d428e850117fe344c42290530f4238fa0a8cc670c2a34146908d310c76127c6078d0b0d921b849db884502a234b230acfb10c2a34ca2d0c51d09f616842b88d068c2b21d46338f75065634846078d311a162e8430a86c919fe1b84422880d11be34b27d8cc67065a2c4a780c1d31e013dd6abd8d0a97ff1b8c3648c0e96473dd45ff8f75164631427bacc67066e303a7abd0891dfe04d48854f5383e6090a799c6bf288d3c7e321942a9d77184468c4e81a70a3cf2731c1a10255396605880c103ad111e09a821921c9005e00b8f1f0876111c7144e4b866e070496c8f169c7f05248704e33846a2362711d5bd25e9384e131826716cf036c15f458d8b1a31441978b66834f3b740d34767816602fc3b34df79c320b6240ac0db01391e2e0fd89b7053620543c590d8801b003484f4ddb801a3d5a412c00d1049198600686609a4b00348c149d7801a275a68ec00d1c9526ce00689b299f700347094a65801a2992655c00d28f519a6006866899530034aaa4b05801a376a305c00d0c15286e0068a1a93eb0034ad949ef801a4f0a4edc00d2c412736006960693830034ae249af801a53b24d6c00d2c01269e00695be933b0034aab4997801a4f42335c00d0cd52656006945c932300349a74981801a50a24bdc00d2015258e006934c92a300349de4949801a4a7a493c00d2589247600692a0818b0034062402b801a00aa483c00d24ed23e6410881891d7187445248df913a51ba46ac331036e0d6a455cd2f19fa130c4558d14918b0b1497948c387462c1245fc6410c6a33ea409c5570aaa2c123b3c00d018251ea2adc2330526517a232c5ad1cfd05462d694a9097e39fa071c2c521c20cdc7ba846506ae038c0b181510ece156a30ac6150e120e8c452869f0d42204c4ce48b38ca24fe20e3c55507463d1434f86a11026071a455c49b2481229676590d4913b0e5c745474b8a361d2a437c6430c6a2e6a434c51b12a5200e16182d48ef71dec77947fb8ca232aa3e1c6c91aa51f064db81fb05361dee68e88148e973b2c8dc45e586561fd22c6c32b06522df22c3c6c51aa514e61948d248a0f0cb47d844c39a12556468f44959d9620ba249c9a3243e246a247c3a3195108ee970858e80ff19240f04037806e09340f2807f263e08ea238c00d021257020b3c00d012a477c15582b30ace501c0c4816706ff10c4485435f81ba43b2170c71b0d2102e6104956e80a703a4093401991aa049a00bce231c49003600680b90926005c0298317219e0b6c9ad8019280a4f52029c01705c215a41af800d05b60b5435c935b00a64e7c0bf854480a7005c249835f0e32014c1ba435f802e0c5c249430b9ea63d2a175c69d0d4e51020e2c6a71291044e2558f08817b193c9dd40ab8c9a4dba00cc49300320034085801d8e3e4c1a00bc96313ea02f400e854d002e27040558019001a227448385211d42211442687e1100a265c2af8561013225ec08588c5037203fc2c787fb0eb902f62498311293a59044fa8493062258bc3b780171382141c07e89db2b2e51d442287e11e1e265a05dc4ab1cfd015631e86a280a3087483840478afe))) (q (q (ReplayFast.packedGroup 6 0x144c956929324194ab630e8c9a964b146c592529fa2864a7c1998590a53f1c7494f92a78c624b546aa52a1859637da94fd09724fe186c36494d509f64a5e21183e10c3a2a0a945c5310849408e36b83e1204617ea93fc019241949e61d18cc2a4ef1be4624500ba01630442ac8ad0a017155c2aa8ace92e31b5c4b84d7fad72402c6bf526f8a2606ba906c61d1879425e30e904a8c37186c84b509b80061934b3b8dc587722702694c0bd137e0c6268dc65526b9323e1f380c30419278624f8d1716265ac45d0486f90de2e5c31c8d1a805b00b44f0909b1e0d189eae48eef080a483230dc61b0c4e188c6984c5f98be0ca41978b7698bf2e341958c5e985f371466f8c2f179649346474b9da4de34a431c8b9ca4df18cc31f8b9a963b155c2aa8b1c967f155c2a78b3ea4d7157481c4ad38aae2b4a1dec3bd24d30e0c200461b91ca186a7eec71b1fb9497e194832f16e1496e6748dd917ae326c926c2350f1948be38d8536a41f19a42fb48cb81d2232a8cfc3b10b994386133826301b627b26c0d3511b0103b6076810a9ff718446c94de58b6652541c194c49a9b18446a68de10c6e357a4e6d4730b6e27326bacaa70c7228826a6c6330c7a3572469c6f91bc90d361a68d830aa234f21a6c54f1a990ade37c8dee819b5a8c6c1852114f1006615b8d7505920adc06686df0db20d344698019041216cc001882d0019396629393a11ff610da00cc5b30db252542fb83df0031349644587110e1a53dc2d38d250b45387632782689b03083c14082629aeb188c3088de88523037415d40198db2577414880192d39234e2d986d900060f84a4a82090ba22654469919e9a4b3874469434d8b661b642e794f70c5a1934ad08168856f033436f80030c8e0d3438d90e105c20adc69289bf10d635d40b485cf01d651f48c693349a9739642d142b7819a191c6ba834d05c24dcc38d93310c5a522415b4d398c222d1268ec5750b450d3600180cd0c8e43842ea83b71382548cafa8d75069a48bc7c4434d92be03348708d750c5a0d34ac580030c8e17541db89c12a4617a469c8ab3297e53521a6c0cd21c235d431680030c8e17541db89c12a46496cafa8121245e191c2e786af000634741a680bf01825694133920e87df0fbc2114d399a96184469c4d4b9b0215543088d4a90b718446e1434d90b6030c107834d061d216e001885b0d2a258c926485bab6a216c18743ef87de1a4292dc64700061754afa8994a49b50641e4830ea45f422c06d8fae9b0318446c0520f817e4bdcadc51838906118a882c6db2b7543866ba9096a04b3bc4812813b220916162da8584a12f189cae84d7591ca03326b9d2c301d92a0e84b969f1ae5143e2aa94d48a0314046ba850f14e9140628d850115050efe38d90e10c9251241df50ed970e0cac62c4d398a9e154469c4c5b97120cac62d506fa58653a27a0ca8b0a2629ca75dc6412c85152e6ed854a9ce711241294ab39566460c196833316c934de2ac8d3697b72f6c1958c9e819b0334686c61d0c22374a448c1c90ac20554a334661896622422f4c61112b5179e30e86271d75033631680cc8a9340e4075854889c7249c1b943b5815a54aa180c61d153d0a2636f816883ef281c6ad41af8c3a3642086c2891a19033630d86d9202a1b7c066810d035e19941ef90d50bea19842bd8530835f033436f83010a6206bc10481f70c350c061649473202a186c0d7810d07c203342be895f0dbe17a434a82930cc213ec35e80031fea258c21083972d2619a4afe82d901fa25ecb2f918306b6495c3d686a10fc2131c7a08bbf166236446c386352d6106be08680cd035e4e6c16486d91ce60c3a0d7d0150c360f842fc87cb0cce06bca17969c835f0f842718422821b033430d86d9202a1b7c0d78531021a19941ef90d50cc217d2086c0cd0dbe06bc298861b021a08240fbc66103ee17c421141f78592186c36c80030bea0f6c876802b01da0b62086d015035e473406686df03c641bc333861b0a62179c08686e5109e1ed419a897b25160d340fb82930d1e4bdc1ac88e70ac2597a0fbd01524321b7c36c82c907b614c40fb864b0d361c3c0eb84250786151c22b962a83af004c0eb41f7a39a1b7c29881e300064a1c1808425076a07dc0064301abae0c02876cadf0849043616491cd0db21aec37288430fd604322f3c5e7084541be80a86d9059206bc36f80030bee1a5435a85b920de5a74141928b11da152a837c5bb059241bc97b811f03ae19a2837c12701d205a256fc04305b119862f584228603257c6aa95fb29a904360868cf683af0b6401f8f88835f186c1f081d70db20c040d785e928e517beaea85918c3a2f5a0d7c6d907c206bc98643018d720c0427c41d78c360f848cf86df000648643349693084106be87282f92715033630d86d9000625dc06682c903ae06bc10485f10bd2108c2c885950bde14f44888adf001906be0eb82c9202a0334333861b12ee1b64a17830f035e1d340934279802a50920ebd0150c3625dc066871b000619943338cab1221033600190150e36186c4bb869505c21c4432586d9019a4bdcafb81d722e241bc7fa85690592198427d90ed09521ad42fa83c704f233da876c20905921b6400185f327a61aec21090ed27624d640ad506f8c36405417087110db225dc38d80cd0d2a192c97b82c90bf2) (ReplayFast.packedGroup 6 0x31625a1c4e320292c5e58b86ba95db16a41e3946295872d0c576832b15852d0e196833316ed2c76194832d15f52a9e35e90cf2c952a165458553141112e62dc83db075a12e492549c994e6155c5044891815a2242478c97129f653f215bc623056d186e6ce8c8119a642645df45599dba3072287c0270251135e2b887ec85af2a9c26542b78ab2138c30d801900061b7c15b8d8d1bce34346bc8f350d921be428d82d71b06153c75084d729aa18c45e9809524a612a42558da90dae0f840a986bb160a0b6216bc4e30dbe379c30d82d712ee36a226bcd790df2138c68686c911e2143c6ab42d789c63cd428d8d0d0c36156493a88430fd621143f086c90dbe379c00c84ab022a135c26c8569078e054cb12831905ae03f44e484c6856f138c30d8a8524222c74066834d09c635348da82b729aa138c15b861b00321af434f86c9184e31145af8bf91a3653f258ec0190c362a1436f882d1b7a2c74ab14b2d9ada15546d04b1d8ab21c7c58e84fb1da52c762ac81d309c6006430d8a85105a36f415b8d4d119e4844a7b82d91a4a0e5c07e86d70dca535442287e11b422a9e263855509563512542c4e31ff62a1437c84e312f634a4364851b0c363534a6a85552a462a9a1c6c029071a241a553c6111abd2a1627186111bc115668568d4d09c6186c00c88cf150a28345968b471686146c37c92110ab25352542c01909c6233c8568d4d150a2a9c7fd8557038b146c07f964b038a1b92553d0ad1a9a138c30d801924222a9c86a8b1c954f138c2ac8019119e362a542d0ad1a9a138c30d8019154e29e469486f90aae3e4c54290d592e253f414792a104193536271861b21aa548c6a650d5a42246d45d541c5838a21126abc61d1aad36a630e8da8a15b138c30e8ddc9e6b187454d4dd58dca495c42282930ee250041344d8d8c3a363256bcad7168e2b0c57f909915d936f60018d389b170adca6a4d838c3a36f26bcc4e30c3a375269cc15307b6269a5a1c623168534a63088aa0963b44ac6bc851b1509156658e8558968718445a1497b803225ea686c0190c3a30e267bccf7165a154c6c14cf78a9e155c59d4c278d8e1b24613497b8c2230fa2accd3d0ab22cb2481c6b90d66521c8bf44e3835e33dc27181af137e06bc30d80190dbe000cab182cb02a63e241ed808f134d138e27181af0566251c4df890312f533de4df89031a19138e0d789bf1206138c435897a89c706bc4df84e312070064441c6df1221138e00c81af0c36138c68680c30c96435410688831205138e0d780190dbe34a42714911863202f2271c4e3122125ee8a1897b06624832271c1af0c96006436f8d39236a02f467b84e3063134e669c8d0c89c7000c27185fc9a7306bc30d80190dbe0f840a989bf2ac533de38d933498b7316c197832916e5219e79a967310ce42b2635cc790aaa31aa609d25f21d92ba666d854f1991216e95c8ae88bd3307c6c58bb521323322246cad115ee5844b3341af835e216c67b8647091a304ca5f95d712be06bc00c85e921c618445ed448d8e360b849b99335091a58949c149a18d6e0b2c16688a1932a268242dc61b10b633dc32381af077e4afc38d82e1266a122c69c842309f622827a0cd910a362a7a69bcd970a362a92574cd37164d138e33995e5017e138a241c48308412afe5748abf065a2dca574c33306562ba242dd0f310b5234e5a28ff11b2d216e0d7861b1a1a34e442d85532a4634e4450c8d306662282469d4bf0032438c30888d2917722ec7a050f3835e17a284bc33316f5138e38e81d909c533de0d78d0c9133009c00a8898983b4bf427b4c13835e186ca918d0c835f23940d74c11983215546124b5399860cdc63a49878aaa30022f7cd5b0aaa3642180d189172106be2f78301130e4b3c0d7855521e5245648a8c130aaa307248ac5510a9e30423f8cce30a9e334a3f6c6610966563ca5a45ef860224542a781ae8b8346141b881b109f10c06472830109f64a5c30d459187461f72180c61b130e17bc84b8301259e355400c86df06320d2494f92070a4e47345a943018bde261c30d96250ad215940e993db239a425c35e8591035e0c0467b92ad095649fc08a82c509ae1fb43f887910fc21e1439a90ef05d217046ec821b043e4042967c71b26e14b2e35c9590a58f30cc2898c24a58b0b5416d8109134d2d4623882d88bdf17bc4728b50a5875754afc8b908bdf17bc472895f1aaa49fc3648b5396a65352937c1b1035a13da5a9c59106564ab25a8d26f1229246648c832f06522d4248ccbe906562d4a2f7d2c30c3648442f792c30c36484493f897b122a06bc2898918a58719244c3871d25114afe95f8b310aaa2c8295fc5570ab2350295dd3af0aae155457a4ad39596155c6014ad195a630742a98ad0930f23944c391430aae06ba906d20d22854ae62ab8555163134760e68d1c9a0b1c74682498791ca261a92dcc75046a35a248cc6c912be535493a884524b62464751c63517c12d7693a884f0f6a21144af835524b6246445643fb89020fea5adcea316b618d45ae4ea38c72190c61b4ce59d465144672529f803218744584987930e450a949c6391bb1261e4c3929f1566186c84b920d26e618c40d78f9312ee33da4c3c019253e2acc14986bd12f616440d783010a3603fc0db9257297618e44c3520d803225ec48a81af0376)) (q (ReplayFast.packedGroup 6 0x5ec0c0856927ea320a446c53724391e3674589af12151cb667481e58d921be415b863503ca1e34446927529524a0c422884f072e20843da8ab30f862d0c38d872d0c923fcc21395750caa1a5c1498d288e5b07ec3968fd508562e8a5a1d667149749d442787b510861e5c36483372c62085c1aa488d8f1a079431a86c90df20adc3708845101a2084779946f072e2acc4b190e5111a29147f9842724aa3fc4840496383f62ad2446c1fb17091e360f286df088f0c64159c16905aa0b2c1668f8900da00fc01582b319f60262159c64b015e0acc824826283cb18d436486f90dbe0adc22392751086558c161888d03ca21ac4b1878c817749d442187970d924a0c31a86f901761f0c6bc81fb1685079636f82b70d92111cab186b30d7222347a994a905860b3418c839703ca133425885670c9211a47b792c489631b24a549275108a1af437c85ad0f0a0dec42186350962258e4528d7918a61f0a258d275108a20849da86c929524a0c01e85ad01ce07ec5b541e5856e1b24a549275108a1af437c85ad0f0a0dec42187972cb220849da87a1250600f431a86df063214c409480bb2106474c3e180e503ca35e40058bb10962426408a8a34911b1b7c15b86c9088e558c35b831929520e5c93a884f0f6a211441087a10c962b249d185970922360c9628833243a14c41ec95f3084e10d492a86610466258c13144478d920adc3708447108a20344108ef3111a29160fd8b81114a2dfa446c2b728de0e5c4464447856e1b7c18c86c90c9616b431a86e1108a2034410946f072e558c0b485a505860b2c9eb8f8902fa111c5258a451e8a291a223c3490d921b844218797088e1ecc876c8a51985111e17282e7088e3ba2872c5532bc5197636f83190cb9402e7fb900a980316946004d73838256a2175c0ff0aae0bac7f844e39a36138a6abcd7302152b2e5658c94985f18e43198b8c96ef328c9268be48ab71be436482b7185e355c08286391aea156c5bb50e38df20adc5c68c2f0c72041286acb81199e332c4908c54a1671acc965508198aa08d45c0488d8c922234213830124a939fe15b8c131aa5314e194832f16d12f165bf832b18a51e3693a8239908a1e8430d40e7a4ea210c3cb88450f421b2435e82c5239e1e3411c8e7f2cb2039cb544887a49a0cdc4438bc49a03340452550318cae272a812c6b325960f644d34ac98c6a2b22761c9930c9e3b0a5fcc2db294203f41cb8bf89d87173c35b8182959316b4a5483970b49060ea8689c0825b04ac0969653015a06840c1465d9d8604acb2981a120491826198832915911786198832f1561156e19b8886879f16c432e83cf0bc106560ca855b0c1140b650f90991471404e5f4817496772bfc0e08b3a966f2cdc95e90b319b534762ae8d1c8b0b16cc2c24e4b8d5e43924f5c3291c95054636f8150838f144c0e345e78bce27aa7b8c6c720591bf634e86fc98bb008462e41958c6606524cbca8d132d02e62dd80b89ed718ec8d84cfb8abe404a66ec0271ee12a362da919e94ff019c7b549e38d7a46422cdc63b0b3501de0338076847b1afc546404f809e08f24e2c64114fd263619489c4820b153c4f1403b8076041237ec6fd131931760098cfa8e47157c39145018a0259c2017c13d005d315e2aa8f84986f420431d8633186d16963fd95790b492fa65058635166e4af48598cdc966f2bec50481c1166d2ec65d88b571d862862571c04326b52aee36f85bf17d20542514cabb065a28a255dcae306562aea575d6532c2a04a2560cac106660cac5754bef865a2ac2560cb75065a2b025f4c70927da1a848184a13865e0ca45094b6d96da2e041958c5496db0cbc1948b6a8e031c04198832913f92d962d68c5c95970ca43848707056e323457a81c727c222746374a3197d20cb4565470193fe0cb451840bb97de1b844218797108a246438487010d7a16b45b680bb0656315462e8c5681771af45a18b8301762d925b6cbef0b5a1b844218797108a246438487010d7a0cbc1948b4316da3176255963526652e2e6028b8b06563172602c32f06522dd25f7c6c70d9230141948bee95c32b844528958a19f32f41948c6e95eb31ec1948ccc95c32b84629832d15e942b66f08c5d065a2bf27fdcc7d0652333a7c9c32918e93cd61948c80996f1b84422880d0e121c1ca54946928d6360c1948cb69da733a4727c32919353786198832915d52b86198832915c111ae3288093008611aa6dec2b715522d246248ced138a32826d4d3a125fa135a6ccc1e3243925ee4bd95e2808b023c0224d8d80860f0a6c5c8532c2d360e1d0839f18d134a61ad83551a52229a6bcc6bd0b5a507c25f872a919f233c6a94d5f94a2333cb258afe9aaf333c6108d991776493463e45238a2e148c53c4d4d8262429a4ddc9bb096632a26a2cd910aae2d02694c1b72175346e6e3854f1b3934366c8854f1b8130b660f854f18592ed65e2854f1769311627d85a703c5309eae9835496872e045b58bb11e7a286251dcd9d1fe22d224bdc2b70df61a7435386f915d631ec7278a3a89c7257c3e182b789c60adc5a18c27188a193c2e785d50d6e0e5c16c80fd0c4625ec7fd8d290d92146c5fc4c45968646d4613c62309c60adc60ecca306562f9233bc677232d2fe6384916e968f2d1c573833316e12d1e195832d15792c7658e8ae70662) (q (ReplayFast.packedGroup 6 0x39a1afc6df01a602ec08282b70d921b8442287e10632333c49c816929424b1416a80fd072e0ec435982d79b520b5a082c0bb01a60adc36f8319020a0d7c15c8e8701a6317c2ad435f8dbe1b24370884f0f6a21143d083190c9e264ca508933258a0b549d18383070e0ebc359853709de3bc432e805f18c9041605d80d3056e1b24370884b103a1b7c18c810505720d7c74c846b09425acc2a694d1258a4a3c0138ceb0dae07bc310c3e30bff14dc27744a18632316c0f785370bd216320f7c97111e207bcab1446b8dbe0c64298841b8cba47a414e8b8286bf333c62f90e2820b1b2437088450fc21be436f831906be18cc082899329424b1416a83af07060dee35985372595041636486df063214c432e8cc519aa2fe4082435f999e337c0b494a10a9e3b321a6d407021f477c1af87fa81cf32d4661805f0932106a05dc0d3056e1b2437088470df21af408780bb01ce41cc5048a4d13923aca073c2b70d921b8442787b501ce1b2437c8afb1992339c2ab8633163a23ca073cddd054623545a040bb821e02ec06982b70d921b84422880d0df21b7c18c86351de6039c1a687010f8615341bd84a108d607ec50c8fd513f50dee53c8fd514190d3631a86f913fe291c52885570bfe23ca073c2b70d921b8408780bb01a6213c3da86df06320dec07385ff0699039e31a86f924e61f0c40180e686f70adc36486e1108a2034779810f01761b7c18c837b03f617fcb59854d257611ac4b18557170111ae36f846b02d117fe36f8ab315c205a42b1846b88d64d6a1bdc2b70c6a043c06986f9199e2bfc2ab9273119d038e36486e1109e1ed442287a1141a0cc42158a3d01c61f0a1a6c2a31a51043e1a6810f056e1b24370884f0f6a0dec76982a311620d521bdc34d01a637721a6c10f01a60adc36486e1108a208440688430df21b7c18c86351de651bc16a82c3069a0dec2508ac9142607ec3e18d791431128636486e1109e1ed41519139146a2294519437b8c4207ec5648a20869b0adc36486e1108a1b7c18c82d50586043c0698821069a0dec564848d85723a1a1bdc10f056e034c31a86c90dc2211440686df06320b54161834d2a520a8ca37884f0f6a210c37c837b0f860d546bc8443066e31a21bdc2b7021e1b241948f35114a31d21a6c6350d921b8442288210df2039ca6a8c5f159226ba073c6c90dc22114406946f0d7a1be42d6878506f63bcc01e8821276a210c3cb8d7901ce31f2087cce9056e1b2437088450c6a034c42186f90dbe0c6435e82d50586043c3e98d7919a5043e36486e1108a203477986df06320b54161884b103a07ec0878e9905961adc35986b902d251bc1cb85ad0c6a20841a685a5131a2aec5b6434d8d921b8442288430f2e2034a378397104232dc0a890ed12523154665847107b60e54213957524aa195418d92e90bfd043e3708845101a51bc1cb85ad0c6a208449785a5171902ee06982b70d921b84422880d108e1be435e80bb021e41cc1a6848d1de628245428eb2891b1c043e18a4b13fa154c51b434d8df227fc3808d00821f1b7c15b831901a602ec0ed834d110e1b7c36486e1109e1ed4426876310960d2c4228821101a1be431a8ef328de4ed40fc81fd111a0a8ca9488d50d0a196c32c810f091a1f0a087c32912b205a484e8ae5073603f4250810f028122369398cf70f850d3636f82b7063202ec0ed834d110f2cdc883434d8dbe0adc18c80d301761b2437c8635069a2bdc4798ab315c205a4950865126b600fc258c267264609a21a6ccdf24e6439457f40bb81a60adc49880bb20e62a7c36f86c90dc2211441088430df25184ab182c3069a2b2450c8a131af21f0a1a6c6c90dc2213c3da8a39054654a489c8a37093628ca05dc6df06320adc44686df056e24c436486e1108a203418c834d110e51bc1cb95630d720b0c35b80bb099a12c42b394d1258a0f64925434d8dbe0adc0698931063229141a6856729a222e674583ad25890d3637c88b9069a54a46ad849b1b810d361a695e30652325a522c6df01a60adc36486e110861e5c4228821101a1be435e86350b5a3bcca3793b5159207f4ab182c30f0a0dec51c9529148a22946bc8f9329a9291652280e79e7a039a522cc69093631da51cc34d2bc626be1948ffb114a31c2498c2b70dbe0c6444682b70dbe0c6436480d30df224c45e9898d15d239fa4c6c6c90dc2212c40e8845101a3bcca308a45171a23349628e9909722e22498cce90d921b844228821159243b4669492f999e229465f45e980be3bc20f2c6472775034e0f280d2829f2a340a792c483cb191c36f83192775034e36482b703ca1b84422884f0f421ed42f480d319d240b44978ae7249a2af2497c98d036e4c945b840d38e5a0adc0f285e901a61b24370884f0f6a2cdc58e88b106ad034e069872d8e36157447340d3925e24c45268afb0d921b8442688050ec6210c3cb88450cea1af459b8cdb1e86154c2c78473163a3164b5e82c50402044406980ff1991034e0a3915901a649c22f4c2b70d92079437088450f421cb44d7888718261be415b93d710d618c43e18c6b249a17a42aa8ba6910f0adc36486e1109e1ed442287a1182640b44438b712b9a32224d7c491056e079439686c90dbe1b8442787b5109a201442287e10f42192cab1816927460b2c07e8c79147232247c48f211e1e) (ReplayFast.packedGroup 6 0x29ec6c28d7b18461274a9a4803950e36942918b328f8f14146978dc915562d2c6db8d9f00be06e407f93ff278d1cce3998d330f8e1ccc2978505242e12746e647c79be61cce29792988cd32a4c08a8c308cbb030c98442ffacf20bfa32dc5570df60cb4784461b87f2436a304cd2b0c4a37b22f0c719091d156e57182da8a4712740dc805f01fe57fc40481468a2f4e647b5450f8fd21d94271c05f0285135e1ba8e8d06e1128638c8317091f5b04378448d8c0211ae2d59180888f505433489f484ff477c3fd827f2c51110e612855715b5106e5ab854f16b10e1e0fd8be0847b1b8c4228847101a08f21afc6fd1aa50bae038806d27810b9e37d87c285af20343f085c50d521322159c5132bfd08e632882d904721adc99e423993260b644d986b72231078635e86e1108a16b437c8f1d266505b631c95e282d70e7c2474163815e09120a7c555174904b64c994a105aa0ebc1db89a681cf1be42d696a681a70ec44d340bb81a62aa406980bb0a363672069c0d3145e034c05d851b1849034e07380d30d920adc09686e3109e1ed451288a729c504b652980e781a602ec28d82b70d9208e437140d38d9202ec15b86df0d7a039c06981630c9e04b43718845109e1e843da93a313fa0cc40a796bd0c6605ac223852314bd05aea918a3282c7034c073812d1422053c31a8a9e829f1b2415b86e3108a1be47ea8a7c825b034c52940e7817613ec36f80d3029e039c53e812d0a2e298a0a7c0d30d920adc371884501761be435e8a7d153e16b4a0f814f097a3c720a7c6df2ac504b64c98169025a558a073c50d0175034e07382b70176034c28d8c8081cf039c529412d82124092073c0bb0a36334a069c6c90dc6210c3cb8329058a0cdc1738137263902ee05d8c4901762aa407380d3017637846de40e7856e1b24370884f0f6a02ec06980e7025a30140b18d4f029d058e15b86c90dc2213c3da8163264a538c0e083371919058e5ba8d73179104b607380d3056e1b24370884f0f6a02ec602812d029f574ca718bdd06a904b615b80bb0d921b84422884f0f6a034c073812d180a19249eb84e30e0a2d7414d8be0825b04b40a78bd129c60cdc64a414f9d962ea4637833729c504b65dc94e3066e31ea073c0d3056e1b24370884f0f6a21143f087a101761b7c18c80e70c9e264c0b494a1258a4e8c07e8397076231ec63785550995039e05d80d301ce04b415b86c90dc2213c3da8def0546309a096c0bb01a60adc36486e1065204b464a80bb15ea025432883290e121c1c42282b727c20e5c0f08aca825b02ec0698329192a02ec15b86c90dc221140968ecb219d04b605d8af481cf02ec06984911b8e0704ad48ca081a733b405dc0bb145e0adc07386e7109e1ed409680d30536538c46a90ba81a70adc05d80d3025a039c2f08ab1115a2622096c0d301761b7c18c82b701ce04b415c814f053647aa0a7ce8716bd04b636f812d0c722d6c31b8b55029e006a096c6f9056e1b7c09686471232578c00d814f27ae2452096c6f9056e2d8c19780e32bc630b460f855510d63052073c0bb1815038e31c89b481a71b7c18c80d3025a0adc07180d30176039c373884f0f6a2b6c46a82a31899039e15b80bb01a6038c30486e7109a1d8c42287e10ee2091c37c80e72bc618d431b8ad5183e06dc4c480ff0e6626140a381752c7e520c9d4882881cf2b4438d900a81c7034c05d86f9056e038c604863314622b4caf140e38dbe0c6415980d38dbe244415b80d30176038c61b8c3d0dce2114410880d0df216b4a3783970b4a306435e8ecb18422fb4a94832908861f4a071c64b27ae038c31a8c3c81c71be40718c2d2bc60ca45f940e38dce2114410880d0df216b4a3783970b4a2454af1832917da3b2c5f540d381761b7c18c82b711d21b9c0698845180e1f840b494a1258a300c07e83970762261c26540d38b5a18d436f86e7108a2034410816928de03f460183972302300205dc6f90dbe0c6415b86bd0d921b8442788470f6a034c07382d701760ae452980e30c6628441988eb305460d6c0b1816d02d6432c7d2901b01d600fc08540e3856e1b2437088450d7a28345108d751faa5ac407142d781ce0adc36486e1109e1ed416b82eb01760a8c5598d2885d70b5c31980e7056e1b2437088450f4202ec5598b0305d6186a16bc2d701ce034c05d82b70d921b8442787b5108a1e8456b847f11a90b5e07380d30176206c36486f9185e357a05dc0e701761b7c0f7c319025b05a457194a0820b06dc59d40e78176034c36f8319020a039c441848c81cf039c529410581ce034c55640e781a61b7c18c80e7020a123407381050c6602ec15b86c90dc2213c3da88450f421b7c18c864f2a52264ca5092c527460ebc1d88e68820b039c0698b7701ce041405d80d3056e1b24370884f0f6a21143f087a10dbe0c64327899302d2528496282d5274603f41cb83b10d660b5c63e40e7820a02ec06982b70d921b84425881d0dbe0c6407382b919e23a6409681ef06be0e1c14e8cb500be3b621c3c6d70dbe0c6446692c507c6135a1afc2b917120a748f541ef8a4e07bc8f4829d171104b636f835f025a14cc20d412d905a484409691eb210e0a7408a8b8286bf335c49a8b89022a4b1414e850f20f1039e05d82b70d921b8442587c70dbe0c641af899329424b141cb83b1075e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc33c4755842207c445781e48cf31474b0f85d50be320a445541c3862e14dc0e14353a2263c4409a909483870c5c188851d2542065e4ac8628820318b41a840e181f2040407081c30a5e065c1a943bd83621d9a1a9c31727aa0074141874f0c5a4b1401495e90ff64c3c96082ba8387040418b82db0c5a03e4084810103860c5c9ea801d03a6567c160930f2895070e29780e0820314cc070c6f301f203842b381c305b6041c080913d132d070e07c898701c20c74080864d1b890406683898718ba18b40cb866881c3261c07c92b31a0e065c316812901c23c0440183bd0cf1038607c8f0101f2261c1dd92b30c5a04a476194eb1a0e065c0ae810101c226341de810900610406abb840110fa33d2070c0f9130e0eec959862d025253ac683819701c20b6435981531bca0e0c64740e1a9d604241de85f1056e33d2018c353119e3c948509173207600c407081010eaa1df40e1822322360d948fe4987930e341c1888829131234ca4c3c98701f2341c0cb89af1e02528457589e9258a2a3441486798cf217c453049af930e03e418e899d8ba226ac2db85b508e117c66888c0d0be23cea4c6ca5514be298452d8f7d142d262600c921c9157054445549879a0e20a43168832905320a44c3840908163cb24c3cf25082249722f8cd2f19fa126c68a419781f21c742f88533062e065c323959f2a15065e0cb80f90be214cc494d543077517c637985f09037159c1dd45f18be203e400d81970e3a4dfc1dd45f1832e03e42b3801b0775065e0cb898701f214cc18b852f03a61d3c9ea862d22e206c432e899c832f03e4379881b1a0e26fc00d862d05aa20cc16581971a0e21cc2f8898890370c4407c89870de6006c38e88e7106624a416c86b90d660b2c7a98d07032e17c440d8989a6321a52494c0f90e3a1bcc4c3801b0622239c38988330212341c0cb92a50c9217c434a82c11252221a2f8d2870be2206a4c3c56101f1258e108814a92b31f1c0ec820c927358e473340df8d2a199433380c503aa037a494c1af0c3e24a249ac8b71e59219e1f3802c82cb059410c886692634a9481c434f869e39bc8b5492f83f635c2494cd59153a017c00b4919a14a102c84a4915a2c6468c10c8f0285bf399c16f8ebe921f1f1c0a548cf919e2a4424c8a6691f71c7c43996812d160dba479d4c30d291e7e3cf837491d321d444348cf892e127453443958d620e5244cd05920c609347a5455b8ab63adc2ec8ec0910359440a5466990ea33d202aca0d141e280c24c805483cb00b4419416d862e1c641ba40f981f218b495084a102da17f4440814b01f218b495084a102da17f4440836503ca19a2440c2431a0e14cc98c8211041a23940ec88331fba03647c08cf50c3e06bc5ea45fd9fda46ac2fe416d81f21c7431692a10f8e128468385331f46090c0b688808cd31284316889901f105b625085331a0e18b407c871d0c8e23942ea951d1f6e55dc35b85b50a9a0b64b0b9653015610040b68669035e23368918f2d026a429a44cd2a10486341c2998881903620ca414d2452482105c786481bab96187c0d78c991bae2f5454e823500be3b423e3d3190e760dca314c62911023a9c10e914e8c53463c8e491348c13010c07645db85a6010c44c83c082db29840d7849f14ba280450b8a61066605b22adc5db11f5138e139827b1dad03e607c84e314ee1bcc31692a119ea0adc30444e3894214ca07cc7c72542138c36f8d07056e14cc796862d22f220a42ad80f90156587c16c86b70b9e1c442a5822306ca480207cc4e3056e1b7c2998d070f8e4a8431688290ab603e4121881b0c52478a414d4f70422572a314c401254a496431483832986499a3e3c8cd09c61b7c299862d02a220a41dd85630f8d233627186df1a0e0adc2998f2d0c5a054481a88870dc221143f08397295235fc46682d920820b3409490a72a5a04c48778a80919b03f4b2984cb2a5a429a441d35b05b520a627186df1a0e0adc2998f2d248a20a4188888302a1223693483c0910f3cb4922888388164972414c4e30dbe341c2998679856e48722a5c71f0b4d0ed638284cb1135056e07e82d3162d03e6327815b271a387413193eb2542091405f80c30afe03e42a3415b8c9e0c7495096130082117433c93eb256602b41da815b0a95206e36f8d07056e1b9c42286bd173a27820ecc0af017e0762404d3952552386a1a3ce251c560fcc713402d805a0d1a401c04305b51e7e3cf836e8f8f4f74200848912090c76188831c869f102c1a7419383263cc233bc67724ce480433d925c8cb7222469846278c5a50122f4c6271dea486c1ff92128a1f1adc1ca44e3aafe143c250853309c634445888d0914c203fc9e387e90eca17a418887c7181a04547f081431c32417c10c822320da4c6483e45e98a664e2c5308d1115d655c460644e38a1e128429984e30bd20c445578da30f8e36ec31984ab234a196a3e3c12b2c9207342cf465b95b203fc32d8bfa8bd3138c25085330bd11cce08a8c3a8bd3189490e44e3894214cc5558b4b1b6e367c07f93c70fd21d942f4831109c517a62f48aaa89c7312c08a84e28a4707ec3bd450f8a0a1ccc18883170f8e19a440488030a1e2abc2918b4e8cd314146888b111a1234545308c0d03724f1c07f93fc8a1f2a4c59e8669278e03fc2874809921e2cbc53d8d850372) (ReplayFast.packedGroup 6 0x13e201ec4f305a900de13d827323c900d6316871d0f3e00c601b831706220384018803d03a64dbc055883302be589426f84e1005a117c01a81af85a62f320afc71f03a6159c2d3403d80620c7401e967707620ee44d382d9063a00f40188037020e265a01ec031006e159c18b8311007a0d949c6883300aa117c01a81090a6e223202ac53701bd00f618b8031006e159c19e88750a6e14749008875126900c601b80e1006215c4b124031862e14dc0708317063a00dc01e8055003600c40af836506220b6435992cb1c6a01043dd415f820e042416985372c2e147425a840d08a6196c43e92668063038418e8037007a0c4476180311e02589426d84e1035e0366083810905a627bc35d403186220c5c18e803700aa0d9401e801b01b2147429b815d0c1e1c440c28edd1c9200c44c6403d87760c5c070803700aa057c1b283670aca169c188803c82bf0c5c29b861a80ab00dc18880e102be01540d780e10aca074c08482d32722152c270962480ab038418b803700aa14dc188831d02be14740e182d925661acc9658e3500821eec9b6801b1c3a53ac1218f8102ba2e8401881e5056e18945f141e5a082353479641c3a9d64acc08482d313de3ecc1088628835f0b643598da882bf01544d5803700aa0c7406cc1070212275a02ac3bb006e0c5c18880e10cf214dc0e985650e3e16842d184db09c25a2c0a5403d8e3e074c2b285a309be079201bc3170622038401e80370c9a02ac29b84f4806f00f406c8367062e00dc02a927d0a6d015601b80d9007a057c1ae836706ca0c5c18880e10a6e158c435936f0b4621d422f85db18ba395426f84db09c215e416c87c7047e1f2c57c805502c2284201bc0d906ca0d9c01e815f1f62176c0af831d05b20b3407083110d721acc2778e3500820c5c41982cb01b20d741b2851d006e13cc76e81ae806f038418b851d02be0c7416c82cd06221ae435984ef1c6a01041c180d910f220cc24495db22fe0a1433782d905960d741b283170622397429d80368333196c0cbc4531069057e01e967702bd059629b85fc82bf19e401e80d906ce0d9418b831101c214dc41985630385017616c86b7235900f602e866d2c3e00f406c8367062e038416c92b30a6e1adc2e7871120b5017601e949b007a19b406c836706ca0c5c18885d129e653dc2ea85b5299e1e1c38883e90a6e00b42d1865b280620d201ec3bb007901561a984191d5611041268ed4807b038406c835d0cda13ec1b28293062e0c44266882b05620aa4157888f106600b427284dd09ce521c2038755007a5ad44f6801505b20c541f4948f00aa03042368835122a03dc13e819702be017420588f721bd00f6188831701b20d941ae882b0562223c419802d0eaa4fc433680e109ce101c15484dd09ca521c12384fb052600f416c831508820b34165805502ca331c3889612807b00b49f884e70096101c272824705a64e54a478915106a066413e834f1d563a547948e311e223c8c01e80d510811d5618880d9105619b418b883301c200b418e83e513b60c5c1b3875490570c4418b80d9052603841b3866d105600b429b836509be48f243cc281290d20ae24f81511a3e2c4467e8b9f0d7e24ba3aacd1d0a6d1ca609a90708cdb1ca43aa80d906ce0d9418b831101c213d438886470c9e169ca2c961f05b21ae435982cd05964b2c28e92fd198e33d433682b7162218945a5476b88021d9e32d883489eb173c44584f48e531d5418880e10cd31744a7b84f4835f19a401bc2b1047e00dc67a81af0e511d561dd8679862e186e18885fd81be20ca2bbc5790aee249a2f8cb1916362ae458f954f159d05860b28878806f39e477f8f251c5a3b447538e911ef2058401b4595a462102c91344198832401a220cf031cce39347188e9505be20aa20cc13b026a3f8a0cbce4d032e3a52206c401255e037e06f8829083210342098f0a880f246473343538eba58e47ac43158cf20d4cb1c840b1c990bfe1dd85f0833f1104442902a832f39f43b58e6681b3065c06c80ab032e0c4407082ff05b24a84166861b033e414a17fc0d906224a84b0f94f712c5075636b82ff09f103660cb871f01c20c542b180d905b20b3482d41c38ece168a06cc0e1032e036418b871f062a49f418882d30bb6070c2ca81d5039a4dd43a9846302961d544ae86d71c9622bc2fa41c3832e4a8438f8311121d03660cb831701b221d438f831524fa4dbc18892a11066070c22f80de838720cc1218779038633d218ac1970e3e0c44070840725420c5416c82cd121e166482d4315832e101c95080d90e3e0c4448789f10b324eac32983150295101e18b80d910ea0c441dd883301bf20a406f840f080e3ca206fcf11082a490a06cc1971fba4a840cb831d062217f430d81cd01b21a5406f88808c371c7c48745858816186a0e1d581177a14645114197863a0c5c0708197038614dc950864d2cee0ec41dc89a700560b6407485850b9d13d635a86b70d5e16d42c282d91c4613d20e1c3170622070c38e88750a6e14749508cf48efb009c1e04197862e14dc0cb46799e523f7c88e41978cf20b641658317062214743be8369032d1df618883170cf20b6428e877d059622ac35b83730e1a173a455c51d077620cc0cb871d11d11df635986b92d0618a233cc67903851d9e26f802c8cf30c5c188870d0e3a)) (q (ReplayFast.packedGroup 6 0x58e0b189ec8b0f161c4ad476d8c9a16cc30485d28e6702bc4f6472984c60984327803f1aad16c6038806d015202d487e45918c9a173a19fc2b712f50b7e42988fa852b20a43b6829505be3c0a14ac2190e5108b6198911e83d7468467791a111d1039e198811281cb18fc3e5405580aa30ec3038c4080ab216416280551ba221446d787c31b29015630382030b621cca027c04f182e308c61d8c4700aa30a2027c9e310b20b140278de31ba221446d780e71b29013e16289e310b2080c2c885b10e6621042d88203058a278c11a85c9045a07ec48c880b00b2015c3bd81eb0f2e205c39582951e720ba492a80e5067e013a399c9e31b1e36ac39984ab2c7516466b38dd71b6616446cd48f7858a0cac19345518aa2153c5d14353856e23dc1a98939111e2dcc7be8c6c92732dd47be8c6e86a724e4645404587c20b2c16682d306a6011401547c78f8e375a49cc88f191924d629095ee925f24bc69e8645177524be31f863d17451e663e987992009246636682030c0e4fec4db49178a3628da487c88f157d23ee6c682d8917b22f42908b2491f3445c1958bee91ef2fdc5f88beb20622fd2474c29d171d233e63f8c731f0a3262461c6bd0fea4edc3f186a10d8e1b242628c1a915720b469c45f18be20ccc1968b68914307ec0d448999e2623e474c488facf650b474c488d895613f462b4885acfe08423eed2030fba202a440c6411a79218e19b8ebc90c30e8c8e8485990b230a43658c4090b31b343678dae90832ef45d68b6117b22f045ef83a30d9a181c073c4ab01cd11ae6cd8de308d6359a415cc9d17f628fc4018c84877337446d58c3b153a0ee4101811520c520a68759061026a3aaa2e4c1fb0b9226dc4284803822a080c44c47ed93de22823eec7971e711f2e14e8ee28f8f181c6f1479f8f3e2a72278c6d70ac21fb41f084f08cd319a4580832d18c11f0e25585ad0fb9130eac38f2a84f709ec26147a58d7e21621dcc3b91bad1e7e5168a3f058a1e7a2e4c5c912de16ac6f1479f945a29ac5518a8714f61b342c8c5ab09561642399c7331b551d564c989ee8cf327c42d3462f8252078c317466d99220cdc618466986620ca4577462f8a623922313d60f1ff23a14098904c8c4304d47e9461ba8e64ddc9d0440d81de1574206460f90d617fe2988d988bfb37bc3178ca28a1f1bec3538c750a1e32022fac69f0351178e2dc88450a9a1bfc5598a3b2a26262a2edc5ab0bc5170659f90d08b7336842ab8b4c8b2b43546664579862a40645df45638d9222920b7cc710aaa31f2070c1b702dd00d601a80e08a97318c1968b028a9340dc726453b86521f4c38587ad0f4a4e8a287c3a32446268a1ecc3d912d113de5368a7d038e2a5227ac55529010eb604a83ad208d13be277813f026e396a277ce89027241420cfc9e50189005e0cf80170262387a272cd470aaa35ea26dc135211908560618214896b4234097910c883336ec5578115189d0dee20c89391c990dc61bd837082b3509c34840fb82b203ea242cb0711862c32236cfcf23b5110613c8896881b59d4242854887c7352c1f64035806a18ec50f43b9993208d45ea40d38772034a1dec5370a3a48d21cac9171bb61512126d1d722ba09347da437b86560cbc630437196f20ca45c7436f862a153ca828d1a86bb16e41ca85f486a71ae4287434f9926338c19b8c328303099c0c08712863b314c5e243159b42455c6ce42ff9e0648cc1ff922c855b5adc131427b84f60ab46c742b58f8630f2156c39d0742356213dc39f074234fa139c6bf0d8229ca125d1db23e6092c7dc41d9a4623bfc1ff922a8387165477f41a98d7e4b420b6cdbb1b463ffc5a74165a9be15120afd195155d0406387836b030d038601a8a2080ab12ac62b40358c7e190c54d4031ac520982007c62d006a003c01893d50e3e0ef400e862727a9003e01a803101c2040400789330c9e52844c9928f05b60b5496283830d6617fc9fc817f02c9003e07081a902be003c0118833078201520afc833006a00c402a92c5070617a2080c035006203840b68101242a006a080c15f13d200d4018816d258a009c9478997002a00c4070851d0a6e070c20681008387009c36b86208347218c200416d806200d416a86b305b6041c4f480e1225205b20b2cadd10c213e40d8816482db1acc35c88330a3a14dc2ff81c3105100d6316803105aa1acc35c88fb006905960d1816c806b057c316803480e72b147228aee806b00d40ec8165001e01b403989e908c6264c42b416583b200d401882d5038659dc0b241d9806203841bd82d4806b18b401a41a9806248520d1d40515b900d601a815f80624854070410190fa487201ac03105b6038401a85370a3a587c33482fe807b0f8c0a9403580624e2c01a803101c21b4ca26803d05620b544f486b9059a057c08080152125057e32e92b115b9040615682b10e3a249c1f4815e807b00d40b681d900621c741b781a306a100d63168035056a1c74018803d0182400401a803d01820ab4080403d806a00c415882ad056a27a406291850e3a03840d483710a6e260401e41a984e600d415682b5056227a406280e1036206a497e96c284e700d415889e90062038413982b1055a0ad406291850e3a0dc429b898109ed09ce07082b1055a27a415a80c50a6e49ba0e1c8031c69057e8c285c11302) (ReplayFast.packedGroup 6 0x54a2072c00d29ee03e400688e500e60adc05d800f111622ac318871105b203f408380e502df13eca7c850c81cb03e44559211105a0e5c4dd80e5038a05bc6d041c5a07a15542558d4882df32045df90350dc221143c8829d2a2a1c246ce8d4102b708d473940e592be40d437088450fc2132c46180d9977e03361958c80801b0364a7980d900e60adc00682c90c5a543416c80fd01ca033428694730b6a2732072c5670c9a16442348076819b0a244af80cd0aaa35b43738baf10960d2c6618d63224235a2066cbab0dce212c1a5884510421f8426584c52bc61aa45c5831d18b6111462f400d80e60adc07c80770b22003427d80cd017501de35b85b50b6e2d42006c0d900e60adc2e9870d0e2200340729573108a1e443d095d70e120b0c5d580bb03a6135c16980772c1a06142aa807502922ebc0ad816f064e35920adc29d24b6094a072cbab12be578c60e94d917b6056c19580e50cae328205bc5271e01003606c85d30e222eac05d800f0dbe53644af82b705b203f437088450fc2208403b800d0dba0c04aeb84c5016e1aa40e28427067e17f45f2433fa9b21b84425834b06a60cac0adcbdb17c2223c5b1400d80e602ec16a950d05b2536415b86e1108a1f845d58077112203e400686bb02b6575c19f85a104821e1ca49433fa5e20d44146949286031c4438681a98a4e413a06cc0730dbe0364164862d2a1a0b64083830100365474afa87ed2c0a06a2180c07301b20b2416c81072a1a18b415c81a9060251cc2864301872e01cc06c82c905b203f415b862d27161b9c42287e10512131c254950d020e0ae40d486bb05f6052a144c6e710960d2c42288210b2a15e46d041a9816627ba06cc07301f202ec00783b7075e269c16c810713de547405d8073056e036427d80cd9e0253649638a1d019a256c072888f14de0c5206cc0bb056e1b7c039800f076603e41d792c5076e269c16c94d90dc221145d580770fc20e5c07e84cb2bae1c7c26384a901b2396436e4077a9b20c546d087cb177d01ce03b85b303521b6416480731aee06a403b88e506021b643b68288860318b41c042e78e360f5a03bc2e7035218b4559807729e6257c180952307510c0603b94f3035218b415b83810c9a257c55994bd0dce0cfc42285e311a501de17381a90c5a2acc1d9830112be34dc95f94bf00ed0ea695f8bab1a6e01de362807686030b9c1d9830087032acc95f8bab067d0b9e6bb82e686bf57dc34b42e785ce59dc180c1a90c5a0adc1c042e7835218b416486df056e0b9c16c92a12c3e09e40218243021603bc1809105077e14da180cd7715661b7c299958b10d6076cb2f835f060243da1c0c95f15664afca5f95e286bf076cb2f90e91d22088c92b42e79aee257c55981e9297a1b9c0ff833f108a212c51d88d3103a16e432b86c529c90af628d8aa6851306a4316828883d30ae40a541c58d62150c27084ed083d06a607c86df009e02ec0b9d523001d05b65df94e319a503e64f480ba81d72b6c6128a2f057a146c34f88a4809f013c15b809f1aaa03ac95f80f8813f027c84b8af081f303e437d8d530d3e1b240d481fb16c503e65fe8b7b0d9207ec1af40eb9aaa2d1c42d8c9b05ce30f2039c82d01da0b62027c04f0176003c03986fb013e4afc95088f129b252fc03b409f86560cb456340779aa653543088d3680e74afc6408bfd15e231d45bd86c9066619140e28a40809f027c5a78d6f17ce01f48cc8ca52a0601cc02782c31b76368c25586c1189e1b3c4f98b4f155e10640b680ff278e140c3ef87e90f2e1fac39587650eee080417484d90702050c0b981e908fa015c02c8076813f027c81a80eb0df6143464d8c8111d631d2075cd5501d6187428692bf206a535451488a50be103ae81a8b4710b62a0ca6a409f809e02ec35b82cd0596003c4ca85d0809f013c07582d901d2004404f802504862d3c6b78be70832571c03e8f4c81d7013c01382d901d603bcab180f901fa0ea42068b14875340d46aa85010a1a16f207cc0f911161c44b2d40f9856e257c00780fd206a2144323871d1f6e53cc2a6839701f21b8442287e1099628a469d88c281f313ec1f7404f809e0b641d496870252042c1dc88e5105a03e423243a985b2013cb4380fd0252042c0219563001e20b421083c7206a4afc28685c9075230644758c3c87530ea430e89b9114a35221d4ca9f075236b22e4ca7d166235046be8c251b222efc03e81150c3a3d621d4c115075116f637294d5108a1f842354501945223e45a389b9129d11ae37d86a7098a3202232c34906320ae423543b9969e35bc5f3841907721192235c1eb2b86479a232c07d1e910ee66ef81fb17cd015637d8c74809f1b7416c80fd2d0e23ec4af92a1025209e410882430b7a1aec254846523320ee4235879f009e1f1c02a8607193911ae1dc88591aaa278c28091bb144e16ac41588c50b91013e6aa846b0f3e013c4674465a57e278c15b90350a1a1b8442287e1098a32046c88d9d08ca309247dd563001e4a844ca94f32542090c108845310a23aa4ae39187228a086476b48519756257c81a82b7257e21446a948e99b2e26dc5df4851958623e44878ac0908308848c745879796153c5dd40b78b0e578a059c0b3015202d405b94790295205e3638ef88f8713742f947298c9e3864394932321c11ca670c8e1d0e52))) (q (q (ReplayFast.packedGroup 6 0x2efa199cbe1169252ec321833303f61bf46ce964b1551015600680551ab60154006885b072a011482582b7163a0dda1cac00d140d0dde7a095e2857b08941148e9e80ab01541ca837700a9058e0b184b081d70e8c2644055857a2c54075835300320e646a08d510a260154af14399857a2c541d28353059203ac00c8045001a18c46618d411aa235540dd85130dce0b6442280fd0fc2515c6ea42bd81d60e641d280451986350463a86fb057a29b21d2c0eb16410e660068d550e5a033211ec1fb158d03ae320835300320e6458a823d01d60e8c37c8b311b0e439429084f687330d4c02292bf0c82006411e83a3067e32045988cd30df610ac6a984fb0d8e1b146be8d9707c2427a1cac33106522bc21bbc0450a950d4e02280ba847b1af411e869f0d3a511a193c6a50a1d0b5e07e82d68637181c76243018ac20e52159c01313650ac616490b283ab1b2c1e741ad835a0752129c5bb04a50a9613e83fa852f0fdc1bb41d5a1b2593a0e3c6fb0a71067e2b4858282df15544e241118a4e4f7205bc1fb016d03ae6e381c71b390336320863b1ad9013e3a79089033d011615b80cd001e18b4027800d01d6575c0b7811109ee0a5c60c897d12f225fc6a88d6d1a820c9c3648ea122763cfc422884b07360e9c40688210696011407e8109020e26e4a208d4909521aa425786610b8e04940fc87270f9a35a4447859b1ac619545828ca907c2343c16582d303aa598498c9656808b003c07580cd022213dc316800d009e575c0b782971832354475088451042350436f8d6d22760c9c79f83a707360e5c4218c750df61b246a9897f12f225f41f886bd05b20b6c6b48b65111e07849418d491ac612bc0fc83e1008a002c2b084f1084e1f142b4853f24aa55d41ea92b7030a0c6c33d91ec852f19043a589991b0e36846128c811d42148424d86c9058a212c42186a3256e0d2c3cb8297054a272c2408d9d283e4a0c1cc83a503f2085cb164111819a1b7c0b780eb2bae18b4027800d187a274c6ad89cf13a237746e08d91153e22ec64d86c9227659ec24d82c5108a212c42686a3256e1f241a58805052e0a9408889cb003e12040d980a70ff20ac407e8e650add0ac6007862d05b21adc16687bb00ea023c228844f0c5e26cc1cb952481d705bc316800d01d60334316800d187a356c5a08ddd1b82364424d967b109a201415981b9153d071600981a9805226ca0b7c9bf009d0336316804f001a03340d4816f0d923094517874b183105be027800d001e03340b7895f0c5a06a43718843038a30646a08a6d18ea35a415882c501fa35e44dc8d49060217720e2c00d009e003c066862d02de06a437188430f2e2114406895f0d7a07143a582b11b3a309464085ad058a1e142548c81058a1d3c2ee8301211227946be89db11bd071653e96ad155106a6027800f001a03340b785650e3e356c54f8f411b220ac42aa80fd1cca06a46d640cd819a40520b7c04f06a60334316800d01d703ac0e286c9184903ae95f80eb183235b45368b2118ea1b2489d851b13bd03ae95f864101d60e8c79f86c902dd0d4e316800d0d7a30f45a0885b0d920d4c6ee913b11de21143a48c9a86a7033402742b183a6159431681851dba0dea066c2b1128d02de37e85f51aa5013e31682b7009e00346aa95d706a602dc27b81fb0dfa0ea46c38521019a578a1d4c6fd0a360ea4af1832b18e90ea60e388a50d9230ca1a9d5d7001a355435e8bd711761b9c4238c9b0df61792193c6df0a36250205bcbcf175e071c5df404f801a013c007832706a607ec00780b7206a14343708845101a3bcc4a18d6907463672193cc3d1b222a7c7a08326873f045440b43819b5a55acb12404f8dbe013a1a9ca2516c62ebc5df851b0ac50cfe1d1839f1a15013e4f4804e864f02dcb128dad0ad2045418ec4ab102d0b3e7a7814a813b20547d7809c855b0cac5eb40f981f236020b1c03f02c50a26061879c84a70b3c72f4207a01e40841118e4c83df052447b41d78406365a039c79316460f2c45a400d801a3b0c039416d8a26554207cd351040e384a039c6df01f20b24006899300e6268400781ee81f3003403982d904a6239436f82892a46075c05d8279021603bc07c800d05b201cc129816c8513003403982d90c9e075c96d81631f11094e0078fe91e6e548c4f6416d801a0b6403988e50c9e1b7c0eb92a11b023e240b1952310d6076cb2f853702d9058e0b182ac82db43a487882191d2101ce006949b001a01cc00783b30c5a46d4a6c816d02df4afc0e2851b14da2844520816f1559071695f8c811a822cc46d0816f8df60cb4ac4416d80e6003c0068993076e0ebc4d980fd0c5a46d4a6c83b3072e0adc37088450fc24afc23584cb190235046cb8b310a0e368207cc4fb220a341a039c6df001a05a4021864f00e61adc35785b30eaa16dc07480bb1b021ca418793052bd24dac072c283057d01ce8d6800d801a53dc03980e5076635da072c07301ca0b2416c800d0db205bc6c54073872e01cc07282c905b203f4006862d056e03e41d883b3038a1b9c42787b5109a1d8c07e82c91a16266c53e816d00be11c40a18335041219fa07cc39701ca0b2416c80fd001a239415b862d0dce21143f083b501f2071681e84a9282503e66d0895f16da578c37388450f2232046ce8cd3177e350411a93b90892) (ReplayFast.packedGroup 6 0x27449480f7013a010404c83bb05fe04a40b583bf0a5d05ae007886b09e105867ed813d0266396a07bc09d013201040078319125202740208440813b01040078319013206640b5809d2a860b6429782ef2b3e0b6416582430a5e159400783491646052cafb8e5d07da20d407b8b971732181c11e40f787da052c07b82c1002a10dc6908d2d1a4e181c34040f7849a11b419f855b10ca346204ec099033205ac29782d9254221ac177809d059a04a4007814b25ee508411f80f702c105ae00783190332010404c8ba102d6550c084852f2b3e003c1a696610f0e084c7a780af01362c8c89f434d801e052c1608b23069209042368769067f0884113912e83b3348419f8cfe82d714bc5d0807f013a3864108807f001e052c591834914c608fc1268485284213240db816b195d0666abf83f48133026402084692aee003c18c819903b212dc1a683ba896f55dc0ec82d905de135a0ecc2d303b22f320ccc4b705b20bbc0cc44b79036003c18c82d3179a0eec62e86e90e260844002814a88d30264020846888fb580c05f84ae83cb0794099813d1ccd11a6007831908d20714270871708fa0b64177802d281a0fb406184b728d91386282852f110d11f6234800f06320b4c06f86eb09c111a600784530cb620d43c38f4f08d11146282852f08a1092641491db049247ca0ecc6eb08010266020847d038a0264abb800f0882076227bc71724f90bfe008877c83b30d242a481d905fd11f623e809889e3076c2248a6288fb003c62e8211078b052cb2e8766838b1894309861f1b9d02661e2847d0a5e003c18c86eb0dda071404c84d705de138639f802c8133003c93e82d90d7200b41f683eb018602c400a82bf013200c226bc00f03d107160cc81c5042111f600783190dd60b4c70c873f042211f2264c83d2219131e70a84b7895e052a23ec02d03310f161e2847c895f037415f447d801e0c6416c86b3059a1bbc094871703b614141a484510892070e45381c287eb003c06f8450878b09e41f583f5078911461a48b23246a45841138efe878b386410881988083003c18c80410c8e1c541e293d70a5e4fa21e2c00f0632010438a845108fa08e402e8715001e0f1223ec00f0632010438a864727d111ae03b82d90b9e1acca644041808211440078ec308d50106228800f06320104376823900ba1144007846b857231744b14239ac3e113c29741d9a176229c07f87b280831144abb800f08fa11ac3278239254212c402096b503b111ae007845108fa0ae4abb81d988d60d24abf81d92176229c45a87b30f2603fc819447d88a61144abb8e1904221daa1e2d48d27060f12235c4530692196c234cb2323ea45941118f0488a3003c18c84510dd617542e894f30c9e1ad415c950f0295114622884658e1a1752228c00f205e0c62227c64d24f5112672484ff11461efc0db8e36879f2bcc0dc81b7195905860b08acd14022c3c5848803156d06860d083ce82cb15840b2444585364b721f7d0b9223a449c33d90fe86bf0fb4a13835e86db1f3c1b6826906860fba1c3c55f11650b461688386888718fca1c951a80ff01fca588fdc8857379c0f582b908a63aa490244218d7e3aea206c6fb16f50feea0b86a91e650fbe04680c487af487c9e34305aa0a2a3a132c30512ae0db498d817904c90f566e6854f1b450f3e078816487971afc2aa8860878f33442a78ce0876b3f741d3c3bb00590e7e6b783a31b45053e2a8814f17650e6e19f954087332f3c2a78bbe870f12dc896436b80e201b4132433d820e1e320b5c16b194d0cce05f80c10ce50c7600580ba86370c6496240918ace0244898400b8c3a002c04f804503c3159c19e400b808a027c00581e106fa0dac8ef41e1812a159ca038187020e042403783b5258a00a43c6416d82da539a005c09f0ace003c36f800b0e3e074c49b9625188a40d42b486e1108a0c6c199880d12865a340f08db518922aa425f839e8637002c04f800f2c4a15a438f81d3126e159c36f8c45177e2f0ca29831c80170f1c421884500161b7c44992c707321b241628e3f12be0ccc6bc8d1a80170f1c422800b1b42372c2a781e117c9002e18d85bf17a60f1c425834b108a210c19983871e7e07840058b6283c32034b468e3f1941002e36486df013e0ccc1d3839b070e257c3cb88210d7e28945bd88e1179e23745f0820103c22d9494184af178607e4278800b0e4a15a43e892b5256e166c0df81b525f50e1e2a78d1b01c62f3a199c80d177e5a346ce431b878e2114406831b17ca26dc6f4431b878e211440688e9109620744af85bf17a60ccc1e591bf070e0c6c5ed43cb8a9e0dbc68d91411b850e1e5ed92ef0cae0e1a1e3c6e70dc61b2496343b9a3f2242a1dac6510ace4e348ef43b18e1a0dca1d4d4e101890e9636f8d3512810e6649a891718ed0e5632188a08667310c4db8b62813f027c05d423da45a177c8d1409f8c3a015404f8651047a1a843648adb088630942ee92c70dce21143f084c501fe28ba11ec055013e08f4371884510420ccc2af90b719f6157c32892a10962024c44189b31bb64e34391936b084e50da199c6e3108a08f404f8b491a3626fc6f7917b194108f602a9367013d02de32180b6813f0ccc37c8635013e1a843648adb11f230944348a2e813f027c2d686350df21b8c9428d53108a08f42ab880d2d1a)) (q (ReplayFast.packedGroup 6 0xa4c39b832286370b941cc85c1063619442a6815f0c2a0efc29888e7012a1fec0b4962b2b96042419e80b926a10efe36d84b304fd0d7e2e08ec31a190c6e2e0835f1d860c6c6c7854f1b7d0c6e2e0835f0faa1944001854d0636185447386071bd61b64164809502ce58ac847431b86be17043ea8ec30006181c30f8deb106612e418d43b998fe153c648438d9bb656bc015435f80321704761831d1a190b961cc835f0b823b0c68682e5071a153c6d0438d9b960b961dc85c12bae0cec38287090c321fc4151838d077e0d3c3d587ad0f5e1ec4406879b06960ecc34285a90d3e1aac1b782e50da207fc2fb43bf8c32170438287090a9e1ecc3d587ad101a0ecc2d68d1a87730cec1dacc250a9e30ca1d9c89d0b890e9e2fb85fb091641521c6d1df050a0ee21afc715029e1534b5f414f8b824dc40a74355978e153c5db434d9792153c5dc433f96d6153c5b743338da21bba17dc8352cba052a082c10520d10b1e70196948347068c06f42c18e3615742ce42bdac3614b42618fe484ef1b148e5936084db06e42a9858e84d701a413b425793de1732126d29317ad07e6007834883ab18fca8d41bd8aca5aaa0c7c1bd29120ccc22994270caa344c44a85e70592349c4b38d211a5a34cc2d586350dc64a14a30884b1742207432585db05b211ec10c80530d1e24740c741bd9a2622542f38d271a4234b469985ab0c6a1b8c9429461108a212c42781f903fa2e8440e87b503aa142c126865b0cbe192c0de85332b9506f653182c905aa003c69385ab0d7e32d44b28961093e07fc17d93511b02180c1318c6725d60f34149832909520d541ad8785032206f416392f8849b176c0ff883484970c4c02042498da254fc38a80410de1090e3368ce0847f1114673829d170d08f6386888a84731b8c3628d2682bf05b40af411f824e26b409240fb823e03ea10fd5b7043e08a4110918a843f3b6c10f8eb4820b2cec0dc810519bd070e38682b9012e26441334137826e04e474a41999846153c61841618c6a1afc8ad8837072e207c2d241598766006a073c7d3044a4cfa072c6c12865032e35f8645101a1e443e989430896095a056c0ad0196285205fd48b1192459c3384097817e025a065c2a305362882059c5090a06361a056c29d05362942054c4ef1ead025e05682be8083003c18c8041012e02cc13680a901ce11aa054c097001e0c6402086d105b21ae435b815301520e0ca6280e507cd02a60ac80b3001e0c64020809705b202a429782cb20ce032c0b0818d114e22c43d9805f0c3e0e847884161813a4c6499b917e82b302cc00783190082025c16c80a920ce05640078b2305b2054c35c86d102c221e40c6c18d22c647cc1118f02831b0af476d8227229105868bf814b09164cda0acc52f01970b6435c86d1019621e4a43828f0d29032e2b282d9019645fa054c3190da21bbc38b80a881cb030ca4340b381660b34072852f0d7201040a992a524d5039e36889ab1bca3174106828f0186434c8d940e5812e003c18c80410da21bbc38782d90d720b344988152819312c413180db01c902ce04b82d8813359242ce4097801e0c6402082d32ca6025c05986ed02121b4407380c90d760e348e1852f29ee02640c6802c8133003c36881092b3e039c04c8b2306922f3406486bb031a46bc0b0828f2a8647e4337815908c506369528e1b091246340b5d39f28d9058636880c92cc2567c8d78907051e00840b08ba102d61994329416b92a2298c12482bd21f641ec09a8eda82c31594473826123f219bc0acc17b2319032635a8b05016a521a04cc099000a21e414082c1094e02c40e880c91955039e00780e7160a02640a540e78d760e34a6240c98a7a512a04bd653001e0c6402080b30dda03242208279012e039c0ac8279254200b41f380c302c10566007809d10cd039e29782790882039c47983b481cf003c01683e72986030c8cd40c9847253da04bc159088214bc13c92a1001e066407384f7174207a4b30873b041a0a3c05780bf018609ac70a8b23012e4fcc1f38f7b049a092c7e8818d1f2e47648ee80c9052d039e95080e70296598410680af13da098432940e7902614bc95084fb01fa003c3898599117e039c0b5814b041a0a3c1f78d308333056429792a10da2003c98c82b9098e13dc0cc87110b463bec8dc4199801e058c15c40e7893e290c52c8a5701ce28020b5cb13036e32d20acc52f2542056434a866702c308340a5415984f24a84007931905ce192c34695f729b502ce020800f06321b44377870d11161c5c1698bcd0153037c228409d81864d0a020c00f008202cc04cc0b5015258142cb82be808302740078319013201040ac95430776058429780de82c3010404c8159001e0c64aa1809d09220e9c1f69427089905660b0809d001e0c6404c804102b214bc00781db05b20b34094844902d6157ca9c415982b2027400783190132010438a800f10d60eec0cc802d281a0f8a0ccc71106be00b20acc161013a003c18c80990e2a010416c82cd025205640ed852f08923fdc0b5c52f0a0a0eec1a481c282b30264325800f06321c5402084f7077605640164161813a0104220827907d600b207bc16121510276007831901321c5404e88e70ac20104950816b0a5e03da0b5c0990e5a027207bcd212afe349c3038cf4813b010400783190132) (q (ReplayFast.packedGroup 6 0x1594033806500d202940c38f611c2e074429a81f31ebe08747b140a580121594051959f0e2e19e4294824b00ce01a40528e4321790296033806b21990026051959f0e2e019c03580050c920024294824b014a02b422d90cc815b019c0328a7f1ece385c7b192a50b0a0f02052c17702f603c4052853f28d9029603580651eee38a47d68f55026a02b2004c649000a15940de8009014906f62b2817d0b4d029603380651eda3d9c70b8f63081e0f02051c5650e2e557c29680011f62410c20f8849037a460a000c7170a5a4b8c2b28679000200260bb85a68003028400080a50146019c032818714fe3db470b93751e8e4bf409c80091ed10d161aa86f2868712844fb411983f6046205bc00b048e4b0c18e8019012202da08cc38d2649033e1a183448107033c21e8119010510a68de91a708223ae220dd24724c2102c79743f5acbe076c49e413faa2205a209bc8cd026e04fa1f7c5ab0c0e0e521f1d32d06e90f767b88dba87ab0f54303860d15350f5654b861915410f4641a8787032d084e71d821b1c71040e10980c3020504fe733813f20ad03ae4d186a901d508561f583ed005208521e6c49314d90f1e6be85551a9100ee260803b0a4a1fcc3ab433f8626557419f43c19a620a74a93432386561bec19143bf8e6258f21dcc6fb065244421dbc33110be23521dac32921450ebe18993e50a520102071c0e3148d0e6628487fe871b0cbc3218791085e50d21c3c6bf10b90b5e320855507460b5c16c437f80321b8a030c6330c1a01820b2c607053607ec0b2437986521e621b7c53724c90c1e38b8306857b557c15e40fb897603ea075c55501d504a616e831c81e703cc094436d8b761d7a159c02105650d8e35f886086bf1bec431435d91ca3492070c33101c10d56296800e869b0c4caaf833fac360102191c63f107d0c6e83f8ee50262408218bd39506b909ee1dd827b1d524922183c719069d0bc62d687a4801718b400542e58c8e0b9a170c0ff036e4b92094c2f1025108667c882191c610a3e0068d3284cb265c1e0425781b656c2121ccf31b9a06ec5a741fda5ca460411387b683e757dc97b899083d31b54a8f41d7910a21ca03bcf0309b64432030c65705461ea2001c0032a4653cc4728647076e0ebc030800d034254742db89f91b9a01dc108887303ae052c43980c30162030418c89750e3a24743a04077800653cc1db951d001a06844fc89ef0d5e1ad4090807707ba15ec27c4077800653cc472951d076e548c00681a113f235bc6f886371b46191c1d780610122540c35b8397266a1c7467982d900ee03f45a7815f066238ba030d40b0e360b84b50933480070684006800300c21b5ca7e94f7105a16cc4b8828f075e12cc4fa948680e3052c741819680c301c40d0806080e301c4229819680e301c415c94cf2522240441a4197832e07a4798822322f907a611482251d59065e9028ee7044e454a038c1a10c9e4b6c8d685b31b0201b60068ea9032d000e038806d131e000c036807128761de446d419f833e4494a6e41d7a66a1c7418c41c983ae30920d0c1a10a56108a0d0c1a126d21c3429581c926d21c3427581e92bda4da436986bb0e9a16dca1e899508c907a6295952083934a6c2e741a189d24da4387870d2c3617542e79523076e1adc0d0965b1d8e0b620d0d3690e1a1c6423c89c103424da438c84792a7a0e0c1e1847109d213b445481f30ff607a20d0d3690e3211e4387870d2a7a0e0c691853f071a22a4b0583c3121607a2030c00d1d51002620184d100c2002439c41198e7a10a2004c7bd0eb20f4400481188333033c2528080829f01dca8e40e394e206ec50240918332038c0a78d1b046a024414d88d8833306643f841598e2a4c52048c3b5012206643f88d1b01c6053c14d85c12bae091c0cc82b9046a0564390856d216a053c0aa8d0c82b31b541648313060e471a048d53f0121038e649854f19010246048801907a90246aeb8199029e17042a6809107aa34340b680e31a35024685b864900362a340ac8d03012216dc12b847102ae348cac74199abae18b40cc800b03423434908800e834307240d081990dbe379c0a787051a1a05b40fd800b20060c4416485a928e617fa0e4c1e10b8106862a695e7216a1534af3836f0332053c31181d51062211c373914b12b5066625083d482cb27544db4155853a07ec30c877a829f17041cc95d706fe15342e081990732575c0a7831103fa090c0aa86db04fd055685b865102ca2ffc1b6815513b505960e48363271e0684132816484871944a538095096615045ff818906c60da478c893a83fb0e64aeb890b0b81053e0cc85c107323b0c0a78d0d00160f520a7c243062e0d54aeb81990e3217042b68bb5029e161c19f834d05ca0c6c1f881fd0676106a0fec6570c0216b437f87050e060b1444c86cd04063a643bf8819101e20344188ef30b8a1a0c0fe84bf06f10c6e38c950a862f0664a2682e5862e0662121d5d7070e0666aeb82430332153c172831b18460f1c2e083990e12570c19183b884870e6432882e50b8218541cc835f063a17041cc83bf012a57f42a682e50592194476188e7048600a43fd962b03ea119ca3984311d1602e42988f2b07810efe0848166848717043c6839883330b941cc835f06360c742e08709078e06641dc824306470b143fd91df0466) (ReplayFast.packedGroup 6 0x48049a8813701ba0a040ed817d26f900b6000801114c6003c29b851d1e5a572c45b804900b20be41799201026e0ef406e847d03be19d40d282a506dd00864a18e931731004601080110059012e0fd8dde80430084008804b0db201349c582f92929013616482d50096004401082f924320e2444b811680970cec16482d9009a0084164804b06062f32025c0210022012c17a85e880970084074804b009a071400882c900b6484c77a830d0806048c299860480b7008402682c905fa2f32026c04b0042013402d82f900d9016e00885e8809b004418985e88097045c021802100220b24a9f804b0bce4d141dd86db05fa183a025c2e50a6e1002010c2c900421b6442982d9006f010c8e140238ca23e9a010c02127160c4c00882c918ba14cc36d8037061e083c05a8022806f3174164800f029a008e16c83130a661b6c29b82c90086299427c8593179a113cad0402188020046025802100460e0c164800f002200dc0a68adf005500de0118383001e0b2430b8021009600dc02d830906260e0c1f4800f2d26470a01bc0110706185c164800f006e2022008c383002201348e19576809b0e0c30b82c9001e013402dc0c305120f943eb404d870653a402d83e88097008c1c186170592013407a804b09d65782026c023009a55dc025805b8b660bfa026c4e700460084090804d07060fa42d9805a818358140a5405b83d2003c44b8168809b0e0c007803725510086010802280972414060812680430e0c010802500260994a754037808604fa011c03700520b240118015071e20949ca86d50a66037a01bc18b001e4c1406f938b03160bd417983130592003c16e828907d20f9c2eb84cd09ba137c01b95e10bda3a74214810d0096013485284111cc1013602d8411009a066c20d405b801e3ca42718ecf10ea079c34a811d265639da026c04d0822106c93191e109021a643c18781255609ac02d811a8097490c1108f0a806f037c007818b05120f9c26f84dd099a0fa42eb938b05ea0bcc18982c905ba22bca0985ed021a00dc0258283094e0afc917869080971a5443a91f71e2208748d44037881610242038ebf1e5e012c0cd84731e6200dc76a869903ce1e0408e826b1cfa035c9958ee48317037c0c5938b062614ca0c5c6170592037c27384dd061e062c1f480c311fd062e16484e7115e17acb4e417b99d249e46694179847a4c520b5d5471ce104ce96d86472b4a46ac155869281e303c410e8229238103c64209200815b594c2958318814b088483240a3840628ba050c1c11b0d01ae360934080d3095447a40678656110a032c32f07dd00ee0268049045d000601d8001056e279c9da8823108e1b9c4cc851b113d018e319950080772744006800080130d340ac4001923e0004463806313ee270c4cc961b136200243d187e3278e227a004c9f70012019c8e7803a80c700240338065085a27dc01dc33b121100261a1893e800f1afc887400193ee0d0c00080070676247c470893f2586019c4848337064a1e843d694e2800f3b0c0358069012224fc48f89d113ce0ca484240018686019c03580690002567c01d825d00c6430c0bd80070a5a0022031c71706fa4bf4acf825d0aca5afc8ea806700d23374031853f070a15d42b88127208a43040348067217e0284aaf852d13ba114c86390c909a20c542ec899f12d6269426084bd02dd02860338069218a0fcc736887b128a04e44aa90c680c7023c03180a1039621240bc81a90601028638b946c80771c5c1be806500d200ec7e890b125fa3e6c2a0853f249e3e840788f4d09a626c201dc06500d600ecacf8f7f04b63eb4032806b042e4c6c7c5403bab3e096c033806500763d8c7ae931b042e3d7a01dc71706fa4bf42a0853f249e03c40b5871706fa4bf492785652d7e121c98d91d50076030c21a82b3048900ee97e8065299610dc1c992c913ba00ec05080a306163d6a051c065099e134c7df8fbb1f8614b418a865b07422742050c92d133e244c4b589a913060e8c2aa81c680773e3c7e685df1f81000600080a2805f0b2c16c40098a52092c16d40078aca05e4b314001868600042b287172abe14b400480072a1200bc01d81790b4d00ee2b2806b00ca01a40c581d11f3a38a49a881f31f1608747d6402f8a5a1c5c29f859c800f0d0caaf800913ba14b41f880012a22567c2b2858102ba0194034800703121d7476e802f00763e7c29a828b25fa3e347e585df1f7d00ee032806900763e647a8853502663e1c1018870807713044cc402f80d601947de8fc71eaa04cc01d40078a5a0574050800700ce01a40568179014a390c7f590c7217e00bc73640ad8a5a1594b3140a58142001c033806b01590026296955f0002567c2b2871702ba0284003806700d63ec47f28005001202940bc845b015b437473a8fef005e435a052c1890a7e118a004c64908a601ac032845508be3f1c7e28fc90eba38a47d6867b027a2ab2000d59f0e2e0024051852d000206f47d8845502ee29fa051c7172c36092c2474009ab3e18c42b2871701460024052817702f602b41a381dd0572169ca368529005a0924a07434786aa0d1c02f8877053621b21a3c065068d0d56035806500d24bf47ce8e290a6a08747c541dd80d601947d48fad1c420fe497e8faa815b0194034849f124a23444a58945065e0a6c0ee80e4814b))))) (q (q (q (ReplayFast.packedGroup 6 0x16842b2800f033a3abcb12967926ce01140d2404f8aca4eac12f82af0552074c0278186834b3aa41e8404f809e14f4b12419d8a5a1bca0c7c2dd03ad062e9c292d28303414c2b88e591dba0f620b0c0ff278e140c9fe41099172003a02cccf30ca227e476180951bbe01640d9818117fe501c6e681490212041c4358df30c7618646528df10b5a0ecc405880d261620bc8e7953b189e3aa450d85411ee501666528ec31bbe01644358df30c3218ec67983b50f5a37c440685ad076501666e68ec31bbe1afc679865108722abc0af80910c2a540c6f886750b5a18d4652832902c21d6c7ca861f00b106060e08aae82db2d3c6d1865113f205b4a818ca51a0a177467d855f065a37cc950802b233a36ec0f18aaf0956254c3198df082db19440498013096105a60108127073a35b40538d5a82a3557c6d8414f8022047202cc4730fa621543b087ad033a39ec3f2826f054201620a6c6bf1e3d04fe3678e9a826f1c1c316901282673b5c87c813520ed049e1cd8020824718ec4404121a9c62f5a08ec00f017501feaaf807e8237147c010411783f6032a020c0110081042e24c802081eb0e8401040d783f608c2032c2dd0175018623a8198805b2abc010801100be570c1a48ee88043042c589800f196a045c06b802d02b234c40308d2100ca1c5c07a87130a9a298c24f8020822f035c12580d72c360192085c06501ea567c06b40658022003c65a8d17181e019469086bf012234b4531863503820ee46334065805a018607a888a800f428c3da8006805b349c0078cb500ca0044607802d1a5a042c07a80d7093e018469880a70e2a34849448d0b0c0e0d8c67f4065801e32d41948c66805b2c4c0328331005901966968065021603d424f8011181e045c69086bf0c6a1f4c41d87ad2616003c65a93a318cd045e00780d7014e319c6988cb505460ca408b406581ae01940538d31005a2e8414f832f18ce045e8ba8011181d01960858d21005a127c0328ba0821b080c80b410b8a9a03d406b93e3012103e637786f70da6092a07ac0f501ae1c44b5f8d31001e03e41518cb481f303d4327800f00222c8c69086bf0ca218c40168cff18ce5a542aa8d0a81eb2e8407c80f51a42003c1e082b903f600445918349229103d60078cb5174234b407c8d2101ea319c06b87c11a4e586c12440f582161c4406b953901f2003c69086bf0b1a18c424f953f1646024441b810d102203d408b829b17262e6cb56822511e9045e5be8ca72aca32c2086c0f91a421afc007858d0c62127c946870b16fa32c48e28c50821703e40078d211a620ae41e0861900222c8c1a491f281f3003c2c6871101ae531c32682b9078203e4008800f1a6218c424f8b230692380c8f78091251a329c24d8cac81f31c4406b94c71a62003c15c83c100222c8c1a4807f08a622248fa40f5972a0a6c66940d7851e34cc0088150816b287c31c8a9880a311dc09880510635029e25088e5016a029c9c1948c8183522c9ab40b58c8e1c5434d40a78c9e173c38a864f0b6604cc05a8993029e1754053898e816b1c54099864f0baa239c22e898e814f095c845407f8e2e586c125931480db0064373850d00fe01b400c86e712ee35da03fc37f0d8a006469b86e680db00640b686e68003000414b405b800246da02cc00124e1014e0008750809b0004053404980021d1a01fc47f053a0a8c5c8402d801e32d2010c63b0d7e0a8c1db40118592008419d82d9007e012432580110922006c29b851d0bce572c016935124ce098c347818080230084024864b007e0b2416c833b0022003c029804d1c323602029c49f05ca21ac69085e700aa32cc6f58b1119fa342419883ca809b298c0ed83cf1279012601f82c900420b64008800f009201341e280f9226e083c3288732809b01241648df68093004401f8021067621f40078ec31a42012462e83c503fe03e4328865b08a609ec924827710c90126007803f0022012435a86af0cb60bec1e480708093008476182c92a1a004401f833b001e16c4412818e807f0b2401082d906764e2c0088a63001e46d402485b110ea00fca868b0500a620942998d070099014e36c8209074e094a026d5cb22f23cb417c820b044604dc2579200807f003c00880210676012469980550db2194416482d9254212c401f810b01d203bc026936b02960a1cb14404d8962096404e80971fea0324187404980421cb40108011236a348416482d906764e2c531800f009a076c1e7893d04f20be444b85370a3a0122026c0210c963e9c36c82c905b20cec008950d020e2c1429b851d088e0134014820901720db4a62814b2b963974274801902fe1d0468a404d80420b2416c864b1f4e041ca86906a8093276409b4021809a0cec00880210d5e1b6c36c951d031d0086024800f00220b2416c814b25ee506418780530182013419d824100422394129954b1a422f342388d3300aa01fc02c40218022013419d8d330032003411c8d2110de211402c880d10d60764010404986760044699938b05f20044531800f00320034690805b05024b34024882880b700440068d2105920b6400c938b05f2298c29a8ba10ef207ec3a9882880b302dc5d0404d8676004400782b9078234cc00c800d22a23484024c1fb174100b600882c9001e0b5419d82d914c614dc28e802d1e5a572c45b85d705f2) (ReplayFast.packedGroup 6 0x49b41979325296e09f432c8063054e064402d804d0fb61e9c251815b068100ae00c802b0ca20bac05d82c92a1a0254036884f0f6a002c6ec8ce91bba06546e986d91d16242c64d95fd076a19ac0d9854117fd00ae00c80bb00da211400586bd1bb233a46ee85ef1c9e018a00cc01910d60b9c3188491005601b4422800b20961af43168c130bde1f4a015c0bb1a0a011200cc019001600ac024809502ce159c7f4954d01fa02ec1cb806d108a1f848b68d908093002c0228c9b017601240058ce900da2114005904b0d7a0ca40fb87d28093002ca4b402b80163702011c00b1175006600c80bb0e3a4a9c00c800b20960adc04882b500160ab464d4019803201b4422800b20961af404887d30c5a304a00cc06d109e1ed400580b5003218b467240198016370400581c1264a2f5a005c31d0046012400c800b00aa31d200cc62d0df60124015806d109e1ed4425834b108a008c35e80cd00320ca43e995ad0aaa2cb44bc80cb14da146c153814f07e247ec1da87ab011254a200cc0490032008c661874b14a501961648b5080ab01b442287e1101a006436f919301d501260118d41009218b4032404985920154024950d2ada00ac011812300da2114410880d00321af421087d31b0e007466e8d9d28de10fc92a95750b6208cc18a825320d50156011805480570124011800b00da21143f0884700321af416482d901fa00ac048832701020b5c1d284cb0b7e05ec63a832921561fd2040c0230592012416c80fd0032002c0158091064e01b44228cd31b0e320419484211a81019679a8cd28057124402a4023863a0124011801500520b2416c833d04f1008e18e8023029e0b24024806d108a208440680190ca2019431a85ad28de0e5c2d282d9254212c4049802b01de020439182c905b203a432886350b5a169495084b10c5a16fc213925504664dac0648b6705025a74837848281030c741648049003201b4422880d00ca0b6441086350b5a51bc1cb85a5029e4a8401186510962024c01580ef011a1b7c391842708b24954119936b05560b9cb3a83a90afa4a2a032c6df00920c7400c806d108a20340a7802300ca194435e895f01021cb42ee90ad010a1c1451d4085a15a257c42388450b7e02143fa40818092053c36f831d003201b4422880d004601949508081012600ac164809f08ae0b640778722813f053c18e80230dbe012400c806d108a203403280812542024c015809f012201d44af82c90ee2211c32886bd0abe12ec6828461215a282c21887f5016e03ec06388ed029205c45a440c78a7e0b442bf40b794160244036884d100a21143b885bf0dbe03f4b3a81370ad22ce445e89231655027e02486df1fee18b43904085870e4242040c049029e1b7c18e801900da2114406802300ca4a8432884b080cb0fc416486510872091c2df815d0ace0254962950d062201842c0929d208e0e5c3968ff72bfa10c401582690ff6043c0e18097263607d40c380c70a82047c46080650b9620a48394065938e0864b3480850e8a1f6c251847505f5018618880610ff60254328931b0ace477c0ae83f10872185472e8675138e019423a883480cb0864b34819880c3477c04a856702ba0fc432884390c2a397433a8f8322fa45dcb3480608047008c024c00b013e033c30e831d00da212c1a5804920320342024c31d00da213c3da884b06961e2404f80b70b0201940408439029e0fc430e80cf258600fcb42835b04fa0644068926d08ea035402484a281a30c740368845101a027c032861d2d1a37ba067c09f063a01b4422880d0c3a033a065c2992c89027e03292c30b7e1af4206809f0b020c74036884501222f4c3e9409f97222dec0a783f100ca18749618be5007e237431d808108720c74036884b109e2894abe834b0f6a0a9c39786a323f6428c19c808988ea238c02d406580ca027c4af80d125861af4044809103510226435809f12be03449618088813f257c18e806d109e1ed44258789003203443c8880d258602dc2b2814f0592035c04f968d03f6538c4db93250536516c11583350366032c03a81ff22e24f6c6ae93a511965a7206bc86b016d02262df86bd1aaa02243e940d1908a01b418e409f8c3a02ec03682c9108a203466982d716fe5a3465e4081810201b442787b510960d2c3c488450c3a0b2404f8cd305ae330a04fc61d013e35b416b8da0813f053c1f8809f175e0a7c80c926d12da135423a80d5094609f40c880498fb200ec024409fa5860b5cab68bbf007e045a040c61d2586020442286e70dc655f434f869d013e0e52040c0810dbe0c6496186bd0572027c3e9803f1c01027e0948c10810318d43218be080cb027c0368845101a006408c8065156a5a3457e4065823201949618ac7013e01b442787b510961e244228791101a006432181fb1286538c4db93250536035ca2d86fd0b8e032c128822b0066034404085af04ea1d0c1024119813e01b442787b5108a00640d28119013e06c42ab8bbe83631034036884525861af40d4cea30fa506966698557172201b44228e3f18c5033eb468cec81132ebc2aa8bbe809f0e74010401d809e1684b1281b10aca003c0e98eaf2cf21d3c044801d019e0314146814a819f16840d881d30e3e030c1ef85f907c60d4200ec04f003a168406783110cb9033e0e9804f011216843a780cf009e)) (q (ReplayFast.packedGroup 6 0xee042805b016e0ca4072834b1022033c01d86850056032cb5691b50015016602d801b009600b40b980110056019407d80cb00b2034407580610c1a109c4de40658022484400580590056055400c40618c9a3d9430a404b80360202016c05b005a021201dc6191d86002a016c0230096018416283290122032400d8117063200ec044802c8077045c048801b0aaa00ec151802d805a063c0c5897701bd01861a480c9003605cc18c8e0b019e5a52025c3490192006c0b9804b00b2034415c82c680970d24064801b0122012c3288ec305d60c6496283ad10ea4822025c01b01a20064719802a8037016c00d804b00160184026404b9222012ca91801080c3035400d872d012205cc01585ad00c20e5c032808500da02dc360883f0eea1f4c3d6872d0c96157c7458461084e445408b810906ae0114190813701c1019607483291d160232030c02b01aa1b0400d872d012202dc0b98061019204440ab915b01de558c35c86b304fe039c04640618b7e035400d872d016e004405d80e906521584a68808d012a242c21992c500c2192c38981d900ca58ac05c40bb85921b040488173107e1f9c05d40ef816e032408f40d5810a006c21c804b00160e8c2aa86c10e5a02dc3258173065220fc3f3853b00460b2405dc2d901fa057c265404b8c96058a00dc0850036035407782e513c60064025829b016e05cc03d80bb250103be00c80b7010a02440b9804d00aa1b04099407b90d60242034c23500d1006e00d8019008a01b402686c1010a0a6c0b980b700b601ec02a82e5009635c200dc0d500da006402685550036002c02580ef02e6055a00dc0b50c8e006c4d0818282c74b6c761816300b905ce0b9806d0c6e00aa0b9c173001618d40154173805618e40b995230022244400c41dd876209a20e9c4b31d39073e2d683a303f906ae1f08152833b068c8ad4157805602dc1784133a856045a088c3290109036e001801a817b0cbc04240af8102126c02a408981120a8c046409b815e032c229809b017903160258018815f379c06584532442026e18883d080e327a42bb800f07c213a427686950caa01c2045c55d0ae20442043c55d0ae212cc29385430ab2151200ec00f033a0134007819d003a045c07f8044803b1c7c2b281d30b461c7c07e960d018a036c0e780af11ae007407e81d30aca061438f960d018a036c0e783750136292404580870e9e0bdc176853d0d76055c4f78652818b00740ee92f101fa0774062876f0cb9031607e81d30aca061404d8f0103ba0d14735801d0e9e25240d580c5051a0b6435986b7026507760e98add013600740e9871f06e60aec07e8565030a0a14140960d1e0239ac01c80fd06e609647fe8133822e17dc06580bb0265026e07e960d03ba077c2d0874f0136021c4a48694813703f40ee81df0b42583400e886b01361dbc97641df83a615940c281ab0e9e15cc49341dd83a615948b841d981f6181c00541d79bce557436a81d7187e186461a41d78c1a181c61c402187e600820eac3fd004107461fc802083970ffc01041c7880600820e2c40b0041070e20b8020837b101401041b1881e00820d4c4130041017e02f8020834b184c01041a38c3e00820cdc409004106661fb8020832b104401041918a3200820c3c49d0041060620a802082e31444010416d8c4a0082060d6090181020e237808282cf0ca48ba415d81fa07920adc6eb075d053e05383be8293358411a802a826f03fc08b412f808a155c0264129927a0dec094813b025e394410d8e528253084c11386208247068c010400d884a0032090c4970041047e02a8085045a011208ec8d5022d002e0058dde80b3002c02c4119801605b2016c00b0059012e005804a822f002c557410f80160f72084c00b048503ee0058dea81df002c1cf40eb801610aa074c00b0cd1037e00584e481af002c20c40d580160dc2068c00b03d5033e00591008197002c75440c98016570a063c00b1c8902ee00595c6816f002ca8140b5801627e204fc00b13e5024e0058c16811b002c6604089801635aa042c00b19e502060058df280db002c6b7405b8016329202bc00b1b7501560058dcc809b002c6d1404980162d82022c00b169d00ee0058d9e8057002c6f840238016313a00cc00b17cd003606f802080170034011801900162d1c15b800b005600ec825800b06ed00ee00c800b1a8900ae011800b0499008e00c82b700162d046c880230a1a36b436386e1108a1f849e38a9e804700640a78023005625dc95082c90c3500ae00c8023023a02ec38f8ff70301008e0058b411b82154c6ec82b70d7a364428986e7108a21343f08821100a008c6ad81f72d7a2c7454f81b901fe4fdc136801f098a10ec6ee86a90f1e18aa011c2b7001637046c8814f07e22d0421c8a9f0a261b9c42688050ec621143f0855300163d0c0dc80ff27ee4f1c1368147130a13142398057033612b41d5856f0fee1ee200cc02b0032008c01d800b13a60d4c2b08651012a04249c68268807718b401540238016326c0058bd706562f4c82582b70076002c82582b700460244af1403b80162a7c0a781d30e3e18b47a08d91187a0ad437386c90bde210c49b87eb070100ae0058019056e1af405d82dd00da2114425884f0f221e241a587b500562f4c11f803b029e0fc46ec8bd719d204846ee8a9f03aa) (q (ReplayFast.packedGroup 6 0x6946f440718082003a037c9eb18e90046000806f014e37040d18053002207e41a7806d152901be0298dcb002207e41a78a9502da01b602f8f0280d7064477f406380a6002c6128cd300d6361c0318a7d13d63202035c0530002002c6128063099a334c198800f008229f4aaf81b7022a072403482e30f361ebc3d583591b420a4c14d8947177d01a602987b280cf00043278717001e010429693e8802b05b431e801480c7018c033809080c7018c6c880011afa0684008800100a635f40d080a719a60cc40fc87b300d20a8c0b687ab0f620d2c035852900fe0c5422986891e0a060491b406b80a6361c01181db030e4422034c001014e3682031c0631b0e019e6be8065ac360002031c06300a6334c0dd83312ada001a031c05319a606ec2c0800100a6003c1898d7d1b4254f40ed8a7d03f2017c3d98e8880c305b402f8e4c80b703d428b405997fa04546434057a23a3ca409a90a480ab017c0b68f2880a71284000404d82da068c54d4045a2ee3a940ca9168804f065401340218042070c0cd81d51e0d00860228f1100423c6a025d25103a23ca2024cf0b044e45a2022c1c5039648fa015ca8b0c322a42007d38b001e5a3c439400f801e5a44439400f801e21cc140802a8067294c1518aac805b358c1018c18801f00042f0800b0002229c01980a7001e017c09682b9228e05e4442400f806600b4a50812d05aa264c069800e805b000401980a7057222b40168ed8801f000401980a7001e0d3c777803b8242061c6b64033916200cc0d18ef500be229a019c2db00021bd43c9800f069e0cd407e8033114e594c3d985031e1e1f7c3f487970eca011401d8c0b0382441c5fe939f12e500ee000803b1161011608a9075210e05040a181c10442318c18f813e8077006430c88b502b23132019d66110e5003e0008717252a003a016c29d1071003e000807f000200440078dff005a1ecc03988a700be3bb4abb821507da3bac8a380f5013a029c458402d801e00441a48b0a80573ba48aa822323cd009e0cc8f148047334c05080e2803f05dc0ed401d8d6a03b200dc0010a56408a00cc60711610056085910280170cec000c01b0076003c00f804d004e18640058001003a045c31680230006043c02b80d728aa140c3ef87e90f2e1d940a1822105d20b1402d400180b600ec013860d01f6006c0078619001648440368675015e01542d9804d0d82005400c829d003e05cc37d832b064601ac3e987e70fde1cd441786870caa0124a7a81490046043c02b80d700f2045c0af820109560e6476484d90ad60002013c027009a1b0400a8019003e00b401d40278092006c007802b004e000c02b80b51156008c01d801500320a74026888b29ee0b5416c870d0e220e5c08b965301ae03f428188fd20fe429c2b483650b4614c2015c015001600ec00c829d00b6148c015402d816e019c02d401f803600ec048801f0156002c01580150032055402d401f809a15540364015807600b48da800b0c320054026806d003e00cc02a89cb02be1252019c04d00da006c8da800b00761864007801d009600ca00fc04d003646d40058015001e007c022804b895625dc02b4045803a01b4019c16f0055007e00a806d236a002c2eb803b0cea02bc02a804d0aaa027c0b9811702be3b2c400882f1bf2007c2c5868b037e06d413880530ffa209c331888d0add00b601d86750136006a013c03b0cea032a00ac0150d82013200ac015004e006c02d8015008a0cb405b804d025e091c0b9936700aa1d2438587f50ec220043bb87e3022e057c0dc80ff12a64fdc136814702ea12b40198082804f011400d8119025e00ac00d805b065a02dc05a803b02e620dc40f8f1301f646d40058619210a456c119839726d6276c2af843126c90056328801b06fa02542b3802d00964b140148027002a1e32025c06f02020daa01dc03b009601640f1801b0c5a0164575853101ae420a02cc01b0c5a006c00782d50356063c011404b8076006c04089bf0096003c29382d5059a0b2415880710b3e13cc0e681248097020401d82e50016006c026804b05ba3dd408b812f05aa0b0c435806d074600ac16e810f016e16b402b85032415012e01180498c5a006a01dc04d010200ec02580550036045c00e804910d60164388806d05ca002c2aa83a300ae0454281945511fa1fa42b4876526c645c202cc5dd0035012600d802b05ca002c00e8311137e01240fd8a270f6e21ac049404b8036003c04580548077045c040803b01fa03fc02580450056006c4df805b0622008c00c81e101b6002c062832b02e601b447a8069101601d42b0930b03de0622025c01b022e020401d80ff137e011402b8d050ac201b4af3802b001603140b5403b8076012c00d403b8036003c01d81170a2a153c18881b900b20f8401581531a0a074c03681cf00150166011816100ad00ee00d803b0097045c28a8045137e158468295e700da00ac00580c50f6d00ee00d89bf01f6045c28a854f018e06e400c8d0500da01f40ba8773100e1f8c4db84cb00160e5ca79402d86c20da41b381dc8037006c040804d005a01140428173016e3f543d682a3023900b600d8173005a012c02c804d00da016c042803b0032155436080bd0056018c3d684d5036602dc072881f00d61e5414f9011124203ec36c8019018a0d7408b942b00a9) (ReplayFast.packedGroup 6 0x186460e403d88ee01440988229014900c60078001034e005ca18814a802f003c01a8001018e04b40d3808500f2038c005837d018600c416f9409007a19bc18b8001018e038c09680312a1a069c01e81830cde005c0bf810702e62d4413081ed241d005e0078035000204b40d3803d0306031c071800b009201e41be8031010a0b7c061802f041a091443f8159002e087a01ec00f006a000406380790ac2239a018c00f018e069c07186b905960b4c0bc803d134e023c0188f89030500f60058153007a02d2061c0e3086e0e2c0a98390817302e4061819b038a3c0a061cefd032a48ca05cd2251dee070c914401788c6052400b803a810b16cc053803501c6021400081a7025a002c05c80710cde17dc08889030f8502e6053888b0e2219bc0b98111083a2672042c00f01c606640634035806a038c07680eb0e1a04240638183010a05f413440b587b601c2042c00b01c603b407581a7021204b4337890305b1012e7038e09298100de07580c70e1e012a01ac03501a6038c07680eb047a021408481a70522002c01b80ab01c603b40758049053a02d4062851502aa47c205ac29d016307ec30c9150806f012405a80b90162145430c8147246900d607180ed01d608f40848091036600d45df832f264a1eb46c88da1113607ec30c9434806b038c076803701d6021408481a70522002c0248091036605bc07180ed047a042406780350d8200fc06194c0806b00d428a8be50c7619f40c49200819f1b04084829b06b61eb406187d3290a18fc5d592111bb9030e7048e050a2a0522042c10901c603b4075800b012206cc6c386c1010a30cc5e78dcb0c7e0ee4649408581c603b4075808c80ff034c14d967c806f002c071810901da02ec0758049007e01fc01b91f3035247ba03fcee123fa070c900407d81f6361a018c08f006101d6319809e804308dc01040738ac204da031c0972809012e9ba815880934bb403e404580c62cc201dc07f183100de0c7817100d1009e0318b28800b00ec00780050082021401382d310a600da013c00500960124297803b010a009c26e800f004e0b4c02285f300e9009e01380f88093012c024403b809600ec0078005008203b40428005019e030c021807310ad030e0078085000a033c09183eb09ba0fa4061966b00ea0112091c04105a64e52067c00f0082009c07c81af00e7029c0398f29001607e406792328097003c00280410331009e013804a81f33c2c92181bd2475033e02f814880830394020409581d603b202bc06901ea0552029c0d301ea013c0674049800a03e401dc005010a003c03c80e100760124794925d038e06c49289243070600dc09183e92bb6498c096819f060901260b68aac8077017c00a8f24800b0124002803a8093021400280491d4a015c02980e31e52002cb309319019200a40f880951dfa3c2c2e1815480a7002c3c3403380a600ca011c0530045006602980188357014c1fa407f80a62d4a000c07f00010026004800081f303e400040a7814e0002056c0530159069e0299608829f053c00041a1866600020ccc33f0001056e0ad8000831f0c1c000418b857a00020c4c053047d060e029847c813b014c04e418189ee000205fc053017d025e029809682f7014cb01417980a656620bbc053069d05d6029879282e7014ca68416f80a64b0a0b4c0530e01058e0298be882bf014c59b415980a6069a082c0530209055e02990ba82ab014c458415180a622d20a4c053114d051e02988ac8287014ca224137ad7e000209ac0532cbd04ce02992cc825f014c97b412d80a6522a090c6c30001047eaad8000823b557c000411baa7a000208cd5430001045e7f38000822346cc000410fac460002085d369000104269bc800082034b7c00040fb8a5a0002077c52b000103b6377800081d71c5c00040e98dd60002073c6d500010396369800081c71b4400040e18e2a000206fc053198503760298c6281b7014c58140d780a6243206ac05319b1034e0298cd281a3014c65d40cf80a632e2065c05315fd03260298348818f014c0ed40c580a62932060c053149d02f60298a528177014c15c40b980a62e1a05bc053172102d60298a148163014c5c640af80a6302a055c05319e102860298ce8813f014c676409b80a633aa046c05319c501e6376800080af3a9476f82251e51012601d80530002029c7948ea5044a3b7c14082b916ce4b6c8da9136807701d47524005800a01d4899822122ed007600080532546030c058809d09160f4a002c08d000a47fc113914c800b0004029803b010a003c140800b0f0e598498c86d12abe004c01485bb25d6053c04a842509f61bb429580ad003a01e40488793069e1ecc2b094550e261f8400284a7100203749e2805702f6012204ac00100a618246c687fb0ace54e415c403b8016014c45383490075024e000936909850236114822322ed00fe029803e81171834044c0012c360542042d03f1c8e089c806408380c62c9a00fc053003d020602980dd018101f6029939c80f3014c005834900763bf203ac075237a089c75c40758436526201dd15f044e48ca00ac1910236361a008c00100a60244008803b002a3684556807502d2017c0ed847d1e163b7c1dd8ec3007d0056029816d00aa38447078a5314da00541948a4080eb014c5568cf100be0704747407382da)))) (q (q (ReplayFast.packedGroup 6 0x14140728100801f029c000400d82960844009802907860032001c2cf03190006000800b0006003c01d81490296245404b801107aa4bd400a400f801e0006000800b0192000c0a4818c8003002c001814914825984149809d012e02ec3c38ff50002053c133809104e618c4b4a80bc801f000c0058149001d005600080050022002c0318097013a000c16c89150d6e013401594f1008d003e00780110016018c04b809d000624541ea804d000a000400d857f0e8200aa008c0bb235a3b0c35780510355003e001800b0292032410f40038076000c00780ff001603f401080d702ae00540bb801f00220564012818700a90096077802480231c3c2b3810b0021007e00180fd003e00d416c401f80e2000c07e801f0016035c061802f0c3218340aa815111560b62017c0030016035c07e801506f6001401880bf030600f40c94025804a03b40ae800b0c3218340aa823d02a1009607e80388043007c001800b01fa00840328051000e009407b8eff1cc604ec8854021831a007c001800f01fe060c01780210195007e00180fd003e008401b8031029500fe07d80c68077002c0644031800a00c416c4037803e008400180fd006e0a8c00586271dba15840c24037803e0084001800f01fe002c064815703190086001800f01fe002c07e809700c602ec02e8021005e0b640ab82cd024a12d430c8b408043000c07e8036803f000c07e801f004200bc01bc015030500be005800301fa00bc98c8097001604a449981248043002c06b80c90319007e001800f01fe2d32007c00301fa003c02e80d30016007c0488d87038236846128d910d7e18ec1dc8c80803f000c07e8014801f000c07e800f002b00e4028400f800603f401c80d31b0e070403f80bb0016000c07e800f09f604f47ec80ed006e3a12007c0d31b0e0704048807f0176034c0058069019255b406c91f11c064a3487d801f0c6224bc94480c6800f034c28180d48007008401f800b0006003c00391b50192017c0b680611e06023c02b8f10800f000c00780510122005400580c9004200fc0b6805f1e5a3c0c034815100b602b40aa40038016008401f800300ca00040338181000e0194064803b00861b0428180d5011205d46a18e0d1856321c1e38378808703240348453062a48e201dc6190c1a022c2818d88800f000c01f818100ca019c07d8001001603240108007204e48d4b2981d71d2e022a003c06902a20554246803a8007002c00180d30d82023428a80af01ba1bec162800701c6010c06a84ab1e1e045436787df0f2e1fac395813f15da1362003c03f0042002c064800300b2054400396510f0e065c32b809e800f00fc005800301a6023428a80af0042032402c800702a2080c0a591c1021a060c042829480b3002c05780590136183403ac203016901660058005236a028430c90290086594c03b404381de53e2003c00b0c3218340aa91b502a1000e0058021000e324c0bb8329000630cc6d382a31d01000e0018d870d8202440058c33129a5a62003c09100420704021956d00b2000c6408d910652001a02cc00b009735f464089eb1849010e0e0800b00421454021804b1e1e1fa43da8765076a01640a04043800603bc28a86c103820244005802100ea326c30c8043224501d615180c90df60ca4a6080070cfa055491a404b8d82024400580211856321c15196970c6636d2021c005030602fc33b401589f6025400a40218016032406b818d012e027401080ab008600140bd806501f63caa021c00b01ae0324025804300ca03ec09580a880973a24886822721cd010e0e08dca8043002c06b80c9001e017c0288f031c82063401081831d1202e40828bcd0086426c9c8403f81d201d404c800b0176012c03280fb023a00fc05881d7011604540678503203e594c83e40cf8176002c0678fd7035a01a480e40cf8176002cb29905d044e395a058d0212402594c83f81391dc9012e03a804b017602dc050803f0161012e05d809900ea00fc0258d910d7e033a025c09100161b040678dc117ae30f428a81c10c7e0cbc079804b01de36b2067c091001618ec30c915103f62d8cb4b8b7a80eb03a403a8099817600fc06740758176002c074800301f2034c06a8503007e01d40578115013205bc079409981a6000c2a680910aaa03aca91800101f6034404c860d214d03e60b780e9000602ec005803f01f22d8c5e181471d022dea07cc0030c7e03e4001952312be041c08196531c7a40241138206820f309460885030225040e064811520f600ec034855501e503e66158c871c6636d2079c1150956140c7848e091bfa02146fd40e98016032406b80bb0319035eac980aa819f017c0b68ee48187050c06b401d8706007205ad1a30f0e0632056c02500a24b6c7618211035501ae02f806a814b087c3148041829201a428a8176801f0104007408f835e003a042c0ad001d01e6081800e80a30664007404982b6003a01ac0f3001d00c6177800e804b03a4007402185a6003a00fc079001d005e00581f8800b000406385610016003c00b80350002069c063808500f213ec0718173006259841068013004a00a42dd82cb0c160b6438980fd02fa007c3188005009203bc45780208093003c254936d012201240d39431025a56742a3812100a21bec2068a4100b2093a028c18d028e01a40aa87791e12) (ReplayFast.packedGroup 6 0x364405081b702c20054008cddd0546059c64d40078012003400585ab0c0e005c0228011004202f405580af000e036c08d80ff01aa46040b080df031604d2010c0090022005c0068607001600845568a2f004a008c3258203005200b2010c0090022003400b8045001600ac9508211005e313456d811b0c960cc40db8c2b00424f1a017c0090c0e080c0178b4d004600b601691c101f604d2017c1b7000200b60048023238200fc87a402b80120114015878b158e2f940db811b02c22f0a015c009008a002c6268adb16c6046c4db83d7185500960058a2f0f16289200bc011001200340058017000e008c6d08c4d155a1e2c28a850317ca372c6dc8025010d008e00484fb023600bc011803514fa13f45444007801202f4055811b000d005e004800d0c0e16ac015801701a602ac08d811901aa124c06f402b80122ab453e811b02320f3454440178012003430385ab000a00ac01881b3027600dc01981190c0e16ac0059181002e00b40b24037801236846e59181023e35b2018c00d0056002430385ab00163c9c0188119002e00ce03e802f1b0d005e004811b002e12446d384931aa100c635f8c4d17ca00940668b2d006100ae30385ab0d7e002c2c081c101223c9c0158c4d17ca009406680318772328a015c0090016046c08c804b0012046c03980179786124c5d7400d801e00240058c43154a365c6e9809b002e00446f4811b001a04646d88d6312361f7c3cb8f3d193d005e00780091b2e1b0404d8dd3154a002c6218b450aae06dc0b08db1023637a431d835f193d003600484fb023600bc6d884fb0056365c27e8dc2800b003c00284fb0056002c00b8001021e003200bc0090016001427d8031002e018a018c005001600c42c08041006500d62c080b30a2a35f2019c0330062160401a8e89034e031c0398132806b001401b80308067001427d802b00161e1c01a80310b02060c2778032806b00c42c0800b000a00eca1e8041006a020474480378b123bf201ac009006216040058005007613ec0158001023653340524031806a00c2019caa50016028c75a806300663ac201ac01b001100c600284fb00460004017c009005600bc16040239b0e369c2818a94802705dc64982c50d5a3c5a002c009001e008c009800101f6001405080151b82002c013cc3d13d6326a002c0090046004c00080fb01de001406a808d004e04d40698073023202dc06f809f03f605aa013c00b015e04540698161028a036c3b087e11236046406f4005800a002c0048023002601f4077804a800b002435f8023002603ec04880ef004e369c0e0800b185600146a4864100330ee464340058012004c00081170caa043c1498649004603ec0778da703821afc04882dd003236c40028df51b6a007c31a83b71669009e004801301f60244011800b0002009c01883a312360b843ef87e90f2e1ed43b2803518662b6c0e0932500e62d8a01ac0090046004c07d81151e7a00d40a24031983201bc6a840278012004c000810f0526192407d80910046002c35f8027006249dc1db801f15b500c600480130002043c149802301f60244b4b8031006b07046494031804600043248161003e2bc2013c0090026000407d80230c6a002c6248dc70382058408c8b488047002c00780090026000451780bd01f603bc5448a7d09562a7c0488aa90df218d400e8a6d09ea0cc40b780731421007600780bd04e6043c1499697148100662eb860704063cc4b288ebe80270024015800102360404073801900f218a400984248033108c0044017823600ac32e8f2a80130024008c675000100260088001017a005c06980090032029c00e81190776014c02f8ef6803b034c00480370033029c00581510032052402b805f1e220eec08c8157088203fc7264009814e002c0028009003a05540a4805702ee068c02f8e951e2206e401a83ba803b029c069801d01ea014c0628649003e00da00ec0a7002e007408c83bb1dee48a402f81a3018900760048091014e034c01b80c5018205a40ce4011802e007400280110002029c00483bb0172002c0a4805702ee017c4954011803a0004002800b014e002432480910022007c01180270292015c0ab805f05c1009e05380230d82257c0088091006e05a4013815f02c603d40d183fa804f257c0088091002e443442a8e89038608ec8574023802e002c03480230106068c886401d803a00c401c80270232364a01cc00b003a00c40a880010c92007c5528037814e005c02f806b007a012406381a302be3a22018c00b006200dc0d280d7007a2ab201bc0a70016069401c80f5006e029c0d28039001600f4517878b144a157c09b403d802e01b201cc017001605540368a9e806f052402f819100f60b8401ac11902ad00c66d08649003e011200ec01d00623684053800b00d236446128c811a82049c32087dc80630074000800b014e0eec01880190292015c02f8f108063029c1dd8017034a00c407a92288063069400b800b00ea0eec00b800b1456305402f804f1ded00760058151002e00746c98a75014e017c6c483bb10ca3bda00ec00b02a2005c00080a70776007477b805f154900760278cf88027004c00e402f8026024a015c013034100a6009969a804b004c1be402180264e1a00fc0132511006e009810a802b046c6d6401381c20002008c00109f6)) (q (ReplayFast.packedGroup 3 0x474048801b000a003c5448aa90c6a00745368011911a089c0b5400f8012000c00386bf023a024400d81c1001e36d431a8018801f00240e0800d0006001c08e809113d605840078b7b12be0532007c00100e62bc2006c0090006001c000811d012229f4022956d1b0e05340398bbe800f000c0058009001e04740008dc101422a7c0138014800700240078005001a002c0038c3d0406005c5a0801102360054011811900e600843c3815500050086004800f1b22356c2aa800b187a2a7c08a86c101422f5c6aa802101f63704825942a804303c4836812f02550046007800b187a004405040178012003c0058c3d153e) (q (ReplayFast.packedGroup 2 0x1c06980bd015e035404f808d000a037c324801f026a058406d40078012002c00386bf0006006c08e800d001e2a546198da71b8e552425586f90b5a004a007c009001a000c005800700020474048801b001e28bc93b8c49185605345b18137000a157c60c4005800e0044002400f8012003400180070002) (ReplayFast.packedGroup 0 0x90006000400d811d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31720 : (runProg 6 (evenMask 217) (s31720,get4 s31720 0) p31720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h106 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7076,(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z4739 u76 76),(R Z7728 u116 116),(R u20 Z922 20)⟩,⟨Z1826,Z5432,Z1826,Z1826⟩,⟨Z2667,(R Z6495 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z269,(R (R Z4010 u76 76) u106 106),(R (R Z7252 u28 28) u104 104),Z269⟩,⟨(R u71 Z1161 71),(R Z4870 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,(R Z6780 u68 68),Z2897,Z2897⟩⟩,⟨⟨(R Z461 u26 26),(R Z4356 u117 117),Z7443,(R Z461 u26 26)⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨Z2245,(R Z5663 u106 106),Z2245,Z2245⟩,⟨(R u62 Z3183 62),(R Z6853 u68 68),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z696,(R Z4554 u106 106),(R Z7568 u28 28),Z696⟩,⟨(R u1 Z1675 1),(R Z5237 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,(R Z5769 u106 106),Z2454,Z2454⟩,⟨Z3501,(R Z6955 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7126 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R Z4781 u76 76),(R (R Z7768 u28 28) u116 116),(R u20 Z980 20)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5470 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2683,(R Z6720 u68 68),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7283 u104 104),(R u7 Z302 7)⟩,⟨(R u20 Z1199 20),(R Z4895 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2050,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2050,Z2050⟩,⟨(R u57 Z2940 57),(R (R Z6799 u68 68) u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,(R (R (R Z4420 u63 63) u93 93) u127 127),Z7483,Z535⟩,⟨Z1461,(R (R Z5011 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2261,(R (R Z5697 u63 63) u127 127),Z2261,Z2261⟩,⟨(R Z3315 u127 127),(R Z6871 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4602,(R (R Z7595 u28 28) u116 116),(R u71 Z736 71)⟩,⟨Z1726,(R (R Z5257 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2503,(R (R (R Z5787 u63 63) u106 106) u127 127),Z2503,Z2503⟩,⟨Z3591,Z6979,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7168 u116 116),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R Z7808 u104 104),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨(R u62 Z2789 62),(R Z6739 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4112,Z7336,(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z4933 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,Z5606,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6817 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4468 u63 63) u127 127),(R Z7508 u82 82),(R Z569 u28 28)⟩,⟨(R Z1579 u63 63),(R (R Z5046 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u109 Z2339 109),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3376,(R Z6896 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z777,(R (R Z4670 u63 63) u127 127),(R Z7628 u116 116),Z777⟩,⟨(R Z1762 u106 106),Z5283,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2563,(R (R Z5842 u63 63) u127 127),Z2563,Z2563⟩,⟨Z3645,Z7019,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,Z3879,(R (R Z7213 u82 82) u116 116),Z163⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4847 u76 76),(R (R Z7846 u104 104) u116 116),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1971 u104 104),(R Z5519 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2850 u63 63),(R (R Z6759 u68 68) u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4251 u63 63) u127 127),(R Z7398 u82 82),(R u1 Z389 1)⟩,⟨Z1361,(R Z4968 u93 93),Z1361,Z1361⟩,⟨Z2221,Z5636,Z2221,Z2221⟩,⟨(R Z3092 u64 64),(R Z6835 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z654,(R (R Z4509 u63 63) u127 127),(R Z7535 u82 82),Z654⟩,⟨Z1639,Z5220,Z1639,Z1639⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5745,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3433,Z6920,Z3433,Z3433⟩⟩,⟨⟨(R Z810 u76 76),(R Z4710 u117 117),(R (R Z7680 u104 104) u116 116),(R Z810 u76 76)⟩,⟨Z1799,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1799,Z1799⟩,⟨Z2634,(R Z5863 u117 117),Z2634,Z2634⟩,⟨Z3708,Z7049,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R Z7084 u82 82),(R u1 Z16 1)⟩,⟨Z958,(R Z4745 u76 76),(R (R Z7739 u28 28) u116 116),Z958⟩,⟨Z1830,Z5440,Z1830,Z1830⟩,⟨Z2671,Z6519,Z2671,Z2671⟩⟩,⟨⟨Z287,(R Z4022 u76 76),Z7261,Z287⟩,⟨(R u71 Z1169 71),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5566 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2903 u64 64),(R Z6784 u68 68),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4367 u63 63) u127 127),(R Z7456 u104 104),(R u90 Z483 90)⟩,⟨Z1390,Z4993,Z1390,Z1390⟩,⟨Z2249,(R Z5670 u106 106),Z2249,Z2249⟩,⟨(R u62 Z3193 62),(R Z6857 u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4568 u106 106),(R Z7578 u28 28),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z5242,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,(R Z5774 u106 106),Z2472,Z2472⟩,⟨Z3512,Z6964,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z7143 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z989 20),(R Z4804 u76 76),(R Z7774 u116 116),(R u20 Z989 20)⟩,⟨(R Z1893 u45 45),Z5479,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2735,(R Z6725 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4072,(R Z7290 u116 116),(R u71 Z318 71)⟩,⟨Z1210,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z1210,Z1210⟩,⟨Z2083,(R Z5588 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R (R Z6803 u68 68) u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4432 u106 106),(R Z7489 u82 82),(R Z543 u76 76)⟩,⟨(R u62 Z1504 62),(R Z5016 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2274,(R Z5702 u117 117),Z2274,Z2274⟩,⟨Z3323,(R (R (R Z6876 u68 68) u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),Z4611,(R Z7610 u116 116),(R u71 Z745 71)⟩,⟨Z1734,(R Z5264 u117 117),Z1734,Z1734⟩,⟨Z2507,Z5804,Z2507,Z2507⟩,⟨Z3613,Z6984,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7185,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z4829 u76 76),(R Z7817 u116 116),Z1077⟩,⟨Z1939,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1939,Z1939⟩,⟨(R u126 Z2812 126),(R Z6744 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4120 u63 63) u127 127),Z7342,(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4952 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,(R Z5611 u106 106),Z2161,Z2161⟩,⟨(R u57 Z3022 57),(R Z6821 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4474 u106 106),(R Z7513 u82 82),Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5724 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3384,(R Z6903 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z787,Z4682,Z7634,Z787⟩,⟨Z1770,(R Z5294 u117 117),Z1770,Z1770⟩,⟨Z2585,Z5850,Z2585,Z2585⟩,⟨Z3661,Z7026,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3971 u63 63) u127 127),Z7218,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4856 u76 76),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1975,(R (R Z5532 u93 93) u106 106),Z1975,Z1975⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6764 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4320,(R Z7407 u82 82),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z4974 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R (R Z5642 u63 63) u127 127),Z2226,Z2226⟩,⟨Z3104,(R (R Z6839 u28 28) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z664,(R Z4516 u106 106),(R (R Z7541 u82 82) u104 104),Z664⟩,⟨Z1651,(R Z5224 u93 93),Z1651,Z1651⟩,⟨Z2401,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3443,Z6925,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7693 u28 28),(R u1 Z827 1)⟩,⟨Z1814,(R Z5418 u93 93),Z1814,Z1814⟩,⟨Z2652,(R (R Z5867 u63 63) u127 127),Z2652,Z2652⟩,⟨Z3715,Z7055,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7096,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7751 u28 28),(R Z967 u84 84)⟩,⟨Z1834,(R Z5454 u106 106),Z1834,Z1834⟩,⟨(R u20 Z2675 20),(R (R Z6683 u104 104) u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z291,(R Z4032 u76 76),Z7266,Z291⟩,⟨(R u71 Z1175 71),(R Z4886 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,(R Z5570 u93 93),Z2035,Z2035⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6789 u68 68),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z499,(R (R Z4384 u93 93) u106 106),Z7464,Z499⟩,⟨(R u90 Z1421 90),Z5000,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2253,Z5678,Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R (R Z6861 u68 68) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4578 u106 106),Z7585,(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R Z5246 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2481,Z2481⟩,⟨Z3528,(R Z6969 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7153 u104 104),(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4813 u76 76) u93 93),(R Z7787 u104 104),(R (R u20 Z996 20) u28 28)⟩,⟨(R u109 Z1899 109),Z5492,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2772,(R (R Z6729 u68 68) u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),(R Z4084 u106 106),Z7298,(R u71 Z322 71)⟩,⟨Z1223,Z4922,Z1223,Z1223⟩,⟨(R Z2105 u45 45),(R Z5594 u117 117),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z2956 121),(R Z6807 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z4447,(R Z7494 u82 82),Z548⟩,⟨(R u62 Z1516 62),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5706 u63 63) u127 127),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3335,(R (R Z6883 u68 68) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4619 u63 63) u127 127),Z7615,(R u71 Z751 71)⟩,⟨Z1744,(R Z5268 u106 106),Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z6990 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,Z7193,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R Z4835 u76 76),(R (R Z7825 u104 104) u116 116),Z1098⟩,⟨Z1950,(R Z5509 u93 93),Z1950,Z1950⟩,⟨(R u126 Z2818 126),(R (R Z6750 u68 68) u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4207,(R (R Z7360 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z4956 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5615 u106 106),Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R Z6825 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4486,(R (R Z7520 u82 82) u116 116),(R Z621 u45 45)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5208 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),(R (R Z5737 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,Z6909,Z3390,Z3390⟩⟩,⟨⟨Z799,(R (R Z4691 u63 63) u127 127),(R Z7641 u116 116),Z799⟩,⟨Z1787,(R Z5299 u117 117),Z1787,Z1787⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z5855,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3670,Z7038,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3991 u76 76),(R Z7225 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4861 u76 76) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R Z5539 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),(R Z6771 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4330 u106 106),Z7419,(R u65 Z424 65)⟩,⟨Z1370,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1370,Z1370⟩,⟨Z2237,(R (R Z5651 u63 63) u127 127),Z2237,Z2237⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6844 u28 28) u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z676,Z4536,(R (R Z7550 u82 82) u116 116),Z676⟩,⟨(R Z1655 u94 94),(R Z5229 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u109 Z2428 109),(R Z5754 u106 106),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3452,Z6933,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4728 u63 63) u127 127),Z7701,(R u65 Z853 65)⟩,⟨Z1818,(R Z5424 u93 93),Z1818,Z1818⟩,⟨Z2658,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2658,Z2658⟩,⟨Z3724,Z7064,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R Z7108 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R (R Z4774 u76 76) u106 106),(R (R Z7760 u28 28) u104 104),(R u20 Z973 20)⟩,⟨Z1838,(R (R Z5463 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u20 Z2679 20),(R Z6716 u68 68),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z295,(R Z4042 u76 76),Z7274,Z295⟩,⟨Z1191,(R (R Z4890 u76 76) u117 117),Z1191,Z1191⟩,⟨Z2042,(R Z5575 u93 93),Z2042,Z2042⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z6794 u68 68) u82 82),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z515,(R Z4412 u93 93),(R Z7472 u116 116),Z515⟩,⟨(R (R Z1445 u76 76) u84 84),Z5006,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2257,Z5693,Z2257,Z2257⟩,⟨(R u126 Z3303 126),(R Z6866 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7590 u28 28),(R u7 Z722 7)⟩,⟨Z1718,Z5253,Z1718,Z1718⟩,⟨Z2493,(R (R Z5783 u106 106) u117 117),Z2493,Z2493⟩,⟨Z3574,Z6974,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R Z7158 u104 104),(R u1 Z43 1)⟩,⟨Z1041,(R (R Z4820 u76 76) u93 93),(R Z7796 u116 116),Z1041⟩,⟨Z1924,Z5496,Z1924,Z1924⟩,⟨(R u62 Z2781 62),(R (R Z6734 u68 68) u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,Z7320,(R u71 Z327 71)⟩,⟨(R Z1230 u84 84),Z4926,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5602,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2963 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z555,Z4460,(R (R Z7499 u82 82) u116 116),Z555⟩,⟨Z1555,(R Z5038 u117 117),Z1555,Z1555⟩,⟨(R u109 Z2323 109),(R Z5712 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩,⟨⟨Z771,Z4656,(R Z7623 u104 104),Z771⟩,⟨Z1757,(R (R Z5273 u106 106) u117 117),Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7007 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3875,(R Z7202 u82 82),(R u20 Z158 20)⟩,⟨Z1105,(R Z4840 u76 76),(R Z7838 u116 116),Z1105⟩,⟨Z1959,(R Z5515 u93 93),Z1959,Z1959⟩,⟨Z2828,(R (R Z6754 u28 28) u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z362 71),Z4244,(R Z7375 u116 116),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z4964,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2213,(R (R Z5624 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u121 Z3059 121),(R (R Z6829 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u109 Z638 109),Z4494,(R (R (R Z7526 u28 28) u82 82) u104 104),(R u109 Z638 109)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5215,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z5741,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,(R Z6915 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z806 u76 76),Z4704,Z7653,(R Z806 u76 76)⟩,⟨Z1793,Z5305,Z1793,Z1793⟩,⟨Z2619,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2619,Z2619⟩,⟨Z3689,(R Z7043 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z263,(R Z4002 u76 76),(R Z7238 u28 28),Z263⟩,⟨(R u7 Z1146 7),(R (R Z4865 u76 76) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R (R Z5545 u93 93) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,(R Z6775 u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z431 65),Z4344,Z7433,(R u65 Z431 65)⟩,⟨Z1375,Z4984,Z1375,Z1375⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6849 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4549 u63 63) u127 127),(R (R Z7562 u82 82) u116 116),Z680⟩,⟨(R u1 Z1666 1),(R Z5233 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,(R Z5758 u106 106),Z2434,Z2434⟩,⟨Z3469,Z6942,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4732 u63 63) u127 127),(R Z7713 u104 104),(R u20 Z868 20)⟩,⟨Z1822,(R Z5428 u93 93),Z1822,Z1822⟩,⟨(R Z2662 u116 116),(R (R Z6023 u68 68) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,Z7071,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7077 u104 104),(R u1 Z6 1)⟩,⟨(R u20 Z926 20),(R Z4740 u76 76),Z7729,(R u20 Z926 20)⟩,⟨Z1827,(R Z5433 u106 106),Z1827,Z1827⟩,⟨Z2668,Z6497,Z2668,Z2668⟩⟩,⟨⟨Z270,(R (R Z4012 u76 76) u106 106),(R Z7253 u28 28),Z270⟩,⟨(R u71 Z1163 71),(R Z4871 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5553 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2899 u64 64),(R Z6781 u68 68),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z462,Z4360,(R (R Z7448 u28 28) u104 104),Z462⟩,⟨Z1387,(R (R Z4990 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2246,(R Z5665 u106 106),Z2246,Z2246⟩,⟨(R u62 Z3189 62),(R (R Z6854 u68 68) u116 116),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4555 u106 106),Z7571,(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z5238,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z5771 u106 106),Z2459,Z2459⟩,⟨Z3503,(R (R Z6957 u82 82) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R (R Z7132 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R Z4782 u76 76),Z7769,(R u20 Z982 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5471 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u20 Z2684 20),(R Z6722 u68 68),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4056,(R Z7284 u104 104),(R u7 Z308 7)⟩,⟨(R u20 Z1200 20),(R Z4896 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2052,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2052,Z2052⟩,⟨(R u57 Z2941 57),(R (R Z6800 u68 68) u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z538,Z4422,(R Z7484 u116 116),Z538⟩,⟨Z1469,(R Z5012 u106 106),Z1469,Z1469⟩,⟨Z2262,Z5699,Z2262,Z2262⟩,⟨Z3317,(R (R Z6872 u68 68) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z739 71),Z4604,(R Z7603 u116 116),(R u71 Z739 71)⟩,⟨Z1729,(R Z5258 u106 106),Z1729,Z1729⟩,⟨(R Z2504 u104 104),(R (R (R Z5788 u63 63) u106 106) u127 127),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3593,(R Z6980 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7173,(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4826 u76 76),(R (R Z7810 u104 104) u116 116),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1935,(R (R Z5502 u63 63) u127 127),Z1935,Z1935⟩,⟨(R u62 Z2790 62),(R Z6741 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4114,Z7337,(R u71 Z332 71)⟩,⟨Z1235,Z4934,Z1235,Z1235⟩,⟨Z2157,(R (R Z5607 u63 63) u127 127),Z2157,Z2157⟩,⟨Z3018,(R Z6818 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z570 u28 28),Z4470,(R (R Z7510 u82 82) u116 116),(R Z570 u28 28)⟩,⟨Z1584,Z5048,Z1584,Z1584⟩,⟨(R (R u109 Z2342 109) u125 125),Z5719,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩,⟨⟨Z779,(R (R Z4671 u63 63) u127 127),(R Z7630 u116 116),Z779⟩,⟨(R Z1763 u106 106),(R (R Z5284 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,(R (R Z5846 u63 63) u127 127),Z2576,Z2576⟩,⟨Z3647,Z7021,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z7215,Z194⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R Z7848 u104 104) u116 116),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1972 u104 104),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2851 u63 63),(R Z6760 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4252 u63 63) u127 127),(R Z7399 u82 82),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z4969 u93 93) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2222,(R (R Z5637 u63 63) u127 127),Z2222,Z2222⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6836 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z656,(R (R Z4510 u63 63) u127 127),(R (R Z7537 u82 82) u116 116),Z656⟩,⟨Z1642,(R (R Z5221 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u126 Z2388 126),(R (R Z5746 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,Z6921,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z814 1),(R Z4712 u117 117),(R Z7683 u116 116),(R u1 Z814 1)⟩,⟨Z1805,Z5310,Z1805,Z1805⟩,⟨Z2635,(R Z5864 u117 117),Z2635,Z2635⟩,⟨Z3710,(R Z7051 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R Z7088 u82 82),(R u1 Z18 1)⟩,⟨Z961,(R (R Z4747 u76 76) u117 117),(R (R Z7743 u28 28) u104 104),Z961⟩,⟨Z1831,(R (R Z5442 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2672,(R Z6533 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z288,(R Z4024 u76 76),Z7262,Z288⟩,⟨(R u71 Z1171 71),(R Z4883 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5567 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2904 u64 64),(R Z6785 u68 68),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4368 u63 63) u127 127),Z7457,(R (R Z488 u76 76) u106 106)⟩,⟨Z1391,Z4995,Z1391,Z1391⟩,⟨Z2250,(R (R (R Z5671 u63 63) u106 106) u127 127),Z2250,Z2250⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6858 u68 68) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4570 u106 106),Z7579,(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5243 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),(R (R Z5775 u106 106) u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3515,Z6965,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7146,(R u65 Z34 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4807 u76 76),Z7778,(R (R u20 Z992 20) u28 28)⟩,⟨Z1894,(R (R Z5480 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2740,(R (R Z6726 u68 68) u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z319 71),Z4074,(R Z7293 u82 82),(R u71 Z319 71)⟩,⟨Z1212,(R Z4901 u76 76),Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z5589,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),(R (R (R Z6804 u68 68) u82 82) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4434,(R Z7490 u82 82),(R Z544 u76 76)⟩,⟨(R u62 Z1509 62),(R (R Z5017 u106 106) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2276,(R Z5703 u117 117),Z2276,Z2276⟩,⟨Z3327,(R Z6878 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z746 71),Z4612,Z7612,(R u71 Z746 71)⟩,⟨Z1735,Z5265,Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z5805,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6985,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z7189,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z4831 u76 76),Z7822,Z1079⟩,⟨Z1942,Z5506,Z1942,Z1942⟩,⟨(R u126 Z2813 126),(R Z6745 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4200 u93 93),(R Z7343 u28 28),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4953,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,(R Z5612 u106 106),Z2162,Z2162⟩,⟨(R u57 Z3032 57),(R Z6822 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z602,(R Z4475 u106 106),(R Z7515 u82 82),Z602⟩,⟨(R (R Z1602 u93 93) u127 127),Z5054,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5733,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3385,Z6904,Z3385,Z3385⟩⟩,⟨⟨Z788,Z4684,Z7636,Z788⟩,⟨Z1773,Z5295,Z1773,Z1773⟩,⟨Z2586,(R (R Z5851 u63 63) u127 127),Z2586,Z2586⟩,⟨Z3663,Z7033,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3976 u76 76),(R Z7222 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z4857 u76 76),Z1129,Z1129⟩,⟨(R Z1976 u104 104),(R Z5536 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6766 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R (R Z7409 u82 82) u116 116),(R u65 Z418 65)⟩,⟨(R Z1366 u28 28),(R (R Z4975 u93 93) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2230,(R (R Z5646 u63 63) u127 127),Z2230,Z2230⟩,⟨Z3107,(R (R Z6840 u28 28) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z665,Z4519,(R (R Z7544 u82 82) u116 116),Z665⟩,⟨Z1652,(R (R Z5225 u93 93) u106 106),Z1652,Z1652⟩,⟨Z2408,Z5750,Z2408,Z2408⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨Z833,Z4722,(R (R Z7695 u28 28) u116 116),Z833⟩,⟨Z1815,(R Z5420 u93 93),Z1815,Z1815⟩,⟨Z2655,(R (R Z5868 u63 63) u127 127),Z2655,Z2655⟩,⟨Z3716,Z7056,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,Z7098,(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z4770 u76 76) u93 93),(R (R Z7752 u28 28) u116 116),(R Z968 u84 84)⟩,⟨Z1835,Z5457,Z1835,Z1835⟩,⟨(R u20 Z2676 20),(R Z6713 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z292,(R (R Z4036 u76 76) u117 117),(R Z7267 u104 104),Z292⟩,⟨Z1182,(R Z4887 u76 76),Z1182,Z1182⟩,⟨Z2036,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2036,Z2036⟩,⟨(R Z2926 u116 116),(R Z6790 u68 68),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z500,(R Z4387 u93 93),(R Z7466 u116 116),Z500⟩,⟨(R u90 Z1424 90),(R (R Z5001 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2254,(R (R Z5679 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z6863 u68 68),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4580 u106 106),(R Z7586 u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5247,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2486,(R Z5780 u106 106),Z2486,Z2486⟩,⟨Z3531,Z6971,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7154,(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4815 u76 76) u93 93),(R (R Z7789 u104 104) u116 116),Z1023⟩,⟨(R u109 Z1902 109),(R (R Z5493 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2774 62),(R Z6731 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4086,Z7303,(R u71 Z324 71)⟩,⟨Z1224,(R Z4923 u93 93),Z1224,Z1224⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5596,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2957 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z550,Z4448,(R (R Z7496 u82 82) u104 104),Z550⟩,⟨(R u62 Z1520 62),Z5027,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5707 u63 63) u127 127),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3337,(R Z6887 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z758,(R (R Z4620 u63 63) u127 127),(R Z7616 u116 116),Z758⟩,⟨Z1750,(R Z5270 u106 106),Z1750,Z1750⟩,⟨(R u121 Z2535 121),(R Z5812 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R (R Z6996 u28 28) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z7198,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,(R (R (R Z4837 u63 63) u76 76) u127 127),Z7827,Z1100⟩,⟨Z1955,(R Z5510 u93 93),Z1955,Z1955⟩,⟨(R Z2821 u117 117),(R Z6751 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4208,Z7367,(R u7 Z341 7)⟩,⟨(R u90 Z1317 90),Z4959,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2207,(R (R (R Z5616 u63 63) u106 106) u127 127),Z2207,Z2207⟩,⟨(R u121 Z3047 121),(R Z6826 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4490,(R Z7521 u82 82),(R Z625 u45 45)⟩,⟨Z1606,Z5209,Z1606,Z1606⟩,⟨(R u62 Z2364 62),Z5738,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3413,Z6910,Z3413,Z3413⟩⟩,⟨⟨Z800,(R (R Z4692 u63 63) u127 127),(R Z7648 u28 28),Z800⟩,⟨Z1788,Z5300,Z1788,Z1788⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z5856 u63 63) u127 127),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3672,(R Z7039 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3996 u76 76) u93 93),Z7227,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4862 u76 76) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z5540 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6772 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u106 106),Z7420,(R u65 Z427 65)⟩,⟨Z1372,Z4979,Z1372,Z1372⟩,⟨Z2238,(R (R Z5652 u63 63) u127 127),Z2238,Z2238⟩,⟨(R Z3120 u122 122),(R (R Z6845 u28 28) u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z677,(R Z4540 u117 117),(R (R Z7557 u82 82) u104 104),Z677⟩,⟨(R Z1656 u94 94),(R Z5230 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u109 Z2429 109),(R Z5755 u106 106),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3454,Z6934,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4729 u63 63) u127 127),(R Z7703 u116 116),(R u65 Z854 65)⟩,⟨Z1819,(R Z5425 u93 93),Z1819,Z1819⟩,⟨Z2659,(R (R Z5872 u63 63) u127 127),Z2659,Z2659⟩,⟨Z3732,(R Z7068 u82 82),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R Z7118 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R Z4775 u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u20 Z974 20)⟩,⟨Z1844,(R Z5464 u106 106),Z1844,Z1844⟩,⟨Z2680,(R (R Z6717 u68 68) u82 82),Z2680,Z2680⟩⟩,⟨⟨Z296,(R Z4044 u76 76),Z7275,Z296⟩,⟨(R u20 Z1193 20),(R Z4891 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2044,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2044,Z2044⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z6795 u68 68) u82 82),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z518,(R Z4416 u93 93),(R Z7479 u104 104),Z518⟩,⟨Z1449,(R Z5008 u117 117),Z1449,Z1449⟩,⟨Z2258,(R Z5694 u117 117),Z2258,Z2258⟩,⟨(R u126 Z3304 126),(R (R Z6867 u68 68) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4588 u63 63) u106 106) u127 127),(R Z7591 u28 28),(R u7 Z723 7)⟩,⟨Z1720,(R Z5254 u117 117),Z1720,Z1720⟩,⟨Z2499,(R (R Z5784 u106 106) u117 117),Z2499,Z2499⟩,⟨Z3575,Z6975,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R Z7163 u104 104),(R u1 Z44 1)⟩,⟨Z1044,(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7798 u104 104),Z1044⟩,⟨Z1925,Z5497,Z1925,Z1925⟩,⟨(R u62 Z2783 62),(R Z6735 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4104,(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨(R Z1231 u84 84),(R Z4927 u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5603,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6814 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z557,Z4464,(R Z7500 u82 82),Z557⟩,⟨Z1556,Z5039,Z1556,Z1556⟩,⟨(R u109 Z2325 109),(R (R Z5713 u106 106) u117 117),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨Z774,(R Z4660 u117 117),(R Z7624 u104 104),Z774⟩,⟨(R Z1759 u106 106),(R Z5274 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2548 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7009,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z3876,(R Z7203 u82 82),Z159⟩,⟨Z1106,(R Z4842 u76 76),(R Z7843 u104 104),Z1106⟩,⟨Z1960,(R Z5516 u93 93),Z1960,Z1960⟩,⟨Z2829,(R Z6755 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z363 71),Z4248,(R Z7378 u104 104),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z4965 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2216,Z5632,Z2216,Z2216⟩,⟨(R u121 Z3060 121),(R Z6830 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4496,(R (R (R Z7529 u28 28) u82 82) u116 116),(R Z646 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5216,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2370 u45 45),(R (R Z5742 u63 63) u127 127),(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3425,Z6916,Z3425,Z3425⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4706 u63 63) u127 127),(R Z7658 u116 116),(R Z807 u76 76)⟩,⟨Z1794,(R (R Z5306 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2620,Z5860,Z2620,Z2620⟩,⟨Z3696,Z7044,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z265,(R Z4003 u76 76),Z7239,Z265⟩,⟨(R u7 Z1148 7),(R (R Z4866 u76 76) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z6776 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z436,Z4348,Z7435,Z436⟩,⟨Z1376,Z4985,Z1376,Z1376⟩,⟨Z2242,(R Z5659 u117 117),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6850 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z683,(R (R Z4550 u63 63) u127 127),(R (R Z7564 u82 82) u116 116),Z683⟩,⟨(R u1 Z1668 1),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u109 Z2438 109),(R Z5759 u106 106),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3470,(R Z6947 u82 82),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z877 20),(R Z4734 u76 76),Z7714,(R u20 Z877 20)⟩,⟨Z1823,(R Z5429 u93 93),Z1823,Z1823⟩,⟨(R Z2663 u116 116),Z6127,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7072 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7078,(R u1 Z7 1)⟩,⟨Z943,(R (R Z4741 u76 76) u106 106),(R Z7732 u116 116),Z943⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨Z2669,Z6499,Z2669,Z2669⟩⟩,⟨⟨Z272,(R Z4014 u76 76),(R Z7254 u28 28),Z272⟩,⟨(R u71 Z1165 71),(R Z4873 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5557 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2900 u64 64),(R Z6782 u68 68),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z466 u26 26),Z4364,(R Z7449 u28 28),(R Z466 u26 26)⟩,⟨Z1388,Z4991,Z1388,Z1388⟩,⟨Z2247,(R Z5666 u106 106),Z2247,Z2247⟩,⟨(R u62 Z3191 62),(R Z6855 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4562 u106 106),(R Z7576 u116 116),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),Z5240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z5772 u106 106),Z2461,Z2461⟩,⟨Z3505,(R Z6961 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z7133 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z983 20),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7771 u104 104),(R u20 Z983 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u20 Z2685 20),(R Z6723 u68 68),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z310 7),Z4064,(R (R Z7285 u104 104) u116 116),(R u7 Z310 7)⟩,⟨(R u20 Z1201 20),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2053,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2053,Z2053⟩,⟨(R u57 Z2942 57),(R (R (R Z6801 u68 68) u82 82) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4423,(R Z7486 u116 116),(R Z540 u76 76)⟩,⟨Z1470,(R Z5014 u106 106),Z1470,Z1470⟩,⟨Z2268,Z5700,Z2268,Z2268⟩,⟨Z3319,(R (R Z6874 u68 68) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z740 71),(R Z4607 u117 117),Z7605,(R u71 Z740 71)⟩,⟨Z1731,Z5261,Z1731,Z1731⟩,⟨(R Z2505 u104 104),Z5800,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3596,(R Z6982 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3859,Z7176,(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4827 u76 76),(R Z7813 u116 116),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1936,(R Z5503 u117 117),Z1936,Z1936⟩,⟨(R u62 Z2792 62),(R Z6742 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4118 u63 63) u127 127),(R Z7338 u104 104),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z4935,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,(R Z5608 u106 106),Z2159,Z2159⟩,⟨(R u57 Z3020 57),(R (R Z6819 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4471,(R Z7511 u82 82),(R Z571 u28 28)⟩,⟨Z1585,(R (R Z5050 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R u109 Z2344 109) u125 125),Z5722,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3380,(R Z6899 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z780,Z4676,(R Z7632 u116 116),Z780⟩,⟨(R Z1764 u106 106),Z5292,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,(R Z5847 u117 117),Z2581,Z2581⟩,⟨Z3651,(R Z7022 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3895 u76 76),Z7216,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z4849 u76 76) u106 106),(R Z7849 u116 116),(R Z1126 u94 94)⟩,⟨(R Z1973 u104 104),(R Z5523 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2857,(R Z6761 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u93 93),(R (R Z7401 u28 28) u82 82),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z4972 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2223,(R Z5639 u117 117),Z2223,Z2223⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6837 u68 68) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4511 u63 63) u127 127),(R Z7538 u82 82),Z657⟩,⟨Z1649,(R Z5222 u93 93),Z1649,Z1649⟩,⟨(R u126 Z2390 126),(R Z5747 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3439,Z6923,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z817 1),(R Z4716 u117 117),(R Z7687 u116 116),(R u1 Z817 1)⟩,⟨Z1808,(R (R Z5311 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2637,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2637,Z2637⟩,⟨Z3712,Z7053,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R (R Z7090 u82 82) u104 104),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4748 u76 76),(R (R Z7749 u28 28) u104 104),(R Z964 u84 84)⟩,⟨Z1832,Z5452,Z1832,Z1832⟩,⟨(R u20 Z2673 20),(R Z6595 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z289,(R Z4028 u76 76),(R Z7263 u116 116),Z289⟩,⟨(R u71 Z1172 71),(R Z4884 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,(R Z6786 u68 68),Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4372 u93 93),(R Z7459 u116 116),Z493⟩,⟨Z1392,Z4996,Z1392,Z1392⟩,⟨Z2251,Z5673,Z2251,Z2251⟩,⟨(R u126 Z3201 126),(R Z6859 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4572 u106 106),Z7581,(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5244,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),(R Z5776 u106 106),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3519,Z6967,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7147 u104 104),(R u1 Z36 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4811 u76 76),(R Z7780 u116 116),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1895 u45 45),Z5488,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2741,(R Z6727 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),Z4076,Z7294,(R u71 Z320 71)⟩,⟨Z1217,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1217,Z1217⟩,⟨(R u57 Z2091 57),Z5591,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),(R (R Z6805 u68 68) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z545,Z4435,(R (R Z7491 u28 28) u82 82),Z545⟩,⟨(R u62 Z1510 62),(R Z5018 u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2285,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2285,Z2285⟩,⟨Z3328,(R (R Z6879 u68 68) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R Z7613 u104 104),(R u71 Z748 71)⟩,⟨Z1739,Z5266,Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z6986,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7191,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z4832 u76 76),(R Z7823 u104 104),Z1082⟩,⟨Z1945,(R (R Z5507 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u126 Z2815 126),(R (R Z6746 u68 68) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4204,(R Z7356 u28 28),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4954,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2189,(R (R Z5613 u106 106) u117 117),Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R Z6823 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z605,(R Z4476 u106 106),(R (R Z7517 u82 82) u104 104),Z605⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5055 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2348,Z5735,Z2348,Z2348⟩,⟨Z3386,Z6905,Z3386,Z3386⟩⟩,⟨⟨Z794,Z4688,Z7637,Z794⟩,⟨Z1779,Z5296,Z1779,Z1779⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5852 u63 63) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3665,Z7035,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3983 u76 76),Z7223,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5537 u93 93),Z1977,Z1977⟩,⟨(R Z2874 u117 117),(R Z6767 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4324,Z7412,(R u65 Z421 65)⟩,⟨Z1368,(R Z4976 u93 93),Z1368,Z1368⟩,⟨Z2232,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2232,Z2232⟩,⟨Z3116,(R (R Z6841 u28 28) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z667,Z4528,(R (R Z7547 u82 82) u104 104),Z667⟩,⟨(R Z1653 u94 94),(R Z5226 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2423 u45 45),(R (R Z5751 u63 63) u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3446,Z6928,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z849 65),Z4724,Z7698,(R u65 Z849 65)⟩,⟨Z1816,(R (R Z5421 u93 93) u106 106),Z1816,Z1816⟩,⟨Z2656,(R Z5869 u117 117),Z2656,Z2656⟩,⟨Z3718,Z7059,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,Z7100,(R u65 Z23 65)⟩,⟨Z969,(R Z4771 u76 76),(R (R Z7757 u28 28) u116 116),Z969⟩,⟨Z1836,Z5458,Z1836,Z1836⟩,⟨Z2677,(R Z6714 u68 68),Z2677,Z2677⟩⟩,⟨⟨Z293,(R Z4038 u76 76),(R Z7270 u116 116),Z293⟩,⟨(R u20 Z1183 20),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2038,(R (R Z5573 u93 93) u117 117),Z2038,Z2038⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z6791 u68 68) u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z503,(R Z4400 u93 93),(R Z7469 u104 104),Z503⟩,⟨Z1427,(R Z5002 u106 106),Z1427,Z1427⟩,⟨Z2255,Z5691,Z2255,Z2255⟩,⟨(R u126 Z3301 126),(R (R Z6864 u68 68) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4582 u106 106),Z7587,(R u7 Z719 7)⟩,⟨Z1706,(R Z5248 u106 106),Z1706,Z1706⟩,⟨Z2487,(R Z5781 u106 106),Z2487,Z2487⟩,⟨Z3534,(R Z6972 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7155,(R u1 Z40 1)⟩,⟨Z1032,(R (R (R Z4816 u76 76) u93 93) u106 106),(R Z7792 u116 116),Z1032⟩,⟨(R u109 Z1908 109),Z5494,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u62 Z2777 62),(R Z6732 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R Z7308 u82 82),(R u71 Z325 71)⟩,⟨Z1228,Z4924,Z1228,Z1228⟩,⟨(R u121 Z2123 121),(R (R Z5597 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z6809 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4452,(R Z7497 u82 82),Z551⟩,⟨Z1553,(R (R Z5028 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2293 u76 76),(R Z5710 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3339,Z6888,Z3339,Z3339⟩⟩,⟨⟨Z765,Z4652,Z7617,Z765⟩,⟨Z1751,(R Z5271 u106 106),Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z7001,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,Z7199,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,(R Z4838 u76 76),(R Z7828 u116 116),Z1101⟩,⟨Z1956,(R (R Z5511 u93 93) u106 106),Z1956,Z1956⟩,⟨Z2825,(R Z6752 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),Z4232,Z7370,(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z4960,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2210,Z5618,Z2210,Z2210⟩,⟨(R u121 Z3048 121),(R (R Z6827 u68 68) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4491,(R (R Z7522 u28 28) u82 82),(R u109 Z629 109)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5211,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z5739 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3415,Z6911,Z3415,Z3415⟩⟩,⟨⟨Z804,(R Z4696 u117 117),(R (R Z7650 u28 28) u116 116),Z804⟩,⟨Z1790,Z5301,Z1790,Z1790⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),(R Z5857 u117 117),(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,⟨Z3675,Z7040,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,(R Z3998 u76 76),(R Z7228 u28 28),Z247⟩,⟨(R u7 Z1143 7),(R (R Z4863 u76 76) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R Z6773 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R Z7421 u116 116),(R u65 Z428 65)⟩,⟨Z1373,Z4980,Z1373,Z1373⟩,⟨Z2239,(R Z5653 u106 106),Z2239,Z2239⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z678,Z4542,(R (R Z7558 u82 82) u104 104),Z678⟩,⟨(R Z1658 u94 94),(R (R Z5231 u93 93) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u109 Z2431 109),(R Z5756 u106 106),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3456,Z6937,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4730 u63 63) u127 127),Z7704,(R u65 Z856 65)⟩,⟨Z1820,(R Z5426 u93 93),Z1820,Z1820⟩,⟨(R Z2660 u116 116),(R Z5971 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3742,Z7069,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,Z7119,(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R Z4777 u76 76),(R (R Z7764 u28 28) u116 116),(R u20 Z976 20)⟩,⟨Z1846,(R Z5466 u106 106),Z1846,Z1846⟩,⟨(R u20 Z2681 20),(R Z6718 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z297,(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7276 u116 116),Z297⟩,⟨(R u20 Z1195 20),(R Z4892 u76 76),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2047,(R Z5579 u93 93),Z2047,Z2047⟩,⟨(R u57 Z2938 57),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z519,(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z7481 u104 104) u116 116),Z519⟩,⟨Z1450,Z5009,Z1450,Z1450⟩,⟨Z2259,Z5695,Z2259,Z2259⟩,⟨(R u126 Z3305 126),(R Z6868 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4594,(R (R Z7592 u28 28) u104 104),(R u7 Z725 7)⟩,⟨Z1723,Z5255,Z1723,Z1723⟩,⟨(R Z2501 u104 104),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3579,Z6976,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R Z7164 u104 104),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4823 u76 76) u93 93),Z7799,Z1046⟩,⟨Z1928,(R (R Z5498 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2786 62),(R Z6737 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4108 u117 117),(R Z7333 u28 28),(R u71 Z329 71)⟩,⟨Z1232,Z4931,Z1232,Z1232⟩,⟨Z2138,(R Z5604 u117 117),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6815 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z561,(R (R Z4466 u63 63) u127 127),(R Z7501 u82 82),Z561⟩,⟨Z1564,Z5040,Z1564,Z1564⟩,⟨(R u109 Z2334 109),(R Z5714 u106 106),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩,⟨⟨Z775,Z4662,(R (R Z7625 u104 104) u116 116),Z775⟩,⟨(R Z1760 u106 106),(R Z5275 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2556 u117 117),Z5840,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,Z7010,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3877,(R Z7204 u82 82),(R u20 Z160 20)⟩,⟨Z1112,(R (R Z4845 u76 76) u117 117),(R (R Z7844 u104 104) u116 116),Z1112⟩,⟨Z1968,(R (R Z5517 u93 93) u117 117),Z1968,Z1968⟩,⟨Z2837,(R Z6757 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4249 u63 63) u127 127),Z7384,(R u71 Z368 71)⟩,⟨Z1341,(R Z4966 u93 93),Z1341,Z1341⟩,⟨Z2217,(R Z5634 u117 117),Z2217,Z2217⟩,⟨(R Z3069 u127 127),(R Z6832 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z652,Z4504,(R Z7531 u82 82),Z652⟩,⟨Z1637,(R Z5218 u117 117),Z1637,Z1637⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5743 u117 117),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3427,(R Z6918 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z808,(R (R Z4707 u63 63) u127 127),Z7659,Z808⟩,⟨Z1796,(R Z5307 u117 117),Z1796,Z1796⟩,⟨Z2623,(R (R Z5861 u63 63) u127 127),Z2623,Z2623⟩,⟨Z3706,Z7046,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,(R Z4006 u76 76),Z7244,Z267⟩,⟨(R u7 Z1149 7),(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R (R Z5548 u93 93) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2890,(R (R Z6777 u68 68) u116 116),Z2890,Z2890⟩⟩,⟨⟨Z440,Z4350,(R Z7439 u104 104),Z440⟩,⟨Z1377,(R Z4987 u117 117),Z1377,Z1377⟩,⟨Z2243,Z5661,Z2243,Z2243⟩,⟨(R u62 Z3181 62),(R (R Z6851 u68 68) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z689,(R (R Z4551 u63 63) u127 127),(R (R Z7566 u82 82) u116 116),Z689⟩,⟨(R u1 Z1672 1),Z5235,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2440 109),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3471,(R Z6950 u82 82),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4737 u76 76) u93 93),(R Z7723 u104 104),(R u20 Z880 20)⟩,⟨Z1824,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1824,Z1824⟩,⟨(R Z2664 u116 116),Z6191,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,Z7073,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7080 u116 116),(R u1 Z12 1)⟩,⟨Z954,(R Z4744 u76 76),(R Z7737 u28 28),Z954⟩,⟨Z1829,Z5437,Z1829,Z1829⟩,⟨(R u20 Z2670 20),Z6517,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z284,(R Z4016 u76 76),(R (R Z7255 u28 28) u116 116),Z284⟩,⟨(R u71 Z1167 71),(R Z4874 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2902 u64 64),(R (R Z6783 u28 28) u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4366 u63 63) u127 127),(R (R Z7451 u28 28) u116 116),(R u90 Z472 90)⟩,⟨Z1389,(R Z4992 u106 106),Z1389,Z1389⟩,⟨Z2248,(R (R Z5668 u106 106) u117 117),Z2248,Z2248⟩,⟨(R u62 Z3192 62),(R Z6856 u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4564 u106 106),Z7577,(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5241,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R (R (R Z5773 u63 63) u106 106) u127 127),Z2463,Z2463⟩,⟨Z3509,Z6963,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7141,(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R (R Z4803 u76 76) u106 106),Z7772,(R u20 Z986 20)⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨(R u20 Z2686 20),(R Z6724 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4068 u93 93),(R Z7288 u116 116),(R u7 Z317 7)⟩,⟨Z1202,(R (R Z4898 u76 76) u117 117),Z1202,Z1202⟩,⟨Z2054,Z5587,Z2054,Z2054⟩,⟨(R u57 Z2943 57),(R (R Z6802 u68 68) u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4430 u106 106),(R Z7488 u116 116),(R Z541 u76 76)⟩,⟨Z1472,(R Z5015 u106 106),Z1472,Z1472⟩,⟨Z2273,(R (R Z5701 u63 63) u127 127),Z2273,Z2273⟩,⟨Z3321,(R (R Z6875 u68 68) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4610,(R Z7607 u104 104),(R u71 Z742 71)⟩,⟨Z1732,Z5262,Z1732,Z1732⟩,⟨(R Z2506 u104 104),(R (R Z5801 u63 63) u127 127),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7179,Z88⟩,⟨Z1076,(R (R Z4828 u76 76) u106 106),(R Z7815 u116 116),Z1076⟩,⟨Z1937,(R Z5504 u117 117),Z1937,Z1937⟩,⟨(R u126 Z2809 126),(R (R Z6743 u68 68) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R (R Z4119 u63 63) u127 127),Z7339,Z334⟩,⟨(R u57 Z1254 57),(R (R Z4936 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2160,(R Z5610 u106 106),Z2160,Z2160⟩,⟨(R u57 Z3021 57),(R Z6820 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4472,(R (R Z7512 u28 28) u82 82),(R Z572 u28 28)⟩,⟨(R Z1600 u93 93),(R Z5051 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5723,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3382,Z6901,Z3382,Z3382⟩⟩,⟨⟨Z783,(R Z4680 u117 117),(R Z7633 u28 28),Z783⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨Z2582,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2582,Z2582⟩,⟨Z3656,Z7023,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3966,(R Z7217 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4852 u76 76),(R Z7851 u116 116),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z1974 u104 104),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2858,(R (R Z6762 u68 68) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z405 1),Z4318,(R Z7402 u82 82),(R u1 Z405 1)⟩,⟨(R Z1364 u28 28),(R Z4973 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,Z5640,Z2224,Z2224⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6838 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4512 u63 63) u127 127),(R Z7539 u82 82),Z663⟩,⟨Z1650,(R Z5223 u93 93),Z1650,Z1650⟩,⟨(R u126 Z2394 126),(R Z5748 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z6924,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7688 u28 28),(R u1 Z823 1)⟩,⟨Z1813,(R (R Z5312 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2651,Z5866,Z2651,Z2651⟩,⟨Z3713,(R Z7054 u82 82),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R (R Z7093 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4749 u76 76),(R Z7750 u28 28),(R Z966 u84 84)⟩,⟨Z1833,(R (R Z5453 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2674,(R (R Z6681 u104 104) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z290,(R Z4030 u76 76),Z7265,Z290⟩,⟨(R u71 Z1174 71),(R (R Z4885 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2032,(R Z5569 u93 93),Z2032,Z2032⟩,⟨Z2913,(R (R Z6788 u68 68) u104 104),Z2913,Z2913⟩⟩,⟨⟨Z496,(R Z4376 u93 93),(R Z7463 u104 104),Z496⟩,⟨Z1393,Z4997,Z1393,Z1393⟩,⟨Z2252,(R Z5676 u117 117),Z2252,Z2252⟩,⟨(R u126 Z3202 126),(R Z6860 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4576 u106 106) u117 117),Z7584,(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5245,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),(R Z5777 u106 106),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3524,Z6968,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7150 u116 116),(R u1 Z37 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R (R Z4812 u63 63) u76 76) u127 127),(R Z7785 u116 116),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1897 u45 45),Z5491,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2744,(R Z6728 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z321 71),Z4080,Z7295,(R u71 Z321 71)⟩,⟨Z1222,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1222,Z1222⟩,⟨(R u57 Z2093 57),Z5592,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),(R Z6806 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,Z4445,(R Z7492 u82 82),Z547⟩,⟨(R u62 Z1515 62),(R Z5019 u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5705,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3333,(R (R Z6881 u68 68) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4618 u63 63) u127 127),Z7614,(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5267 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u57 Z2516 57),Z5809,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,Z6988,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R Z7192 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z4834 u76 76) u117 117),(R Z7824 u104 104),Z1088⟩,⟨Z1948,(R (R Z5508 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u126 Z2816 126),(R Z6749 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4206,(R (R Z7357 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z4955,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z5614 u106 106),Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R (R Z6824 u68 68) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4478,(R Z7518 u82 82),Z620⟩,⟨(R Z1604 u127 127),(R (R Z5056 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2360 62),Z5736,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,Z6906,Z3388,Z3388⟩⟩,⟨⟨Z798,(R (R Z4689 u63 63) u127 127),Z7639,Z798⟩,⟨Z1782,(R (R Z5297 u63 63) u127 127),Z1782,Z1782⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z5854,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,⟨Z3668,Z7037,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3984 u76 76),Z7224,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4859 u76 76) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6770 u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4328,(R Z7418 u104 104),(R u65 Z422 65)⟩,⟨Z1369,(R Z4977 u93 93),Z1369,Z1369⟩,⟨Z2236,Z5650,Z2236,Z2236⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z675,Z4530,(R Z7549 u82 82),Z675⟩,⟨(R Z1654 u94 94),(R Z5228 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z5752 u63 63) u127 127),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3451,(R Z6932 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4726 u63 63) u127 127),(R Z7700 u104 104),(R u65 Z851 65)⟩,⟨Z1817,(R Z5422 u93 93),Z1817,Z1817⟩,⟨Z2657,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2657,Z2657⟩,⟨Z3722,Z7062,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R Z7105 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R Z4772 u76 76),(R (R Z7759 u28 28) u104 104),(R u20 Z971 20)⟩,⟨Z1837,Z5462,Z1837,Z1837⟩,⟨Z2678,(R Z6715 u68 68),Z2678,Z2678⟩⟩,⟨⟨Z294,(R Z4040 u76 76),(R Z7273 u104 104),Z294⟩,⟨(R u20 Z1189 20),(R Z4889 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2041,(R Z5574 u93 93),Z2041,Z2041⟩,⟨(R Z2928 u104 104),(R (R Z6793 u68 68) u82 82),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z514,(R (R Z4408 u93 93) u117 117),Z7470,Z514⟩,⟨(R u90 Z1433 90),Z5005,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2256,(R (R Z5692 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R Z6865 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7588 u28 28),(R u7 Z720 7)⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨Z2490,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2490,Z2490⟩,⟨Z3572,Z6973,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7156 u116 116),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z4819 u76 76) u93 93),Z7793,Z1038⟩,⟨(R Z1920 u117 117),(R Z5495 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2780 62),(R Z6733 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R Z7309 u82 82),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z4925,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5598 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),(R Z6811 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,(R Z4456 u117 117),(R Z7498 u82 82),Z553⟩,⟨Z1554,Z5036,Z1554,Z1554⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5711 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨Z770,Z4654,Z7622,Z770⟩,⟨Z1754,(R Z5272 u106 106),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z5814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7003,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3874,(R Z7200 u116 116),(R u20 Z155 20)⟩,⟨Z1102,(R (R Z4839 u76 76) u106 106),(R Z7830 u116 116),Z1102⟩,⟨Z1957,(R Z5512 u93 93),Z1957,Z1957⟩,⟨Z2826,(R Z6753 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),(R Z4240 u117 117),Z7371,(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4963,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2212,Z5620,Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R Z6828 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4492,(R (R Z7524 u28 28) u82 82),(R u109 Z632 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5212 u106 106),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z5740,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3420,(R Z6912 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z805 u76 76),Z4700,Z7652,(R Z805 u76 76)⟩,⟨Z1791,(R (R Z5302 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2613,(R Z5858 u117 117),Z2613,Z2613⟩,⟨Z3677,Z7042,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z262,(R Z3999 u76 76),Z7237,Z262⟩,⟨(R u7 Z1145 7),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R (R Z5544 u93 93) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,(R (R Z6774 u68 68) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z430 65),Z4342,Z7430,(R u65 Z430 65)⟩,⟨Z1374,(R Z4981 u106 106),Z1374,Z1374⟩,⟨Z2240,Z5657,Z2240,Z2240⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6848 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z679,Z4544,(R (R (R Z7559 u82 82) u104 104) u116 116),Z679⟩,⟨(R u1 Z1663 1),(R Z5232 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,(R (R Z5757 u106 106) u117 117),Z2432,Z2432⟩,⟨Z3458,Z6940,Z3458,Z3458⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4731 u63 63) u127 127),(R Z7710 u116 116),(R Z859 u82 82)⟩,⟨Z1821,(R (R Z5427 u93 93) u117 117),Z1821,Z1821⟩,⟨(R Z2661 u116 116),(R (R Z6021 u68 68) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3750,Z7070,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,Z7124,(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R Z4778 u76 76),(R (R Z7766 u28 28) u116 116),(R u20 Z977 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5467 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u20 Z2682 20),(R Z6719 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z298,(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7278 u104 104),Z298⟩,⟨Z1197,(R (R (R Z4893 u63 63) u76 76) u127 127),Z1197,Z1197⟩,⟨Z2048,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2048,Z2048⟩,⟨(R u57 Z2939 57),(R (R Z6797 u68 68) u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z531,(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7482 u104 104),Z531⟩,⟨Z1458,Z5010,Z1458,Z1458⟩,⟨Z2260,Z5696,Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R (R Z6869 u68 68) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4599,(R Z7594 u28 28),(R u71 Z733 71)⟩,⟨Z1724,Z5256,Z1724,Z1724⟩,⟨(R Z2502 u104 104),(R Z5786 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3589,Z6978,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R (R Z7165 u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R (R Z4824 u76 76) u93 93),(R Z7801 u116 116),(R Z1072 u117 117)⟩,⟨Z1929,Z5500,Z1929,Z1929⟩,⟨(R u62 Z2787 62),(R (R Z6738 u28 28) u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4110,Z7335,(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),Z4932,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2141,Z5605,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6816 u68 68) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z564,(R (R Z4467 u63 63) u127 127),(R Z7503 u82 82),Z564⟩,⟨Z1565,(R (R Z5041 u63 63) u127 127),Z1565,Z1565⟩,⟨(R u109 Z2336 109),(R Z5715 u106 106),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨Z776,Z4664,Z7627,Z776⟩,⟨Z1761,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1761,Z1761⟩,⟨Z2560,Z5841,Z2560,Z2560⟩,⟨Z3644,Z7018,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3878,(R Z7211 u82 82),(R u20 Z161 20)⟩,⟨Z1118,(R Z4846 u76 76),(R Z7845 u104 104),Z1118⟩,⟨Z1969,(R Z5518 u93 93),Z1969,Z1969⟩,⟨Z2838,(R Z6758 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4250 u63 63) u127 127),(R (R Z7390 u104 104) u116 116),(R (R Z386 u68 68) u104 104)⟩,⟨Z1358,(R Z4967 u93 93),Z1358,Z1358⟩,⟨Z2220,Z5635,Z2220,Z2220⟩,⟨Z3071,(R (R Z6834 u68 68) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z653,Z4506,(R (R Z7534 u82 82) u104 104),Z653⟩,⟨Z1638,Z5219,Z1638,Z1638⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5744,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3430,Z6919,Z3430,Z3430⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4708 u63 63) u127 127),Z7672,(R Z809 u76 76)⟩,⟨Z1797,(R Z5308 u117 117),Z1797,Z1797⟩,⟨Z2632,(R (R Z5862 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3707,(R Z7048 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z268,(R Z4008 u76 76),(R Z7246 u116 116),Z268⟩,⟨(R u71 Z1158 71),(R Z4869 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R (R Z5549 u93 93) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2891,(R (R Z6779 u68 68) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z453,Z4352,(R Z7442 u116 116),Z453⟩,⟨Z1378,Z4988,Z1378,Z1378⟩,⟨Z2244,(R (R Z5662 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u62 Z3182 62),(R Z6852 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z691,(R (R Z4552 u63 63) u127 127),Z7567,Z691⟩,⟨(R u1 Z1674 1),Z5236,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2452 u127 127),(R Z5768 u106 106),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3477,(R Z6953 u82 82),Z3477,Z3477⟩⟩,⟨⟨Z917,(R Z4738 u76 76),(R (R Z7725 u104 104) u116 116),Z917⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨Z2665,Z6245,Z2665,Z2665⟩,⟨Z3758,Z7075,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31720 ok31720)
