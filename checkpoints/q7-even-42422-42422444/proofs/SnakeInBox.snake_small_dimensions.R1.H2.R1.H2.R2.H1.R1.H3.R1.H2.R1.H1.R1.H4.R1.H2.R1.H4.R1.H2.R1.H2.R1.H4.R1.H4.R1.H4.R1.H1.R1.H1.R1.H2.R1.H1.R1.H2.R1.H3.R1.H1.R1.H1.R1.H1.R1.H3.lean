import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026932871938015272) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1130525563401519142) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 135804250415255) (lf 104464745562150) (lf 135804250415255) (lf 135804250415255)) (lf 3211543)) (node (node (lf 1269899) (lf 126450682822714) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 999873890375335944) (lf 4362575901) (lf 4362575901)) (lf 12913148743045081579550) (lf 3457381)) (node (node (lf 3422773267) (lf 116561923440716) (lf 3422773267) (lf 3422773267)) (node (lf 57730333745223) (lf 1071933684510261260) (lf 57730333745223) (lf 57730333745223)) (lf 13355938164705535475786) (lf 1035937874518523976)) (node (node (lf 2214846487) (lf 1130496974353940492) (lf 2214846487) (lf 2214846487)) (node (lf 5436465223) (lf 118754235842580) (lf 5436465223) (lf 5436465223)) (lf 2056419) (lf 1053962166686400536))) (node (node (node (lf 1335431) (lf 1035953265466703912) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1130525564072607792) (lf 1433647) (lf 1433647)) (node (lf 66526426865689) (lf 936845484885590064) (lf 66526426865689) (lf 66526426865689)) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 983098) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 14161633475) (lf 7231844327605877866504) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3449251)) (node (node (lf 14429642899) (lf 128657088397396) (lf 14429642899) (lf 14429642899)) (node (lf 118761216090308) (lf 7453250294686092181516) (lf 118761216090308) (lf 118761216090308)) (lf 7315497005) (lf 15301640199)) (node (node (lf 1318945) (lf 16845881364) (lf 1318945) (lf 1318945)) (node (lf 12396576851988690042896) (lf 909831588400414742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13872496543863466164312) (lf 10469457948))) (node (node (node (lf 1122437) (lf 7527172396562072010796) (lf 1122437) (lf 1122437)) (node (lf 16040583343) (lf 138004682096710) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350171) (lf 1071964470836248644) (lf 122610379350171) (lf 122610379350171)) (lf 3350935)) (node (node (lf 1433735) (lf 117655797940288) (lf 1433735) (lf 1433735)) (node (lf 125907840311491) (lf 104462732296200) (lf 125907840311491) (lf 125907840311491)) (lf 15906676933) (lf 3441023)) (node (node (lf 50031738724379) (lf 1053962167626055770) (lf 50031738724379) (lf 50031738724379)) (node (lf 129206375243971) (lf 82470351585300) (lf 129206375243971) (lf 129206375243971)) (lf 7449927759) (lf 954848888546885656)) (node (node (lf 1859747) (lf 1130534358420930582) (lf 1859747) (lf 1859747)) (node (lf 14698586323) (lf 7969714100451206758426) (lf 14698586323) (lf 14698586323)) (lf 140754267504860) (lf 119857237147676))) (node (node (node (lf 40134926082057) (lf 119858310889516) (lf 40134926082057) (lf 40134926082057)) (node (lf 2023615) (lf 5682227753418909384712) (lf 2023615) (lf 2023615)) (node (lf 6241820749) (lf 1071975465952804952) (lf 6241820749) (lf 6241820749)) (lf 3342673)) (node (node (lf 5436219409) (lf 8486457146985404858440) (lf 5436219409) (lf 5436219409)) (node (lf 8412670172895966150788) (lf 8191327221019652587528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846502) (lf 1105960)) (node (node (lf 18143888236557) (lf 1130496974085505032) (lf 18143888236557) (lf 18143888236557)) (node (lf 130306155323595) (lf 972874282441244692) (lf 130306155323595) (lf 130306155323595)) (lf 17248690353) (lf 475160)) (node (node (lf 15503515811) (lf 138001461280800) (lf 15503515811) (lf 15503515811)) (node (lf 990910679573217476) (lf 104464342630432) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227913) (lf 475176)))) (node (node (node (node (lf 286731) (lf 1035944469373550632) (lf 286731) (lf 286731)) (node (lf 1053937981793255562) (lf 1130511270018580522) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108004270019068054) (lf 91266445000742) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326231)) (node (node (lf 42334217805837) (lf 109959216431162) (lf 42334217805837) (lf 42334217805837)) (node (lf 175926223011888) (lf 6493929528659879837704) (lf 175926223011888) (lf 175926223011888)) (lf 1004422578034032798) (lf 3391851)) (node (node (lf 115459056910483) (lf 8634058123372137234508) (lf 115459056910483) (lf 115459056910483)) (node (lf 44535120437257) (lf 675616914617319436) (lf 44535120437257) (lf 44535120437257)) (lf 131407411765419) (lf 13691347020)) (node (node (lf 6375596055) (lf 1130511268005314572) (lf 6375596055) (lf 6375596055)) (node (lf 7449731147) (lf 6493974572352735019030) (lf 7449731147) (lf 7449731147)) (lf 991349) (lf 983064))) (node (node (node (lf 1597579) (lf 11543199788) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 138002266832970) (lf 3154468903) (lf 3154468903)) (node (lf 119311374647496) (lf 114361960628294) (lf 119311374647496) (lf 119311374647496)) (lf 3457321)) (node (node (lf 385055) (lf 13422362688) (lf 385055) (lf 385055)) (node (lf 46734412128323) (lf 720650714149552136) (lf 46734412128323) (lf 46734412128323)) (lf 15504007331) (lf 3187075)) (node (node (lf 13745439023113) (lf 119861129461846) (lf 13745439023113) (lf 13745439023113)) (node (lf 118761216090248) (lf 972881982512627724) (lf 118761216090248) (lf 118761216090248)) (lf 15906726061) (lf 15704580202)) (node (node (lf 88521290514576) (lf 1130488178931875862) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027448525) (lf 1071961174986047510) (lf 14027448525) (lf 14027448525)) (lf 2056427) (lf 900805692213428252))) (node (node (node (lf 1613957) (lf 900814491527741484) (lf 1613957) (lf 1613957)) (node (lf 35737416605737) (lf 1130534361910591562) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 111057654333510) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 1695919) (lf 15301640256) (lf 1695919) (lf 1695919)) (node (lf 112713432342661) (lf 7674728314962298044424) (lf 112713432342661) (lf 112713432342661)) (lf 61029942616103) (lf 1105944)) (node (node (lf 85232590831888008332066826) (lf 15436021862) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8634004080183119200394) (lf 104464342319124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943791) (lf 94560953106456)) (node (node (lf 15369347235) (lf 1130500273828397082) (lf 15369347235) (lf 15369347235)) (node (lf 14430134467) (lf 936833390257684506) (lf 14430134467) (lf 14430134467)) (lf 25636552798) (lf 128653330300956))) (node (node (node (lf 79791760605869320014209030) (lf 981879284820557868) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819161239) (lf 7453115184498247565320) (lf 12819161239) (lf 12819161239)) (lf 14832853205) (lf 3490133)) (node (node (lf 14026940557) (lf 8412679177889687191624) (lf 14026940557) (lf 14026940557)) (node (lf 98531217785703672605851654) (lf 720652908340871180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017) (lf 900814492534374444)) (node (node (lf 51129505521677) (lf 1130514566271811592) (lf 51129505521677) (lf 51129505521677)) (node (lf 121510062301381) (lf 972885277557686292) (lf 121510062301381) (lf 121510062301381)) (lf 1153052362329948336) (lf 524312)) (node (node (lf 57727649128487) (lf 1130517866417356832) (lf 57727649128487) (lf 57727649128487)) (node (lf 120960776315076) (lf 882793492593016864) (lf 120960776315076) (lf 120960776315076)) (lf 3178765) (lf 524328)))) (node (node (node (node (lf 548899) (lf 14630469672) (lf 548899) (lf 548899)) (node (lf 11068532865974057410602) (lf 1130525563669954602) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 48934106603593) (lf 8781650069469870669862) (lf 48934106603593) (lf 48934106603593)) (lf 3293467)) (node (node (lf 112710479126669) (lf 14362001466) (lf 112710479126669) (lf 112710479126669)) (node (lf 4765294659) (lf 7674521149379438624776) (lf 4765294659) (lf 4765294659)) (lf 1004422578034032798) (lf 3342703)) (node (node (lf 10182728842672787832836) (lf 13691191372) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 57730333810761) (lf 693631313126834188) (lf 57730333810761) (lf 57730333810761)) (lf 9224444023324234301610) (lf 14362402902)) (node (node (lf 14966595743) (lf 999876090942701580) (lf 14966595743) (lf 14966595743)) (node (lf 14027448523) (lf 720658410730946582) (lf 14027448523) (lf 14027448523)) (lf 991351) (lf 85769960357916))) (node (node (node (lf 7158066364012550996100) (lf 94566053527596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 138004682752110) (lf 11879702695) (lf 11879702695)) (node (lf 14564360392) (lf 972891881472720976) (lf 14564360392) (lf 14564360392)) (lf 3326251)) (node (node (lf 1187975) (lf 13690830912) (lf 1187975) (lf 1187975)) (node (lf 55531042054213) (lf 8191102041038283653128) (lf 55531042054213) (lf 55531042054213)) (lf 1876069) (lf 3416479)) (node (node (lf 48929945346057) (lf 128657222615126) (lf 48929945346057) (lf 48929945346057)) (node (lf 58829979639883) (lf 1071933684510670860) (lf 58829979639883) (lf 58829979639883)) (lf 15906676941) (lf 983051)) (node (node (lf 10805805200) (lf 1130500273559961622) (lf 10805805200) (lf 10805805200)) (node (lf 14027432081) (lf 882787997316579350) (lf 14027432081) (lf 14027432081)) (lf 761917) (lf 85769960554524))) (node (node (node (lf 319495) (lf 918828890037256236) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 1130525566756962392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029675162) (lf 118754235842630) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211591)) (node (node (lf 2214731789) (lf 1053967664244621376) (lf 2214731789) (lf 2214731789)) (node (lf 125908377247941) (lf 936823494653034504) (lf 125908377247941) (lf 125908377247941)) (lf 108203214755541699262988326) (lf 1035913685262712860)) (node (node (lf 120407194820755) (lf 137999045009434) (lf 120407194820755) (lf 120407194820755)) (node (lf 1679437) (lf 972865486348091412) (lf 1679437) (lf 1679437)) (lf 131407411994799) (lf 94561892663320)) (node (node (lf 1876101) (lf 1130514567479771162) (lf 1876101) (lf 1876101)) (node (lf 8043744303020015894674) (lf 855775199403229216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195139) (lf 1053928082765594652))) (node (node (node (lf 900799099506311300) (lf 11543707692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439015923739) (lf 720650709317615624) (lf 32439015923739) (lf 32439015923739)) (lf 14832803997) (lf 3391835)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (node (lf 1646665) (lf 104463000043532) (lf 1646665) (lf 1646665)) (lf 66527500738601) (lf 119856096297018)) (node (node (lf 88521223397517) (lf 137997836943368) (lf 88521223397517) (lf 88521223397517)) (node (lf 8707854109071898132676) (lf 122052099489812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974947) (lf 13690830872)) (node (node (lf 1400875) (lf 1130496976098770982) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 87967910117408) (lf 48934106488855) (lf 48934106488855)) (lf 3211535) (lf 963880277192015912)))) (node (node (node (node (lf 1204357) (lf 15301640232) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 1130511270421233712) (lf 11611234445) (lf 11611234445)) (node (lf 48934106505241) (lf 104465416372272) (lf 48934106505241) (lf 48934106505241)) (lf 3211553)) (node (node (lf 112711552835717) (lf 1053962166686400570) (lf 112711552835717) (lf 112711552835717)) (node (lf 6644392003) (lf 693629114103578632) (lf 6644392003) (lf 6644392003)) (lf 6778806339) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 117661971955796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 119311039013061) (lf 720652910891106316) (lf 119311039013061) (lf 119311039013061)) (lf 7315742797) (lf 1035947770123173978)) (node (node (lf 12819095703) (lf 137999044263956) (lf 12819095703) (lf 12819095703)) (node (lf 16040714443) (lf 747680008495218710) (lf 16040714443) (lf 16040714443)) (lf 974935) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 1026915279751872556) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 138002265882694) (lf 12819226795) (lf 12819226795)) (node (lf 12765570287955625001034) (lf 909834881834991684) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309873)) (node (node (lf 1302667) (lf 14227767360) (lf 1302667) (lf 1302667)) (node (lf 112713432342723) (lf 7969786148149640167432) (lf 112713432342723) (lf 112713432342723)) (lf 13134604255219359170628) (lf 3539325)) (node (node (lf 48930482233353) (lf 128657491050586) (lf 48930482233353) (lf 48930482233353)) (node (lf 99740291233317385788735498) (lf 104463671148564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449960551) (lf 128652189565034)) (node (node (lf 6644097059) (lf 1130514567211335702) (lf 6644097059) (lf 6644097059)) (node (lf 5839167571) (lf 972859989864153110) (lf 5839167571) (lf 5839167571)) (lf 2056413) (lf 112160655638556))) (node (node (node (lf 1368199) (lf 8043744281021662281772) (lf 1368199) (lf 1368199)) (node (lf 3959840803) (lf 1130534363252768862) (lf 3959840803) (lf 3959840803)) (node (lf 1810525) (lf 130849266532422) (lf 1810525) (lf 1810525)) (lf 3342663)) (node (node (lf 3288473609) (lf 8633995070778330677320) (lf 3288473609) (lf 3288473609)) (node (lf 8412670172896167502018) (lf 7674755336560062316552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1108016365720846502) (lf 94560953106443)) (node (node (lf 981870491076804746) (lf 1130485978969063432) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 42336231399437) (lf 972868784883023892) (lf 42336231399437) (lf 42336231399437)) (lf 17248936145) (lf 981879282806915096)) (node (node (lf 88859811084653856798556166) (lf 1130534358689366042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726246480931749908) (lf 747685506053357600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3514795) (lf 11543085096))) (node (node (node (lf 221195) (lf 109955995140154) (lf 221195) (lf 221195)) (node (lf 4362575931) (lf 74771488473096) (lf 4362575931) (lf 4362575931)) (lf 6376087639) (lf 3514795)) (node (node (lf 1204243) (lf 8634103157169387765832) (lf 1204243) (lf 1204243)) (node (lf 40136939708425) (lf 936825693675880460) (lf 40136939708425) (lf 40136939708425)) (lf 1925227) (lf 109960223064128)) (node (node (lf 120956816408716) (lf 1130488178260787212) (lf 120956816408716) (lf 120956816408716)) (node (lf 8707854107422429315212) (lf 972891874627551252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13651122103079349665842) (lf 1053958868151468056)) (node (node (lf 90068884478223274941366282) (lf 137999849930790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122610110882003) (lf 855780697364103206) (lf 122610110882003) (lf 122610110882003)) (lf 3326223) (lf 109959216431144))))) (node (node (node (node (node (lf 286725) (lf 112158239719464) (lf 286725) (lf 286725)) (node (lf 8633859947400709554314) (lf 1130534359494672422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804653068439) (lf 882796791127900198) (lf 135804653068439) (lf 135804653068439)) (lf 3227927)) (node (node (lf 1400971) (lf 128649974513722) (lf 1400971) (lf 1400971)) (node (lf 4094009373) (lf 74773770174472) (lf 4094009373) (lf 4094009373)) (lf 122610245099727) (lf 3539301)) (node (node (lf 10403111059) (lf 954875279242330188) (lf 10403111059) (lf 10403111059)) (node (lf 48933166964745) (lf 5903633720499123699724) (lf 48933166964745) (lf 48933166964745)) (lf 13355929156955920744490) (lf 109960223457352)) (node (node (lf 6375612447) (lf 792710508083281932) (lf 6375612447) (lf 6375612447)) (node (lf 6376005711) (lf 122052770775060) (lf 6376005711) (lf 6376005711)) (lf 2056403) (lf 15301640216))) (node (node (node (lf 1597575) (lf 125352379449384) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 1130534360165761072) (lf 3288719403) (lf 3288719403)) (node (lf 66526426767385) (lf 96764003139632) (lf 66526426767385) (lf 66526426767385)) (lf 3309863)) (node (node (lf 7527046286980976582794) (lf 1053967664244621370) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15235375299) (lf 720650711867850760) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3473785)) (node (node (lf 14429708439) (lf 14228062292) (lf 14429708439) (lf 14429708439)) (node (lf 972891882211803272) (lf 792710504929165324) (lf 972891882211803272) (lf 972891882211803272)) (lf 1941739) (lf 15301927012)) (node (node (lf 35736342732825) (lf 138002668584980) (lf 35736342732825) (lf 35736342732825)) (node (lf 12396576851988690042896) (lf 936853186164686870) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1693419988264583272) (lf 1026906483658801180))) (node (node (node (lf 13221568645) (lf 7822320301741961707564) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 999910175803162698) (lf 1450033) (lf 1450033)) (node (lf 121510733439179) (lf 936856481612562500) (lf 121510733439179) (lf 121510733439179)) (lf 3408193)) (node (node (lf 1695879) (lf 14630469696) (lf 1695879) (lf 1695879)) (node (lf 125908377182403) (lf 1071961174046523400) (lf 125908377182403) (lf 125908377182403)) (lf 129757741859012) (lf 3539327)) (node (node (lf 50031738740763) (lf 126459138850916) (lf 50031738740763) (lf 50031738740763)) (node (lf 129207314784459) (lf 104463939616788) (lf 129207314784459) (lf 129207314784459)) (lf 13503516619794991923246) (lf 963856087935844376)) (node (node (lf 11476983971) (lf 1130491477735243802) (lf 11476983971) (lf 11476983971)) (node (lf 14295916739) (lf 720660609754202138) (lf 14295916739) (lf 14295916739)) (lf 7986864223) (lf 8634058096983858167836))) (node (node (node (lf 79790579942186610048679940) (lf 8412697176895033917484) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368215) (lf 5903588682303826657288) (lf 1368215) (lf 1368215)) (node (lf 6241820701) (lf 1071978764487688286) (lf 6241820701) (lf 6241820701)) (lf 3375445)) (node (node (lf 9731940489) (lf 8634031099575349706824) (lf 9731940489) (lf 9731940489)) (node (lf 8412670172896167501956) (lf 972852293282758664) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 66527500755045) (lf 327691)) (node (node (lf 51129505521691) (lf 1130500272620437512) (lf 51129505521691) (lf 51129505521691)) (node (lf 114912724082829) (lf 96764002959380) (lf 114912724082829) (lf 114912724082829)) (lf 140753462198480) (lf 128649974464536)) (node (node (lf 15503581351) (lf 1130511269347491872) (lf 15503581351) (lf 15503581351)) (node (lf 120960776315090) (lf 936853186835775520) (lf 120960776315090) (lf 120960776315090)) (lf 3260681) (lf 126450682773544)))) (node (node (node (node (lf 548875) (lf 14362001448) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 138000118366250) (lf 1417261) (lf 1417261)) (node (lf 1108007568621101206) (lf 7969903258232626429990) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3195163)) (node (node (lf 80999653353768227677749252) (lf 13690830906) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 175926223011872) (lf 855766401699463176) (lf 175926223011872) (lf 175926223011872)) (lf 122610177982622) (lf 3244399)) (node (node (lf 46730922074131) (lf 125358016593996) (lf 46730922074131) (lf 46730922074131)) (node (lf 57730333745221) (lf 675616916899020812) (lf 57730333745221) (lf 57730333745221)) (lf 129207851638955) (lf 112159515148364)) (node (node (lf 10805829787) (lf 137998105100300) (lf 10805829787) (lf 10805829787)) (node (lf 6375989319) (lf 855771900197208086) (lf 6375989319) (lf 6375989319)) (lf 958565) (lf 1053968763756265496))) (node (node (node (lf 1335443) (lf 1026915279751823404) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 138002669486160) (lf 7449468971) (lf 7449468971)) (node (lf 14564376788) (lf 118760007204934) (lf 14564376788) (lf 14564376788)) (lf 3195179)) (node (node (lf 647199) (lf 1026930672914726976) (lf 647199) (lf 647199)) (node (lf 55531042021443) (lf 855775197792616456) (lf 55531042021443) (lf 55531042021443)) (lf 15772442819) (lf 3219847)) (node (node (lf 48929945346069) (lf 8634058128869695373398) (lf 48929945346069) (lf 48929945346069)) (node (lf 972891882211803272) (lf 882782497476739084) (lf 972891882211803272) (lf 972891882211803272)) (lf 1941733) (lf 15704612970)) (node (node (lf 10805821596) (lf 1130491477466808342) (lf 10805821596) (lf 10805821596)) (node (lf 14027448521) (lf 882787995034877974) (lf 14027448521) (lf 14027448521)) (lf 2056411) (lf 10469507100))) (node (node (node (lf 1105927) (lf 112161729380396) (lf 1105927) (lf 1105927)) (node (lf 26941055115281) (lf 1130525566220091472) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245001371) (lf 972891874627551302) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 15435874368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 125908377215173) (lf 7969876220142187741192) (lf 125908377215173) (lf 125908377215173)) (lf 57731273252903) (lf 1138712)) (node (node (lf 87421711769747) (lf 15704457322) (lf 87421711769747) (lf 87421711769747)) (node (lf 8634058124478226456714) (lf 87965628104724) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040911055) (lf 3892641816)) (node (node (lf 1876131) (lf 138001461231642) (lf 1876131) (lf 1876131)) (node (lf 14430134419) (lf 84669375234074) (lf 14430134419) (lf 14430134419)) (lf 25636487262) (lf 10469965852))) (node (node (node (lf 110510650499205) (lf 125355869110316) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577454247) (lf 7674476113383164837896) (lf 16577454247) (lf 16577454247)) (lf 14832853197) (lf 3359063)) (node (node (lf 10805715081) (lf 119860189937736) (lf 10805715081) (lf 10805715081)) (node (lf 98531217821732469624815622) (lf 747674506507747340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500754985) (lf 981879282806915079)) (node (node (lf 85837127663781805736280084) (lf 1130517864806744072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 130306155323589) (lf 107759119400980) (lf 130306155323589) (lf 130306155323589)) (lf 140753461969072) (lf 128649974513688)) (node (node (lf 57727112241161) (lf 1130525562998865952) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 882793494874718240) (lf 1761367) (lf 1761367)) (lf 3195149) (lf 125351036977192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865974057410572) (lf 138000118644778) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 66526426882133) (lf 104465013719082) (lf 66526426882133) (lf 66526426882133)) (lf 3391773)) (node (node (lf 112711552868493) (lf 14630469690) (lf 112711552868493) (lf 112711552868493)) (node (lf 5033730115) (lf 7969669054559328321544) (lf 5033730115) (lf 5033730115)) (lf 1859683) (lf 3482023)) (node (node (lf 83418980732527781374738436) (lf 8634103159368411021388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 48933703852041) (lf 7674539165976971395084) (lf 48933703852041) (lf 48933703852041)) (lf 9224435015574619766954) (lf 14362001419)) (node (node (lf 10671579287) (lf 1130525561656688652) (lf 10671579287) (lf 10671579287)) (node (lf 14966989007) (lf 855775198732140566) (lf 14966989007) (lf 14966989007)) (lf 8121147495) (lf 774704901707366428))) (node (node (node (lf 1089541) (lf 900814488306450476) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 138001863196740) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 999917877283504216) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 1302673) (lf 1053954470104891456) (lf 1302673) (lf 1302673)) (node (lf 55531042086981) (lf 8781397851398063046664) (lf 55531042086981) (lf 55531042086981)) (lf 59930162520133) (lf 3441021)) (node (node (lf 18143619751945) (lf 14362280022) (lf 18143619751945) (lf 18143619751945)) (node (lf 99739700883462732043010058) (lf 972854492306014220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909) (lf 1138808)) (node (node (lf 1335331) (lf 138001461198870) (lf 1335331) (lf 1335331)) (node (lf 14027399313) (lf 936831191234428950) (lf 14027399313) (lf 14027399313)) (lf 1711431637323710524) (lf 7527172387765978988572))) (node (node (node (lf 581639) (lf 7896161321232462676012) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 138003205652568) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029609626) (lf 1071975465952673862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227975)) (node (node (lf 3288473613) (lf 128650914381888) (lf 3288473613) (lf 3288473613)) (node (lf 117111747289221) (lf 972852292208869384) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567) (lf 85771236081692)) (node (node (lf 711654513434574986) (lf 16845881461) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535388921925) (lf 87967909806100) (lf 44535388921925) (lf 44535388921925)) (lf 1076488969238724782) (lf 900814488306286616)) (node (node (lf 125355869618308) (lf 1130517866014703642) (lf 125355869618308) (lf 125355869618308)) (node (lf 1744981) (lf 747685503771656224) (lf 1744981) (lf 1744981)) (lf 3252619) (lf 94561892663336))) (node (node (node (lf 109960357789828) (lf 8634103141776224976940) (lf 109960357789828) (lf 109960357789828)) (node (lf 1414163272303001642) (lf 747672307484491784) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 14832738461) (lf 3178845)) (node (node (lf 14027071633) (lf 128656283091016) (lf 14027071633) (lf 14027071633)) (node (lf 44535120453701) (lf 882782497342128140) (lf 44535120453701) (lf 44535120453701)) (lf 57731139051561) (lf 1138746)) (node (node (lf 87971467575436) (lf 1130534357481406472) (lf 87971467575436) (lf 87971467575436)) (node (lf 8117504253868195217548) (lf 6979895316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811091) (lf 981901273039798296)) (node (node (lf 58827831877675) (lf 1130500274633703462) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 909815092638990368) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 13422362664)))) (node (node (node (node (lf 1335429) (lf 15435874344) (lf 1335429) (lf 1335429)) (node (lf 15906218155) (lf 138000521019440) (lf 15906218155) (lf 15906218155)) (node (lf 66526426882073) (lf 972881984928546864) (lf 66526426882073) (lf 66526426882073)) (lf 3244321)) (node (node (lf 112711552966797) (lf 15301640250) (lf 112711552966797) (lf 112711552966797)) (node (lf 13624713411) (lf 6125039683181291503624) (lf 13624713411) (lf 13624713411)) (lf 6778806307) (lf 3375481)) (node (node (lf 10256777031044749778950) (lf 119860995244116) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 114912455598217) (lf 7969714092754625363980) (lf 114912455598217) (lf 114912455598217)) (lf 7315742765) (lf 1035947770391609434)) (node (node (lf 14966579351) (lf 137999446966292) (lf 14966579351) (lf 14966579351)) (node (lf 16040845519) (lf 7674638250666331865110) (lf 16040845519) (lf 16040845519)) (lf 16577781975) (lf 8412490002516081475612))) (node (node (node (lf 1409392645) (lf 1035922479140831276) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 138002668585030) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287955625000986) (lf 936856480001867844) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326257)) (node (node (lf 1433739) (lf 1053958868151468096) (lf 1433739) (lf 1433739)) (node (lf 117111478853827) (lf 8191147077034557440008) (lf 117111478853827) (lf 117111478853827)) (lf 13134604257418382426180) (lf 3359103)) (node (node (lf 1269787) (lf 14630715482) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 82468069883924) (lf 120410416455883) (lf 120410416455883)) (lf 61030076833871) (lf 774704900767711256)) (node (node (lf 3422904355) (lf 1130517865746268182) (lf 3422904355) (lf 3422904355)) (node (lf 6107603027) (lf 1071939182069088278) (lf 6107603027) (lf 6107603027)) (lf 2105581) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (node (lf 3959840787) (lf 138004682096744) (lf 3959840787) (lf 3959840787)) (node (lf 6241869909) (lf 972888577166475338) (lf 6241869909) (lf 6241869909)) (lf 3195211)) (node (node (lf 5435957257) (lf 918844283200045128) (lf 5435957257) (lf 5435957257)) (node (lf 7822338331541218279556) (lf 7969903241739952013320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130857387704486) (lf 94567328481320)) (node (node (lf 981871590588432522) (lf 1130488177992351752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535388872717) (lf 91266444738580) (lf 44535388872717) (lf 44535388872717)) (lf 17248936113) (lf 11543085080)) (node (node (lf 10847144904496058220550) (lf 1130494776672829472) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510599237843) (lf 792721500045443104) (lf 121510599237843) (lf 121510599237843)) (lf 3383707) (lf 1035922479140667432))) (node (node (node (lf 352267) (lf 119852807749690) (lf 352267) (lf 352267)) (node (lf 4094124077) (lf 909801896485748744) (lf 4094124077) (lf 4094124077)) (lf 6376087631) (lf 3375461)) (node (node (lf 1543675923) (lf 1026930674257133640) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852103) (lf 972854491231715340) (lf 48933703852103) (lf 48933703852103)) (lf 59930564976683) (lf 524299)) (node (node (lf 120957017759884) (lf 720652914045222924) (lf 120957017759884) (lf 120957017759884)) (node (lf 8707854109071898083468) (lf 114356189265940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056439) (lf 14362001432)) (node (node (lf 129204361732267) (lf 1130514568285077542) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311441748119) (lf 7969786164642314584102) (lf 119311441748119) (lf 119311441748119)) (lf 3195157) (lf 954875276826345512))))) (node (node (node (node (node (lf 548869) (lf 14227767336) (lf 548869) (lf 548869)) (node (lf 1053937981860438154) (lf 1130500274902138922) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1108007568621101266) (lf 936839987327451174) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3277079)) (node (node (lf 1663115) (lf 13422362682) (lf 1663115) (lf 1663115)) (node (lf 12819218590) (lf 5903633718300100444168) (lf 12819218590) (lf 12819218590)) (lf 122610245099679) (lf 3457383)) (node (node (lf 14161207443) (lf 117661435084876) (lf 14161207443) (lf 14161207443)) (node (lf 57729259986953) (lf 6493929530858903093260) (lf 57729259986953) (lf 57729259986953)) (lf 131407411962059) (lf 13690830855)) (node (node (lf 2080595991) (lf 1130500272888872972) (lf 2080595991) (lf 2080595991)) (node (lf 5302214727) (lf 130849266532372) (lf 5302214727) (lf 5302214727)) (lf 1859795) (lf 15435874328))) (node (node (node (lf 1204363) (lf 126451891093544) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 138001864179780) (lf 3288719399) (lf 3288719399)) (node (lf 12691900403601495359512) (lf 972874283515314224) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326247)) (node (node (lf 7527046286980775231620) (lf 1053968763756265530) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1017928978064244931) (lf 7674566185375712411656) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 15772475619) (lf 3506553)) (node (node (lf 963857191810515078) (lf 1026937271326900308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 114362699776136) (lf 7674638245168773726220) (lf 114362699776136) (lf 114362699776136)) (lf 15906726117) (lf 15436144742)) (node (node (lf 10625473221738958618640) (lf 122053643190292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1513254010252492816) (lf 972881983183716374) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1693419988264583256) (lf 1053928081825677340))) (node (node (node (lf 1155205) (lf 109962706092076) (lf 1155205) (lf 1155205)) (node (lf 35737416622125) (lf 1130525565817438282) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733439131) (lf 972885278631592004) (lf 121510733439131) (lf 121510733439131)) (lf 3440961)) (node (node (lf 1433759) (lf 1026940568519524416) (lf 1433759) (lf 1433759)) (node (lf 117111747322053) (lf 882780298453483528) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 85770966892568)) (node (node (lf 50031738707987) (lf 128658162139236) (lf 50031738707987) (lf 50031738707987)) (node (lf 129207314768067) (lf 936833390257324052) (lf 129207314768067) (lf 129207314768067)) (lf 16040943847) (lf 981870486713761816)) (node (node (lf 15235080355) (lf 1130494776270176282) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 972881983452151834) (lf 14295916691) (lf 14295916691)) (lf 210014640652382) (lf 125354795368476))) (node (node (node (lf 79791760533807327459983364) (lf 8486484153190006341676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2023591) (lf 7231754255613330292744) (lf 2023591) (lf 2023591)) (lf 6241755165) (lf 3391829)) (node (node (lf 10805715085) (lf 954873080219074632) (lf 10805715085) (lf 10805715085)) (node (lf 56630687899719) (lf 675616911396077580) (lf 56630687899719) (lf 56630687899719)) (lf 57731273498697) (lf 1138728)) (node (node (lf 15944730714125) (lf 138001461084168) (lf 15944730714125) (lf 15944730714125)) (node (lf 121509793849541) (lf 118760007204884) (lf 121509793849541) (lf 121509793849541)) (lf 140753462198448) (lf 116553870213144)) (node (node (lf 1035923583015338118) (lf 137999447277600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118761551708356) (lf 972881983854805024) (lf 118761551708356) (lf 118761551708356)) (lf 3293449) (lf 128649974464552)))) (node (node (node (node (lf 286739) (lf 1035945568885194792) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1130514568553513002) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568553951382) (lf 972868785957175334) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244315)) (node (node (lf 81000833945388945089052676) (lf 14227767354) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1441187618913386528) (lf 7231799291609604079624) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 122610177917086) (lf 3285391)) (node (node (lf 46731190542357) (lf 126457528238156) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933166948361) (lf 6272586616372495335436) (lf 48933166948361) (lf 48933166948361)) (lf 9224444023324234498250) (lf 14228185172)) (node (node (lf 10805829783) (lf 1130514566540247052) (lf 10805829783) (lf 10805829783)) (node (lf 7449731143) (lf 720658408449245206) (lf 7449731143) (lf 7449731143)) (lf 958549) (lf 128650914381848))) (node (node (node (lf 1597587) (lf 1035922479140782124) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 138003609010270) (lf 7449468967) (lf 7449468967)) (node (lf 119311374647496) (lf 12751536198) (lf 119311374647496) (lf 119311374647496)) (lf 3244331)) (node (node (lf 81605370723245044590002182) (lf 1053952271081603136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 46734412161093) (lf 747672309632122888) (lf 46734412161093) (lf 46734412161093)) (lf 15772442787) (lf 3375485)) (node (node (lf 18143619768329) (lf 125358687682646) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663051) (lf 909804095509413900) (lf 1663051) (lf 1663051)) (lf 1941709) (lf 983047)) (node (node (lf 88521290514576) (lf 1130494776001740822) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027432137) (lf 7674728322658879438870) (lf 14027432137) (lf 14027432137)) (lf 893021) (lf 1026906483658850332))) (node (node (node (lf 73735) (lf 8412634126500250615852) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 138002668781648) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410684874907) (lf 114356189265990) (lf 120410684874907) (lf 120410684874907)) (lf 3178821)) (node (node (lf 1187857) (lf 15704342592) (lf 1187857) (lf 1187857)) (node (lf 117111478853765) (lf 882780300735184904) (lf 117111478853765) (lf 117111478853765)) (lf 61029808136231) (lf 10470088732)) (node (node (lf 120407194837147) (lf 1035953266674679908) (lf 120407194837147) (lf 120407194837147)) (node (lf 8634058123378647646346) (lf 909815090625380372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040911023) (lf 327704)) (node (node (lf 1417349) (lf 1130511268944838682) (lf 1417349) (lf 1417349)) (node (lf 14698569923) (lf 8191327230915257237530) (lf 14698569923) (lf 14698569923)) (lf 3162371) (lf 1026906485001322524))) (node (node (node (lf 79174032212100) (lf 126455380754476) (lf 79174032212100) (lf 79174032212100)) (node (lf 135252682260630) (lf 675614712372822024) (lf 135252682260630) (lf 135252682260630)) (lf 14832853149) (lf 3227993)) (node (node (lf 11879456905) (lf 981894677983346760) (lf 11879456905) (lf 11879456905)) (node (lf 98531217821735768226848774) (lf 765688905285664780) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273269289) (lf 11543830572)) (node (node (lf 85837127663781805736280076) (lf 1130522262853320712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912724033677) (lf 111055641034772) (lf 114912724033677) (lf 114912724033677)) (lf 140753327751344) (lf 8053587992)) (node (node (lf 57727649128457) (lf 137999447556128) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232775721031) (lf 909815090625691680) (lf 52232775721031) (lf 52232775721031)) (lf 3244301) (lf 918844280247222312)))) (node (node (node (node (lf 1106053) (lf 1035947767908483112) (lf 1106053) (lf 1106053)) (node (lf 11879686315) (lf 1130534359763107882) (lf 11879686315) (lf 11879686315)) (node (lf 48934106603545) (lf 972881984525893674) (lf 48934106603545) (lf 48934106603545)) (lf 3490077)) (node (node (lf 95118293049477) (lf 1026940568519524410) (lf 95118293049477) (lf 95118293049477)) (node (lf 5033746499) (lf 675614717875765256) (lf 5033746499) (lf 5033746499)) (lf 6913040483) (lf 3359091)) (node (node (lf 1237015) (lf 1026932873280389196) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 7969687071156861091852) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 14630838362)) (node (node (lf 12819095707) (lf 1130534357749841932) (lf 12819095707) (lf 12819095707)) (node (lf 16040730831) (lf 747680006213517334) (lf 16040730831) (lf 16040730831)) (lf 8121147479) (lf 774704902110019612))) (node (node (node (lf 872488965) (lf 981879282807078956) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 999906877268279364) (lf 16040468655) (lf 16040468655)) (node (lf 52232909905947) (lf 118760007336024) (lf 52232909905947) (lf 52232909905947)) (lf 3457325)) (node (node (lf 1433745) (lf 112158239719488) (lf 1433745) (lf 1433745)) (node (lf 55531042021381) (lf 765686708141637640) (lf 55531042021381) (lf 55531042021381)) (lf 107598678076773038304280644) (lf 3473789)) (node (node (lf 48930482233365) (lf 125358956118106) (lf 48930482233365) (lf 48930482233365)) (node (lf 99740291179273090748661770) (lf 720658405899026452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301) (lf 1035953267681312868)) (node (node (lf 2886000675) (lf 1130511268676403222) (lf 2886000675) (lf 2886000675)) (node (lf 941365585509941392) (lf 82470351978518) (lf 941365585509941392) (lf 941365585509941392)) (lf 2105595) (lf 109961632350236))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 1130534362850115672) (lf 11879686289) (lf 11879686289)) (node (lf 9224362949183415074970) (lf 122052770775110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260743)) (node (node (lf 5435957261) (lf 112163608428616) (lf 5435957261) (lf 5435957261)) (node (lf 125907840311429) (lf 74773770584072) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941351) (lf 94560953106439)) (node (node (lf 8043492070650799079562) (lf 1130480481410842632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 51132727140427) (lf 792724797103849492) (lf 51132727140427) (lf 51132727140427)) (lf 16040960209) (lf 954857684640038936)) (node (node (lf 56627600613411) (lf 1130525562596212762) (lf 56627600613411) (lf 56627600613411)) (node (lf 102762974726248130400632900) (lf 7969741125347505913888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163) (lf 963864884028997672))) (node (node (node (lf 1138699) (lf 8634112148975479734316) (lf 1138699) (lf 1138699)) (node (lf 1414163272303001626) (lf 792708304429285384) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 995415378645057692) (lf 3277151)) (node (node (lf 14027202705) (lf 13422755912) (lf 14027202705) (lf 14027202705)) (node (lf 48933166964805) (lf 76970511728652) (lf 48933166964805) (lf 48933166964805)) (lf 66527500509225) (lf 128652189450298)) (node (node (lf 120957017759898) (lf 76973665845260) (lf 120957017759898) (lf 120957017759898)) (node (lf 8707800064226900869260) (lf 936859778536783892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811059) (lf 14227767320)) (node (node (lf 58827831894059) (lf 138001461329958) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426780905495) (lf 8191327234213792120864) (lf 65426780905495) (lf 65426780905495)) (lf 3260687) (lf 1026930672914726952)))) (node (node (node (node (lf 1597573) (lf 15704342568) (lf 1597573) (lf 1597573)) (node (lf 11879686285) (lf 1130514568956166192) (lf 11879686285) (lf 11879686285)) (node (lf 66526426865737) (lf 104465416650800) (lf 66526426865737) (lf 66526426865737)) (lf 3162407)) (node (node (lf 6346382602072256233604) (lf 15435874362) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 14161584323) (lf 6493974564656153624584) (lf 14161584323) (lf 14161584323)) (lf 15504023779) (lf 3408249)) (node (node (lf 10256777031044682629126) (lf 125358553464916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 119310502109321) (lf 720652913172807692) (lf 119310502109321) (lf 119310502109321)) (lf 7315693645) (lf 1053962166686400519)) (node (node (lf 14966841503) (lf 137999849668628) (lf 14966841503) (lf 14966841503)) (node (lf 1071978771065200842) (lf 7969786155846221561878) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2023655) (lf 774704905868115996))) (node (node (node (lf 4630683653) (lf 1053936877918748716) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 138003608223814) (lf 12819226791) (lf 12819226791)) (node (lf 12765561280206010400794) (lf 972885277557702724) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3359035)) (node (node (lf 1695883) (lf 116556286296128) (lf 1695883) (lf 1695883)) (node (lf 125907571876035) (lf 104462732017672) (lf 125907571876035) (lf 125907571876035)) (lf 13134604257418583777348) (lf 3383707)) (node (node (lf 32437673631771) (lf 8634103167064992415834) (lf 32437673631771) (lf 32437673631771)) (node (lf 129206509478091) (lf 936831191234035732) (lf 129206509478091) (lf 129206509478091)) (lf 7449960527) (lf 85765799510040)) (node (node (lf 1368227) (lf 1130525562327777302) (lf 1368227) (lf 1368227)) (node (lf 6107619411) (lf 855771900465643546) (lf 6107619411) (lf 6107619411)) (lf 2105565) (lf 8634031075386093895708))) (node (node (node (lf 40134925950981) (lf 8486466138791496826924) (lf 40134925950981) (lf 40134925950981)) (node (lf 1564839) (lf 630578715964833800) (lf 1564839) (lf 1564839)) (node (lf 6241869901) (lf 972891875701358672) (lf 6241869901) (lf 6241869901)) (lf 3178833)) (node (node (lf 3288604689) (lf 116561655005256) (lf 3288604689) (lf 3288604689)) (node (lf 8412634141899923931268) (lf 7969930263337716285448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135255434215590) (lf 109960223064104)) (node (node (lf 1286173) (lf 1130491476527284232) (lf 1286173) (lf 1286173)) (node (lf 114912724082885) (lf 93465468026900) (lf 114912724082885) (lf 114912724082885)) (lf 16040730801) (lf 94566053412888)) (node (node (lf 10847144907794660253702) (lf 1130496975696117792) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 119311307530437) (lf 7969786161343779700768) (lf 119311307530437) (lf 119311307530437)) (lf 3178761) (lf 1053936877918584872))) (node (node (node (lf 614411) (lf 524346) (lf 614411) (lf 614411)) (node (lf 4094124061) (lf 936823494652624904) (lf 4094124061) (lf 4094124061)) (lf 6376087583) (lf 3391845)) (node (node (lf 1812111379) (lf 1035937873511891016) (lf 1812111379) (lf 1812111379)) (node (lf 57729796874311) (lf 999876089398591500) (lf 57729796874311) (lf 57729796874311)) (lf 61030076604459) (lf 13422878792)) (node (node (lf 1302559) (lf 1130491476795719692) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 1071971067906097172) (lf 1695823) (lf 1695823)) (lf 2023651) (lf 1035945568885194776)) (node (node (lf 129204227498147) (lf 1130517866820010022) (lf 129204227498147) (lf 129204227498147)) (node (lf 135804653084887) (lf 8191147093527231856678) (lf 135804653084887) (lf 135804653084887)) (lf 3227925) (lf 981896874993221672))))) (node (node (node (node (node (lf 155659) (lf 1026937269984591912) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 138001461362730) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 999917878962176150) (lf 999890383050162214) (lf 999917878962176150) (lf 999917878962176150)) (lf 3293463)) (node (node (lf 1155085) (lf 1026930672914726970) (lf 1155085) (lf 1155085)) (node (lf 35738221944865) (lf 6124994647185017716744) (lf 35738221944865) (lf 35738221944865)) (lf 122610177982670) (lf 3228009)) (node (node (lf 14161240211) (lf 119860458373196) (lf 14161240211) (lf 14161240211)) (node (lf 57729796874309) (lf 855766401967898636) (lf 57729796874309) (lf 57729796874309)) (lf 131407411962027) (lf 13691314252)) (node (node (lf 6375596059) (lf 138001461116940) (lf 6375596059) (lf 6375596059)) (node (lf 6375989323) (lf 855768601662275606) (lf 6375989323) (lf 6375989323)) (lf 137455464104146) (lf 15704342552))) (node (node (node (lf 1335435) (lf 981879282807029804) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 16845881414) (lf 7449485359) (lf 7449485359)) (node (lf 119311441764553) (lf 972885284402954308) (lf 119311441764553) (lf 119311441764553)) (lf 3375401)) (node (node (lf 253969) (lf 128650914381882) (lf 253969) (lf 253969)) (node (lf 1613893) (lf 7969714090555602108424) (lf 1613893) (lf 1613893)) (lf 15504007363) (lf 3539321)) (node (node (lf 18143619768341) (lf 1053958869091172436) (lf 18143619768341) (lf 18143619768341)) (node (lf 118760746287240) (lf 104463000453132) (lf 118760746287240) (lf 118760746287240)) (lf 15906726093) (lf 15435874315)) (node (node (lf 10625612834976808763408) (lf 138004682096660) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 114912858317001) (lf 999903580947988502) (lf 114912858317001) (lf 114912858317001)) (lf 1693419988130267224) (lf 85769960505372))) (node (node (node (lf 13221601413) (lf 8412616112101741101100) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 138002266128458) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733373595) (lf 972888576092618822) (lf 121510733373595) (lf 121510733373595)) (lf 3506497)) (node (node (lf 1695903) (lf 1053962166686400576) (lf 1695903) (lf 1695903)) (node (lf 125907840344261) (lf 7453367386077380771848) (lf 125907840344261) (lf 125907840344261)) (lf 61029942616135) (lf 9060024344)) (node (node (lf 85231410240267290920763402) (lf 15301804132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8043708269824413548682) (lf 972862187813158932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943823) (lf 10469212184)) (node (node (lf 1417379) (lf 1130496975293464602) (lf 1417379) (lf 1417379)) (node (lf 14698602707) (lf 882790194058133530) (lf 14698602707) (lf 14698602707)) (lf 25636552814) (lf 126454307012636))) (node (node (node (lf 79791760605864921497911300) (lf 8634058105779951190060) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2023575) (lf 630578719320277000) (lf 2023575) (lf 2023575)) (lf 12839352759550854397980) (lf 3424597)) (node (node (lf 11879456909) (lf 117661166649416) (lf 11879456909) (lf 11879456909)) (node (lf 98530627489893313900199942) (lf 693631310173995020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273498665) (lf 126450682626059)) (node (node (lf 18143888187405) (lf 137997836664840) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713566560397) (lf 107756837699604) (lf 112713566560397) (lf 112713566560397)) (lf 130857723101360) (lf 117653516058648)) (node (node (lf 26940786663433) (lf 1130514567882424352) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960574963908) (lf 1071961175657136160) (lf 120960574963908) (lf 120960574963908)) (lf 3326217) (lf 109955995140136)))) (node (node (node (node (lf 548883) (lf 117655797940264) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 1130517867088445482) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777753) (lf 999890383721447462) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 1053958868151468090) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1597507) (lf 675614715594063880) (lf 1597507) (lf 1597507)) (lf 122609909481630) (lf 3309935)) (node (node (lf 46730922074117) (lf 128656551526476) (lf 46730922074117) (lf 46730922074117)) (node (lf 57729259970569) (lf 855768600991186956) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234498218) (lf 14228217940)) (node (node (lf 12819112095) (lf 1130517865075179532) (lf 12819112095) (lf 12819112095)) (node (lf 7449862223) (lf 7969714098252183502870) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 10469310492))) (node (node (node (lf 1597603) (lf 1053936877918699564) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 16845881448) (lf 11879702699) (lf 11879702699)) (node (lf 14564376776) (lf 972888582937837642) (lf 14564376776) (lf 14564376776)) (lf 3260715)) (node (node (lf 1187979) (lf 109959216431168) (lf 1187979) (lf 1187979)) (node (lf 55530505183301) (lf 7969741112153366380552) (lf 55530505183301) (lf 55530505183301)) (lf 8634112179769926238370) (lf 3391869)) (node (node (lf 48930482233367) (lf 126458199326806) (lf 48930482233367) (lf 48930482233367)) (node (lf 58829979623499) (lf 76972793839628) (lf 58829979623499) (lf 58829979623499)) (lf 1941677) (lf 1106040)) (node (node (lf 10805821584) (lf 1130496975025029142) (lf 10805821584) (lf 10805821584)) (node (lf 114912724066449) (lf 7969876227838769135638) (lf 114912724066449) (lf 114912724066449)) (lf 892989) (lf 1053928081825726492))) (node (node (node (lf 188423) (lf 8633995055385167888428) (lf 188423) (lf 188423)) (node (lf 35737416572945) (lf 1130534362313244752) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224371956933029675210) (lf 999917870841004102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162439)) (node (node (lf 1140957193) (lf 983104) (lf 1140957193) (lf 1140957193)) (node (lf 125907571875973) (lf 909801896486158344) (lf 125907571875973) (lf 125907571875973)) (lf 65427854647335) (lf 10470121500)) (node (node (lf 120407060603027) (lf 137998776573974) (lf 120407060603027) (lf 120407060603027)) (node (lf 8634058124478159274122) (lf 936836688792256532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411994831) (lf 128649974317080)) (node (node (lf 1876141) (lf 137999044624410) (lf 1876141) (lf 1876141)) (node (lf 14698569875) (lf 6494001599448057430048) (lf 14698569875) (lf 14698569875)) (lf 3187075) (lf 8634112140179386712092))) (node (node (node (lf 900799099506311300) (lf 128654404042796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33539064422427) (lf 693629111150739464) (lf 33539064422427) (lf 33539064422427)) (lf 14832804045) (lf 3359067)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (node (lf 98531217821735768159698950) (lf 792710503452540940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500738633) (lf 94567329103916)) (node (node (lf 85837127663780156267462668) (lf 1130525561388253192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 121510062301325) (lf 114354578571284) (lf 121510062301325) (lf 121510062301325)) (lf 958515) (lf 13422362648)) (node (node (lf 1333122667527872520) (lf 1130534359092019232) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 52232775720983) (lf 936836688792567840) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 954873077803057192)))) (node (node (node (node (lf 1138821) (lf 1053962166686400552) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 138001461411888) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 972870984980430890) (lf 66526426882121) (lf 66526426882121)) (lf 3178785)) (node (node (lf 112710479093893) (lf 1035947767908483130) (lf 112710479093893) (lf 112710479093893)) (node (lf 5570650179) (lf 5903651732698609958920) (lf 5570650179) (lf 5570650179)) (lf 7181475939) (lf 3391859)) (node (node (lf 10256524826167014998022) (lf 1053954471044661324) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 57730333745161) (lf 855771899526119436) (lf 57730333745161) (lf 57730333745161)) (lf 7315742821) (lf 14630871130)) (node (node (lf 14966579355) (lf 137998775795732) (lf 14966579355) (lf 14966579355)) (node (lf 14966972619) (lf 7969741119849947774998) (lf 14966972619) (lf 14966972619)) (lf 974951) (lf 7379472334386467536924))) (node (node (node (lf 1409359877) (lf 11543248940) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 138001863475268) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 1071975471321563224) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 1695889) (lf 963886874261880896) (lf 1695889) (lf 1695889)) (node (lf 97926681079912863791333380) (lf 855780695350837256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13134604257418583777378) (lf 3506557)) (node (node (lf 48929945329673) (lf 126458467762266) (lf 48929945329673) (lf 48929945329673)) (node (lf 99740291233317385855918090) (lf 747680004065902612) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1957999) (lf 126452897874022)) (node (node (lf 3422871587) (lf 137998776188950) (lf 3422871587) (lf 3422871587)) (node (lf 1728595) (lf 936831192845123606) (lf 1728595) (lf 1728595)) (lf 2056429) (lf 900805695434719260))) (node (node (node (lf 1237127) (lf 954857687056285740) (lf 1237127) (lf 1237127)) (node (lf 97318457409680) (lf 138003608305758) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956382669815962) (lf 1071978764487606342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293511)) (node (node (lf 2214731785) (lf 8412634141893413404744) (lf 2214731785) (lf 2214731785)) (node (lf 125908377182341) (lf 1071931485487415304) (lf 125908377182341) (lf 125908377182341)) (lf 135255904018658) (lf 94567060045864)) (node (node (lf 981871590655615114) (lf 137997836255240) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535388921869) (lf 909818389160312852) (lf 44535388921869) (lf 44535388921869)) (lf 16040960177) (lf 963864884028997656)) (node (node (lf 10846892702916925472774) (lf 137999044902938) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 102762974726248130400632852) (lf 8191102054232423186464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251) (lf 981879282806915112))) (node (node (node (lf 106507) (lf 1053936878858616876) (lf 106507) (lf 106507)) (node (lf 1414163272302936090) (lf 882780298318872584) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1826911) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 8486529204579442917448) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 57729259987013) (lf 909804095509004300) (lf 57729259987013) (lf 57729259987013)) (lf 13282128667113555558440) (lf 9329115194)) (node (node (lf 990879889489084556) (lf 137998104690700) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8707854109071898132620) (lf 111057654333460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987) (lf 1035944469373550616)) (node (node (lf 58827831861283) (lf 1130511269750145062) (lf 58827831861283) (lf 58827831861283)) (node (lf 103367511432038939215151174) (lf 972865487422292000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293455) (lf 1035937872303685672)))) (node (node (node (node (lf 1204359) (lf 983080) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 1130517867491098672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972287513) (lf 1071961176730878000) (lf 48933972287513) (lf 48933972287513)) (lf 3227943)) (node (node (lf 7526974222789667537028) (lf 15704342586) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15235326147) (lf 855771899257683976) (lf 15235326147) (lf 15235326147)) (lf 15772459235) (lf 3424633)) (node (node (lf 10671546515) (lf 126458065109076) (lf 10671546515) (lf 10671546515)) (node (lf 119311039013001) (lf 747674508655378444) (lf 119311039013001) (lf 119311039013001)) (lf 7315693613) (lf 119856096542810)) (node (node (lf 8191210140627843104918) (lf 138000118136852) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1712209) (lf 104463671541782) (lf 1712209) (lf 1712209)) (lf 2023639) (lf 85766202408988))) (node (node (node (lf 9463472261) (lf 94566053576748) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 16845176902) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350219) (lf 107759119417412) (lf 122610379350219) (lf 122610379350219)) (lf 3391803)) (node (node (lf 1302663) (lf 14362001472) (lf 1302663) (lf 1302663)) (node (lf 117111747289283) (lf 972881982244192264) (lf 117111747289283) (lf 117111747289283)) (lf 15369789637) (lf 3408255)) (node (node (lf 32437539397651) (lf 8634112174264247173210) (lf 32437539397651) (lf 32437539397651)) (node (lf 120410282221763) (lf 972859988789870612) (lf 120410282221763) (lf 120410282221763)) (lf 7449960495) (lf 85766202163224)) (node (node (lf 1400995) (lf 137998776467478) (lf 1400995) (lf 1400995)) (node (lf 14430150867) (lf 720660607472500762) (lf 14430150867) (lf 14430150867)) (lf 1941725) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 963864886311043116) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564823) (lf 5534653800828964536328) (lf 1564823) (lf 1564823)) (node (lf 6241869853) (lf 999917871512141912) (lf 6241869853) (lf 6241869853)) (lf 3244369)) (node (node (lf 5436088337) (lf 8412670170690432434248) (lf 5436088337) (lf 5436088337)) (node (lf 8412670170696942895236) (lf 936823496263729160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135255904018598) (lf 327687)) (node (node (lf 18143888236565) (lf 1130494775062216712) (lf 18143888236565) (lf 18143888236565)) (node (lf 121510062301387) (lf 104465416192020) (lf 121510062301387) (lf 121510062301387)) (lf 15906513073) (lf 4295442456)) (node (node (lf 10847144907794593103878) (lf 1130500274231050272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510599237829) (lf 792721502327144480) (lf 121510599237829) (lf 121510599237829)) (lf 3211529) (lf 94566053412904))) (node (node (node (lf 1155211) (lf 125351036977210) (lf 1155211) (lf 1155211)) (node (lf 4362575917) (lf 972852292208459784) (lf 4362575917) (lf 4362575917)) (lf 6376054815) (lf 3424613)) (node (node (lf 1812127763) (lf 1053952272021405768) (lf 1812127763) (lf 1812127763)) (node (lf 44535120453641) (lf 76972793430028) (lf 44535120453641) (lf 44535120453641)) (lf 58830516477995) (lf 13422911560)) (node (node (lf 2214846491) (lf 1130494775330652172) (lf 2214846491) (lf 2214846491)) (node (lf 5436465227) (lf 999917870841004052) (lf 5436465227) (lf 5436465227)) (lf 2023635) (lf 14630469656)) (node (node (lf 129204361715875) (lf 999890384593862694) (lf 129204361715875) (lf 129204361715875)) (node (lf 122610110881943) (lf 972881984257458214) (lf 122610110881943) (lf 122610110881943)) (lf 3162391) (lf 13690830888))))))
set_option maxRecDepth 524288 in
private def p24414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35446aec04f022d356e071806c9ab30e344fc4d039a0628026abc04f015a342c08e4d5581b2034c4af850112fd354607c80ff1aa118f635e863c9aa703cc0d74d518fae27126a7c5ab0b5202141a5898b06c628ea6a6c0dd01b225726a5c181030a270a6a4c5b70b6a15926a3c15d0291351601b80629a871aac2f54a5b94b609426a0c9c5099a273a63cc5790b6631e434a4d3f8b9216cc63c86ba9a7b011404e4d099a12187a69dc0511a4d34e60bf8161015a023469bc5ef0d5217a2037c05700de33fe2dc803f02f11b5e1c886d68bab0e241c68a388b9f187431185cf0baa177432b8cfe9a6b174c699c5f3015934c605685ef0be6173c2e985dd0ca633fe67f80669a5f1a643294d2d8c4619dc32b4d2b80a2014c4fc4d2983660822693c1b503b11b5e03f85ab0b521b5a692c29507e60bba691ccd70472348601582089a3f08e41044d1d82e2277a68dc38d1435346627e8295086e0ce2643c081190d345e07c80ff0fae271a68ac0630002045a689c0851a230e440654d0f9a0e02b2686c6990c05342e3018d098d3217ca683c5f51952045a682c5810af6135a681cc8b0ad134060c28187137933fe00282e899fb01e403d89c699f71aa42ff4ce180c602b452aca550bb9269e1f9811c8c1f1a3430747e383e614e43f147dd844a014405685f30ba6187c0eb41f78fba33d40fb8219043a011450a8a2300f6088c4d380bf02fa06740cc818f14b227044f78869009e037405685f30ba6187c12e8a0319b6079c036897299bb08f414249a78fba07dc10e8a2319c225cc06c804d043228541118285047a280c4d381e719b600dc30e85cf0bba018c0948cdc82e305c46724ce18fba011402a8cf500d92656354861c8fbb26540fb8cf719d627bc0688cfb033206544e089d902c21f7409389a68fbb03fc0278ce1022e1f742ff4cfb83ee339c67b4cf98d56182a67bc5b70b52087c041823919e533d605980b5050933ce0df820899e31aa43274cef8702014c0c380ad0bde173c32e83a099db1aac2f84ceb831e339e119828499cb16ac0abc08102ad328e0598256949f063c1424859815a17bc3eec5cf0c2e06923ebc19519ad1f5630287d38d1a18823a7c11700c61d2e2ff86a90bb907de0fb80c10e9507de0fb86d9142a16e414280b3017206540c78257144608344ca804502ea02723a5c25d1406097c4e081f70db228542d480b50466288c1068995008a269c03689730252079c3a581f30e9d1b6e088861906231aac2fd41f7862207dc142431186221b6a0fbc1f7016a030411e82331406288c0f38973008201b236dc5ab0b0615ec0ce819914b22704520840d07e6216236cc5a90106339236bc36306951b560428ca28663175431143118b0615ec0ce819914b211e4206885a83ef16ac2c1857b0fae097c0fb819d14b211e420687d483ef16a43ee87d30db6339c50a81f503ee0c444358517092e1b5436b86d90b561f5c5278285016a08f41198a031446075c30f85d30be60cc405680d301b226544b98501807e01b2198c8690662172c28086bf0d131ac43444ce98c4602b42ea85f6990f16ac6434ce78b52339611c820499c70c740394a4f82fa293c1424ce182fa16ac0bf818113b2270466fc081190d336e0da81d6949f05f42d580bb0192336c5274cdd84be270266dc5ab0312061c4e089d9190f040c0ad4a5b815a18dc52ac6a90bdd293e2468a5890d30e2c520407380aa01ca42ec5910b8e31ac2d04311862216dc2da8581098621742b18319108921762db85b50ac601246438a5b060a2902188c5b70b02295442e88690986296c024884906220c5c5278c87990e25ca66cc043190d21a62db85ab0b52160426182c7057a21dc43486ef10a20d341978a4890bb097c42e40eb81d601b266bc5ab19ab02040ad485d84ba29542c185810af6270452d84d9081221741f88a4090bb217427587d498df16446374cd38b5209042a98cd1818e0a120e2c1c50b0d1a961eb86690b4a17662ec86a4999f02441bd416b828205aa2edc69b0bb61aec666c5910b91175e34f85d70c8a0a22662c19d198a0a12323c6470515332e0df804503a533261df8cc788e20f8a662c0c9091d330e2c485a4998311ac2e04cbf8a5a1702333c6a10ccd198e331866f8d7a19ba65ec0f104ad19ae35e866a997708e41004cb98a4e32de235834306e132d600c802d05b532ce02a80ed00d92b766598add05fa2b4a659ccad15be0c045684cb184a218743548636995f02cc05b848c995b0c4417d8ad499571954654c68d0c09329e05e80c3006132962d9867f0d421aca0e0c1c10b0d328e1cb834e99430154079831f00dd327e2b1856d046a32761cd80ca993703ac64cc18d0351325e0758c9580aa01b20d8c0eb00aa0c7403741ab836202cc0d54c938a6a1702648c0c50359323e02a80ed00e13236354865c8817102c2bf8406990b25a421b896e8917021414d8c84890f122c063848699170644644c3930919321e02a80ef063601ba642c35d07220d1a641c5b305121abc3588642990307440e5803098ff11cc2e04c7d88ba0cbc28c8c7b887216cc3378c798d7a1ab263bc23b040931d60e1820098e716242d184b718e31a7433ec6b10cf918d62d986350d261ad2637c5a318db171c635c69b18d31af435d4c6787860f140184c6584f209ca2d0c5890b41) (q (ReplayFast.packedGroup 6 0x1d3e01a8d048c43031c06285810af616a46ac8d8b140514ee09680d700b605f4317853b13921d8c4e382290e9e07ac4eb453b82fa18bc09680d7009a01e431f86050d1a17d4310853b133518be09680d703ce08943a7453b809a04b40be863f0c0a1a3431085ff0d52177406b80c7018a16a429d8d290e9e018c11680030c5e076c26285529a5307ac6c34d0582c2022a317c763142914ee026812d02fa18fc302868d0c5e18842fa807901ae031c05980c50b5206d411480ad03be131412b8553041607e4682853b033a28c24cdc17d018e03142d48cbd036a08a405681df1a3613142a98a228d3f06842dc817500b7065469b89f51afa065c0ca8c870ed636b434f805b0e270e2c513469f8af6160c03d8a0b07e61034389405b8ed606545038d7d0316321c34f8dad1afa06540be80c7018a02fc05c804d0b5616a402d8159005600b407c834f022e1814346865503ca3684514405b8316016c6d38d29032a369c6d7815d02fa01344cd80ac9b5f088c50b4da782ba36b46be813b0ade065c0ca8c8702fa01342bd85831b5e369c4cd80ad03ea103451383f31121266e6be818b02fa01342f785f30d521a6430b8603022e03ec0d2899a9b4f04ec2b7818b01ae036c4f4897d0dae369c4f34daf831616e4043817a9b5b065c0ca8a2c9b57013401c830f00c9369e27e855d13dd36862628d25144d366e17c82e89a9b13140f24d2981ae35344ef469f8d3e04b44cd4d15818a02e42d48cdb03ae34a44ee474f809a345433b862303ae0034001874e9a2b01342f286071a2921a61c788689a1334240ee4d8b89ba154a6c3c763142534de0ca8d7d1a6e35fe0f58a2e9afb06546bf4d7b871626da69bc18b032a01346b889e101ae04b403185dd0d5217fc0ca818b13c204b40cb8a2d02fa01344d080fb02320fcc5134d05845206d403d85a90bea188405681df098a14ec2a9886914b133b600980ad19da174265ec5a9140a32360418cf28ec706fc3b149418d5219741d246598c82196210bc07f0b52085c10249279a6e02b2469c5f10159229e056878d874a32342f7478b846a158a2fdc5fb02211dae0418d928ec716a40418da08d3f04a46cd46659a4617b231fc0ff022d17660ca8ce68adf25442b785d91b0e321c040857b0b6e062c66b8171003e35f41368d93043e03c411880cb0aee07922d2c5891b1515de2a58d048adf25446438d7b0b5616042db85a90ed617640e985a51b0e06843c688d3114e250443b80610ec609fc6d488ff0c861ac431f866504ea15bc2bb84c3054e0b2c493845b07a91766643857b005606f43eb826c8b4b361c6bd89510b22162464385810b6e068426185d90c8a1a8434f8d8b0b4a07b40f58ceb04ba27ca2ecc5d91b4d16962bd826d0b2216242d48d8b0b4a07b427587630f16285c0f18cbc8ec704dc09889968bb30a9c2c485ab0b521d8c0308da9118e22b416588bb08420eec22d85a50bb20f526d4c27f04920a323b1c5a90ec51dae04085b90b560064022815902b6062c0bd47638ec61dac13d828a9b4f16a4417883d1b4b09e41454da384f20a226d0c22f0411364e2d48d929b3f1ac431f4d9d9a1a186a6cdc1331355361e4a88d87190e266464389ab0252266a4ccc133025a265a4a8c9511331365e073821d04ad34f603f80e7043a34f24adcceb139125464a8895b00aa010403680b501660a144e5495192a235ec2d48d970ec61dac3c68279139609744e281e703d60a246c58d999b0a19126cbc129026626a44e1818d04c627140f389c91b2b03c40d74d93838608dc1044d918b46363e2d9869d0d621aba314c6930c5129560568a5500c9363600c803f02f60562352c5890776108422d86a48bb317643344d8b8b22168a03ac07513e5362635f86718d6219c26c3c5a90f0d3616350869e9b0717dc0564d81939635fe64389b29afb33ac67b4d7b8b5220726bcc6b10cc935de1a78a289aeb08245034d7389c631ca643c193190d35c601b89a09adf0db40504d6d805600640e945fb8bf61aac2ef4d6b938e13f44e84c85990a256a6b3c14308fa27526b0c5b50b6e322c2b64d17872a032a4d3c223044a27c24cec39b09191d260278a111416345c0c489a68e77090c3a480751ac2090412f8a4f04ba16e40ba89ad13b627144ce812702be1cea6b0c24300ea1f761208759832a0a123a4c749048601043a8c0550b6a16dc03680ef0ad91d2612f86d91ad61f5c67e8d610482293c6a68d670e921f740f3895d12b2256c3a8812712ad1d462dc85ab0eb21d440a081750e751d264b089dd135e079c09687488fbb090411280510b5206d43ee837d0aa613146588d269ad7160c6b58199032a04226b5cd611ad309041424d679ac209040be82849acb279c0c089b89a97352c4d4817f1355358e0be89dd02fe06044e38c87135d150602885f50c4202b42a081de9ac3090c6a44d5f83f202b4676862a9aab014411380ad0be6174e2e9861f19b5354604182390b5208240d987dc9a9f16ac2d4834b1a9e0d4401a808c9a8b1a6430f4d238d321782681c05103ce351203ac25f04ba01d46aa85b70b6a16ac4d68d510302062468189da80eb16a403a807900f627144f881951a45355606680d912be01546aa4d5184ba26b402781f71ab2089c05685f30ba6180c6a889db031e293c05a81ae9aa33544093899c9aa3) (ReplayFast.packedGroup 6 0x179602d805d0ed633f43a7817d009a00cc5188a07045602b406380c5017e02e42d585a9069e1ff414d8a24827f00cc02d805d0ed633f409f8621034206340c787d31366281c518822b0bc914fe11589af14220fcc29f892a8c43188450189e093371d3c019805d00b6031c06280bf017216ac2d48989069e1ff414d89cc93330d441a54997825204624c5c04d025a04624c4c05d0ed6016c4bfc56f12fb35ac4ec494f89fa0ce23fec5f30d32194c147802f009a0be46a682e88e9f00cc1c6863f83ee28c20a3c12d028d00ce019855d0c7e0e2c1c08a4b033a28aa31fc05d00b618fc12e89ca8c7f00cc06385a9018a15742a984c502fa1d3c5178a4d031e06640ce82ff13da26fc31f8a568e9f00cc06385a9018a15742a984c500b601743b58cfd02fa02e402685ab060a1d3c3e9862113c228ac0c689b301fe0fcc176864f0ca21aa4355865d0c160e8c1a8834b145210dc6a381aa8fa7181c516818f13d51d3e18280c70b5203142a984c502fa01342d5874f08ee067429d812d01fe1f4c17486550d1a18144cd47d3800a34a23a7c3050066031c2d480c50aba154c262804d0fa606643a7463f81fe18fa3e9c0c7017216ac2d48a2b074a197c34c865305d20a3c14a8d768e9f068419bc05d00b60cda31fc04d025a18fa019c05d0066097450b463f87e6046465582ec8c7307b4182862b809a34c2019c03300b601743b58cfd04ba188c30389e1139628b40c689b301fe17960be8713144e0fcc6ab45d58baa29041c28a488a7728b40cd89b2806706842f28033033a14ea306c5ef0159179602e8263133100ce01981ed145d00ce2f2862b041a082c2da85b700ba15b431c80330c1918e62f2862b041a088c2da85b700ba15b402d876b19fa05f402685dd0d5217bc0568a27070a261c31bc6d7145100ce05980b9009a01a46d58063060a28cc0198d6f131518ae02e862b0ed628440ce8a068bcb16d42db805d0ada18ac02d876b19fa05f40268637043e1b5c2f28a111426282c506819d03da0e143118a5a8bcb18ac0d082230a7606742f2463780ba18ac3b5873b0c4617960268a2d145e289c0cd81ed060a26cc128812d0c7201a433b85e48c5711dc0d0853a8c4736bc503462184ba0172306c25d145d14ee02e805b04c60cde12e819e834f33f44e381b50bed017629d81a703320174137ca31045a27d202ec1a7033228c40d381990c4228b430681a7033209bc02e833713ea031431181e71979188e1c7817d009a01e405685ef0d5218dc0cc80c5017216a45038a17040a082c1284337834e066402d89ca80bb069c0cc805b00ba272a137c38f0c1a016c0be80c7017201342d585a904de15bc3b18cfd1ad602b41a785f31a82273c147829b0d3227343298d9a84df069c0c6819913c20e3c306817d009a01e4056805d0bde1aa42f481a7033201e406280b90b52281c102821704161d3c4c3405d871e18340be804d00f202b42f986990c3e194c2f886ab0cb618ac30585ef0d5217a40d3818d0332031c05c85ab0b5209bc1a5834f06a20a3c19b829b073e1b5c311863f00ba262c0b08d4e8c7f01e44fb897f00720584046405d80f201342668d2705d2017417c8d391311188e02689db13ca278c2e1c4cd1b350cde0d3818d0b5202e42d580c703320e3c0be804d00f202b42f886ab0c1618ac32d826f06960d442f786a90cba28ac513829785fe0e82137c079071e05f42d585a913c227d46828953145210dc27e889903f20cdc19c826f04e2170c14b460d834e06340cc829981ae27820d3c1a7017216a4062829919e626ba2fbcce903b10a660d38621137a35ec4d6860d00b626a403c817d018e031402685a904520a644e08553098a18fc0ec86230cee17dc05680d901b626c42ae89ba8533069c4d682290c4226f46bd860d00b626a403c894f02fa031402685ab0b521f4c4dc843709fa22642e1826f04e226cc52789ab01ae02b42f886ab0c1618ac32d81f9066e0ce414bc521001e0a5c14c8c7902c605223e9c60d00b626a403c80c7017201342d585a9069e26dc147829b099a26d401c82f905d2194435585d1002603f44cb463f83d626fa310c1a7033606744d9460d818a02e42d481b3036a08244d7453b818e16a406285530b0215ec26e41a7834e016c06286070a76272c52789c28c0f06440ce89e08a7714ec0d380c50c0e07ac5178a4f13d9181e0628115034e18342bd860704d9185e35886970af1181e07f853b034e031402685b90b5616dc527861713ce10dc3038225045208b44ef89dd13de085c4be855d13d20ddc1ab87fc8c0f013407f817d1a2a188c33b8607023a0fcc4f2461782fa031c06280b90b5616a41a789e5005e0fcc104811d13ba181411487d319b518365168a4f13d514ee0d380c513b6293c4fa41a78c4214ec02d89c5025a035c0be804d0c7e17fc3548617034d051e07f80790c1a051a694c05b139603fc0d08115033e04b406b817d009a16ac03285dd0d5217fc4cd4d05818a02e42d481b3036a35d2501c15f1341269e1b683b48c1b16ac30686990c06266e08c869f87d6121a310c12d01ae016c0be804d0d3e14ec4e280790c7e17fc30286a90d1a17a42ee85f50c4202b406b80b3017201344cd8063006600d44bf8d3d013a27cc10c89a69337016c4e2807901ae02cc062824713e634f412b897f0416))) (q (ReplayFast.packedGroup 6 0x16d42db856280bb00d414a8357011a17b434c865300b918de02c8231019518162c0857b0b521812315c5ab00660df424646078d7e1712302c2351b15017602685ab00b9179601982998b56123202ec2ff0d3e0b9a02dc05d00b6181451e82990bca28b431b8a590c0e08ac1c68079009a06d429f84cd0c5617da2f2c0cf01b6179214cc05b14220a64516462b83ce2882302c05b0c0a035c06c89eb144233ac5164217845e085a302c05d00b629645228389145a0a6450884fd0c0a181e12e8a008c0b017402d8a590532284403c813b0b5214fc51081e71aaa359c3f2453f8066339a14cc033051f08e4142405b851e016c06780db04ba14fa02dc05b00ba181c147863f04560214434818700f201342d585a9015a17bc2f986a90d3217a432e86530c56097450b8a27053228ac302853e8b8708342e1462b80ba21a403c818700b6181c147863f0456013405685f30d32194c2f786a90cba00cc118853b0e9209745154605841a0e442e1c9990fa50a3e3038605051e036406780db0a7e08cc493428f80ba181c02d86050c7e02142d585a901920d3c14d828f044221a40c38079009a02b42f986990ca6170c11989931312133403a45c380ba18fc0268a2713ea170c51246058c0e00cc30280d701b2033c06d853f124e188629d8ceb13d1181602d805d0c7e08ac3038869030e01e402680ad0bde17cc35486990cba18ac4c9861f0ca600cc14c86050c41264e31f89f91302286a315c05d10d201e40c3805b0c7e08ac02680ad0be61a6430f86530bde1aa432e8607006614ec315874980660a641428a268c57188451d453b810a16ac2d4853a8c4308ac02689fd036a13340ef46058722181229dc39101ea18841a74299809a0bfc04285ab0b5211e417383a1051e0d441a6405b8066016c3b58cdd140d016e02e863f0c0e0214434818700f216ac2d4805b053203241108239045e0d3c51389f5142e0a6c26680d903ce18ac512429980b6181c2d4808519e5016e303805d10d2061c03c804d142a27c4503822d00b614ec69a874880b7017450a89f1045a281c5058607010a16ac2d480c904660d2c1a7835105360a6402d47498c061d2412f89ae924f261436b8a1e8a77021401985a9019a036406780db0a76082401080cb0722287c10b898e8fa700d40474607886e0174434818700f2292430387d3141a28a411e8233124e264a3e9c607086e1f4a493c0d701b2249c4f3499393f628744c0c1e71aa91f4e11c8a288c5b348c316471381b20e1431c405d80ba1f4c389474f86fe013414a82ff05d11c4e02e874e8c6f097c680405d80ba18dc06480bb086e061c38980790b5616a44c0834b06ba0eb4442899314660c3c51f4993860a0be451b4989809a0e2c69a8988930b0364067898493130134329861f05d20be44fb8a19036a079c0ec405b830e01e4026853b140a282c4f88a09019e00d41c581e700b5260611f8235044228744fd8a47147225e606c838b099618e202dc2f900b602b2315c2f90c5518162d585a90c0924ae2da85b70ad9249e6758a1c8c0b02141a780230b5616a4042860506951ff62d48c8c8e271c4c3a787d3848228b23a7c033050a28b2389c141028601e4026805d073e18dc1108235048208ec29f8a070e26285c0678035041a249c045463780ba0e5401985ab0b52181c042834b069e0ec4310c0230195181e21b8033050a28a202ec0790b7216ac2db85a90c4202141cc834b069e0d4414d837b010e181c11082410a7e017451346078b6e16a431080850b560e641a585b9069e0a6c1bd80230c0d188621b80331ad228a2305c24100660a12303c0330b6a032c073856c8c0b0ec406545f9810616a411d8209005e16ac1cc834e866f0e542c0857b0b52020c6c9823b1b150a6603c805d81b60bfc677405b8be6348c033403380b600cc06c80cf01b601744e4897913a61b5c2ae8988828f1dac50341459436157451d405d80ba051c14c405d853206440c7818d0066036c067805d0ed60cdc2fc8a070b0615ec20685ab0b5228b44d98a311456261c1f986d7028a24aa2fcc2990322063c01980db019e14fa2f2c9930dae292a29fca2d1456261c21b86368a7728444c08a0f086e1b5c50643378532063c01980db01b228ac2ae8a168533017412e8299006504fe2fc80ac806700cc09f8147831e289a09fc13f033a00cc513413f866e00cc0cc8a268067016c02e876b19fa05f402680330e9e04fc4ec89c7133608ac056414589fa28a209fc145027e1ff40be804d0a7614fc0ce8607028e26ca29fc145135114ee31081458ffa00cc02e876b0b5615ec2d485830342063c0c887d3140e28c42f289b3081a0fcc51484fd086e24aa09fc13f0ffa1d3c019805b00ba1dac67e817d009a051429d80ad135a16ac2bd85a90b0610340cf853f03ed14ee3fe805b00ba1dac67e817d0be21aac305814901fe09744d941458ffa1d3c019805b00ba1dac67e817d009a051429d80ad0c0a26b60ce89ab940e08ac518460580ba1dac02d817d018e02e402685ab0b52067c0fb822b13ba26bc50883f3086e262c5068605069e1a34147829b0caa0b9c17c8a088a7705f42d585f30d32180c4d48477033a181c29d869f131526a619b87fd8e9e00cc02d805d0ed633f40be804d022a066429d8a07146208ac05685f10d56196c2f28d191451) (q (ReplayFast.packedGroup 6 0x7dc02680ad0bde1aa42ee821709fa26044fd429780660a1402e414780ea016c4e489d1138a051c1be83870bca27520a3c1e700b6274403e805d009a02b46a885f30ba6271a03ac53f00bb016c019804d0b5616a403a89cb1b020204643815b04de00ac01680f9052e28a41a7834d144e03241be839907220e5c1a8805d041226ac516807b0312051c056429780b636044e585ab010200cc0ad89a1025203e403a826f00fa0a5c4fa876b0c4617542e18189030228b46b089e08b8701342e180ac8bab0e1451345c3809a341a14bc07d00b636044e58033134204a4672815d00ea09bc6b88a171a06177c35585eb052e06240c08a2d13c226240b8898706ae023214bc075142e016c6c089cb0b560204019815b134204a41378d030bba1aa42ff85ef044a01f407c804d015a04641be838707d612445164147809a17bc2f986a90d32197430182971376051c525426980b600cc02683990bf2249c016829b19ae27344e489cf138a271c01c82f901b2079c03385dd0d5218741348d268a77287450284fd14450a662da85b7019615b42dc80f301d205ea137c03301ae036468e8984842f321c502899f135e27c40948d0280eb016c2b78033009a16ac2d480751396360431f808102b635c401689a1025209bc03d822b09fa28a41a78a2706fa0e441cb8217145628b417f818914a909be02e822f140d04f602d897e80eb016c01985b90b5608d42ae8217139628ac0408ce502b6007c09e805b1b0226840948d71009a0df41cc839b145228b4513829500e909a626589d6827b04f4065421780b600cc06b80cf01b627a44c7817113a5051e1f98997134504f607380f102f501d617f83f300ca0b9c02fccf10bb9017602d80330b5616a44e58a07010234840ad405b80b6017406b80d901b6017c03a89df143e09a41208a4e80eb14fc02fc05d01b2285c09e803300b6017406d8075145616ac2d48147046214ec31f8a2909fa205c02d805d027a01d431f80db0066051c1188a2b0a7628a427e85ab0b52017c3c04147827a016c02e80cf01b601d451585ab0b52261c31f89f50dae28a427e8d7f102d05164fa863f0b5616042bd85a909c2289c266893e827b017406c8a1700ba033c4c9407580ea157402e80d9142d01d602e80db1455017602d805d00ea05140a381f704ba04f46ac81e7042d051e3058145944e01d41be80330b560e2c4db413d9a36288a03ac05d00b6051409e814703ee097403a82178b5616042bd85a9102e14e42708814828f182c09eca27028e09bc09e829900f201340a2805d042e1dac31180ad0be21aac32d85ef0d5217a402d85ab0b5228ac31f894f1452021436b83910b86261a0a3c147042d09be09e829900f2051402e82170ed6188c2d4823f14560e542a984c5144e18e45174217944e04f414c8079009a085c13780ad0be61a6430f81450baa27d431f81e7099a349a2eac21704de04f414c814500f201342d489f5140e18fc0f38083099a17dc0d982070416296a10bc13d0532085c513429982fe26240c34217842e01746d7814500f2013405689f50be61a6430f804d03ce266c6934217842e0cdc5034217827a28aa0a2c13d00ba016c50f8145042e09a650d825d13e6288c2d585810af616dc2d484cd09c224fc44b826903e213f40f98a1d10ca1b5c10f4269940a08e465e4217828a04f402e8a1f04820e542d485530b0215ec12e84dc828b017450b407583ce01d209ec39f125601760198243042e017414c813d028a21a43158a3c827b0a641be8231071604f429d855d0ba904f62d5848d1495017610b805d027a09a46758941030d04f610b823100660a14513821704ba017410b82310ed6016c03c8033009a04f42ae8a2a827b26ac05685f10d56196c5038a2b0c7e14ec4a78a2880bb085c118805900b601e401985ab0d3e1e341348ceb01e2061c065807f010a1bc45138987145204f402e478d935a1e324dbc48d14591a7e10b825d0d3d253e14a894e935b097410b469f935a0e7c34f49ad8736061c3c6c78d144d061e0c38a2c8f1b085c3b5805b00f201343c680ad03eb16ac2d48893127207d4503478d85fe1e3214cc37d07020a644d649b58b1231ba10bc03319ce085a453cd0901591c6e1148cda842f016c0198217145603d4453837d0e35229e10b8a2b01ea016c01988a7145a0e4c38d48a7842e28ac07a805b0066061c453871b8aba289c38cc63f13ea16ac2c0857b0b52133427087190e3624fc44b80cb045e281c12981f310c9229e10b8a2b13ea01e40268391072a28a4513826f0c7e0a5426680ad0be61a6432982e9060a28ba10bc8a70c5627d445380330b56123402d807907360e5c513863f1452133414a874f042e26ce32889b18d56196a1a5c0850695229e4538a26935b0e0c51e49a984aa032a4ccc0f10351085e4a78333140e0d5c10b8986914f01e4026838105fe2664302826f145a061c453499985fe0e0403c804d145a27d40c3899904de229a4ccc38100b601e4026839914520a544cc874f1337132c51749998ca2194c35586990cb617cc19980ad06ae08a44c9c987042e281a3a4c0ad1a16046202dc05b0b5600cc3a4848c931316ac5158c8b13c109a609d817f1a9609a44f04621846618824a0c5ab191633ac51549278b5616a43f2c085069d193e4a0864e8e93016c1cd83930d3f) (ReplayFast.packedGroup 6 0x182e34c866c8bfb1a642fe46038d5218322e6c6a90b9917fe32586488bf719e433445f98cf218522fac6930d0917ce34986808af31af42bc45f18c821a422f7c6410cc117ae33b868e80271aac00945b38d7216ca2f2c6b70b65178635785b28bab1ab42d945d38d6a16ca2e8c6b30b6515e634a85788027174400945cd8b9a004a2e1c0510e3515be0418cba868f02141a340a580fe0292050c07f01410d260428348869b02141a6450f8b52143a0f2c05903c9082604182088403020c10042038106080a102c083040914fe0418c74840f020c10344518b561142289c5a90a25114e2d5845288ab16ac22a444f8b56113a04fc07f013d027603f809c814701fc051412580ae0492288c5a90a2114362d4850c80e301540384155810205520a9c08102a50566040815888af16ac22b406d865a01b229ec041191d06c602181b08a7700cc4b74501806625b227fc03312d113ee0198966890300cc4b14467806625821aac03312b90d3e0198958866f00cc4ab42998066255214bc03312e10a1e255803084e3036468141638a6a0dc20adc5e10d32186c0d240eb891a123c1e38454815b14a410f406d803617640a1806c814f0eb41b8406d80da006c1198285033a33ac0198c851b2e00cc4ae89510b7216ac2d4817712aa05843e1406d8ec6006c119828519d6097c6a580b9028600cc4af8961045213f405389728037006c04080330b5601b40c5815b003e0064075896480db006c019896502c601542dc806d1ab602cc056411781f6049c08b426f805a0b820fac081032e01ba0b1c0810b7216ac6c640ad82f63392053c07d00a200cc2d482350aba25ac053837f015a17cc34c861f02c6077c0d981b5041225820b1c03312e2132c4b3401b9396058c00d40a9831a032a00dc01b0ed633f40548a291a92285c4f080dd02fe00cc4b2876b0c4616a411f85d5144e014c14a80ad0be61a64329892b072a154c2628a2f05d20bdc66c8a24830f06f40e940a9803601642c0857b046202a426b81bd03c902a60c3801b046216a42ae839b0aa6131451485d5145602a45138a2f00a60a5417e864f05d1061e00d876b19fa016401985ab0b52061c4b28a29140e278451680ed070e10dc0fa863f135613f438e8a27129e196c35585f1015a0344280898683eb28b41c3803312ca03b43b580590aba28ac0548a2703ea014c14a80ad0be21aac32d833306a62894021806c8037006c4e54217810631da00dc01b02c700cc0a289648037006c5148d4913ea00cc4b28163125603bc10b817084d308ec2a94217873616ac2bd8583063e1234243819b081105c602a804100e1058e4f0817f00f228b41c38163066e285c06e8051044a02b42f986990c3e281c51781e91a4e132c513416393c205fc03c8a1701ba01441128a2d070e02b42fa868d0cea17bc3548673086e14dc4a985ab145605c4461889309020a1c2cc85c70d761afc35e86b10d5a1a5c0b18a0704761ff20b1c4fb09fe09c42d9857902c60d541dc846683ef06340d741a78bea02b20a3c03f00aa356a0a2c041192d006e00d89ca82870104659401b8036031c3028a290c7e050c27e8763140d050e2bd89f5018e181431f8a27099a160427085b90b5205144528437028228b43e7805b832205d200dc03312ca016c04185a9045e006c104406f81ea01761c980ca803703b4010801b00d9016e2c0857b0b52016c02e806f145227d4503863f09fa13845138145099a050c452405d9396069c0c3405b80b615ec136405b940e016c037805d028d05c62d585a91271051e2bd858109c204f407680570b5228a44fa8a270c7e1c6426684fd114a05043e78cff00d901be4be895080bb017409e8057028d0176514857b00b6160467e8a07027a05c42708d2b07260df405b805d0b5227d451380a90c7e0a5426680ad09fa17cc0a288a50d32050432987cf05d20bc40374171945228b421b814509fa18fa02dcd9500b5051e64d8cff01d504f6019896480b718142ae805d00b602a651580df13c1029e019895d01be25aa02eca07045227d202dccfd06fa34ac05685ef0d5219742ae8a2b144e28bc17e83a48067017412e805d006616ac2d4813d010a016c0ad802d069e01d6064828480b7017402d803300ea0a3c4e3407580ea016c4e489c503ce04f44e781470156029c054805d0ade01342c0857b04d207dc2708d410fc61f6c6938cf70b9e1b5c17f89d2827b017401985ab0b5204f4040815b0056347c09e8033190e01d402e805b0ade09a40fb853b04de05c467b873b042e13f4106898c842f16ac040803302b603e4672815d190e01d40a380a7133e085c4d78037025217ea137c14700b615bc6b184fd1ac909a6305805c827b0174019828f00ba00cc6b4813c834f0e6c302414780ba051c13481a700663372134c05d0066035c06d82990c4209ba0d3c147010a00cc2d585a9034e056c016834f01920a5a0d3c14700ea017402d804d0b0215ec4e289cf1392079c112826903ee13841c684cd034e1b9c6a8414780ba00cc66e805d028e0a642ec826e8533036406b805d00b6256c4e1414780ba00cc0a382210509051e29f805d00b615bc0a3853d03ed051e29f837d0b56051c040803302b6007c672805d00ea090414c453f80ba0a5c11c853f00f601f4506453f80b615bc03a805d028e0a5c11c82410a76)))) (q (q (ReplayFast.packedGroup 6 0x292e1dc83d48ec70a443b14a498d9229345258a48948f030c05f8057091e291c2464a4d8d921c4420c86fc9497015c1df840894931c3420f86fc948f0f1c20447d583be1f5408e4a45818602c429683b4948329046078c07098e3042520ca4118aa132462b4a418996133463146c38bfe1b0a51fc05900ae04b40998b371676132c5a04a3d86d2170251dc059060a07ac6024a39953607a454e4a3783d607b45e74a3396c629d40f58b5494630164517c49d09b919562f1865505fe0b9c0028064945b142428584d68b9f173c0ec4a2b88da05ea514c22d03b1092e01f824a944f010c6714a2597be079c5ec4a23818e02dc0d74a218a9e129426b4a1f816e02d42a949e186ce1c6e14d83468d330a8c2c3456b8452077a2b3c5670b7615aa318c46b06761c6a125c0e300e107e602984cd00fa13f40da81f90d3207620fcc24b03f218c42f885428497092c4f08542914f229c2d34a1d8cce191250dc3990a0a0a8c1a44a198d3a19f425a4a17877e28562cf858694270ac4508c4970969283e1a18378941b12742614979898601244bc4a0b893e07ec2874a098b3e1012503c5350136087a502c2bd059e00c2137c01904dd280e28f827f0492084a500c04701491aa604280830d510f5e231810d07ad27f6239837693f714dc2e349f98a8a15924fbc5e113eb1a742d349f38b7e087a4f8c07f010211c40bc49ef8b3610224f0c5eb1b0521a643485d0817b02f405c808501022784247845293db125c25b49eb8ba236144a949e9810a020423489e887af0ee420a83d693d30f0422a49e780fe02040bc49e58a5e087a4f1c5d30be612d24edc07f010227664ed89d91692059458b49db93b62ef24f0c0850102277e1e3845493bb059c0af8b1292ab25542e8497392e60f5244bc589112d276e5a18167161d27660af816115e1275e0b28b1a93ab08dc0e181e493a708c44e749d1808e02823fdc8070ff60abc3f749cf837a079219cc385052a0bbc4d9833887130e2414a84cd05dd273626682ec9397034c06e8a629393165c2e349c7831e032a4e2c0f10322032a4e1c22f042a27060df8200937f31c42d149bd84fe0a2a4ddc057081526e624b84ba936f012434b49af86ae0d4c579471d8e3a0b9a4d6cafb02622b924d5cd89087526a607980e515f1268e11982569343020c11c80ca933f03ec07f8ae68e93013c3a4499b809200c24cbc4a7132716742c3498f81ce02824c6c473013605ea4c5cc690b89262624a84b6930f164435243e187820f824c2c27904ed260629185c085c714ac2b642d985b20074171497f81d202824bec04706ce25e614d82da92e717ec2f2497188d20f041f1496f9af219f425a857307a925b629585c092d70f041f3496388d6164424f8343089e258c28649698b3e10324b3c2cb12cb0efc1f249638a6e11dc2e249618b0a130c024829d05b5257e1df83e292bb127c286495b88d60d0c22749598bf217924abc4a10985255633383d692a71644661495185a20f9a4a7c4a3094200c24a0c3c1089d24fe12989a890cb116c43248a79b320a2a452c5550b81225e6c785a090d336146614865877610f240ac0510cae34bc1988d33001207623fec07d0712180a3f1c46b08a91f6e023809e8fa7350c32847cf83da0a54182805f85d2017c02647c3832203cc02e478d809e0fcc1c38cab023917a601d804f01a21e3408b8cfb0bd11e360b3808a8f0300e406c81ed061e01323b5c4a50a191d8e01c82f905d21c7602f80648e37120c1e3844e8e33064c08181528e2714d41bc462d81b2079c11481b50c591bc62ab85c08dcf06742474287895a0a1a36dc4af0b0d1b5e06281ae8d7b190416d46bb80ae066406546b98bde0e9235bc5270a251a3e291868e8d6b127c26146b3846a095a054c0570151157e2b0855f0b811ac612b86af81920ed2356c46f0b811aae119819d00dd1a460ce86908d53129428946a18a8e032a34fc3eb02491a662a185f10c4918660d2808d1a86186234bc64105bd1a560ec801105d11a4e11284c90a851a461208c9c8d1f127c28941138622044a346c5230a251a1e23783e28d0b17741384111807a0442340c1c103a519fe11284c91962076233cc6db034918b610680350c5919de07281ae8ceb010464a4673899619b614882e88cd317fc2d94661875a15b232dcca50975194e07f817f0bda34346ae45fd811617b42fe81108c9703a41b680a08c5b07e431680628c9316cc2ff828a8c830a7c14e85868c7f03cc1da46399a5a0ba22fbc0510bed18ce02888a68a8308b42a0462f80fa1c4a315c22512f1173e02985ce87070e0c1d24387870e349208bc181022d188e0c0898a8c430604317461f80ee1f4a033c31319590136026806680c701340314065809a0192034c04d00d112e62c584b88977162c25d41d780a2075a047c077011d07e603d81f8829301e40a442eb80a60baa174c05305d1022e03b808a866b01f419a42e780a60b9a177c05305dd0bb602982ec83b701440ed41df80a2077a0ecc05103b1077602881dc823b013c08e4119809e046208dc04f02350cce03e8332811b01dc04643d98b1a0f621ebc58d07ad0ce603e83388b4716242d145a78b12169a1eac58d07a912f62c584bc896b162c25a44b78b1612da30ec6a10cfd178635885e08c2b1ac431946138d62184a306c6990d0d) (q (ReplayFast.packedGroup 6 0x1c3420e872e822704ac36441118d92015401a812717be2a9a046c57f04d9022e06180b1134d018e1ae83b480970fcc08c401397be004a01bc38706120c3c6264013802600d4025808d17b600dc0318bf105e2030c0588315076a2fba031c11117e100de01b8b19019e044c03185ed0116082c06080b104ad018e58c80cf00b22f4c5c6803700c5044e05f801f02ba054c58840639a46018c0f58bf0811b004c025805917a6079c0464111862a0c3c5f7836d17d102365c686c68097004c02b804b011a044c088818117660c545da4111802600d4099805900ae056c6028bb318420444138415b802600d409980d700b20c540d2861b1a46308c1388c088227044c0098315011a00d409980d7006e056c07d81810cf1056e02b8bb48227056c046804b002600d402b8bb301f604cc06b803705e203040588023002a095c4c68c4d061e28ec61d806305b6177c1e9811282b70234009803502661b12088c1810266035c0ad408d809600d405f801f02ba057c04681531791023601a815d00260c54088808c862311ac1bb4111803e02fc0a9408d82be2f2a025c04b0302004c01a805700b22e5409980d7006e0bc406180b1076a0d445da830f03d62eac031836d0bbe2c246a1808c8097004c01a8133006e0bc406180bf0162007c1da8a4506a20c44088836f08e611ac1b481550c020c3c02585ed011a2cba025c05700962ed468681168c03015c5958bab178e194c046436f86a204cc06b803700aa13ec02585c10abe15641b7830f03d6018c2ee85df1a8602345918b31165608941ae87fd16590dbe0998037165e308c046866504e1044606180b105e229141da836d06c60dbc09980d7006e015427d804b0b82157c2ac8111045a180418781eb187231540314601845a04cc06b804b1892308c3fe86848623030c05882f1076a004c01a805906222c7c1b68c03061e3022188c0c301620ed41a8813301ae00dc30c411198820c3c62c401380aa015c5478035149a2f7c551818101f6049c08c8d0d0c361804178801315a2037c0d2815d01be015402b8a8f030203ec09381191a1a186c05f801f034a054c0af8a988027015455180c301620ed40888013007600f4533836d1589004e1a88d4300aa015c54780fb00b22ab4025808d14ce0db4562836306222b3c55a8293002502360b3808c862302c400a8219013904461a883111a86015402b8a8f1546049c07d815d14f6299c1b681111589004e03d81b5002529ee01d808d81a2023253cc59f04d918660b3861894ef130c2c283e6949b0fac02a82f1149a10bc56941b9824e1b2201ac055006a06e453c805514ee015417b8a8294df10c42178a3f88de26c61df83e68ca301642cd84dc8c3f015c02a8a8d05e62a4221bc2fd18e90cd654682f7152906e619a830f03722dca1c3cc3b062a30fa19ac03503722d9a199c52b141906e618282f916d600d617880c301622cec01a81b905fe0c141da8b7a8373015417880c301622a741da8a7c806b015459d81b900ae00d41f98a6d060a2d0201acc0f03722cec199830506660d441c5805900ae2dec5ad8b4106ba0db40c48b7715fe01f414a8035019e0cd41778389170a15745b181e7044a28fc5ef8b52866b033c03e805916b6030402580210ca234bc4d88d431a660cd430f822909f2082c1018b5c866701541a8838b017e016402b804b003e29f45368a7306d20d741b68a7b052a2a0c26583870ca226c41998433086e29bc0aa8bdf02f5303e59d805505fe0bf45414b8380ae2d2e2c2857d08192cee02b8b3b00aa29e45ef8b4b025a1b225b8c59519850c2e180830b1589293e06180c10046249c527801a89bf0bc4526430d861a30f418b8c3e861b0c3426f4ad985f20c141818c4495030c0c17f830518b929ae0da85f6936708a469d498b8bb616924a8cad505ea2b32036c06d09fd15e656c835914d5133e17f83050606133c6078724899f0164606872f099e13342d0898b0d35137e1878c508627137c189831518a1137e6258317189906e60dc8b71018602fc5b9872f09d213bc392872317b2123a0dcc055066e0bc406180b100b206e417f82f9060a2dec5b58b5b17060ed4522835106ba0da45bb89b30e4a133426f8b8483730154540805503720c0454141b980aa29fc4a88c76836f06e40db857898f316842bc869a98ef2a7453e495185e2030c05883b506a20154218842f08de25441df83e706ba29ec02a805914e629e454189b309961cd439b4c7585ee2b22637c4970a2e12da39ac4e909de1cd2631c5850afa102262bc28504d931563fe85dc9823125425a4c0f85e2030c05882f90606311462e8c5f076a0d441ae89b318b528f62ac8a3c947f012c51f818119c126ce14a8385018602fc262848f091a0fac21989b305dd137e2ac85c089b7137c2be84da980f11bc4af4bdf817e2efe05881ae96232c445df816516312c460b3815f16212e3602b8b8d02522d2a4a8c3bf08de25425ecc59b14612f3e29b8b498b2217125a1c3430a192cde1f5848e9637112c2464b138a6a026c1bd4a9780460054296852b05b926ce4d9833294c711c41f34a6194c2298c0b28a9694c3059c0af8a60961f14b42918348953b015454182fd14f1017e008800300bd29d602b8055152a0bf45474a5980aa2aa417e8aa294af14ac2614a558a3e12f23e9c7d30119) (ReplayFast.packedGroup 6 0x202647084f51011107e20f88f4990f116c49d4c8584920a22629c45b11850b9647a894b12662524172853918a5320e1cb848e8cc7116c3314411990a320c2084c859232248c20b88dc9907104c20e88e698ef03cc5d8441191ea104449948698b1221a263ac18f02e931ae238852b14ed317662e841b0846239a62ec76f082e1dea62ac0b7091119de0ba867702f13146117820298970a6c1a44917994e02e4246487790ee146428d885090ef21dc2908916989311e45a44a918a622a4221ec13b08792c2e1de8b0a988b0a8c2614875822621d2621c5370ac908c61188564988316742548586987f11e44994c3d9276117c3e54c218b0a15fc6104c3b88de025c169837a987322c422e88c29847242c22e89348fcf13bc3f34c2183c21382607c4791259302615383e6980b31c42d049eb8b1227aa601c59b0b0d2dee28b8b7a8c8f17e43234bef8f9611944884bdb8732159a5e9c90b08ca1f125e5c59d0c352f2623483c1178f01241f34bc18492320a5dbc51b0bc12ed648d845f0f7526fe28b89bf14212ece28f85e0975b118c5d64bb188e6333a4b9c51d056625ca5d6c45b0f812eae02482de8b8b14e42cb85c497330eec4b94b9589e220425c6c3ad14512e1622d8461120d2dee28d883896ef0e642b14b7388c2174a5b5c2570acd2d9e24a85931ae52d8e29b88728f171e2c2b64b5d81e2324412b49738b1a25ca509c4ef1425244e1d68562814b011405248738486159a34cc2a10d31213628b884c8da303d412b461d8c3a1b42427c8730a3e1474427487390e61484489484d8a3614644264b3b96761eec23289009677118423187b89663011404f4b2f8a32145c48549f598e2169a4b7c96f13e912be15184ae96570e441cc856896470e441a44b1f8a3a044a58dc59b09ad2c66190804306512c5665284b6962709042b4482189ea13a44104b1183461e0a585c47908712c262cc84791a7d2b7623c893095b311bc16983e68e07004c38146f980261be2567c02b005a082406487e4956b0ebc0654aa58b0a135a54ec2a30fc92a6e2cd840495330a8c14d84c294b3296436048f3883a23ca54bc5850afa1012548c2c7141905560c9810302a92a3e34e85a290cb0f2c2c3431388621012033c31300cd198e1dd88650cc60f52546c479125d2a061e5812112d129f628b88c894f704343524a758bb6330a533c04906f52986164837a94bf0eb4163832494b336142d24a4f8316032a526c5e10d3a1692524c59118e5291611d8566946f070c11b820883f3088c0fc47cf870a1f3a4b1c52712c5044e27181128cab036c32a4a25946e28923c6c1890f1919fe0f4867e8da3145c3684685873e1a120b5c27d02d528fe2078a48886f0c1421b430d95b20c32509c5171425283e2358a0e939b0e344e64a3b8322123a330c52d0cc10e0e06f83828c03065c3004387832e0e1a514c4731625282e2948a0a939703644e54117809e045a50cc5ab02b200b42d48157018e1f940ca801a92bb14944ae453f846e14fa4ebc34b06920f0414d83e6937313342e749a7873608ec06547fd89ce147c4c441db980e0b7202fc05f03b51fb606c85ce8ee70a4417540a381d2028a2e7c05f0b9d1cde1cd8735833a12322b5c1b50ad51b4615989b882b7056c4eb8bc08d8b1dcc22f87408d0b0bfc01b46798b3a127426b431386262b72033c31315be019c571431395020c4a332c2b305621fb2329c1bf03a5187e1e0845082d7117c0b5461b8b0e190430cc4a9006118061cb8b1a8a1b149c25583410a1912d6297825685eb08c40f241b9882a106c49141a98a3a12d2089c593092a28642d141118e1a022e2098710806b14746394015899a28a2009c0570026044400a803506060c145dc403580ae015454982f502262a3200ac05700aa04440098015006a2f7c5424035860a015c5ef8b90802b015c0888013006a0bc40d0801505f20bfc18281a901160cd40dc8bb700ae01541a78059148a17042ac8b0b17322eec26d8167099a1b420dcc05703720da45d8408b85e20be418280570c02022c5d84601860a0bfc0dcc057176d06a6178830505fe015c06180b1076a2eda00ac1a10222004c01a82f1018602c402b8055004600540dc8a5f02ce18041da81a905b61b341ef817a8c0300d4088805700aa06e452f816703421b3419ac47302f506e602a811100ae004c0dc8a75152106e602a805705e2022c19a41a980ae187c17c82ff1759044600981a905f20bfc18281b9188606e408882f1018602c421783b5147e10c22ebc46f07cd06a601a8013037206a4093805517be175c17b8aa0835306e4088803505e210bc21880bf0162015400f8015077e0f9c238846f08d206a43628155013e29822efc3b707a9133e22d83bb07a906e626782f10222004c01a80c30162016402a81b90d9204a42eb84310bbe2f7c54d8aa509961cdc39a82d10769177e09482f100b2136c3008a970bbd180602a8bdf0ab22a922efc2f108620f7c2e08055149e0d522ebc05517be2aa20dcc1b90069137e2e28c6b1985133e01a81b900262f7c17f8a5887a7175c2d34387889605521b7c18101ba1d22184c2f9188509c66bc83d482b7059c0af8b148223004c0ad84cf0221056e23b83f313761c42089c4df05e2030c05f805700460054205815b05b625c42464111806a044c088415b980e))) (q (ReplayFast.packedGroup 6 0x26d2189c6e90dba1be4172c27f1909092e0598c5483ef367c30b843504e9039e64184548123255c0738091081e10441e3846d01d601fc29584c30afa318c2028a47033632040a7867681232edc0738957039e11b403f8087008a072c0fb8c810ca2053c1e7876502ea02440d741f790f21be2073c957039e03ac199852b176e039c23980910986160454e85c10ac215641b183a903ee103c2088bff062507de2c2824b00fe07dc21882e50df232043b2825d04be06bc3e788cf0fd213d445442e5983a10c4504824b00fe021c43c8c810eca097412f81af0f9e0b942c889530d3631a42e4880d09ea13ac47847cf97ee2b8c6128bb90c4230320fbc585049601fc0fb86f919021d942468313085230d460d8c3718562afc61384c7007203643e78c2e8ecb052c5b5817483ef1614125807f010e21e464081f70206052c246831308521d920fbc1f7021121e637480130dba092443c41f783ee05d25b5c18d02112a762be858106e22a7434c80c916d5039e0228bb7039e03ac199897f0142039c636ca1f0acd0c4e2be8585062530760ce807509192ffe631819b09192ff62c489f6976f03ac35ac52b0d692b4e24f895d8a5634744ae495781d614ac4ab4a5997fe306c55f8be50c422e924bec4a1005e0d0460086b691e710c450448ad85ee2b4a328c46d079e053c32886c18c9a1152328c46d116e11441a4814f194d05360a684508c9715b45fe856481d7011c03f86c1041623cc45680eb0c37004c37e40eb91e6092c03f804701d61b04105864b12fa186c16d84730ca21044280849d1902326c2bf8105079e137412e84870ecb30cc4718a5916c9194624e852b0ca2166c64083cb0b0e16d43b2856c8c3725f4360820b0c9603ac295804700fe008c01682c1053a19e44e8854b0166039c67a856d003616f430d848f116e335407248f38d82082c32580eb0a5610c416883dd13a2039c2b685b5193522b616889d10162072c68446c18d82073c325824b18391b06075849d0a56103c21882d107ba073c32589d101ce159c2b685370b6a161c2c78c6d10e103ae075820b00fe011c32584bf0396347c4be8c010d1e10c412580870d82090c07389d3014201b4160806710f228fc208487990f2254c47a487990f21a7435386150bfe084c28d828911591b06075820b0c9612fc0e58d1f12fa300434784310496021c2b3853700ce349447a88790b22171c2c486bf0d8218546c285a5101223cc6908bb6947f342c2cf8a3f190121e613d827f10f1347e325804700fe11c416882c313a2039405880b701ce00c42b3814f143e0d1c68f4d259a3223d2690c5ad042622a412487f2980314ac1038c0112b92786082858681d7011c12581cf0c9603ac07380a105a210c460e40eb839e192c023807f0a56159c2b685bd01d60a6c1b3839913a227840588c81029e039268fc52b093e347628981bf180103ae29581cf0c9615b42de85b50ace011c125807f0dd2072c25f8c01143e02841608c8101d62a042178c1d80ce2112600c5130a920802075c0eb0736065c0a7848c8c97011c32547538ea6107a5fec39507692aee1c983b4901b2aec406480f983a2b040f38c00901b203c3f884e910192aee23c881095632aec5fe81ed15612aee0f481eb15751b7600986dc9a3708fc0f248e191c2237268cc59118d9345661f88ec9a1b121c2368455029a123c1cd83930acd03ae1cd80eb018a154a26fc59109bd016e02d8676883f107c4914ceb829e11523b2c01b19d617640ba47558eca1d52685c59f10c934262388c6707c51d9e23b876694f31cdc2468487033629e2683c09b13f92d2646788b9083a22a252cca591749246e48c8479123529660948abe91c71dfc23c877a9183048c4b4471388e61c4a45eccd502e522de236844e90bf06bc0b948578dc213ac3924843879e11423b3ca5916911d563aa88bc8ecb1d94209876508421d9a3b2c8b708361d923aac8c1082a1db23a9c755083a10843a947559086108c3aa485391e6238c21187788eaf214c20984210ead214e429841b0ea90d861b085c08ebb215c42f84150eb934161948b1919291ba600986e88a070cb42814d038b3a1362680c2b31a0110ee21d85d48d871b0c2e34d018562236a67fc783083624b25e0c27f178133f62cd85870c33129c30c40a78a5a0b140534cfb988200c2679c4210e9933c615f83e699df00bc0e9461b8b36186a639c4970a2e31ca53ac59114e927d64fa84b692bf109c4af4ce580921a02639c4f118e5338e296837a99c318543214cdd8792265a66dc4e309e2206a30ec58b0c39335e21084130ef527b633e89ec935716641de8479135617225cec7ff08ba204255ac097066926f612488048cd309fc33489bc909f04a45ce469987321a643f243a7874e2ad230ec61d0ba12136426884e999f15b40a183248cc704ec3314cbd88ee262a65dc0b7091d31b66368cc29963031c1da4cad87923202152c3c9054919be1e48586887719bc21d4c5181ca011c0bc424d940a130a122c24d048a069a303c5e10c0d19361cb83488b9b06fc62842b78b9a193415b4c9d8b3a13725c2cb8519392e661568b9881cb05d40bc80e501413276480845d1235326e24e8992992f11dc2e24c8f991e146428d884a991f243c290886e9013202427484eb0fdd107e20f878899171074470c4210edd) (q (ReplayFast.packedGroup 6 0x1b860c5808101e6344202ec0ef00aa067402e46cd810608dc06546c9870a0a54173438782060e1a30fc49f0a1d1716234861e86c7036402641a98662077a088c5090691030e29b84de81830b2c52b40bf994a06a2045c129024e2aa2009c6e10e5e022c392859310ae2a3c6bc867d01161c9442b80c101861c8c3fe86ed197a022c392859300261bf44dd84270e1a103c02b86c9017e02c44b483c70e2a1a94267810d05661b3438381af1319030e060808b10ae1c942c985a30d3631a46bc80130dfa015c02a8a5f0e0e030c52b82a705961c342308cbd1376103c1ea83b712d1030e24f8b83192e1ca2060c08b10ae1c942c985a30d3631a46bc80130dfa030c06080570e220d8c3918111093e1ca42a985390b8a2eec1f98c5886c71c4433e80130dfa022c42b8725092a2f64153836303522844162870697b3022c392849500261bf42c9885700aa0c941d680350e0d0d8e24a8d790cfa004c37e82a7022606a42d6870714960b1438641118e22015452b8a5f054e0b2c383870d02221184525408b80aa004c1b186fd09e23074391870d17b2127452b8a5f01161c44153870712a61184686c69d1af2292a1b1c05906c6136a658c39f064930762788723176b14ac5d6c2cb141928461f581110e5d283e2368c1c8b93148c2e4471381361c4a053c46f014d210e5d68bb48e3b145c50846558a4e283a31cc46d10850f8623483e086eb013c687437386ea16fc1b94623899a18e400a400f825a195417f8ca90c46003c000871c9767162c5d94cad8b161782641c45d0ba1313e0798d16985708d44e245db8bb6169a29fc50f0a7e13825dfc07f010a0de2456c30d159622b45714b498242318a51fcc5f189e0c145704a3184c2161a42fc08100fe02bc05c885e92fb152c58d495d8afe042246ec0e3014122ce25082c309851b2e36584230dfd214e26a858690130eec1ec4753833a0a1236bc8dd08c22352048c1cf01211ac605a86d68cdf062c66a461b987e24ea233c18f02e50c4e2cf866e81231ac4189840f10120ccc024809103960f8c4f3857f1462319a048c313083e14ac40480910d620c4c199849d0396012420784110c3622cc160895d12fa081c43c8377076233640bd84110ea6214c0d781f30172119c51f48b38b3614ac1998049093a0b6c4b08405163610242a5819b091a16ac4cb480991660c4c20f83130d6202445a488090b4a1a743538d9f0bfe2efc2d286a70bfe1a746cf852b093e21e46d289b5034214dc0bb850f0276320a5dfcbbf0342369443c4bbf82ee04ec3a98c8b10a6223436cc1f31309120613385868533120436c8298916f07c409d827686270c4c459c6b1012205e40bd818b177e1ac44f388b705a22194048817b02f222cc0c582d7039632046338d090ca2040c2178a230b3e123420648b393ce22dc16888b2916f21941f383c5190122ce432817b13ce32045698c1d14460d1a432c2c307860f9a381c89308ba222a2e4c5450a1d128e290851b1165101e2cd88648627101c18987030d62024429588b709460de41bd83911855128e45b840706261c0c35880910a56130c4b084a10946074465885c9183a11540408030916f101c18987030d62024429588b705aa072c690897d8a56347c39d8c2a916f0c4c38186b10a5625f44b084bf0b9216ac45b8455032e32b450a8d0c995b1cec50a848e8b931724467497d996a021414d8c80880f0c4c381852b093e101c261495d893e14ac2a2850f0a7e136a203c49f0d6232b44be895d0b52127c048808506860d742188c8102f218040838103117a101c2c3806704c234546194cad83a20b6c14d8ad2985f248c2308910862702443588c2f195a07440e589530d4e17fc1898d1f0a563474690c377076205e40bd818b035d3476295896101221ac46178cad03a2072c4a986a70bfe0c4c68f89e702f205ec0c58d1d196a0ccc51181af0c7e31b268ec18b19aa347423b8d0d09be120c29b863f0acd347e2958d1f17b630aa68fc979094232c268eccd519020f3445b4cb1869a0d2460e8ca692af02144ab4cad893e30bc29584c315a625e41ae8ca38ace321629b8d1897b70ea45ed4bb78b562eda641c1f1130931561c9848e985f1ac40488aa71b2a05ea615cc2b09420b042614c2b810a1f946408c1d829e05e25ffc57f09b9210e0a78842976f0f1c50a473b81921cea5ccc22f046a143a5c7c49f0a561514523c9c30a1d09ce0f982728d631ac423985bd0a56291c32580f30ad9291e35880f1154e06ba45ec04300e51ac6358847308e211b42de80910a56291c1998cb50c9602cc45e4a478a5616f423986b1167e11cc2388a4696d702cc6584b3f8c96287c2b249f983260492478c52b13f12026404841d0d6723c427587f28d632a9c236847108e6291c35885bd012214ac0b98cd5196a0ccc3598562954f031465149a399ea268a358c0f50d611ace50f86b2953b0124261473b816e095a36cc6d90e7608342334a93837e081a53fc80d11c5291e295849f12f22b4a504c19519a9255e14d803090f3221420e888c901b20345a88a7f025a2cfa406c7cf152604cc5c747cf824e04a455346f984720822374c927003503ae1508346812303ac048847107ce0fa436ec3bf085d1726438827f0b91185e21a8a148b932e1448888f5124624ec2908b98886b342c65643638a6e) (ReplayFast.packedGroup 6 0xe0e57a8383098e2bfa1c1caf505220e0417882e91a5e197c1c1439f810a012c1cb8cb10c460c7e1198af0820b041424042fb873e2bdc5ad83a2836708d468b418f81de05c206fc04b0442089c3118aee81b7036c06f899e80972bd44fc804b07e629aa0bec2f1063a2bfc3398af28097012c57c82fb15d2037c1c0860d15d601440be80b3001e2974578819515ce01e40c7831f1a6634bc0d982ec863f063c0258af905f62ba41c080df0c1a2bac1128aef063e0bc427b431f80962be417d8ae90702037c007853d14b9063e306838715d5012e0c78a5d028a2ba418f8afb0ee618244cd8ae515ea04bc0258af0863f3284577818f14ba0c7c29e47738cb21f5457f818f14ba183457582f1063e0c6c57d8af515e6132c3b983ed07e2344457e4ca195fe063c52e814515d21834575817d03d2089406e87d505e22bd42658ca10fd934562658af48fab063c3ea8a5c9a23066c57247d5816605c20c7caff031e035c3ea418f8c1a2bac0f58af5060a2bc40c7804b0e971d2c034418f831e0664574812d15c932861c58a6b94d62bf2645caf70a12082206cc0dd01b2267e574814514b9012e0be8199032a0674572899f00962bf259bc6090cb20bb2535c19d15e127e6572899b83322bc23eac2fb15d11a2e2ae8aee8387325452e402183862bb4013802104562c04345869115fa0fcc57a468b84461a2c577405f860a07ac265805e8df30e5c57e40a981e202a235cc0590b0e19040828c6707a100260a18aee800f001c00487d48d27060423f468b81ea2be43458af501e22ba40768a5d01ea2be406680b70166003c1f983eb091e2bf2345c38115e919fe29e8aee8c47015407680ca8bef19044cd447f84c62b921d2c2f315e6010c1788072870f132c57f405d8716017457e433581b6013217dc18f15e1038607083a483630bfc17d82f314ba2bec0d88af2845314242a941b580f629aa00ac0ef002a06ce1788170802b005406e814515d1005657f822d071a133410280150d16150c27c80ef00aa090c3f6817d15e211fc0d98afd0c460e4c14a89a1036a2bda102c1e915fd0056266838d1a5e35141748011002907e6070822d03ce0bfc4dc41b595de2bb411481b514ba03644dc82f915e607661ae89f8836b2bbc5768229036a13340ec862500822bfc5788659099a0e340fc8afd040a2ba46508afb07da0c04176420581ba060c10241f9872206740fc838715d205fc19a8ae708960d2a1c3c65919421ae41808afa80bb0e141c08af715f2021402e41f9844606d426581e903b2189432c819d00f609441c681f9070e2be457b80dd07262ba435c82f105ee18fc2f8c35d15e511fe11281e9099217c427c81b303b2189432c838f040a11fc1768af4836706cc0da86f915d917c6349838d15e9081626481e9044a0e1c03d800915da19fc0ec82390416189410285f109f2150a1c3c22500a217dc52d81b3036a082c2b78aec866b06840c0817f15ca2b9c19a83868d732cdc4e6464f95fe094612881e90c772bac306c25d15e1094626382fd01c20e04128864f05d113de32782ec84a3038417e838104a2197c1d2425185222bcc0088005044e038431d82510416131c17e8d231a8a183402681d909ee297457584b10086061a31dc2fd01c20e0435c863a91c31334148838d05dd107e20f88e11916108c3ba4c03877e10325dfc42112392cd6098813702722cd20a6c46d02992d6e5ad8b7506b22be25adc35b06a62bda08dc18107e2046a5aac38105f60e9238ac5450e2928e60cb844102ad28965128a3915512d1e3a687e903461e3a539c48d017a032a519ca3314e62a0c0f38b5a94e72d540f48a72940705a450148418a3a2102566c27f05021e5a508c2ff05e62b3221fc97905b10d961b2843f14212c861df8c02961b17fc6d147178a621c5a367c85f0d9e345468846f5810a01fc041808101122c84586832f02821bd20adc15b168d1c3e36784630e1d1c5e23782d1177d1c26384845d0e2d345605c80af035d02b603f80830159244e296891296ab07ac0f68b549a2302ec05c828513b51aa629486a8806f0c1401b46f783e61bda687c0bb01720a124f2c07f0106279256bc4cb15ad343604280830d19330669782e8997b14c42614ca58a3211942f04c978f42118c4464153805a0f343f18153089d284e2778a129913224c22f87a098e31eac22f88c28d1f020c042868e8d871b0c6d247db98e212e23e9c36d0fb5035606a86c906ae1f4a4f1c49513c53166210878481c703a40718328989f16741364c4b865a1daa615cd0b006125be1cd8c2a91bb0ab4230851d09de25ba01fc03f11b925fe022897e980b1ba414d801a9427284c20e8c048b9312942e44c1d8a8a1daa5ecc0830476313a4dcc38d13712f0e11d820896a311bc1f44b4795f62d1c0b08b509777059c0b28bc2970700a416e4a8f893e14945cc806e94230e5c38d49f98722312a4fbc01913ed054e0cb815293ef00b416e49bb833632220d2c0df034925a605a8c94831b19dc0c6817490af040c4fc47ed902a0ba43aec00b002217da30fc5250c3d1d5e1a187e287470dfc1d1472f894e1372394c58508a21154151864c8e4b1d5c3ae472388de0dea38ac4a509b10d161a2844e88130f2c20447118b563302386c58908ca0a044fb47078092255a37ec4131a1a254a376c2250fd9))))) (q (q (q (ReplayFast.packedGroup 6 0x75e2ce84d683670eac31b418f81be063c57c40df95ea2bfc1288aef0a7a037c57d8af515fe094457782fd01b60514574831d15e606241c18d2f15fa197c1cf82fa81bf075c3938af515fe0bf406d838d00a61b3c0a28b550cbe17bc69782e905da0a541f583ed15ee2bf40d9839701be04fa0ebcaf515fe094457780ed05fa036c1c685370d9e012c26d863703ae0774579831d15f62d5432f8d2f05d20bb414a83ed0df22bda0eecaf50a6e136c0eb8aff0d9e012c1288aef01da18dc17e80db028a2ba40c483831a5e2bf432f839705f5075e57f82510cfd070e112838105fa132c070865f1a5e351434a41b7873208d431141b395d2012c0c1817f15fa09ac573418987020bcc336407d87020e94070400395ea2bac11280db06fa193c580839907362bdc57e899b00060e1c3f64003830606245748ae5028a01f452e86c90cae196419885e7000506c60c4847e82fb04b423f40f1824a0fec200858680fb001c025869e80df297402ec0d715d2036c57c804b1aa5007e02580590d9e1aac065401181ea06ca007cae914ba003c008868a801f1b3c025800f046a01ba008c0590c422baa007caef15e22ba452e862104ba2baa003caf500ba2b9c003838b070a2bf43008af6800f0174573867315ca088407c801f004a012c0038afd002201f40788b0105de0e6c065800f15f226a40fa80ef15d22bbc52e812d06dd003e0be800f15d105f657a860d15d606c4012801f01e22c040038afd12de2bbc0be814514ba0e1c376417d81e22c043068aeb000e2bf400f8025001e2ba40a2896f14ba079c577400f80fa03c458082ef000e2bf40db80110c1a2bac57a867315ca013c11080f90032060400787491a6629740978d2f02f903c60038afd00fa06dc008805d15ce2bd43398ae50032007c0788aef03ea2be40e18ae9001e32cc52e41c380fa001c57e801f00ba2b9c0788aef03ea2be4008860d15d6088457a84cd004a27140d883970e76273457b86570bd6085427b854281e32bd43068aeb099a001c57e807d036e00443398ae50442007c012820501e2060457481450f8629740fc8af880fb00443068aeb15ea01f46558b01099a2bc4119823915de2bb4102864f13662be431286590712238457b848b15e501f6658805d15ce001c57e844b15ee10cc008860d15d62bd4266833915e213f411c8aec8023001c57e801101b6036457c81d715dd004657a867315ca0fac3068aeb000e2bf400f8025002206045748145063e2974580807d0f862be40fc8aef1446271203ec0c91475004657a83eb0c1a2bac0038afd0386004458082ef07360e1c110860d15d6009461086328023070c3068aeb000e2bf402e8ae715ea19cc572804f0442007c266807d1a6618cc6978d45040a077c577801103ea0ba457c82ff0286297203ec00715fa0174573801f004a012c03e8af7072e112c12580ca8387001c57e805d15ce012c06481c300fa08f457b41c386ea2bbc05a860d15d619cc572804f044200646998d4503ba2c0411d8aed0386170a0eecaf50442133410281dc86eb18345758af50ce62b940278221046a08bc5808aed099a01ec674856a863f0e6c51d426b872e08f62258488836f007c012804b019a036c065839315f1001e0038aeb15e208f43398ae503122bd41f9805d15ce041c11080f912ee06dc6ab807b00fa2bb457b8a370a1609ac2c341b78056344426281e4800f06dc5778af506ea2c04266831f0ce62b940c483f3044203e468880071aad0dd60db8aef0ce62b940c48af507e6088407c8235133e355c177c02b00f601f46458aec836f19cc572818915ea0fcc027822101f2006406c81b714ba051457482ef16020dd43a4813f025e19640becafb02fa01ca1bac02b00f601f45768af70a122f0a177c0d90ce62b940c48af507e60884173c4cd040a03c20dbc0d90ce62b940c48af507e608840f381b5870e03c640a875d05dd017602e81b5160219cc572818500f22bd411080f9003e00940258235133e06dc065862301e203d452e8ae915f204b41c08374836f06d4580867315ca061403c8af5009e08841be839907360e5409f8af715fa2be432c829507e6266c173405d95de06dc3068aeb15ea19cc572801f004a012c57883f506fa0e0402e80cb135229743108ae887eb2bbc06c81b5160219cc572818500f22bd411080f90096355c1f583f315fa0e6c24741b7996206d63068aeb0ce62b940c28af5044213341c681b707ea2bbc6508a5d036a2bc21fac31f036f2bd41c6860d15d61334339813b15ca061403c804f044203e400f8025009625d408483b71a22360c09f83751aae18cc198865907e60fd410281df15fa2bbc00881b700de0ba43138af900c20bf40f74d1195ea19cc57280f9003e009402580cd01b6032c57c839307222bf43c68af68d5708f457841b5846608e45778aed01b2079c0da41d7803e00943558af0809b04b45744003809a000c0eb41c383ce070a658cb01195709045784ca18c9e005457c4c2194d62bfa5adc50513f129ae02581e903d62bbc3118a5c93f31f941a4846b08a1267e00f80250096033406d80cb072a2be208ec11d19561b224cdc2ff074a2972429c4d310a512461e7849084432bc411087d580960a123b9c18915ca19ce12f8af089ef13f45764481984231021d1c38d099a0ba21b1c1e706c5) (q (ReplayFast.packedGroup 6 0x46e097811a85fb0bf45084153867e054a0c8c191035d11fe015847e8b3716145ff41b98b3606e22e1c219199515ae02081868ab711bc678429999ee0a6229ec59b0e5d016602c86cc8a1b109c4b3450388d2250227bc5231839064e0c98cde81d303a43e9439b873629e2265c51d0c3911fe00c865088cf04ac3e7427584f209d221dc4ef10411006023829b06ce0b721fdc19513410fd62a5867887e716344aa43e188be050421d43b9961a1a9a1d2c1a31b490e862cd83bf08090e7e2c48a4c872b0f840ec894087170b645b44389943a36921c3cd991b490e1616883328707107446e437d8b560f045e4868086f3145c28f883c86eb0a0c04484650c6a084a1b7c4a5095208221b1c49f01220d5e1638a56867301ec6af4335892615c44fd850e866315d4281431f8336123a18ac55b0de1069609a81a48097127c0268655037e011410c804a85ff0bfc3ca82790f250bfe13f827b0f3d0bee1418281106d0bce141827d106106ce1cb81b285d72b241ab8ac685d30ba4175880085df02d464842eb8ff60ba415687f485d319943fd42e7808e1a5a169c37b08d61f941b942bf87220d1a14ac04502f10a464cb8cfa84d709f44ac816a84a30f3c1e68c8084971ba42c3423d8a4e2d0a11ac02f0402081c11d850c845712b40264225808201ca111c2a30699088628e8517121108162918c1d145a17220fcc5a9130107d62a486a083bf149c2a283ad122607762de837a838b068c14585ff08ca16ca0e1c1a3114d06e625384d6836f078412e8c051a1617da0dac49d0c2d06ce14d87e4831f06e40c78421123106c662c891e831f06e449941898f12335c3ba417d9a36143a03bc0770446083452d413f858a2d42070c5370c3d037e2bf80db94c6036615384bc816311e466640ab885e0f8a03ec47107c60c64531406f95220242032c3b9056611841ea4063858a10ba02fc27f176501760a1856c80af0064072404d86861ada025c09d016a03a465c820280731f2c2318922804700c463382bf14c500860588c7701e61c1c1bb401f990e248a008c471012e0b4c1bc400f8a6a341a004c241138d001e2de817a800b065423340038a4e1daa000caf1000202d43ea400195ea001c025800101560012000c00314ba002406c800115d608940f3838700222bfa002c00f0d3e003c02b801f070a0e2c57b800515f9007e004800115d608940018a5d03ce03640da4005803e2be41c9800314ba012c689800505e20be42f883b4800b00240008aeb044a000c52e81e701b226e45808aff0476132c57689b30c4a265432c85dd05d600141b1400f803e2be4004800115d608940018a5d03ce03645728021098a008c5808aff0d9e00441c58afd001e2bc45ef8690804700240008aeb15ca007c57c822501b2012c1c682e707d60fcc62a8afc804300240008aeb044a000c52e81e701b2008458084cd071a1c9c319402195ca007c57c800900022bac112800314ba079c06c824300962bfc1ca84cb060a1c9c317862b15ee2bf4007802115da26cc4ca85dd00d21e044d68af30632018a010cbd90a12008c38085590cc2193200fc00900022bac112800314ba079c06c82ff07020e1c2e740018002032400f400180b2012c0008af91a262bdc57a800115f20164025802115fa0e4c36780ca8043000457c805915fe00240018a5d00961b3c06583951602131c11387730c5d000602c8009000629740258aff0d9e07b418a80cb15ea0944580839b07322bf457b81b108fe0fcc08e86c9000219642f3802080132bbc0048afe80430bfc19a40098c7634540018a5d0012016457581eb00ae2b940018a5d0096008436340098d9e000c52e8007009625dc00481eb15d618dc0de826506fa01742fb8af315ea1d8c0be8d9515d10026004863a802b07140f2400980122c040018a5d045a01bc57a838d00230c142e740098d9e000c52e804b002208d457c80cb01b60df41cc8af515ee1d3c32b8331002a274c0048aea802b012c367801115f2000c52e839915ee2bd43a786590bce195c198837d062a036c0048aeb09aa0054131806515ca00866ca804c802b000c52e800712ee00e4579800b837a17da004c00300be2972001c015098a002c001813f15dd000e005800916021b3c02a804b00062be41ca8cab0195000e0058015098a2bd40048b0115fe1b3c02a804b07020bf4001823f01960e6403e8af70cbe0a54660400b81be2bac23f80df15d62bfc0768aef01de2be457a82fd0702033400a84c500a605145748055000e0604070865f0cba34bc174818905da002c14a8af315e2180c57b80430042255a06fcaf515fe03bc57c80ed15de02dc05a86cf14d6070a00acaf515fe1b3c00a8aeb01be02d405b80ed01de29ac57781c315f1037e57a8aff002a2bac265800916021b3c02a804b0006037c577400395d600245808aff0d9e015402581e9031e032c1ca800315f1063e0048cb0827f2bd40048b0115fe1b3c02a804b01bf00440db8af915ee036c1c082fd052a0ba4697865f074226bc0218c94802b0024580823f139d002657f8009098e2bd2004c0df15f22bd409f8aeb002a002209fc1dd0e4e063c57a838d15fe037c57c8cd915e60bdc14882e90cb203bc02986cf028a2ba402589d515da08ac349813f01b206cc57741dd8a6e1b3c02a800709b601040de8031094e) (ReplayFast.packedGroup 6 0x1b260848ad900611b1e3da846511a915e61f3835b878a0f0c0e68353838e00c2175c2eb0af20d4c1ad8a6887030e040bc46ab87ce1b7408e46a1910e09e445540ef81de19da348c857031903be0ca8c748027004c07741658026059208ac0130229059e009816680ab004c02a400b8026002a027c013009d034e00980d2849b004c12643fb80260fea0dac0130369094600982508c33004c30c4685802633f2148c013052107d600981f48bef004c2fb466f80261c1a004c0130011008e00980228cd3004c4a74665802629ca31bc013151d189e0098956886b004c21a46178026185a2fec0131a110e9e00983a68ad7004c5e5453f80262812298c013127d13e6009869089db004c64f44e580263202065c013019500c6009803089c7004c63341c58502071226acacd0f520a0c41944918a3e2102244c51d0a2e2362224c0130136263451487130dc205e221ec09b0e2605e4196843c882b129429f43f189e2138c3fb43ed94020f9a1e6c8e51a0223ea1a2c01300160d1401843b58b0e0a1e0098286871b149c38843818cde05ea1bfc1e11a050d8607a86368627278409242eb85d62992067c22d019d0c2628e8c8285fb139c60842ed88ea1702170c41514950a86234896a847f17fc172421b909e2d82104c51f0cd102fe28e8495017d06de28b89ec834b08f42c2895a831f09ec13e879c831306240c7894d09e623f20c7c4ed09ce23ea0c4c7f910461394412417f82fe2b7c1848c4c82ff1a1417e8ad482cf0ea41d88a7282c314c4168846f14ed047623883e88237158c2b286d1016a03241da878a822f1f0423c87be822b0204527400180020892075c449072e03aa07fc38d05d903f62c5858d124903be63383e681a70c4c61540cd831e0622057c0af1712034c58140af81ba0344582407786be0d8202ac5ab0b0e002e1e783cd006100061318041192a02d44e780ef015e050c0de80550ea203340008041192a03bc02a8143015e02d44e7800b037a1d441908077020e03f206ac2a1132d002e0208c95016a273c07780af028600040de805500161d44429832118ce035407ec03119ba10aa06ac0010082325407780b5139e002c19080af037a01540a1875110a6319c0278d0b0855013e2c286268017010464a80ef0286159a000c6cf0082325405a89cf04c60004027859d00aa050c3a8800b016e02cc0a38145063a3364178816101fa03fc06a81150922214a08ac1610cf2046c0c3826f04360c4424440ff8d9e010464a80b5139e167402a81bd02861d440a3831d047e05fc08d40d584ba2e9c59c8b8b173e2e945d08b0707da00ec0b380d481fb015402086cf192a02d44e781bd02861d4466c80cd98ce01de4298566809f010464a80b5139e050c66c811d05e20c740a28143028e010464a80b500aa1b3c4e7859d0ea2002c26b8d0b047e161c1e28107036e000408a80f904ba060408b81430082325405a89cf098a097408a814503020b840a3804f019a06f42a28209039e03f43aa872501fe09245938077182503f65f28bc516522d9460a812701f903fe0d280fe85c3306c60c81a516bd06de0b989cf19b206f4020818705c209bc10d825d06a20ddc10489d90b7a13e4332411d89a6159a07fc0ff07e204bc08e8b4c834b04ac07f417f945a082208bc37f07022db45968c4717da059c0d28d9d022d046e2ce867909ae002c0c3858513e60f8c10f853504dd03fe3508d5c8003046c367831d19b20bc40208055028a32540a380b702e6000413180ff04ba2f8c09389dd02c21d0c2b58c3082c3167463181b681ff09745d14001828a051c0b98cd9037a010402a8b45169e00040b080ff04c62cf207fc17f16de2de408a80ff07e204bc08e874316ea27bc1e5895682370c7466c82f104c6135459e8b7916de0fc42fe84c5028a050c5a7811b0c12196436482ed16ea0e3411f8b7c8bfb06f402086aa8ad72e8c1f88c2889ab135466c814504ba2f8a26ac5fd0ad61b3c0208143192a02d44e784d50cf117f6105826319b217f40a18147173617a459245fd8d9e090c2fe84d5837a346c26984d5008201543a88587020e002a2feccd910e508fe0208055037a255c66c8d1b047e1354269892b13260f3c2fe8699058e28b417081868d5725a40f246a187e22cda170c9cf0b3a01040de8055192a051c3a880af043e1904429853518ce0b8234fc529095a07f4287418582621d2c08c41818d3e06140c08bbc8d3f2e1c0bf8b8a8d2b16246c845fd8732346c38d83cf10a504461cc8110841b0f3c08441658106269a067c0cf1371010e02182e081fb00ec069820d01fa05942fe419382e628ac0c9469398ba23d21f7c1a30d850fb61f683ef173d1a2e28f851d109519fe1cc871a8ce707c413b415582b20554083840c8cdb065c0ab46658f6a1ee43e485451225191e3da845f11d505ae323816a802f005c5c1465f8b2613ac2d1465d87320d1a328c12f14d9193e142823316250a2e145863b9b32169231ac1fb0a2118ce09081088c5f18bc27884f5115518be3f387ea8c5715443b5424d83920932313c1090c31189663489c88c432d4c0458b908c3b22e423187aa8c1b10844804603992a0c9a2f8c7830a2e1e1a1c3c38712a517be53e88cc8bcf068c3d045dd93ee0f9a2e7c8cd0f92068c3c343f7877a11e41fb439588de32fa19fc4690729))) (q (ReplayFast.packedGroup 6 0xf042c3415982b2103c64281da82b3010c01083ab075a076c2a2833f0696006c367854d01da0c7c39380430b3a00841d583ad03b6151419f834b00361b3c2a680ed063e161c1e284e3059a04740d58159033e098c64e431f8b3a1614269826d07ca047c166856a83b700841d680430b3a1b3c26d81e301da0c840ed831909ae161425284a700fa2c8c0d5850307ce1164131831f033d0c8636780210b3a010c26d83a109ae161425284ef067e11641f282cd04c6013c18fc13b05330c844d5880b09e224b2036c06d053108e62c885890b8e1afc18f85e104722cbc558881c86432e5449a431f97a613c45ce42ed944a1f8436187e884732cbc56e893884670c940a3837a80fb161403e41d78e06368c61c411589c6264a076c3ab0766032a061c54b0186088c26b40c38a960e72035c23906dd010e010859d008601ac06480b70756152c2bb83970ace120426b84b5094e158c2de80c9016e12d439d83ab039a329c64a832504de365c1bb406b80d610ac07681e1008600842ce86cf01860bec2438b1900a9030e035842b019a03b40f1804308ee00842ce86cf075a0ecc0658487032e0e4c06184d7022a18640e68256822b1d4439784d680d7008407681e10086167436781d700d6135c5db8737091a02cc08a8aa7039a034c64a8c05064904562ce84d703c21b3c495811501a60fe458c406b8042075c07684d30ace010c03581e103c61b3c119819706c22a9a119c4d30ace1b3c3118531064a01240e941d7804203b40f081e30086167436783ad076606440658123090a065c0ce82050696006c0eb80d309ae15642aa82ed008a05ca0ebc021075a16741028043076606440f186cf09a6318c207804f039a104c5c281cd109a05d408d89ea81db010c07686e70b3a0c7c13640ed80421b3c26d8c9d0a9a1d3c06583b300d61d4c627406b8d9e04841ff8b190c31010e010859d00d610ac02183ab0a961d2c17d84d6808701ac215802103ae010c0008328808701ac11980210856075c64e854d0b0a129c19483211632051c0218c950a5a03b42b685bd06ee2d6c42b8759189d08ce2ce81d700d61b3c26c8567024a313c119875913460d860e6804e824b0494553811f039a1862092c1250a6235b217dc4d306522c64659856683af1674102802100d610ac1d683b306c20bec36781e30196075c1c985550ab207842ce825d04c60f442d580550b0e0074591840b033e114c23681aa881716ac22285c087a30d2c00d858707a20074205441384ae1d42205c29d0c050d8664e82fb8d9e01ac01083ad0766129c591858508560d840f184d304ba098c06583930c32073412b8751089e0bea1c9c01904de180a17dc6cf04ae1d441c9819f03560bec0bc4393872635b40ac43938316052c0bd80450c310d8603580cd05ff321426d42fb808a013a08dc2fb05fd01ae2ce806b12fa046c3a540f5828e0c92035c06b03c600840ed84d303c203d42078c8485d313c4464428584fe20a20edc59d1636046e13181da822b24ac42940f58d9e2a6c20585830246034c07a80ca80d7008454086cf09b632742a685850c32230406583b300d6012419240f587662c62010c021022a10bc62e811b08ee030c2ce86cf09b6078c07a80b7018e0e4c2b384d7096a13bc2de84ec8237045462e842f0042046c29b84df12e2107208dc11518ba10bc010859d09b603d451184d70de213bc3c08469083a2fd207ac59d06c213bc26b40218042045429b811b1a31008608a802108ee046c53a40218c5e0454214811b12a61a9c2ff80210b7e16f43a8856309b6090c07a87931b4605c4239825d0825008608a84490852046c2ce84db03c61e4c01080b7018e28845118171050a0ba41d48567131a1cea224c429023616ac20e8a508043045408d84db0f2607840f184290b3a135c2c284a5094e089412e87950b760ba40108449039a1a5a010cd6d0042061a174c59105b222b461386d709120ba443484f10d411e5608d85c1161e29d4227841c8ee7123c0cb845489131dcc24488f88d931614243848f0336065c36487288de311c4277c58507c50d8636785bf0b7a11bc3a8856316d60d8220ec6f109ea13bc40c42e786e20b9c1bb4413957e0b6461382e9061e13c4443411b883a046c27888e90826237a08dc7f108261fba08ac1150a6e046c68c4115822a11dc08d8a748f170a0417f4115822a0efc2ce84db04c6103208ac11b022a11dc06184db0b3a2a94218826313dd04563c5859b11e500862398097156a0a5401081148f2710c40d5878104ba2f923c5c43104c6102a3c0cb4709e213d4477475588b6224a0edc5850819046e207875502360efc1d0876312e20e6a08dc755081e06e408d83bf03b60f9208dc3bf039a0f8c60385bf0b7a046a3b9c4890a32235a3b1c4d30ebb27bc0918bb713391d5620e88ef09e21fca20ec4f509de107440347518b7e16f42b2474f890a0e6a3a5c54b09b50dd629083748e9309246d1472f894a1ca2393c1e1193908360a7820c8e4b16ac1e08c4114c60b3416282bb0062264c252847e8e2711c44af47118c320152148c00b05211a1623187c487930f24342470788e61122380c1cd00611be623b8ccc8de323ac23c88e68aa3026c2398176887b11cc21e454f8a9e154406546ed974a2afc0968be48dc313ac47b46dd877e1a12366c4e307c5) (q (ReplayFast.packedGroup 6 0x27e04f827f04f220b2092c20502490c4e06082cb060f16145314301951a24da15fc53f14ad075e0eb82bf0f590276022809c85ff2efc3c142fb84f621f2021c04310090bb61bc8b7b11a10b5e3a384210f750b46448841b0ec10af6342891c83330af440240a381460662167c47110ca0f8c1e284e485830c0455e4239843a08e201bc037086e2b141838ad0857f0a0c41c42bd88c61e3a126c00b02a21f8a102c27904fe20aa002c49d0d9e130c26e81e10009057e25f815e8363215422d88608327024c1bb4173808a05ea035c4a31096146441e405d921a118448f40218a660932002c49d05ae0452000c02100d6000406082cb0b0a0f9c0e784590d6a0f942078a6305a20bb2000c001004201ac168852b0d9e06c400285a9093e1ad430b81cb057a14fc2158205057e0c7c1908173141e041c518819300b90afe0e7897f141e0afc5694205804201ac00286cf0b52127c0e586b50a7e04141028021000a01ac000849f0d9e16a430b842b03620ca40a18ca284e30b044654205804201ac00081ab000a1b3c2d4849f0c2e10ac2c886b5054e06c4168820506362034661869d1af21d34275877714961df20bec9d502f90016000802100d606c4168852b03a2073c0e582fb059e10ac17f800510ae099c0c6811f0b720c4c25f8327028e05140b940058a560bec016847f04e20c7c190805d000e00143274321828e0ca218fc14506510176003805d063d09c629582fb005a11fc1d583b312fe32541938501097e0c840b98271063d0c860d780c503162a9c2a9875118a10c7e243880d11c630ca101c203045e2912167c0210a5601ac0e881cb05f600b400082d10b3e0f2c090810905fe11fc0a582cf0756123454042ff8042000403581cf03620b4410282ed82360bb217dc6cf0a7e19a426142f58a8e1c6a102c20500861184275890c85db323c4f542cf859e03240f28c56859f1b3c17685670a620b3a176cd1b1ad209b2118c1e51a3608c20d8c1b109d633cc10242cf93460bd41364271820e28c212ac2550acd081648f84eb10090006010806b05a21b3c2958a0d176a167424e83f5054e0b3c15e800109ca072c02a8b85040a10ac066850119360edc33c853704e10816102867915021cdc60242e98b3a15340f184d880030004517427192a6137c34e827112350b461ab84a1058e1ad41d6852b039e0b440a38a5e85a30dcc169873b17b5027604e8d3d18d90b063e381a30f090a663cb85210f65057e1ee858680d701ac0af86b2847303a42b341b98d9e19a42fb8a56833b0ec41d480ca82bf13d4274881a80d70084367859d06661274024806b085e31740af84dd03c20004280811482bf01ac010852b0666057c62e842f0092258403985011935057e03580210666012424e859d01221b3c16882c10852104426e81e1000201540188501090e326c35c8107035629fc5fa8b7f179a2d1c0af84f50f6901ae0108333009212742ce852b00d608e40dc83bf132616d46028cf50c96339c0ce88c08373167416d8961086214f40dc8763080908e619982d10862107c10282250a01081636781b483af09fc140879a8333280401f832a82b300041934125907209ec43f409f907609ec44040218042336c04f88188187303c49a409f89d6250a03ec43b07e210ec37087f480d7152c26b404388c21ffa020c0b3197500860208043004201ac2ce807d0d9e161403a8319059a25c430c8b49090d01f60cf8487077e109c3ae8b1a80d7010402180210b3a01ac0cf8487077e109c119406b8082010c010858500ea0b14035407587ca0f9c2138469090d01ae02180210b0a160402086cf059a15ac0358487084e2d22035c6cf008600841538041094a129c254849308d225c4392895f0d92103c2c8854b03ad010601080c3024a0ecc1d680430b3a01d4102806b00fa0efc04f81cd134605641f4811d0ea206ac29b825d008208e20acc02101860eb42ce8043024a0ecc035807d0b0a160c1ed84d70ab2229204fc0430042049406183ad0d9e0ecc035807d07860f142c28727006101f61f2840f04ba0bfa035c59d0d9e0c641668299059a0c6403e861900d60564277809f13e635b2061c0c30332049214cc31f046508e62c882ed04722d1c3c582e88467161c2dc83e28333097464e40c38042010c09280750b3a16142528233058a030c0cc423387ca0f9c20785bf0b7a32142b14199824a010c01082cd0d9e33d40ac85670a9a1aec3ac804e82b3339c2ec8199009d01d62ce83c10b8a140c234819f07ce065425282c500ea275a092c04302b2008409281db8a5a11bc1628232824b16740218125033e00840ed8159040a030c1a5801b0b0e0f7464e800106490496021802103b6109c2c8840f02b21b3c2c28493094a04942e284690e4a215c1f38c4f054e0b1426981d78ace090c661869d0cfa075c66186a70bfe1a7433e8299097621a444d827911910a662f78b2f1b46227a0ebc5ad09762f4a092c6cf008600840ed84270b22103c0ac812509a6159c121826302860bec661804f064a1a9c09d82c50bfe075c14c41258d9e16743a5826d024a328a17dc2cd00820c920edc59d040a1674021815900420e840ed819f0d9e04fc061834b0036161c17d831f8e4e138a17dc2cd00820caa0edc0430042167436782fb09de1d2c13685bf0b7a04942b6419f8b56) (ReplayFast.packedGroup 6 0xc1417b830f15450cd62ba86b906691b0616380908ca3127c1ab45798b1a2dca233c80d166a15e42338135150915e659a865114e10f8e1f186ec84230924108430597d20c14550418b82f6062c0bc421b88e215e2095ca330d7e086c0958137151207a4543421b84362abc0f48ab88d7f0d8409581371529132e00c84ca8c7f288c31f46af816a1aba35dc7b5034622a232dc0011369115e22b87388c6b0a3c673821e8a0f1edc424837584920dd2261c1ab168e1afc40f430785960c1c26142178062034c50c860c8317062c6ca4207842e141c1038c0082fb06f40be44638b3a1052222c80508b6204207bc09301ed0e2e42a84630f3108f620f8431055a0e2a0cdc857033608f205fc58b08c202fa1c6c68705ba0f920a9c153071910a62148854819f2a7c58b8bd117c2033c5f3423d88d218d20b2c95b047a01343ab8041032e059221ec445087918d61e080e6887b10f4483463398a622e2315c5a90d750a462d582908c1b0f2c31945db810601fc10f4095812a196a2a7c461117113be239809714cd1086239809714c10d165378b50868311b431c8344854b0d0415c84ab05490ebe1d78bb0878f0b1408e43a78c1a1dc2126c4211119067628f84ee8327217427e85da82a70d0c23580bd0a4e0f1c31889df12b6065c0a98377012619940fa863482a7149c2ac86350339000e252852708d61b041a181530c56000c02681fd006209342a783a703251b0604c82c90ca919ee1e0823d12b614dc3b346259312189433d45538a2a16bc34d86a718d217fc2e3855305111afe0008bf687b30acc1ec46bb894a264a35cc1f118c91ade485852110d51076234841c849b0064126416b84fa05aa126c0b904991a864f48724868b1a841a245718ae21a52359c2b309791a86040808508a51a4e2d583c113251a162cf812108110bd624f85250a260bd430f46798192334232dc47100320e020cdc19b0b89193e44984cf111910562918414876b16a41da464b83d62fea195c15f06f903960728381008a0caa31bc641052918be437851710d5189e2de87288b8317044384623875a0c8a310c1470286087a301c8531a350b963c8880301121f7a108c27f04223384172429583821b6a072c29501c917be236814f00ad17760e381cd00a90b364f88579059a0aec1a94329808a0ca20afc2cf02be31aa210c4210ec117662ec8746817f0acc05f45d988361efa2e6c1cb057d17063ad841b10b50afe33482be896b35b425a445f9262106c3c343cd92460acc48840478702011c62842818502233a135c45f04d509061208576855b0ab41e645b38b16196a2cdc3bf12be1772093c12717ed0a0614082790f4d1666287851109560d1a143c1f50a1d08d61438235006115de3ac875308a114264f485088ae315c42774047808e0caa2b5c4611119156e0d187988aab162421083bb18f1154e1218c428a8f14742d9453d8a8a129458d453389e21f2a28cc08912f5142e2c589e28a130a1c0cf45038eda13c43d845018a5a0eb41628722865f23fc46d832f11d913f623b8537034911fe230897286df28dc1b743e387c604e40978a8a87c72a7c0988b8a825b166c1f1408b825a022c541415182a20422195c381014202cc66a405d80ba14e41954235846a11fa103c509040d124624888d70a42211a156c4fd124a0ab4158891489fb0abc158890288af1bdc377435f88a2115c2df835f16ee27e2278c1a3119d13be2c58b1489db1b14231845b0e89137e68680d288ff0d0435b40e781ce11420acc64102b21372179c41b1209063e0c782f30f4d119627288b30b7e21921b0cb8106c22b8a227c3bf14c50c5e62d8465182d0c0e18b830318590c36024847e82670d9c10f850b159d04b63108133025a2d02185c8ad061a0c2c22744078b7a2cfa175c2eb11b50f2620383c90061134e2d484a51641132e01682de899311c423982d88117022c54a4395872a0b7220ac5450829131e141839e88331a4c62e84188903120455684c7156512d632984a08947056c51f874308f21d12250c50f0a220214143448597ee2b8c0968bb8843712140f3821a890b2d640948b968903132456b435f86be2c8a23fccef05bd0c9e13e832688cb13f46304455842a17320bfc66f0536072c16f4037806e05fa227c30d12a110663c484191265112603f808506e5111622e84650f8110761e0841d0536115221ec45f08ba1ee221dc78f08be2042031c97100c60a8221bc92108c61f22195c92108c2243a17dc32b099d0a1617d8279050910d64f487088853118442542fb85f620da20ec3c10d821712209c7bf08be24a2205c51d121d101624e8b2083870a040e143ff9452189c00743f997022b8c0998bf687c31f1458888c88313160c1f0407d80fa06221fbc59907ed0b3e4f882ce86ff12a41bf43f5832a055a0a9c46b02a50646079819087e300b423f40fd8b1203f21f4c3c30ab50f862c2843487b708b44dc43d188c2132a1dec68f0c6d0e862e785170f8a2c442f7439d873a0a0413c873c873b1cfc13e875e87270e4c41e827b11050e4e13f8279105d0de61bc888304fa1eba1bcc28104f21e921b7cbc309b50d860948bb88697302425e41b3803606cc206433f80020e7a195c2a708790ca610e898e864f0ef423c83e0864b109c1d04321923e118c3e3431f884e2592102cb2f1289)))) (q (q (ReplayFast.packedGroup 6 0x7e405a806f0a22156427740eb80ba227c4a580eb119903b602e80ed114207cc02640ed80ba16442d28c730d4e08fc464404d80ba16b410888ce809700e4021805d086605742d8881f0fc21fa42d2828b0222196c34e86a708ee0e3c0c185371b3e17fc37186df034a368c40e824503e61b643078c650202052200fc445009a007c2d286a70bfe18cc02e874900950136000801e808703b40218c2f00ba092400085a50d4e17fc6d1804c80df08d40df822a80bb01bc0a88113170a30bc01c845902fa0fc405e89b50a6e01740e6837f052105f60a88b85185e00e44c589b508ee14dc34f81cd0681044e03781130e6606044a5801f02fa00e404d8151141e07340e38059052225220c0c01f02fa00e404d81510caa0a9c0c086830bfe00e445088cf1b4a06844c64181803e0d0c2d68c1109ee2522089c06f02fa00e404d81510b5a060431985a50d3a19f463788cd0686195427b82a70226232a0c0c06f02fa00e404d85ad0302012c3798a0f039a071c5b382911139060603785b1007205440b8c5a505161a7435381a11b3e17fc2a88171051105f601c81cf02a216c4464894711360bfc2d2828b0d3a06841e98d9f0aa205c6121813b0ce6281a0a8c001039e251c01c8001185e026c00f86cf141e207c2738949023f16740e681c70e2104660058ceb006101be4388039036210a408c84770cb6000429b85a5034a1a74437867d0a7221b40378c6f10d5046643881118002262a07fc14f079e1d5a076c54f116101362b5888a80971d544464039807200042d286a70bfe012c1c58c970c3a1d240cc404b90862cec01c80010b4a012c34d8c69199a13f432d404b80960af421b8497007216b4022404b908616ac59d803900021c3c2d2869b18d2012c21b80ed06420ccc24e81c905aa002c4c9404b8096127c02681fd12c60b5400540ed807214e432d40eb8c761d22036c01b04ba01b2073c46f0025038e1b182f50d69033e1838090818b02d42e440b38b0a0422057c3dd05bd02ae3348cbc81470c44657406987ae068c1c440598a72145c312404580022922020c299073d00862958045153200841a683470d6a032405b839905ea159c10a8256804314ac54c80450042159c1cc8a1b069215140be80590a56011401085671436295c0248a9905c616f40428bb700820b6c21582511a0a02cc0734041808a00842b383991436295c02c8069176e1714165819b008228ec217817114b101a602280210ace286c5db806880b30114010856714362edc02c80698832030406640598a562a6402280210ace044402c8399069216ac50d8a57089a161c5db858f0c02021403482cb015501a6295821f14ae01242b38537039613941a08103035610ac59d811b098601a40518001112e30945998b811772083c2f440a38f12140c45083ef0f9501a65ee8bf703d22f5202cc0450042159c2958a9907320d2450d8a57089a2edc30080c500b2030421580e280b314ac022856714360b8c2de89790122073c1f640218a562a644e185ab0042111c18a861f0692073c39d4021804214ac54c8585093e1934313835e804300842958a99073216ac18a844300b2092c133895c80b3021427240218a562a6452b89c3008a02142b180590c3e16f406480b7072e10742288979079e008412b40598692127c52340458a5601a435a83910e36011404280af019e072c33786b500920d042bf849f176e0ecc0608319063614ac06b80ed050e2e6402c80cd1836130c61a81e90145035e08f8150819f1ad4042829b093e0e44128824a818b01244e88b3103920d02055c469078202aa057c52b00d2127c35a83910e3610fc1e08bb708d202aa051c1ed155d01a659181d91889011635a83910536127c0628c5501d601141fe824a808b0e4435a871b0a56127c0228971087d011606283bd07221ad438d844b093e16a407580850a560bc418d8319076603b462a81f5050e08dc0ff8a0b0cde011405181ad00d2100c2c3406981f20fac0c083e303ba01a461b8c1f15862ea44e5818480d3077406780af0232182465486590bc601a455e8ac1090203fa034c0d700d102be5458b9f172602bc1ed40c58d6a0d942d480c50ab225b20eec80f03ba07b40f58bf883bb2adc0f48aaa818b031424f852b0a1e073c4e040718b760772008c0010b3a0042023c47112e2331c08e83c5008d00460088471096201c40f0cd6d06fa0392038c9f1038e086c0e684e3054e331c2078a27052e161c2498070802300442d583c103c2264a008c01103c3161424986f1081e175c15380718fb6169a008c01103c2264c1d68ad9076201c414b41e180222b6429681e10022161a0f0c5b5052e32cc2b641318a961382008c52d08e2004461d807f09c6078426e41158d32138203fc07f010a0dda008c3c30a5a04541d487e500221c9c4f884e2822b18ac2ce84a51a1a15141e08415094a16a434f8095022902d60df822f008a14b41d684ef0ca60d5c24f8202808b081c3298045037e080418280b5018a1522097c12f02622aa2103c207045e020c0df8a930d6a14fc56985ef0915081e0df89c3040e159a2a4c1af000d08be1178a92861f1a2c35b422f845e11cc04886531ada170c0248655070108be0df830f040627042a4822f0acd0c3e18285bd0122194c31f8172860b06fc10089c315261524291856485ef) (q (ReplayFast.packedGroup 6 0x214c1318b4b195e2aec2b1402b877e0f9c051859f077e07040e78bc70056214c50b899705ba0efc5e381e304c62d2c021816704aa1992015c59f077e07040e78bc7132e02dc0638ca7035e2a042cd898d0055028e03983bf0b72028c09883e681470efc2dc80a304ba30141f340a3877e16e403981cf019600bc2d585810b6e167c27086051786087c1f384010736028a065c3bf01ee032c098c5ab0b02167c098825d04c606ca07bc5b91361032e2d5859f0dd2249c39a80a39806097c00d40938a1e19742894023877e0f9c04d885f131a008c3b28d531b2a04cc1bb40738a5216a42cf83bf039a285426984ad095601cc04981210c1a010c30080a304da1f741478510814716a44ea86030a2101ce54085a9077e285424f84ad039a167c1da89f10b520efc50a81cd0a52167c0518a971502109c1da8073010602b4250855d062a0f7c01b86fe814716a41df8a15095607342cf80930c1a055422081530b35024e1da8509122d00ae30681970906055c30640198c1a0f2c090859f081a065c0ec8685084e09bc00c863102ad006600c802b03b218342cf83cb14321a02015c02d02420094306859f079610340cb809301961a140d581d9084e09bc18c81e9143200ac29a866d1472112c1bb821d01ee08e42a6829481271a140ec842704de0c642cf81210c1a0f2c20681ef0a6a024c30080a283df07643068a190796167c00c868081ef149c0cb8a1901ee032c0f781fb04da087c30183670a2107be1fd84f90cda112c28841e9863a10220ecc02d0032009401584bf042d04e62998788825f12140978138833b1254273819c83930bfc3898cfe82732a5409c8b90827f0814597840a81b304fc2078001019a036422f8cff059e073c2ec85c10a36131a06cc45f0a2e033420780010392169434e867d01b1072628b813f00020e7c2ec827d05a104fe0e4813f081e25c400f41c9803e103c4b88c5d003e103c0e4841b125211741e382f28393007c3bf845d078e1dc209fc40f0826105c323843d027e007a037c22d00dd06d613c864883631d6c2ad8836835b27c410d41a984fe147c30a8a03195906966878c348337147433e86b28203146c0804039868600e44ad40d981b20472077c2f701dd035e1e780d6815f0a74057419988c20f620c2c47105990606254872682ff116c404417d886a007a0acc4a702b105a62d484de826714d409940058b3a00120aac66d02a905462d5832a81cf07442e640ab809205fa032c27f14ea07cc36c847704e604ec198845280c300042d2405f870e00ca01ac52b019d00ce43e87e10066228400085a50d3a1a9c30a85ff006a226c0e78829050a09246d4805f073e084c00f816906261e8202fc0330a36148444f8651111500d63f088a10002169434e867d18de227c29187610d4e17fc3388d790b2200cc379805f0f42179c6d48829039a071c030889d092a12e401a82a711160eb465b889314f6039c02640618de6167429e84a50bba224c644806080bf0004637889f0b521f84032805f0156124c24a85870b3a2272055c033097200d41538b8d1115019641480c50ffa227202fc5850afe1bcc2ee81cd038e224c27180d3009a007c126889100ca02ac44540338fc222840198879110a054444e84e90b26168435385ff00be073c43e882901221d842f38da882a300cc4508879003e013402f86f306660a9c4a986fd0d3a22446bc864f0b5606d2019c8a1110a1f8427a817d006622742c985a10d4618a402f81cf10fa20a4124815103dd00ce45088850fc213d40be805f0de6169c3518629039e07440e5887d1052138c1248c9b006607ba0bec8a1110a108c3b04061912213dc1968b0a80bf22143f0876110fa226c27988a10846169c34e805f00c20a9c15783451115018643e88a1110a1f8427987610846169c34e867d0b2201844df8a55113e20a42d4817d1116073403981810cf6285c4498487112210bc23c8ae08303124c25c417d8a3a2c7c386889d00221e8202fc761084635e42c8889b009a007c158838314260b8402f864f1116227c448815310510546030876081df2fc45f582f91551029e0538788811b125c2d94063858a11bc21381871ada018c2eb8691011a282407740a78002103c213877b16e205440be80a706861dfc34d8c69016105f620784270ef62dc434e867d02a2044c3c187710a3a1da43868747002226243c2415182a21e0c5da878500021e1c29c89b482a3109c3bd8595081e00042d0869d0cfa31bc3c3411385961ad2080c1f3042103fe28d839e8113236c42487b7115e022412489830a0d03b618182c1158103ae5c788f08167000414b40ab87760bea037c3a3099a06a432b405d872a2eaa026c923009722e4026885500ba0004446804b0516007c1cf804d10aa1474480817100de1eea02ec1cf1239016e000805a809b22e402e804d1242147c48e849f0a4224041ab8923000209fc04885a50f761a9c2ff89bd051a01be0d1877480bb248c000827f00b7007c1cf404d84fe007c28d833f1245012e13c888c808702e40cb80b3006100e63b98486803f007c01c804300ba082c02580011142116402d881f128e013427381f31292118c4a5404b808600e422c804b00b702f429680910d820eb421080ab029e016c31c404b8096116405e80ed01d600e402180ff06860174105852d08b2) (ReplayFast.packedGroup 6 0x11b4014821d03150146048807d0b3a00b438a8001000a1fcc015876f00ba01440f58067065e2d5c09b801b1815019e2ce8091005a00ac033405d8e2a1a6426d4051812201f402885850b3a00b4015805d00cf14b463f84730ac2006c09682e680bb024403e859d005a1c54000800500560cbc112801b198e107c56d4051812201f42ce802d0e2a0004002802b044a0ba426c81151b2e0c542ab855d13fa1324175402b8af6160426e802a805b08940288005012223bc112801700fa00b4367801b037a07342fe8225002e01f40f1859d0002006c002876f136e107c383823d04c60ab45658129175d014612e813c8093000447a402d800a1fcc231802d005100de477802d809e2112014c8af11fe21240808888802f00143b782970fe6006c00b84191992107a00dc42f0862167c1df8023089e057c672401795c6217c1b083f904c61ac451180a90195001600280170b0616e400d83e70861006e002801a802f001400b801b844a0c2a00bc005085e10c40118a17085e10c41128a6f006e0efc1f385bf089e06ac35786d101de006c202849f080d0016002802d0b3a005c1318a2e802f00b42ce800504c632742c080290092005c4db4049805a00141318c9d0b0216142ce8ce4805300b4002826309b6327414f8581117a019c2ac8028805b001401681cb097e024445e826704be012409c8001052e04142fb80b90d9603c461a404984ce072c25f8049012206ac45e8355020a06e2016c8bd000a01f414b82670c822eac0028267117a01f414b802d00460efc672402d90ae00b4238818c805b215c03e88bd085e019c4b8805101d210644dd83f9094500a6024805c803704e4004c1b1009e0f82002c0050afe167c2ce8261001210bc03e88bd0146019c0c880f3083206ac0d78361147e05344714009800a09842cf88bd012210bc0d58467014600043c44005800a002425f84c1039e00a400d85870b6a334c4d185648037002425f8049039600a46878055117a001400d84c1054e160c0c489610bee10b4208810700ce0da41b681790356056c40687430f1213b437e8740805322f400280090036072c25f804904da273c05d80c9180a161c2fb86170d7a041c216841100ce30d41b4836d000205e43c482ef08cd006e26081cb097e0124161801b04da273c05d80c909c6092a00dc1cb1a1e119427181090b0e033c50c4009800a012445e802b0c8226dc16e800906ba019c1ee8681002f008c2174009800a00ac4db80490c820b7403e88bd0012061c3298681015e0efc033836d06d61ab42ac846f0abe10646128361182e0c5c5718c0d0c5a2cca004c02b136e012432082dd08de005c01181c7085e1b32002c049117a1314002800909960b7c16c830d0d2e02ac01485350b6a13ec1a78337003601b427f8cf501f608741b6856909f21e3429d4009800a012400b802d0046071c0768009053610bc1c6402d809206040e94009800a005c02488bd038e00b44fb85f70c3216e400d806d04ba1f5c67a8679166213840048174805b03b4011842f0d0d005e0248027010a343c00b81d3003611bc29a80b6800b12fc2608c9d09ae0974016819f070a19fc00d8004805b1b3c25f8c9d04ba135c0e5802d0bee02ac00d402d897e327412e802d0242006c1cc86e8824332d425f84c1117a185c2168a3d00cd0476011843081f30f2424e81d281ef1dfc0d188c281db073427140cb8196079c0f68c0c8197192c612405181e6326201dc1cf062600ec4f487170dde1b4c347871f0e16115c37a403b85960c4c0e784b105e214341508487187a186c0e581d109c6004c2eb85bf0b7a02945d689490b2e030415f8113044603e411888770076290429b818f0c0d00ee03c8991134a27fc51a8a4305ca00ec02881d505260d6415b40a3825e30d4076876e80f31cc403c80978d3a018203cc0331b3e01e437d4095854e06b203dc58b0a8d01e603c807b1309010e1e283c10786010c04a803080e711b40b9834080c709e4019404f80e6147c105804f0002018434e867d014611c425880df02a235b41c084bd012e0a9c08e80630d55028e030869d0cfa0004039804f08e2147c10584b101be0782027c0610d3a19f428f85910002082c08d869500e6013c63880a314a9013e027878f00c21a9c2ff869d0cfa0004039874914aa3224051c2a7054101ce039827b006501ce000801f0a3e0e7a027c15d0506147c000857116ce169400f851f0d3a1a9c33e85ff096e124c027807318e21a4c4654073835236a2027c01f08761a4c40d4043805e14a42568042808b020c049404383fa024a011c3bf0b3e008c21380430b0208ca021c073039e008c18f859f077e0704213863713de04842fb89e900920aec653832502461232011c023039e01cc2cf83bf008600ac31b4043835a0efc2cf8073039e008c01586370356285c14a81c1095e124c11283e912ca0a84207807d008a03bc5f988ef091227d4197402b80fa089414b4023839a028c50b859f077e070402180cb00560484136846f004600941f3804f032a35a429a82390c69008e090853508de083401140cb8146010c29a846f0dba02de03f855f0bb5010e1df80a3132e073c16e804307cd011609c83e107420112021c0a308d211c401580430d9e1b72021c59f024218341fa826c80570efc0518a17005611bc23485bd0b7e))) (q (q (ReplayFast.packedGroup 6 0x1e46378003121e00240e681c7009a002c2c8800100c21a7433e80790d3631a46bc8d850006162400f83a70ba222c438287710ffe005400686a5099e00f408582ab0966155401980610d4e17fc34d8c691b46196c6668259049e091c1c7847d0055005637c834080170004030869d0cfa01e400180631161000e030869d0cfa00040048535000a014c001802700160ae46378031075a006431081ab0b9e0d5400a801d005e0a8c03480d3085500c615c8b8c80170004030869d0cfa31bc004800500a6000c01380390016000c004800500c2009c01c81c70082026401881470d4e17fc1d6804906f2173c02781630b7a1984121828d1199013e02986d50c462a042154049800a000c01380090002018434e80390082014c0e3809900620eb400f80870c2614d423583cf06e20de42e7833b01ae01244fc813b02da0a2c3d740498c0218342474041800600240028053004e00e4258800b003e01042de846b06f20cfc29a81ab075a0dcc16980c7165619e40ab8066808314d41d6837a801700240e6800500c21a9c2ff869d1af219f400082a7001612e425e80d90ae616b41ea87bd0ef2223c1d288ba8073026c239817b03161ac46468a06804f018434e867d000231bc39540198a6a115410c8ce300e20dcc2dc80491656035413440038032000c002800900a610ac01385c90432077a013c027075a16a429a8039043201c41b98041009100e63108322804f050c3114019800a0eb400184490012167c152853d00320cf40e3802504a614c40f2812304da06543068700804b071c1d681cd02d214142b34019801200141d68003145214d400ac37106e634f42de8660800700141d6800900a60a9c164800302a600340088027004a02e468789e507fe266401c89db05ad004615c82c9075a002c0078473013616a40a98353031604cc685400b80320d4a001c00505720b240048053019a00542358343002202f408c8003001500e6030869d1af2133c0264015854e018434e8d79001a133c00280530099002e23585a900161d5c4ad816500721c64662857d01920054136401183fa08aa004c009009e004403e8097010212c42c4801f0c5e1782008c09f002201f400080970cfa12c4426804f0146022415382a100190226258807d109a01846c280810b120222051c71d10e901f605284b10002025c33e807d015202d42be80a301bd01f6027800100f902a623881e0814b12c42918005075a108432d85370969028e2588515109a143c29b865a8013000404084b1009e20dc004828a813f014c00240899906212a040c5af01022d9c04f408180c21a74000867d023631bc062839280fb01340cd884a80f31474359405f80be2322023ccc706b6011a03bc2a9005501a6191800480b700cc029805b0f1201343e5893300d2233a02dc4b100a6000402d839d019a007c5fe8a750be2064c471405b80a6018435385ff0d3631a434e8d7900020334026805b07ae02c400681b703261f2202dc7bf074a22fa029c3ad03b500d6235800c80531a3c24f8525153a002c2de8576803705dc45b821e802f162c104400d801a005c03b893a802f003400b893b0102006c03e802901220c4c00f4029802e082c49d805300c1006e00680170a3624ec040887b112a09fc01a805a802f218400681cf00f224ea006c93b00c21a9c2ff869b18d21a8c2fa869d1b3e00042c8808102ba00a404488350dd6209c13c828b1b46196c6668183044e03741c7801700360ce467c800d0376052413a4089927601840148081011201440278052811300a449d80610d4e17fc463889910ce1d2440b40538d4e17fc0444029839e24d4040802900a6026c280800480a700a449d80810022241c49b851d16cd00a601988c3039e0014297893b00c21a9c2ff869b18d21a8c2fa869d1b3e00042c885890102057413c828b1b46196c666817101ba060c1218537044e0e3c2b3801f0756178400b81f10b32088449e401784f2319413b857504b609640a486110c1e17ac00b80290a86014c268409d84f205c2040c0811275022e29583ad06ae2a44163849f013a01c4667408990262254431874911890216059896c8103230c03086a70bfe1f0407b8da5006501f6000827b01fd01e649a80778b2200042d181b70d3901b61d680f519c5019e1218067006601b44ec87ae80db27643e883b900c1019e28b806713b21e8a033c5170486019c4ec87ac80cf368c32289d91b0a01843e6405d8002044408b88e305e6070c458405580760012028c0b501c5012603b8568808308ec5958228806f127401b80c1000900de24e859d000200140e581d1085603345c081a514a601540ac84870062317c08288e30d7e2ee40a28126805b01e442c402b80f233b2014c079034d006e03c88d2802f01e42a04005800a006c00b82250ede06ac35d802900922aa45fb813716a500a608e842e8037005c00280290056000400d80368057001447a4029802e00143b787f3014a00ac45787b70112068c5ae80288057001400b8001014a1354112876f03561aec3638aa9163a01040458b53026e2eec5fb8bfd0102040c2188465092100a645787b711b6212428c8374803706ac112876f02c210c420f83f8802f089400b8029012200b401580050fe608943b7801b0256097c0ee4029812201f42ce802d0e2a000400287f300a2) (ReplayFast.packedGroup 6 0x9e45c6802680bf00e400f8019007d0096030802500c6000c230858d00320acc01582790af217942f985fb00ca011c252805f0a7a16742c380cd0bbd019617e801280c700ac03081cf000209e41e8406180c216340264061850a007c01980190bc2190c005801300bb1d24015401980ba0064290800a80330064010405d8032008402dc51d004b073c0004019800a0094026801900ba000428b8003001f0eb4066805b08e6026c0078a29065a0034153866302f1006600c802580ba000428f800a803301740008517000614f41d685a90a2a0064649807f00220dc4038802504a6365a02ec05d000a073c045405d812211cc360806c806b00d40068370807f02340014023809e167c01183bf000a257c18f85b919c900b601c847108e611640158021006601342c6803f00262f0400581cf000200b400c403f8a3a148400081cf001500e6031802a805b01941dd851d02ba162c22c805d00f6175423f86670bfe31a40cc803f08fa11ec01c802b036a368c09a8247049e00b201fc4590b7e31f463d85cb0a6e312c0014019808e006403980128033011c030803f0b7216f42df80190d5a008200cc067003101ae0248da480cf0184019804d00560164024816a807f00fc009404b838a012a01fc35100861164033819d0a3a162c2cb8d3f0016008c01f40618086018402680350042011c03580be80e7139c22c847308e200cc037c0210a3a00ac02282790a1501ae273801280d31174010403785e200da033c43308e900361a1800c80cb11b4006406188d2003202fc5ab001901762c5830880b30434025403d807a027c00f405789ce016202ac14f001901460d1804a800300044a3404f8002015201dc0010075012e00087888093000409c404780022522022c0010799010e000828080830004278403f800230fa01ec00117dd00e6000872c806f00042124031800224ca015c001119d00a60008850804f000445a40218002244200ec0010f21006600087ca802b00043ce40138002207a005c00110e10026000883e800f00043d840039296000600981cf0032000c46480050026000400380030d3631a40048713039a071c4968015004d002635385ff0d3631a434e8d791b3e164400380130a5200040ae80090016000c2c489430e4200cc02684eb013a09e466683351b4a368c485865b08ee0e3c0c18227049e14dc01681cd05fe1a7c1a0800d03ee261c267825b04b2043c03b40198012002c001865f1285004e00080070a46004c347849f00a20d8c05a868d0a1e008423682510481004e019800300c21a9c2ff800b10d61d2446440018002073c00183e10026008c67f805e8027000c00e40018052000400c830f0025006601480610d3631a400381cb0b220062014c00500c21a9c2ff800b000600a4045886b07c236a446440298006001402981cf003b0bfc1f0805e8027000c0eb802a8013002423180068013001c2948013094a16742d48587076e0184004801d003e00a4252859d0b52161c1e786a9023d00a634d8c690d3a19c4001800d018610e41968bcf0ed5007635484a50b3a16a41ad8586802714f40034009800e149434784a50b52172454e81bf00120ccc27b85c9037e15140fd821501d6159c1ae848b00520082003c01d0a5600740e780070b7a11640098031067e073c142403180c201ac2c885528027073c00284730115001e00e81cf000a001c0458007003a072c0e881cf000a004c08d81cf191e0cfa009c17d0025001e00e81cf0062001c01f814502f5001e00389e7006200740e581d1039e001400083b3052e002450f85670652062a003c9e7006200740e781d1000a0284073808500ae001c0a581ae8063007400282c7075e19d452f800480572f4c1cf401d803a000c4a2401d803a00042d286a70bfe1a740198005000616243e2827d194a242c1d688c91b462d8c32d401d800a00740018001128a00cc464827902e2196c09f802b0a722ff44a1801f0d42308a015c003081e036466482fe803b001400180610d3a367c344801d005611c40298d6d039203944a2886b00660194464402b803a018434e80030b12007c09285e0803b018435385ff0016000c00e82ed00061d24435401d9146146c415401995a600842b780e10b8d002e00280030fd2206437281cf03a2072c3ec827f0016207428d833f08b2004e00f82cb0025002e0018819093e044c1ab801f0ffe148419f400981f200da001c0090006002c015858507860f0400c8529038e007404940198002018434e867d006231bc6c2800b00560f0400680190b120de418440318032018400580090d3a19f4000851d012a12f2017c3c1078616142948045008500ae004800b0032147400080610d3a19f400280db097a0a9c0d584b70932126c249898905e21a6c3358c6900460d2c15083e500ea16e4006840f0b0e16741328271125e0c045eb8c4900de0fda00ec08301d9006600188b10002000c00580090046169434d86a718d217fc00c80331b4626d412185370d3e00ac00280a7015a0072015cda50342333423b83a50f72241403980278162003200ec04712e2017200cc0010b4a1a7433e800318de243a005c04b00060004030869d0cfa002c03c88b10002018434e867d00f2000c3dc800100c21a7433e807900c21a9c2ff800300660e943b8400b8002018434e867d009a)) (q (ReplayFast.packedGroup 4 0x5402b8002802b001c0298185005e042409d805500d226aa008c007004600c2007c011001e011a008c009041600360028d6d0b3a0032007c0070012000428f820b092a00146b6800d0afe298c15384bb0d0600cc00985ff00b90026019800f004200042c5800900b600ac01e80488013003c004802b061e00f4000858b1782007401e800100a2005a004c30f0002162c004802900960052007c09f000d0036003803b00a6061405440078066003403081cf01fa006400f800f000e00c401582791611003e00f8019036a00aa003c061039e03f400382430072007c00c85e10c86368c0154007800e01840e7852f001e011c0d0801f003200b407e80010072175431e801b0026026c273806e801f001c03081cf000214f40c0836f140e00e400f8019008a00fa003c061039e03f400c803d00861784321800f00d6001a007c061039e03f40068043003200f40268327028217942fd85f9000a073c000820b07760164135817f033205bc1f980d1056a023c2f6860b008200da006c061039e0004026805f004a0184002800d008609e4031802d13ce009c008800e801b017c012858d00c2007c00c85d30be600142978021075a003401a84f7054e0194023405f804a018400f801900be0a9c002802b004216341d68a29009301240da40638086) (ReplayFast.packedGroup 2 0x1c027800f001200140068033001e0014003800913e211c400081c7035a03b4153800b00a600ac0c282790eca19dc3158055000604fc034808c8017002400389f1038e03b46638023085d00160238007001211c4000802300220014348800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24414 : (runProg 6 (evenMask 217) (s24414,get4 s24414 0) p24414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s24414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5142 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u93 93),Z6440,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2225,(R (R Z7603 u31 31) u116 116),Z2225,Z2225⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5516 u93 93) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 Z1516 62),(R Z6745 u74 74),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2423 u48 48),Z3780⟩,⟨⟨(R u1 Z404 1),(R (R Z5710 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1826,(R Z6900 u74 74),Z1826,Z1826⟩,(R Z2740 u61 61),Z4494⟩,⟨⟨(R u7 Z710 7),Z6056,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1984 7),(R (R Z7168 u74 74) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2958 121),(R Z4879 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5178 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z6524,Z1129,Z1129⟩,⟨Z2258,(R Z7713 u99 99),Z2258,Z2258⟩,Z3503⟩,⟨⟨Z296,(R (R (R (R Z5570 u48 48) u93 93) u112 112) u124 124),Z296,Z296⟩,⟨(R u65 Z1703 65),Z6785,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3861⟩,⟨⟨(R u91 Z535 91),(R (R Z5770 u48 48) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1865 u99 99) u116 116),Z6976,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u62 Z2792 62),(R (R Z4649 u48 48) u112 112)⟩,⟨⟨Z758,(R (R Z6136 u31 31) u74 74),Z758,Z758⟩,⟨(R Z2052 u48 48),(R Z7259 u31 31),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R Z3092 u64 64),(R (R (R Z4972 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5247,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1175 71),(R Z6652 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2325,(R Z7802 u99 99),Z2325,Z2325⟩,Z3613⟩,⟨⟨(R u71 Z328 71),(R (R Z5623 u96 96) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1744,(R (R Z6854 u31 31) u116 116),Z1744,Z1744⟩,(R u82 Z2605 82),Z3883⟩,⟨⟨Z609,(R Z5833 u124 124),Z609,Z609⟩,⟨Z1903,(R (R Z7051 u74 74) u116 116),Z1903,Z1903⟩,(R u63 Z2842 63),(R Z4741 u76 76)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6232,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u121 Z2115 121),Z7303,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5285 u48 48) u112 112),Z161,Z161⟩,⟨(R u92 (R u91 Z1374 91) 92),Z6715,(R u92 (R u91 Z1374 91) 92),(R u92 (R u91 Z1374 91) 92)⟩,⟨(R u62 Z2365 62),(R Z7851 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3696⟩,⟨⟨(R u7 Z344 7),Z5667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1763,Z6878,Z1763,Z1763⟩,(R Z2665 u99 99),(R (R (R Z4162 u48 48) u84 84) u112 112)⟩,⟨⟨Z654,Z5984,Z654,Z654⟩,⟨Z1953,(R Z7124 u74 74),Z1953,Z1953⟩,(R u120 Z2924 120),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112)⟩,⟨⟨(R u91 Z958 91),(R Z6316 u31 31),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2183 u122 122),(R (R Z7454 u31 31) u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3353,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5152 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1075 u93 93),Z6464,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2239 u99 99),(R (R Z7616 u99 99) u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3430⟩,⟨⟨Z267,(R (R Z5530 u93 93) u124 124),Z267,Z267⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6753,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R Z2449 u112 112),Z3803⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z5728,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨Z1831,(R Z6910 u99 99),Z1831,Z1831⟩,Z2761,(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u7 Z723 7),Z6072,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1993 7),Z7191,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z4887 u48 48) u76 76) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z6580 u31 31),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z7777 u31 31) u99 99),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3512⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1717,(R Z6791 u116 116),Z1717,Z1717⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨Z548,(R (R Z5789 u48 48) u112 112),Z548,Z548⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7005 u31 31),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u126 Z2807 126),(R (R Z4658 u48 48) u112 112)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6172,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u120 Z2059 120),(R Z7264 u31 31),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5256 u124 124),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1193,Z6672,Z1193,Z1193⟩,⟨Z2332,(R (R Z7821 u99 99) u116 116),Z2332,Z2332⟩,Z3619⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1751,Z6858,Z1751,Z1751⟩,Z2620,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨Z621,(R (R (R Z5845 u48 48) u112 112) u124 124),Z621,Z621⟩,⟨Z1920,(R (R Z7073 u31 31) u74 74),Z1920,Z1920⟩,(R u120 Z2855 120),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u82 Z897 82),Z6252,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u121 Z2123 121),(R Z7378 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5038 u48 48) u112 112)⟩⟩,⟨⟨⟨Z166,(R Z5290 u124 124),Z166,Z166⟩,⟨(R u91 Z1384 91),Z6725,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u126 Z2380 126),Z3713⟩,⟨⟨(R u71 Z364 71),Z5674,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1788,(R Z6886 u74 74),Z1788,Z1788⟩,Z2674,Z4206⟩,⟨⟨Z667,Z6008,Z667,Z667⟩,⟨Z1961,(R Z7148 u74 74),Z1961,Z1961⟩,(R u120 Z2928 120),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112)⟩,⟨⟨Z977,Z6332,Z977,Z977⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7461 u99 99),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3372,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u18 18),Z6484,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2244,Z7631,Z2244,Z2244⟩,Z3447⟩,⟨⟨Z288,(R (R (R Z5552 u48 48) u93 93) u112 112),Z288,Z288⟩,⟨(R u1 Z1663 1),Z6759,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2453 u127 127),Z3825⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5736 u48 48) u112 112) u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1835,(R Z6925 u99 99),Z1835,Z1835⟩,Z2769,(R (R Z4594 u48 48) u112 112)⟩,⟨⟨(R u71 Z740 71),Z6089,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2007 71),(R Z7200 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5233 u93 93) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R Z6600 u31 31),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z7787 u31 31),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,Z3525⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1726,Z6815,Z1726,Z1726⟩,Z2560,Z3875⟩,⟨⟨Z555,(R (R Z5798 u48 48) u112 112),Z555,Z555⟩,⟨Z1885,(R Z7021 u99 99),Z1885,Z1885⟩,(R u126 Z2815 126),(R (R (R Z4667 u48 48) u112 112) u124 124)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6192,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u120 Z2072 120),(R Z7270 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u62 Z3193 62),(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),Z6692,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2344,(R (R Z7828 u99 99) u116 116),Z2344,Z2344⟩,Z3644⟩,⟨⟨(R u7 Z336 7),(R Z5639 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1755,(R Z6864 u99 99),Z1755,Z1755⟩,Z2637,Z4102⟩,⟨⟨Z638,Z5890,Z638,Z638⟩,⟨Z1924,(R Z7078 u74 74),Z1924,Z1924⟩,Z2864,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z6272,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2131,(R Z7414 u31 31),Z2131,Z2131⟩,Z3319,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5296 u48 48) u112 112) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1464,(R Z6733 u74 74),Z1464,Z1464⟩,(R u126 Z2393 126),Z3735⟩,⟨⟨(R u71 Z368 71),(R (R Z5688 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1818,(R (R Z6892 u31 31) u74 74),Z1818,Z1818⟩,Z2681,(R Z4392 u93 93)⟩,⟨⟨Z680,(R Z6024 u116 116),Z680,Z680⟩,⟨Z1971,(R (R Z7155 u74 74) u99 99),Z1971,Z1971⟩,(R u57 Z2939 57),(R (R (R Z4852 u48 48) u76 76) u112 112)⟩,⟨⟨Z1023,Z6404,Z1023,Z1023⟩,⟨Z2198,(R (R Z7472 u99 99) u116 116),Z2198,Z2198⟩,Z3384,(R Z5129 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1108 82),Z6504,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2251,(R (R Z7698 u31 31) u99 99),Z2251,Z2251⟩,Z3470⟩,⟨⟨Z292,(R Z5562 u93 93),Z292,Z292⟩,⟨(R u1 Z1678 1),(R Z6772 u99 99),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z2515 57),Z3854⟩,⟨⟨Z515,(R (R Z5754 u48 48) u112 112),Z515,Z515⟩,⟨Z1855,(R Z6939 u99 99),Z1855,Z1855⟩,(R u62 Z2780 62),Z4630⟩,⟨⟨(R u71 Z748 71),(R Z6108 u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2019 71),(R Z7225 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5241 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z6632 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2316 u61 61),(R Z7797 u99 99),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3550⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1739,Z6835,Z1739,Z1739⟩,(R Z2584 u18 18),Z3879⟩,⟨⟨Z564,(R (R Z5819 u48 48) u112 112),Z564,Z564⟩,⟨Z1897,(R (R Z7044 u31 31) u74 74),Z1897,Z1897⟩,(R u63 Z2836 63),(R Z4716 u124 124)⟩,⟨⟨(R u1 Z827 1),Z6212,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2086 57),(R Z7288 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3198 126),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5277,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1253 57),Z6708,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2348,(R (R Z7832 u99 99) u116 116),Z2348,Z2348⟩,Z3651⟩,⟨⟨(R u7 Z340 7),Z5659,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1759,Z6869,Z1759,Z1759⟩,(R Z2661 u116 116),(R Z4123 u84 84)⟩,⟨⟨(R Z650 u93 93),Z5964,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1931,(R Z7103 u74 74),Z1931,Z1931⟩,(R u120 Z2912 120),(R Z4776 u76 76)⟩,⟨⟨Z940,Z6292,Z940,Z940⟩,⟨Z2161,(R Z7421 u116 116),Z2161,Z2161⟩,Z3337,(R (R (R Z5066 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5509 u93 93) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1504 62),(R (R Z6741 u74 74) u99 99),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u63 Z2413 63),Z3763⟩,⟨⟨Z387,Z5694,Z387,Z387⟩,⟨Z1822,(R Z6896 u74 74),Z1822,Z1822⟩,Z2719,(R Z4422 u96 96)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6040,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1975,(R Z7163 u74 74),Z1975,Z1975⟩,(R (R u57 Z2948 57) u61 61),(R Z4864 u76 76)⟩,⟨⟨Z1046,(R Z6424 u99 99),Z1046,Z1046⟩,⟨Z2216,(R Z7579 u31 31),Z2216,Z2216⟩,Z3390,(R (R Z5136 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5146 u84 84) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1072,Z6448,Z1072,Z1072⟩,⟨Z2234,(R Z7605 u99 99),Z2234,Z2234⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5517 u93 93) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1520 62),(R (R Z6746 u74 74) u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2438,Z3783⟩,⟨⟨(R u65 Z424 65),(R Z5715 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1827,Z6902,Z1827,Z1827⟩,(R Z2744 u61 61),(R Z4506 u124 124)⟩,⟨⟨(R u7 Z714 7),Z6057,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1986 7),(R (R Z7170 u74 74) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2959 121),(R (R (R Z4883 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5181 u84 84) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),Z6532,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2262,(R (R Z7716 u99 99) u116 116),Z2262,Z2262⟩,Z3505⟩,⟨⟨Z297,(R Z5573 u93 93),Z297,Z297⟩,⟨(R u65 Z1704 65),(R Z6786 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3862⟩,⟨⟨(R u91 Z538 91),(R (R (R Z5772 u48 48) u112 112) u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1866 u99 99),(R Z6985 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨Z770,(R Z6152 u74 74),Z770,Z770⟩,⟨(R Z2053 u56 56),(R Z7260 u31 31),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3093 u28 28) u64 64),(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z6661,Z1182,Z1182⟩,⟨Z2326,(R Z7810 u116 116),Z2326,Z2326⟩,Z3615⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1746,(R Z6855 u31 31),Z1746,Z1746⟩,(R (R Z2607 u116 116) u122 122),Z3886⟩,⟨⟨Z615,(R (R Z5838 u48 48) u112 112),Z615,Z615⟩,⟨Z1905,(R (R Z7059 u31 31) u74 74),Z1905,Z1905⟩,(R Z2848 u56 56),(R Z4742 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6236,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2117 121),(R Z7305 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 Z3228 63),Z5032⟩⟩,⟨⟨⟨Z162,Z5286,Z162,Z162⟩,⟨(R u92 (R u91 Z1375 91) 92),Z6716,(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨(R u62 Z2367 62),(R Z7852 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3707⟩,⟨⟨(R u71 Z361 71),Z5668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1764,(R Z6879 u116 116),Z1764,Z1764⟩,Z2668,(R (R (R Z4163 u48 48) u84 84) u112 112)⟩,⟨⟨Z656,Z5988,Z656,Z656⟩,⟨Z1954,(R (R Z7126 u74 74) u116 116),Z1954,Z1954⟩,(R u120 (R Z2925 u116 116) 120),(R (R Z4822 u76 76) u93 93)⟩,⟨⟨(R u91 Z961 91),Z6320,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7456 u31 31),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3355,(R (R Z5110 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R Z6468 u99 99),Z1076,Z1076⟩,⟨(R Z2240 u99 99),Z7619,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3443⟩,⟨⟨Z268,(R (R (R Z5535 u48 48) u93 93) u112 112),Z268,Z268⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z6755 u31 31),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R (R Z2450 u112 112) u127 127),Z3821⟩,⟨⟨Z444,(R (R Z5732 u48 48) u112 112),Z444,Z444⟩,⟨Z1832,(R Z6915 u116 116),Z1832,Z1832⟩,Z2764,(R Z4548 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z6076 u99 99),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1995 7),(R Z7193 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5229 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z6584 u31 31),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R Z7778 u31 31) u99 99),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3519⟩,⟨⟨(R u7 Z315 7),(R Z5592 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1720,(R Z6809 u31 31),Z1720,Z1720⟩,(R u121 Z2550 121),Z3868⟩,⟨⟨Z550,Z5792,Z550,Z550⟩,⟨(R Z1870 u116 116),(R Z7009 u99 99),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4660 u48 48) u112 112)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z6176,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u120 Z2062 120),(R Z7265 u99 99),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4984 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5261 u48 48) u112 112),Z88,Z88⟩,⟨Z1194,Z6680,Z1194,Z1194⟩,⟨Z2336,(R Z7823 u99 99),Z2336,Z2336⟩,Z3620⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1752,Z6859,Z1752,Z1752⟩,Z2623,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨Z626,(R (R (R Z5848 u48 48) u112 112) u124 124),Z626,Z626⟩,⟨Z1921,(R (R Z7075 u74 74) u99 99),Z1921,Z1921⟩,(R u120 Z2857 120),(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z6260 u31 31),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u121 Z2125 121),(R (R Z7381 u99 99) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z5040 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨Z180,(R (R Z5292 u48 48) u112 112),Z180,Z180⟩,⟨(R u91 Z1385 91),Z6726,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u126 Z2382 126),Z3716⟩,⟨⟨(R u71 Z365 71),(R (R Z5680 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1789,(R Z6888 u74 74),Z1789,Z1789⟩,Z2675,Z4221⟩,⟨⟨Z675,Z6012,Z675,Z675⟩,⟨Z1962,(R (R Z7150 u74 74) u116 116),Z1962,Z1962⟩,(R u120 (R Z2929 u116 116) 120),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨Z980,Z6340,Z980,Z980⟩,⟨Z2189,(R Z7466 u116 116),Z2189,Z2189⟩,Z3373,(R (R Z5121 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5166 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u18 18),(R Z6488 u116 116),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2245,(R (R Z7653 u31 31) u99 99),Z2245,Z2245⟩,Z3452⟩,⟨⟨Z289,(R (R (R Z5559 u48 48) u93 93) u112 112),Z289,Z289⟩,⟨(R u1 Z1666 1),Z6760,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2507,Z3830⟩,⟨⟨Z462,Z5739,Z462,Z462⟩,⟨Z1836,Z6927,Z1836,Z1836⟩,Z2770,(R (R Z4595 u48 48) u112 112)⟩,⟨⟨(R u71 Z742 71),Z6092,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2012 71),(R Z7218 u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57),(R Z4923 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5235 u96 96),Z35,Z35⟩,⟨(R u71 Z1163 71),(R Z6604 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,(R Z7791 u31 31),Z2295,Z2295⟩,Z3528⟩,⟨⟨(R u71 Z320 71),(R Z5604 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1729,Z6817,Z1729,Z1729⟩,Z2566,Z3876⟩,⟨⟨Z557,(R (R (R Z5800 u48 48) u112 112) u124 124),Z557,Z557⟩,⟨Z1893,(R Z7032 u116 116),Z1893,Z1893⟩,(R u126 Z2816 126),(R (R (R Z4668 u48 48) u112 112) u124 124)⟩,⟨⟨Z811,(R Z6200 u31 31),Z811,Z811⟩,⟨(R u120 Z2075 120),(R Z7273 u99 99),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4991⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5268,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1212 120),(R Z6696 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2345,(R Z7829 u99 99),Z2345,Z2345⟩,Z3645⟩,⟨⟨(R u7 Z337 7),(R (R Z5648 u96 96) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1756,(R Z6865 u99 99),Z1756,Z1756⟩,Z2652,(R Z4116 u124 124)⟩,⟨⟨(R Z646 u93 93),(R Z5918 u31 31),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1925,(R (R Z7080 u74 74) u116 116),Z1925,Z1925⟩,(R Z2877 u127 127),(R Z4772 u76 76)⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z6276,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z2136,(R Z7416 u99 99),Z2136,Z2136⟩,Z3322,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5299,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z6735 u74 74),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u126 Z2394 126),Z3742⟩,⟨⟨(R u71 Z369 71),(R (R Z5689 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1819,(R Z6893 u74 74),Z1819,Z1819⟩,Z2682,(R (R (R Z4396 u48 48) u93 93) u112 112)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z6028,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1972,(R (R (R Z7156 u74 74) u99 99) u116 116),Z1972,Z1972⟩,(R u57 Z2945 57),(R Z4860 u76 76)⟩,⟨⟨Z1032,Z6408,Z1032,Z1032⟩,⟨Z2207,(R Z7477 u116 116),Z2207,Z2207⟩,Z3385,(R (R (R Z5131 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1109 82),(R Z6508 u99 99),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2252,(R Z7701 u31 31),Z2252,Z2252⟩,Z3471⟩,⟨⟨Z293,(R (R (R Z5566 u48 48) u93 93) u112 112),Z293,Z293⟩,⟨(R u65 Z1692 65),Z6780,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2516 57),Z3858⟩,⟨⟨(R Z518 u27 27),(R (R Z5761 u48 48) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1857,Z6942,Z1857,Z1857⟩,(R u62 Z2781 62),Z4632⟩,⟨⟨(R u71 Z749 71),(R Z6112 u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2023 71),Z7243,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3058 121),Z4931⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5242 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R Z6636 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2318 u61 61),(R Z7798 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3551⟩,⟨⟨(R u71 Z325 71),(R Z5613 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1740,Z6836,Z1740,Z1740⟩,(R Z2585 u18 18),Z3880⟩,⟨⟨Z599,(R (R (R Z5821 u48 48) u112 112) u124 124),Z599,Z599⟩,⟨Z1899,(R (R Z7046 u74 74) u99 99),Z1899,Z1899⟩,Z2837,(R Z4734 u76 76)⟩,⟨⟨(R u1 Z828 1),Z6216,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u57 Z2089 57),(R Z7292 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126),(R (R Z5014 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5278 u48 48) u112 112),Z141,Z141⟩,⟨(R u57 Z1254 57),(R Z6712 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2354 62),(R Z7838 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3663⟩,⟨⟨(R u7 Z341 7),(R Z5661 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1760,Z6870,Z1760,Z1760⟩,(R (R Z2662 u99 99) u116 116),(R Z4124 u84 84)⟩,⟨⟨(R Z651 u93 93),Z5968,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1937,(R (R Z7105 u74 74) u116 116),Z1937,Z1937⟩,(R u120 Z2913 120),(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z941 u27 27),Z6300,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2163,(R Z7437 u99 99),Z2163,Z2163⟩,Z3341,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5513 u93 93) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 Z1509 62),(R Z6742 u74 74),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2415 63),Z3775⟩,⟨⟨(R u1 Z389 1),(R Z5696 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1823,(R Z6897 u74 74),Z1823,Z1823⟩,Z2729,(R (R (R Z4443 u48 48) u96 96) u112 112)⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z6041,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1976,(R (R Z7165 u74 74) u116 116),Z1976,Z1976⟩,(R u121 Z2954 121),(R (R (R Z4869 u48 48) u76 76) u112 112)⟩,⟨⟨Z1053,Z6428,Z1053,Z1053⟩,⟨Z2219,Z7584,Z2219,Z2219⟩,Z3413,(R Z5138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1073 u93 93),Z6452,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2236 u99 99),(R Z7613 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5525 u48 48) u93 93) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6749,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2440,Z3789⟩,⟨⟨(R u65 Z428 65),(R (R Z5718 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1828,Z6906,Z1828,Z1828⟩,Z2757,(R (R Z4525 u48 48) u112 112)⟩,⟨⟨(R u7 Z716 7),Z6060,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1990 7),(R (R Z7172 u74 74) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5185 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),(R Z6572 u31 31),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2267 u48 48),(R Z7728 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3506⟩,⟨⟨Z298,(R Z5577 u93 93),Z298,Z298⟩,⟨(R Z1706 u99 99),Z6788,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2544 121),Z3863⟩,⟨⟨(R Z541 u76 76),(R Z5777 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6987,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R u126 Z2803 126),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R Z780 u48 48),(R Z6157 u74 74),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7261 u31 31),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R (R Z3094 u28 28) u64 64),(R Z4975 u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5251 u48 48) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1184,Z6664,Z1184,Z1184⟩,⟨Z2328,(R Z7813 u116 116),Z2328,Z2328⟩,Z3616⟩,⟨⟨(R u71 Z330 71),(R Z5626 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1749,(R Z6856 u99 99),Z1749,Z1749⟩,Z2613,(R Z3974 u76 76)⟩,⟨⟨Z618,(R (R Z5839 u48 48) u112 112),Z618,Z618⟩,⟨Z1914,(R Z7063 u74 74),Z1914,Z1914⟩,(R u120 Z2852 120),(R Z4743 u76 76)⟩,⟨⟨(R u65 Z853 65),Z6244,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R Z7366 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨Z163,Z5287,Z163,Z163⟩,⟨(R u92 (R u91 Z1376 91) 92),Z6723,(R u92 (R u91 Z1376 91) 92),(R u92 (R u91 Z1376 91) 92)⟩,(R u62 Z2368 62),Z3708⟩,⟨⟨(R u71 Z362 71),(R Z5670 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1773,(R Z6884 u74 74),Z1773,Z1773⟩,Z2669,(R (R (R Z4164 u48 48) u84 84) u112 112)⟩,⟨⟨Z657,(R Z5996 u31 31),Z657,Z657⟩,⟨Z1955,(R (R Z7141 u31 31) u74 74),Z1955,Z1955⟩,(R u120 (R Z2926 u116 116) 120),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R Z966 u84 84),(R Z6324 u99 99),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7457 u31 31),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3357,(R (R Z5111 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5160 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z6472,Z1079,Z1079⟩,⟨(R Z2241 u99 99),(R Z7628 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3445⟩,⟨⟨Z269,(R (R (R Z5544 u48 48) u93 93) u112 112),Z269,Z269⟩,⟨(R (R Z1632 u28 28) u64 64),Z6756,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2451 u112 112) u127 127),Z3823⟩,⟨⟨Z453,(R (R Z5733 u48 48) u112 112),Z453,Z453⟩,⟨Z1833,Z6920,Z1833,Z1833⟩,Z2766,(R (R Z4562 u48 48) u112 112)⟩,⟨⟨(R u71 Z736 71),Z6080,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1996 7),(R Z7195 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4899 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5230 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z6592 u31 31),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R (R Z7780 u31 31) u99 99) u116 116),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3521⟩,⟨⟨(R u7 Z317 7),(R Z5594 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1723,(R Z6811 u99 99),Z1723,Z1723⟩,(R u121 Z2551 121),Z3873⟩,⟨⟨Z551,(R (R Z5796 u48 48) u112 112),Z551,Z551⟩,⟨Z1871,(R Z7016 u99 99),Z1871,Z1871⟩,(R u126 (R u120 Z2812 120) 126),(R (R (R Z4665 u48 48) u112 112) u124 124)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z6184,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u120 Z2068 120),Z7267,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u62 Z3191 62),(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5262,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,(R Z6684 u116 116),Z1196,Z1196⟩,⟨Z2339,(R (R Z7825 u99 99) u116 116),Z2339,Z2339⟩,Z3632⟩,⟨⟨Z334,(R (R (R Z5634 u48 48) u96 96) u112 112),Z334,Z334⟩,⟨Z1753,(R Z6861 u116 116),Z1753,Z1753⟩,Z2632,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z629,(R Z5855 u124 124),Z629,Z629⟩,⟨Z1922,(R Z7076 u74 74),Z1922,Z1922⟩,(R u120 Z2858 120),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6264,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u121 Z2126 121),Z7392,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5293 u48 48) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z6731 u74 74),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,(R u126 Z2384 126),Z3727⟩,⟨⟨(R u71 Z366 71),(R Z5685 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1790,(R Z6889 u74 74),Z1790,Z1790⟩,Z2676,(R (R Z4226 u48 48) u112 112)⟩,⟨⟨Z676,Z6016,Z676,Z676⟩,⟨Z1963,(R (R Z7152 u74 74) u99 99),Z1963,Z1963⟩,(R u120 (R Z2930 u116 116) 120),(R (R (R Z4836 u76 76) u96 96) u124 124)⟩,⟨⟨Z989,(R Z6344 u116 116),Z989,Z989⟩,⟨Z2194,(R Z7468 u99 99),Z2194,Z2194⟩,Z3375,(R Z5127 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5167 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1103 82),Z6492,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2246,(R Z7656 u31 31),Z2246,Z2246⟩,Z3456⟩,⟨⟨Z290,(R Z5560 u93 93),Z290,Z290⟩,⟨(R u1 Z1672 1),(R Z6762 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨Z493,(R Z5741 u124 124),Z493,Z493⟩,⟨Z1837,Z6928,Z1837,Z1837⟩,Z2772,(R (R Z4622 u48 48) u112 112)⟩,⟨⟨(R u71 Z745 71),Z6100,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2013 71),(R Z7220 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57),(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5239 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),Z6617,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2308,(R (R Z7792 u31 31) u116 116),Z2308,Z2308⟩,Z3531⟩,⟨⟨(R u71 Z321 71),(R (R Z5606 u96 96) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1732,(R Z6822 u99 99),Z1732,Z1732⟩,Z2581,Z3877⟩,⟨⟨Z559,(R (R Z5817 u48 48) u112 112),Z559,Z559⟩,⟨Z1894,(R Z7038 u74 74),Z1894,Z1894⟩,(R u126 Z2818 126),Z4674⟩,⟨⟨(R u1 Z823 1),Z6204,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2078 u112 112),(R (R Z7276 u99 99) u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u126 Z3195 126),(R (R Z4995 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5270 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1224 120),Z6700,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2346,(R (R Z7830 u99 99) u116 116),Z2346,Z2346⟩,Z3647⟩,⟨⟨(R u7 Z338 7),(R (R Z5656 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1757,(R (R Z6867 u99 99) u116 116),Z1757,Z1757⟩,Z2657,(R Z4121 u84 84)⟩,⟨⟨Z647,Z5956,Z647,Z647⟩,⟨Z1926,(R Z7096 u74 74),Z1926,Z1926⟩,(R u120 Z2907 120),(R Z4774 u76 76)⟩,⟨⟨Z921,Z6284,Z921,Z921⟩,⟨Z2157,Z7419,Z2157,Z2157⟩,Z3326,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z194,Z5303,Z194,Z194⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z6737 u74 74),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R Z2396 u112 112),Z3754⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1820,(R (R Z6894 u74 74) u99 99),Z1820,Z1820⟩,Z2686,(R Z4408 u93 93)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z6029 u74 74),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1973,(R Z7158 u74 74),Z1973,Z1973⟩,(R u57 Z2946 57),(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨Z1038,(R Z6416 u31 31),Z1038,Z1038⟩,⟨Z2209,Z7483,Z2209,Z2209⟩,Z3386,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1114 82),Z6512,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2256,(R (R Z7703 u31 31) u116 116),Z2256,Z2256⟩,Z3498⟩,⟨⟨Z294,(R (R (R Z5567 u48 48) u93 93) u112 112),Z294,Z294⟩,⟨(R u65 Z1694 65),Z6782,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2535 121),Z3859⟩,⟨⟨(R Z519 u27 27),(R (R Z5768 u48 48) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1859,(R Z6944 u116 116),Z1859,Z1859⟩,(R u62 Z2789 62),Z4633⟩,⟨⟨(R u71 Z751 71),(R Z6120 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2024 u99 99),Z7244,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5243 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R Z6644 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2320 u61 61),(R Z7799 u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3589⟩,⟨⟨(R u71 Z326 71),(R (R Z5615 u96 96) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1741,(R (R Z6849 u31 31) u99 99),Z1741,Z1741⟩,(R Z2586 u18 18),Z3881⟩,⟨⟨Z602,Z5824,Z602,Z602⟩,⟨Z1900,(R Z7048 u74 74),Z1900,Z1900⟩,(R u63 Z2839 63),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6224,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u57 Z2095 57),(R Z7298 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3202 126),Z5017⟩⟩,⟨⟨⟨Z157,Z5280,Z157,Z157⟩,⟨(R u92 (R u91 Z1372 91) 92),(R Z6713 u74 74),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨(R u62 Z2356 62),(R Z7844 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3689⟩,⟨⟨(R u7 Z342 7),(R (R Z5665 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1761,Z6874,Z1761,Z1761⟩,(R (R Z2663 u99 99) u116 116),(R Z4142 u84 84)⟩,⟨⟨Z652,Z5972,Z652,Z652⟩,⟨Z1951,(R (R Z7116 u74 74) u116 116),Z1951,Z1951⟩,(R u120 Z2914 120),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R Z942 u27 27),Z6304,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2164,Z7440,Z2164,Z2164⟩,Z3351,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5514 u48 48) u93 93) u96 96) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 Z1510 62),(R Z6743 u74 74),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2417 63),Z3776⟩,⟨⟨(R u1 Z392 1),(R Z5700 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1824,(R Z6898 u74 74),Z1824,Z1824⟩,Z2735,(R (R Z4486 u48 48) u112 112)⟩,⟨⟨Z705,Z6044,Z705,Z705⟩,⟨Z1977,(R Z7166 u74 74),Z1977,Z1977⟩,(R u121 Z2955 121),(R Z4871 u76 76)⟩,⟨⟨Z1056,Z6432,Z1056,Z1056⟩,⟨Z2221,Z7585,Z2221,Z2221⟩,Z3415,(R Z5140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5151 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1074 u93 93),(R Z6460 u31 31),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2237 u99 99),(R Z7615 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3428⟩,⟨⟨Z247,(R Z5526 u93 93),Z247,Z247⟩,⟨Z1620,Z6751,Z1620,Z1620⟩,(R (R Z2448 u112 112) u127 127),Z3795⟩,⟨⟨(R u65 Z431 65),(R (R Z5725 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1830,(R Z6908 u31 31),Z1830,Z1830⟩,Z2758,(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z6068 u31 31),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1992 7),(R Z7179 u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R (R Z4885 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5227 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R (R Z6576 u31 31) u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2270,(R Z7772 u31 31),Z2270,Z2270⟩,Z3508⟩,⟨⟨(R u7 Z304 7),(R (R Z5582 u93 93) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1712,Z6789,Z1712,Z1712⟩,(R u121 Z2547 121),Z3864⟩,⟨⟨Z547,(R Z5784 u124 124),Z547,Z547⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7002 u31 31) u99 99),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u126 Z2806 126),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R Z783 u48 48),(R Z6168 u74 74),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z2057,(R Z7262 u31 31),Z2057,Z2057⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4977 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5252,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R Z6668 u116 116),Z1187,Z1187⟩,⟨Z2330,(R Z7819 u99 99),Z2330,Z2330⟩,Z3618⟩,⟨⟨(R u71 Z331 71),(R Z5628 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1750,Z6857,Z1750,Z1750⟩,Z2619,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z620,(R (R (R Z5841 u48 48) u112 112) u124 124),Z620,Z620⟩,⟨Z1919,(R Z7064 u74 74),Z1919,Z1919⟩,(R u120 Z2854 120),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6248,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u121 Z2121 121),(R Z7370 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨Z164,Z5288,Z164,Z164⟩,⟨(R u92 (R u91 Z1377 91) 92),(R Z6724 u99 99),(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,(R Z2370 u48 48),Z3710⟩,⟨⟨(R u71 Z363 71),(R (R Z5673 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1787,(R Z6885 u74 74),Z1787,Z1787⟩,Z2670,(R Z4171 u84 84)⟩,⟨⟨Z663,(R Z6004 u99 99),Z663,Z663⟩,⟨Z1957,(R (R Z7145 u74 74) u99 99),Z1957,Z1957⟩,(R u120 (R Z2927 u116 116) 120),(R (R Z4829 u76 76) u96 96)⟩,⟨⟨Z976,Z6328,Z976,Z976⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7460 u31 31),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3359,(R (R Z5115 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5163 u84 84) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1092,Z6476,Z1092,Z1092⟩,⟨Z2242,(R Z7630 u116 116),Z2242,Z2242⟩,Z3446⟩,⟨⟨Z270,(R Z5547 u93 93),Z270,Z270⟩,⟨Z1659,(R Z6757 u99 99),Z1659,Z1659⟩,(R (R Z2452 u112 112) u127 127),Z3824⟩,⟨⟨Z455,(R (R Z5734 u48 48) u112 112),Z455,Z455⟩,⟨Z1834,(R Z6923 u31 31),Z1834,Z1834⟩,Z2767,(R (R Z4564 u48 48) u112 112)⟩,⟨⟨(R u71 Z739 71),Z6084,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1997 7),Z7198,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,(R (R (R Z4914 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5231 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R (R Z6596 u31 31) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z7783 u31 31),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3522⟩,⟨⟨(R u71 Z318 71),(R (R Z5596 u96 96) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1724,Z6814,Z1724,Z1724⟩,Z2556,Z3874⟩,⟨⟨Z553,(R (R Z5797 u48 48) u112 112),Z553,Z553⟩,⟨Z1879,(R (R Z7020 u99 99) u116 116),Z1879,Z1879⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z4666 u48 48) u112 112) u124 124)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z6188,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z2069,Z7268,Z2069,Z2069⟩,(R u62 Z3192 62),(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5264,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1199,Z6688,Z1199,Z1199⟩,⟨Z2342,(R Z7827 u99 99),Z2342,Z2342⟩,Z3642⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1754,(R Z6863 u99 99),Z1754,Z1754⟩,Z2633,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨Z632,Z5886,Z632,Z632⟩,⟨Z1923,(R Z7077 u74 74),Z1923,Z1923⟩,Z2863,(R (R Z4764 u76 76) u84 84)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z6268 u99 99),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u121 Z2128 121),Z7412,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318,Z5047⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5294 u48 48) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1455,(R Z6732 u74 74),Z1455,Z1455⟩,(R u126 Z2391 126),Z3733⟩,⟨⟨(R u71 Z367 71),(R (R Z5687 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1791,(R Z6890 u74 74),Z1791,Z1791⟩,Z2680,(R Z4248 u124 124)⟩,⟨⟨Z677,Z6020,Z677,Z677⟩,⟨Z1965,(R (R Z7153 u74 74) u99 99),Z1965,Z1965⟩,(R u57 Z2937 57),(R (R (R Z4842 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z6348,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z2196,(R Z7469 u99 99),Z2196,Z2196⟩,Z3382,(R Z5128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5168 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z6500 u31 31),Z1105,Z1105⟩,⟨Z2250,(R Z7683 u116 116),Z2250,Z2250⟩,Z3469⟩,⟨⟨Z291,(R Z5561 u93 93),Z291,Z291⟩,⟨(R u1 Z1677 1),Z6764,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z2512 57),Z3835⟩,⟨⟨(R Z514 u27 27),(R Z5748 u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1838,(R Z6937 u31 31),Z1838,Z1838⟩,(R u62 Z2777 62),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z6104 u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2018 71),Z7223,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3029 57) 63),Z4925⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),(R Z6624 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z7793 u31 31),Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u71 Z322 71),(R Z5608 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1735,(R Z6830 u31 31),Z1735,Z1735⟩,(R Z2582 u18 18),Z3878⟩,⟨⟨Z561,(R (R Z5818 u48 48) u112 112),Z561,Z561⟩,⟨Z1895,(R Z7040 u74 74),Z1895,Z1895⟩,Z2825,(R Z4702 u124 124)⟩,⟨⟨(R u1 Z825 1),(R Z6208 u99 99),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2083,(R Z7285 u116 116),Z2083,Z2083⟩,(R u126 Z3197 126),(R Z5000 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5275 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6704 u116 116),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2347,(R Z7831 u99 99),Z2347,Z2347⟩,Z3649⟩,⟨⟨(R u7 Z339 7),Z5657,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1758,(R Z6868 u99 99),Z1758,Z1758⟩,(R (R Z2660 u99 99) u116 116),(R Z4122 u84 84)⟩,⟨⟨(R Z649 u93 93),(R Z5960 u74 74),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1928,(R Z7101 u74 74),Z1928,Z1928⟩,(R u120 Z2908 120),(R Z4775 u76 76)⟩,⟨⟨(R Z938 u27 27),(R Z6288 u116 116),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2159,Z7420,Z2159,Z2159⟩,Z3333,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5308 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6740 u74 74),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2401,Z3756⟩,⟨⟨Z386,Z5693,Z386,Z386⟩,⟨Z1821,(R Z6895 u74 74),Z1821,Z1821⟩,(R Z2689 u56 56),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R Z702 u94 94),(R Z6032 u74 74),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1974,(R (R Z7161 u74 74) u116 116),Z1974,Z1974⟩,(R u57 Z2947 57),(R Z4863 u76 76)⟩,⟨⟨Z1041,Z6420,Z1041,Z1041⟩,⟨Z2210,(R Z7484 u116 116),Z2210,Z2210⟩,Z3388,(R Z5133 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),Z6516,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2257,(R Z7704 u31 31),Z2257,Z2257⟩,Z3501⟩,⟨⟨Z295,(R (R (R Z5568 u48 48) u93 93) u112 112),Z295,Z295⟩,⟨(R u65 Z1695 65),(R Z6784 u31 31),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2538 121),Z3860⟩,⟨⟨(R u91 Z531 91),(R (R Z5769 u48 48) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1862,(R Z6964 u99 99),Z1862,Z1862⟩,(R u62 Z2790 62),(R Z4644 u124 124)⟩,⟨⟨Z754,(R Z6124 u74 74),Z754,Z754⟩,⟨Z2030,(R (R Z7258 u31 31) u99 99),Z2030,Z2030⟩,(R u121 (R u91 Z3060 91) 121),(R (R Z4966 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5245 u96 96) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R (R Z6648 u99 99) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2323,(R (R Z7801 u99 99) u116 116),Z2323,Z2323⟩,Z3591⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1743,(R Z6852 u31 31),Z1743,Z1743⟩,(R u82 Z2596 82),Z3882⟩,⟨⟨Z605,Z5828,Z605,Z605⟩,⟨Z1902,(R Z7049 u74 74),Z1902,Z1902⟩,(R u63 Z2840 63),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z6228 u116 116),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u121 Z2112 121),(R Z7300 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3207 126),(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z5283 u124 124),Z158,Z158⟩,⟨(R u92 (R u91 Z1373 91) 92),Z6714,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u62 Z2358 62),(R Z7849 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3691⟩,⟨⟨(R u7 Z343 7),Z5666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1762,(R Z6876 u116 116),Z1762,Z1762⟩,(R (R Z2664 u99 99) u116 116),(R (R (R Z4161 u48 48) u84 84) u112 112)⟩,⟨⟨Z653,Z5980,Z653,Z653⟩,⟨Z1952,(R (R Z7119 u31 31) u74 74),Z1952,Z1952⟩,(R u120 Z2920 120),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨(R Z943 u27 27),Z6308,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2173,(R Z7442 u116 116),Z2173,Z2173⟩,Z3352,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5515 u93 93) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1515 62),(R Z6744 u74 74),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u63 Z2420 63),Z3778⟩,⟨⟨(R u1 Z398 1),(R Z5703 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1825,(R (R Z6899 u74 74) u116 116),Z1825,Z1825⟩,Z2738,(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u7 Z707 7),Z6052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1981 7),(R Z7167 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121),(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨Z1062,Z6437,Z1062,Z1062⟩,⟨Z2222,(R Z7601 u31 31),Z2222,Z2222⟩,Z3422,(R (R (R Z5141 u48 48) u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24414 ok24414)
