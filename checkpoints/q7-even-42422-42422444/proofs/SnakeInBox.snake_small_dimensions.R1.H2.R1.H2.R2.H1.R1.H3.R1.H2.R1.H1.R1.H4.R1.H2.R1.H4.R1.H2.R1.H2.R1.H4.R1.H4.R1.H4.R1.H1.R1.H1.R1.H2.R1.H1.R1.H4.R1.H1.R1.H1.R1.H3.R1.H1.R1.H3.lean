import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36507 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 1071978769856446558) (lf 90117)) (node (lf 1026915284114751620) (lf 1026915283510263852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1080989262411497530) (lf 1695823) (lf 1695823)) (node (lf 16040960227) (lf 8781559983183671934988) (lf 16040960227) (lf 16040960227))) (node (node (lf 1138699) (lf 100066027552779) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 954857684640038952) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 1117024657037197384) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974965) (lf 114361961201686) (lf 974965) (lf 974965))) (node (node (lf 5570224147) (lf 100060390408203) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 7084369473998944649260) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 936825697433911304) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 210014640652382) (lf 855780697229885476) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407194837147) (lf 963886877550231636) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 9150449851752004452406) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1044953869933281288) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 999900284157935664) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3457383) (lf 127557309087814) (lf 1204359)) (node (lf 26940786663461) (lf 117658213859386) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8486457142587358347328) (lf 16040845519) (lf 16040845519)) (node (lf 7584194605) (lf 8781397857995132813332) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 123155772432480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 4832313384) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191327264458147414166) (lf 9150666041026793046100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135255098540210) (lf 828755800259641370) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14295408787) (lf 105557411708939) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 8043645201829859950636) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 855768600722751496) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 127557308809252) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1026938369496236043) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 8486466144289054965814) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 8191020978444014092300) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457325) (lf 1071971072335527984) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 117658213859400) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 16175194343) (lf 7969876226739257507860) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302673) (lf 123154362794024) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 119852807815208) (lf 132504104607889) (lf 132504104607889)) (node (lf 12691792317210438565960) (lf 8486511200076538052698) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130775) (lf 882796790993436704) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 131948912001035) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 8855392013067104190508) (lf 4362575917) (lf 4362575917)) (node (lf 122610245099727) (lf 936842190108573704) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 1071957877524906022) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455674384) (lf 1117015860944044043) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 98531217821735768226848774) (lf 963875879145439290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012120989734) (lf 1071933684510359564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375425) (lf 1071964475802632260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1117010365802020950) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 1080981565829988424) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363537) (lf 891795194289324054) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473613) (lf 94567328710700) (lf 3288473613) (lf 3288473613)) (node (lf 12013838485) (lf 1080981565829988392) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287955625001034) (lf 693631316280950796) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956185273) (lf 114362363183136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376969) (lf 1080969471201902603) (lf 12416376969) (lf 12416376969)) (node (lf 106115624272048) (lf 8855464070661142249516) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212113) (lf 972881982244192264) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 828759099868315690) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 10469457960) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188648968) (lf 1008922871206674490) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 9076870068535266394310) (lf 104465953816588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375437) (lf 891820491110137924) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 936859786321412164) (lf 155659)) (node (lf 56628540153895) (lf 100066027585590) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 954868679756546112) (lf 6375989319) (lf 6375989319)) (node (lf 16040878283) (lf 1071971069919608844) (lf 16040878283) (lf 16040878283))) (node (node (lf 614411) (lf 105563585773579) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1026915279751708712) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 9150548947436481200212) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 1044942875756363798) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 981884780365135883) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8412535047308448284716) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 6493920521460625080328) (lf 6241869909) (lf 6241869909)) (node (lf 17249018097) (lf 1044931881579446308) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043492070650799079562) (lf 1026937272333533268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 1008906378532159542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 666609712812425228) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 909831590145245232) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1044957172628963398) (lf 1335435)) (node (lf 1333091880732508196) (lf 131951865233466) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123159329751184) (lf 8265105220901695832128) (lf 123159329751184) (lf 123159329751184)) (node (lf 1974509) (lf 936845489448812564) (lf 1974509) (lf 1974509))) (node (node (lf 385041) (lf 131951865233419) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 131948912001064) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 909828290133966874) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 116553870163979) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8855301941074556616748) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 114358336356360) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1117010364392734806) (lf 2080595991) (lf 2080595991)) (node (lf 125357547602052) (lf 8486484158687564480566) (lf 125357547602052) (lf 125357547602052)) (node (lf 128108474179749) (lf 936831195260567564) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 108864403341382) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898317) (lf 126454307012680) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569923) (lf 9150666030031676768320) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 7969885233938512265236) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 126450682626059) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 131948912115752) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564384981) (lf 8855464095949909688410) (lf 14564384981) (lf 14564384981)) (node (lf 16577650871) (lf 882802288551657504) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965446) (lf 105557948628999) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935550638) (lf 8412679162496524402732) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 1044931879700398088) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 936856485773213734) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 1080989262411497483) (lf 2885984291) (lf 2885984291)) (node (lf 963883583311200390) (lf 1080969471201902650) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726957799) (lf 828753600296828940) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522881) (lf 127556637884486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1080983767806247002) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573217476) (lf 1035947767908483144) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507057856689) (lf 828753600967917590) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731940489) (lf 981879282806915083) (lf 9731940489) (lf 9731940489)) (node (lf 101167016476820) (lf 1035947767908483112) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287405265141786) (lf 111058526748704) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058410315186360) (lf 118761215164448) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14563844233) (lf 116557561364552) (lf 14563844233) (lf 14563844233)) (node (lf 140750441873584) (lf 100060390441014) (lf 140750441873584) (lf 140750441873584)) (node (lf 123709890961617) (lf 8191237149027105013768) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 114361558712362) (lf 3162395) (lf 3162395))) (node (node (lf 55528357437477) (lf 119857237147688) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698537163) (lf 1026938369496236090) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266164902) (lf 127555697999884) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 127556503715908) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 127557309071428) (lf 548883)) (node (lf 88859811120685952419553286) (lf 981884784794615862) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 1026926274868215872) (lf 14027448519) (lf 14027448519)) (node (lf 130857723248842) (lf 936831195797438484) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1663115) (lf 116558702215179) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 864791188308672552) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 8855419056655101018196) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 999913476552638486) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1026920777309929479) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 954857684640153644) (lf 135802505322663) (lf 135802505322663)) (node (lf 761941) (lf 7969660047360073564168) (lf 761941) (lf 761941)) (node (lf 17248952513) (lf 882809991575666724) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 1080980466318344203) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704818755) (lf 1116992771199664182) (lf 5704818755) (lf 5704818755)) (node (lf 1859747) (lf 6493920523659648335884) (lf 1859747) (lf 1859747)) (node (lf 3162411) (lf 936856486444302384) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3441009) (lf 1071975472529522776) (lf 1597603)) (node (lf 1400875) (lf 963875883843240000) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 9150548936441364922432) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175177901) (lf 972878684514615316) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 136349911810059) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 963875879145439272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 8855446079352376918102) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 936856484967907354) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 119856096297018) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 981879282807144492) (lf 16711688377) (lf 16711688377)) (node (lf 6376087631) (lf 7305649318299359805448) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 104465954029606) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1035947767908483083) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8486511180285328752694) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 855768600991186956) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522871) (lf 122058542874718) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 1008922875233304660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51133264076869) (lf 1026937269984591944) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657386792662171696) (lf 972891878654148628) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695879) (lf 136348770959400) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 1008922871206674472) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 9150666044325327929434) (lf 136904298930389) (lf 136904298930389)) (node (lf 206716307161204) (lf 12752191520) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282224791) (lf 954868679756480523) (lf 12282224791) (lf 12282224791)) (node (lf 105015575691422) (lf 8265123224305089069100) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690051161) (lf 114361558433800) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223))) (node (node (lf 6644129827) (lf 1080990361923141643) (lf 6644129827) (lf 6644129827)) (node (lf 8486466157489704943750) (lf 119852807815226) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 855777397084340236) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 122059750834270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 1035953269090599012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573102740) (lf 1035951066443415624) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132506789224625) (lf 936845489583030294) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 1035951066443415592) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 12752191605) (lf 121510733373595) (lf 121510733373595)) (node (lf 893021) (lf 828753601907441700) (lf 893021) (lf 893021))) (node (node (lf 118757323341960) (lf 125353386082376) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033746499) (lf 1026920777309962294) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564942032) (lf 8191246156226359771144) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178785) (lf 936857585553293354) (lf 3178785) (lf 3178785))) (node (node (lf 10773348923200854310916) (lf 136349911810088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241689613) (lf 1026940568519524410) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803303) (lf 114361961119756) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490133) (lf 127556637933638) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1044957172494745668) (lf 1138821)) (node (lf 1035923583015338118) (lf 1116992773615976502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 7896161332227578953792) (lf 14966972619) (lf 14966972619)) (node (lf 130857051963562) (lf 828753600833699860) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 95118293082253) (lf 119857237147659) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1026920777309929512) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 8855446078252865290324) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 114359544315930) (lf 2023603) (lf 2023603))) (node (node (lf 151734014066692) (lf 1080963975456096310) (lf 151734014066692) (lf 151734014066692)) (node (lf 9076653869361651925142) (lf 1116987273641410604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 828744803935240200) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 7969876235535350530084) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408724) (lf 981902375571374166) (lf 120956816408724) (lf 120956816408724)) (node (lf 55531042054213) (lf 8486457137089800208438) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426148) (lf 7305577262904345001996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309867) (lf 8191246178216592326704) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1044957173836922968) (lf 1409359877)) (node (lf 11611234467) (lf 1035933477881299008) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 8855419045659984740416) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897071) (lf 114361961185300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647215) (lf 105557411561483) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 1080969471201902632) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332425) (lf 8855473100950141190230) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 999913476821073946) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295474325) (lf 125351036928011) (lf 14295474325) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 1080958476085690412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025195735) (lf 855775197792616456) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 114361558679590) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 1035951066443415563) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 8191048000041778364428) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 114362364133444) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 1117009266290393172) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632900) (lf 981902372551442504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 8191327227616722354196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600842271574581133446) (lf 94567328596012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1117009263874179112) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 9150666047623862812768) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956299993) (lf 108864402407456) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7896026205551422750854) (lf 981890277923356683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926222913568) (lf 8412724198492798189612) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348696) (lf 1071957875511640072) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 999913477626380326) (lf 3277077) (lf 3277077))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 131948912115770) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 828759097855049740) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375433) (lf 1071975470918910040) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9740205138888510980100) (lf 131950455947275) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1117024659453182064) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1080989262411497544) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 972878684648833046) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 100064886734902) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759362289686) (lf 1080989262411497512) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 120410684874907) (lf 114362363584580) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105581) (lf 7969741127546529169444) (lf 2105581) (lf 2105581))) (node (node (lf 118759605043336) (lf 131950455947336) (lf 118759605043336) (lf 118759605043336)) (node (lf 13624713411) (lf 7896071254737473241142) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 999913475613114376) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 882806693846089776) (lf 3178789) (lf 3178789))) (node (node (lf 11611185285) (lf 94568469561388) (lf 11611185285) (lf 11611185285)) (node (lf 1495254454881517580) (lf 1026943867054456890) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 131957033582820) (lf 1044942875085275148) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277145) (lf 15570960574) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 936857587298123844) (lf 155653)) (node (lf 1368103) (lf 1035922482765021228) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1117018059967332410) (lf 5302214727) (lf 5302214727)) (node (lf 16040960203) (lf 972891878117277708) (lf 16040960203) (lf 16040960203))) (node (node (lf 106507) (lf 100066028249142) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 963864884028997672) (lf 7449468971) (lf 7449468971)) (node (lf 122610110882003) (lf 8043744303011894837332) (lf 122610110882003) (lf 122610110882003)) (node (lf 958547) (lf 127556100734998) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 954863185889493046) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 819749695013699628) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 5534689829625983565832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 25636552814) (lf 7305703376888051138596) (lf 25636552814) (lf 25636552814))) (node (node (lf 120407060603027) (lf 963886874261880843) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 954863182198407222) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 1044957168468213768) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 127555698294832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3162479) (lf 1071971073811923014) (lf 1335431)) (node (lf 22542605918217) (lf 119857237147706) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 8855392024062220468288) (lf 132506252353743) (lf 132506252353743)) (node (lf 893029) (lf 855780696156143636) (lf 893029) (lf 893029))) (node (node (lf 774704907479523466) (lf 125354795368459) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446959) (lf 119852807700520) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 855777398023864346) (lf 991349) (lf 991349))) (node (node (lf 10537312403) (lf 9060286522) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 8265006130714777223212) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 936833394015420424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 9150548930943806783542) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1044916486805815308) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522861) (lf 8191327243009885143088) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 119857237147720) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 8486529200181396406336) (lf 14698602707) (lf 14698602707)) (node (lf 16175194319) (lf 8191237155624174780436) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433745) (lf 123151745089547) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 123151745351720) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987498056) (lf 8855446081551400173658) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130743) (lf 891803990382395424) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 131950724382778) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372719) (lf 9150539918246993887276) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099679) (lf 828759097586614280) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260685) (lf 972881984257458214) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225552) (lf 1035953267681312868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 981890277923356730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 855774098549407756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408193) (lf 114362498351174) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3359103) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 1008926173768187994) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237829) (lf 1117010363385823304) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419363505) (lf 114359275880470) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214731785) (lf 954857684640038923) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 1117010363385823272) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955625000986) (lf 909808496441638932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141303956054201) (lf 127556502716448) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563860617) (lf 1116998268757737483) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620231119024) (lf 9150611975841031946284) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179345) (lf 127556100620296) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 7305703380186586021930) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 105563585773608) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1026937269984591930) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 909828289194442764) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 114362364182596) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 7969903274725300846660) (lf 286731)) (node (lf 56628003266595) (lf 864791194482769974) (lf 56628003266595) (lf 56628003266595)) (node (lf 7449731143) (lf 963875879145504832) (lf 7449731143) (lf 7449731143)) (node (lf 16040878251) (lf 8781623033578455236620) (lf 16040878251) (lf 16040878251))) (node (node (lf 1155211) (lf 10470088776) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1080958476085461032) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 8265123246295321624660) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 936857584211116054) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8855256905078282829868) (lf 105015642841255) (lf 105015642841255)) (node (lf 761947) (lf 828743704423596040) (lf 761947) (lf 761947)) (node (lf 17249018081) (lf 104465954013220) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590655615114) (lf 1026937269984591883) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 1026920777310076982) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363)) (node (lf 3424553) (lf 114361961414704) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3342703) (lf 972891882278027338) (lf 1597579)) (node (lf 1333088032240467976) (lf 136349911810106) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 131955422773392) (lf 8412679173491640680512) (lf 131955422773392) (lf 131955422773392)) (node (lf 1941733) (lf 7969786154746709934100) (lf 1941733) (lf 1941733))) (node (node (lf 647185) (lf 131951865454704) (lf 647185) (lf 647185)) (node (lf 35737416572945) (lf 136347495383080) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 9150566962934502342742) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 114361558581274) (lf 991351) (lf 991351))) (node (node (lf 1286293) (lf 116557561364538) (lf 1286293) (lf 1286293)) (node (lf 1581241) (lf 9150449846254446313516) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 127552475889672) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 936845490656772134) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 1117010363385823243) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 8855419040162426601526) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 693631310576697356) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 111063426596938) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 131951865233480) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 963886874261880904) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317645164718) (lf 8191246162823429537812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 131950724382760) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 136347495497768) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136904298930391) (lf 9150612001129799385178) (lf 136904298930391) (lf 136904298930391)) (node (lf 1117028512710705334) (lf 891809487940616224) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279781031942) (lf 105562176553024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 8486466138791496826924) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926440472734) (lf 104465953783816) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 7969876236634862157862) (lf 3244303) (lf 3244303))) (node (node (lf 6644080675) (lf 1117018060974129252) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 1116998268757737530) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 7453232280287582666764) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 1117012564825276506) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217428) (lf 1080983764853276744) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507057660081) (lf 936839992024809494) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456909) (lf 981879286095626284) (lf 11879456909) (lf 11879456909)) (node (lf 11946721428) (lf 1080983764853276712) (lf 11946721428) (lf 11946721428)) (node (lf 122610379350219) (lf 101166210785318) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153058410315055288) (lf 122059750096928) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139157) (lf 117656804573256) (lf 14564139157) (lf 14564139157)) (node (lf 1597507) (lf 963870381587251254) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1044942874816839688) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195163) (lf 127555698245674) (lf 3195163) (lf 3195163))) (node (node (lf 10773096719422698307588) (lf 123155772080168) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698504387) (lf 1035945568885194810) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 1071957875780075532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 114362498400326) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 1071971073677705284) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1008906382558887990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1035933474257174592) (lf 14966989007) (lf 14966989007)) (node (lf 130857723248810) (lf 114359141662740) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1155085) (lf 116558702665812) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 100060390408232) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 9150566961834990714964) (lf 122609976631447) (lf 122609976631447)) (node (lf 13651122103079349665842) (lf 127557308694550) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1008900880973905964) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 8191020976244990836744) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 972881984123240484) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 1117009264881107028) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021443) (lf 8043735279319965663286) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 8191237171017337569328) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 127558248693854) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 981890282352754752) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 127555698065428) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 136349911965816) (lf 385031) (lf 385031)) (node (lf 91882494582086001678942224) (lf 981890277923356712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348809) (lf 9150593984532266614870) (lf 53332287348809) (lf 53332287348809)) (node (lf 974951) (lf 1044942876024799258) (lf 974951) (lf 974951))) (node (node (lf 1745045) (lf 123151745236999) (lf 1745045) (lf 1745045)) (node (lf 1414163272303001642) (lf 1008900880974020652) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6376087583) (lf 936838891573641224) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1080983764853276683) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 8855446061760190873654) (lf 47833655337027) (lf 47833655337027)) (node (lf 1062975421309026468) (lf 7453178237092054122508) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 15570813112) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1026937273742819412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133264076821) (lf 1035944469373550664) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657386792662171696) (lf 999913476418420756) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1433759) (lf 819749693805658123) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 1026937269984591912) (lf 1499315) (lf 1499315)) (node (lf 15101272277) (lf 8855464099248444571744) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 108863999754272) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429708439) (lf 954868683447631936) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 8412697176895033917484) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 972878683709308936) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 8191246172719034187814) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 1080990363735162982) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 123151745351738) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 7231889365801174908940) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 15570960568) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 105562176487435) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 1080989265364385892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1080987063388209224) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 7969786155846221561878) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14027202705) (lf 1035922479140667403) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 1080987063388209192) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 13960151157) (lf 122610245066955) (lf 122610245066955)) (node (lf 892989) (lf 855775199671664676) (lf 892989) (lf 892989))) (node (node (lf 118759605059732) (lf 125353654517832) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570617411) (lf 1116992771199549494) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564909264) (lf 1044943974328483848) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211553) (lf 8781541985277836836906) (lf 3211553) (lf 3211553))) (node (node (lf 11611185315) (lf 819749700650844204) (lf 11611185315) (lf 11611185315)) (node (lf 7315431437) (lf 1035947767908483130) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803301) (lf 999903580276899852) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 114362766835786) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 936859786455629894) (lf 1204357)) (node (lf 1035927981061849222) (lf 105563585773626) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 8043735284817523802176) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 7231871355800711905300) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 119857237549146) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 1080963973643681832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 9150593983432754987092) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 855774099488931866) (lf 1859795) (lf 1859795))) (node (node (lf 1243039678052057092) (lf 1116992772206690358) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 864785691287486508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 7305586267904576503816) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 936857585150640164) (lf 3195139) (lf 3195139))) (node (node (lf 120956816408716) (lf 981902372551442443) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734143692805) (lf 9150539923744552026166) (lf 46734143692805) (lf 46734143692805)) (node (lf 107598678076771388835266596) (lf 7453151215494289850380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326251) (lf 8781541988576371720240) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 1071984269562069086) (lf 2483101701)) (node (lf 11745452195) (lf 1080969474155085888) (lf 11745452195) (lf 11745452195)) (node (lf 14430150867) (lf 9150566950839874437184) (lf 14430150867) (lf 14430150867)) (node (lf 7584211023) (lf 972881983049498644) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723245044590002182) (lf 9060286504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1116998268757737512) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 9150621006130030886998) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 127557308727322) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 125353654517818) (lf 14295408773) (lf 14295408773)) (node (lf 1414162721943142426) (lf 1116987273641525292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459926) (lf 1080987063388209163) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 9150666024534118629430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 1044919785340747788) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506491) (lf 972885284000301124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 981902376980660310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 1008923970718318664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1044953870738587668) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 864785690750451723) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 981902372551442472) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 9150621013826612281444) (lf 1794139) (lf 1794139)) (node (lf 141303956299961) (lf 111063425695776) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10134659209) (lf 1008911876090232843) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389105) (lf 8486511174787770613804) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315872) (lf 882809989696618504) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293461) (lf 127557308825638) (lf 3293461) (lf 3293461))) (node (node (lf 11476983971) (lf 1117024657037197323) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061188665412) (lf 136347495497786) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 135805726941383) (lf 855780695619272716) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424585) (lf 127558248497246) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605864921497911300) (lf 10469310475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 819749693805658152) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470487) (lf 1117018059967332424) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445818464107209818288) (lf 999900282413105174) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1117018059967332392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 5460866824533992112136) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105565) (lf 1044926384021225508) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 136348502523976) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8043645207327418089526) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 127557308579848) (lf 6778806339) (lf 6778806339)) (node (lf 3195173) (lf 891813893100847152) (lf 3195173) (lf 3195173))) (node (node (lf 15369347237) (lf 954857689472204844) (lf 15369347237) (lf 15369347237)) (node (lf 1495254456089526284) (lf 1035951066443415610) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 136355080093924) (lf 7453376395475658784780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359067) (lf 130855843905646) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 8191246189211708604484) (lf 286725)) (node (lf 30239321546787) (lf 1080958479038808108) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 1117019159478976570) (lf 6375989323) (lf 6375989323)) (node (lf 16040960171) (lf 999913475881549836) (lf 16040960171) (lf 16040960171))) (node (node (lf 221195) (lf 10469457931) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 981879282806915112) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 8265105231896812109908) (lf 119311441748167) (lf 119311441748167)) (node (lf 958515) (lf 1071961174986047510) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8043600165833586163756) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 666607513789169672) (lf 1810525) (lf 1810525)) (node (lf 25636552798) (lf 936845490522554404) (lf 25636552798) (lf 25636552798))) (node (node (lf 120407194820755) (lf 981901276059746388) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 963870381587365942) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 1071957878195994672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3211631) (lf 8191327255104513048646) (lf 1597575)) (node (lf 26940786663433) (lf 123155772080186) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353681) (lf 9150539929242110165056) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315693613) (lf 7231916391796985692180) (lf 7315693613) (lf 7315693613))) (node (node (lf 774704907278172292) (lf 125354795688036) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 123151745237032) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 8412697199984778100822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958565) (lf 936842191316533274) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 4832313355) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 8412580083304722071596) (lf 12953526455) (lf 12953526455)) (node (lf 6510338139) (lf 101164196823048) (lf 6510338139) (lf 6510338139)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 1035945571368353878) (lf 2214846487) (lf 2214846487)) (node (lf 125358554259650) (lf 8265123229802647207990) (lf 125358554259650) (lf 125358554259650)) (node (lf 130307766132933) (lf 8781316788803793485836) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178801) (lf 1044953872617635888) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 123155772080200) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134467) (lf 9150611986836148224064) (lf 14430134467) (lf 14430134467)) (node (lf 16175194287) (lf 1044942875622146068) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695889) (lf 125353654517800) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 125351037042728) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709622509781) (lf 9150593986731289870426) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 114360349671456) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 136347495383051) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691372703) (lf 8043744281021662281772) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973774) (lf 7305703361494888349704) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293453) (lf 999903582021730342) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1008911876090232890) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 936838891842076684) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 972886383511928902) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 1026940572277702746) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 1008926169741606984) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507191877809) (lf 127553415413782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 3288473609) (lf 3288473609)) (node (lf 12349489316) (lf 1008926169741606952) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955624935450) (lf 909809595953266710) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 136904835801273) (lf 114362497417248) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139159) (lf 1116998270033264704) (lf 14564139159) (lf 14564139159)) (node (lf 140750441922744) (lf 9150620983040286703660) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490649) (lf 936856483759947784) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 7969786166841337839658) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 10469572648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107553867) (lf 1117009263874179130) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 114361558466572) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440973) (lf 972885284402954308) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 972891881875374148) (lf 548875)) (node (lf 88858040197222780681601030) (lf 100066027700278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 981890277923422272) (lf 7449862223) (lf 7449862223)) (node (lf 16040681643) (lf 1071984264059142156) (lf 16040681643) (lf 16040681643))) (node (node (lf 1269899) (lf 10470121544) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1116987273641295912) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415303) (lf 8412697198885266473044) (lf 135804250415303) (lf 135804250415303)) (node (lf 811091) (lf 936859783234404374) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1008906378532012043) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 9150404810258172526636) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 7305577260705321746440) (lf 6510321749) (lf 6510321749)) (node (lf 17249018049) (lf 114361558663204) (lf 17249018049) (lf 17249018049))) (node (node (lf 981870491076804746) (lf 1035944471588290644) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734143692867) (lf 1035927976699035702) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 972881984928546864) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3375473) (lf 999917878491463768) (lf 1335443)) (node (lf 1333091880732508168) (lf 105563585839168) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1080987069898670224) (lf 8486466149786613104704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941677) (lf 104465953882132) (lf 1941677) (lf 1941677))) (node (node (lf 90119) (lf 136349911810055) (lf 90119) (lf 90119)) (node (lf 62126769446953) (lf 105557948629032) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 8412724221582542372950) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 909831588668850202) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 117653516009483) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 954857684640268332) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 828752500516749320) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 9150566945342316298294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1062977070778040516) (lf 6272586616372495335436) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408183) (lf 13960200376) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 136349911810120) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 981901273039798344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 1044943975133790228) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 136348502523944) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 963886874261880872) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272279) (lf 8855473103149164445786) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 114361020842016) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 105557948629003) (lf 12282159251) (lf 12282159251)) (node (lf 105565935485086) (lf 8855401020266358947884) (lf 105565935485086) (lf 105565935485086)) (node (lf 1004422578034032798) (lf 882806691161735176) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260687) (lf 8191237165519779430438) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 116553870278714) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777063) (lf 936839991353720844) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 127556906319946) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1026943870812586080) (lf 130303739076749) (lf 130303739076749)) (node (lf 972894631594852500) (lf 1117012562409111624) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419314385) (lf 828759098526138390) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14026940557) (lf 1008900880973791243) (lf 14026940557) (lf 14026940557)) (node (lf 12349374612) (lf 1117012562409111592) (lf 12349374612) (lf 12349374612)) (node (lf 122610379350171) (lf 101166881873968) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531562716496056) (lf 15570960416) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139145) (lf 117657073008712) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 936857583271591944) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244315) (lf 909831589742592042) (lf 3244315) (lf 3244315))) (node (node (lf 88255274378863047984037892) (lf 125354795368488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 1117010363385823290) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404901) (lf 891817189219811340) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391829) (lf 972886383914582086) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 8191327254005001420868) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1026920781068402742) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 1080969471201968192) (lf 16040730831) (lf 16040730831)) (node (lf 130857723052202) (lf 855774099086278676) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 9887652990688889487364) (lf 117658214260822) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 981884780365135912) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 8412724220483030745172) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 1071971070590697494) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1026915279751823404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 1044916486537379848) (lf 14832853205) (lf 14832853205)) (node (lf 1157561459784024256) (lf 127556100849700) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 121506572181645) (lf 1117009263874179083) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704851525) (lf 8265096208204882935862) (lf 5704851525) (lf 5704851525)) (node (lf 59930162520133) (lf 855765302456254476) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244331) (lf 936857585955946544) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1071978771064406110) (lf 1089541)) (node (lf 10994466657705893576714) (lf 1008911880117026880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 8412697187890150195264) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 882809990501924884) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 3892641803) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 1008911876090232872) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 8486529212276024311894) (lf 66526963769431) (lf 66526963769431)) (node (lf 974935) (lf 936857584479551514) (lf 974935) (lf 974935))) (node (node (lf 10537312389) (lf 123151745237003) (lf 10537312389) (lf 10537312389)) (node (lf 1414163272303001626) (lf 1026915279751938092) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376054863) (lf 1044925282630533128) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 9150593966940080570422) (lf 56629748359235) (lf 56629748359235)) (node (lf 1062977070777794724) (lf 936833394283855884) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3391803) (lf 130854635896942) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 1035944472997576788) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933972254741) (lf 1080980466318344264) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723697200) (lf 127557308678164) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 1695903) (lf 819749699509993516) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 1035944469373550632) (lf 1466531) (lf 1466531)) (node (lf 16711885013) (lf 9150612004428334268512) (lf 16711885013) (lf 16711885013)) (node (lf 206716307144792) (lf 13960151072) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14429905047) (lf 963875879145439243) (lf 14429905047) (lf 14429905047)) (node (lf 175926223011888) (lf 8855419034664868462636) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690018337) (lf 999900281473581064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 1044943976341749798) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 125351037042746) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 7453250294686092181516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 117656804573195) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 1117018062383415396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 1117015860944044104) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107210014928) (lf 882806692101259286) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 936845489248239752) (lf 1116987273641295883) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1396146124410372118) (lf 1117015860944044072) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245066907) (lf 111063426048074) (lf 122610245066907) (lf 122610245066907)) (node (lf 761917) (lf 7305658340891777351716) (lf 761917) (lf 761917))) (node (node (lf 972878684649324680) (lf 126452897726536) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6644359235) (lf 864791188845625398) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214430691536) (lf 936859782294880264) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244321) (lf 1071971071932874794) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565667) (lf 94568469446700) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254456089526340) (lf 1080983764853276730) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1117024664621465828) (lf 936856484028383244) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178841) (lf 118761216000088) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 972891882009591878) (lf 1335429)) (node (lf 1035927981531652230) (lf 10469572666) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 8265096213702441074752) (lf 14966972615) (lf 14966972615)) (node (lf 7584194661) (lf 7305658332095684329492) (lf 7584194661) (lf 7584194661))) (node (node (lf 6346382602072256233604) (lf 123155772399712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1116992771199516712) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 9150611997831264501844) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 151738241949700) (lf 1116992771199516683) (lf 151738241949700) (lf 151738241949700)) (node (lf 9076653869361651826838) (lf 7822284272944942678060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 936831194992132104) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 7969903257133114802212) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1008923973335646294) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778691653) (lf 8043744286519220420662) (lf 6778691653) (lf 6778691653)) (node (lf 13134604257418382180388) (lf 936830095748923404) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375405) (lf 972891880533196848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1116998271174115392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 8412724209487914467392) (lf 14698586323) (lf 14698586323)) (node (lf 7584210991) (lf 127556100718612) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187979) (lf 9328721960) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 116553870278696) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 9150666042126304673878) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 114360215437344) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 126450682773515) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 8265096202707324796972) (lf 4362575931) (lf 4362575931)) (node (lf 123710025162959) (lf 936839991085285384) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293663) (lf 1117015860944044039) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 105557948629050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 104463000141836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522875) (lf 999906881764573252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1008923974744932438) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726246480931749908) (lf 1026938369496236104) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 1044957169273520148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140957193) (lf 94567060275244) (lf 1140957193) (lf 1140957193)) (node (lf 12416606373) (lf 1008923970718318632) (lf 12416606373) (lf 12416606373)) (node (lf 52232909905947) (lf 9150666049822886068324) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775456473) (lf 13960200224) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416376981) (lf 1026926274868150283) (lf 12416376981) (lf 12416376981)) (node (lf 141300197744825) (lf 8855446056262632734764) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323098144) (lf 891817188951375880) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162391) (lf 8191327237512327004198) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 94568469332008) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 963886874261880890) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407143297191) (lf 936845488911941644) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 1071978769453793374) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205152083120300038) (lf 94568469331979) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 94561892663336) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1080990361923141704) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464106941382832) (lf 127555698081814) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5570207763) (lf 100060390408199) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362191382) (lf 1117019159478976552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253867162) (lf 6272523563778688778248) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1941725) (lf 7969759141945038684196) (lf 1941725) (lf 1941725))) (node (node (lf 10404224882845061103626) (lf 136347495497739) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 8265006136212335362102) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 1071971069651173384) (lf 6778806307) (lf 6778806307)) (node (lf 3309861) (lf 114361558761520) (lf 3309861) (lf 3309861))) (node (node (lf 125905692565637) (lf 981879287236476972) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285399777292) (lf 1080987063388209210) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 136355549880550) (lf 936857583540027404) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391835) (lf 127557845893208) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 1044943978355015748) (lf 548869)) (node (lf 30239724216359) (lf 1116987276057837612) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 1117024657037197370) (lf 7449731147) (lf 7449731147)) (node (lf 15906463915) (lf 127557308612620) (lf 15906463915) (lf 15906463915))) (node (node (lf 352267) (lf 10470121530) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1008900880973791272) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 8412679184486756958292) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 936856484699471894) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 963870381587218443) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 6124985639985762959368) (lf 6510321755) (lf 6510321755)) (node (lf 25636487262) (lf 7969786163542802956324) (lf 25636487262) (lf 25636487262))) (node (node (lf 711654513434574986) (lf 981901273039798283) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 981884780365283382) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 882809992380973104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1044953874094030918) (lf 1204363)) (node (lf 26940786647049) (lf 125354795368506) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429430990) (lf 8043744292016778559552) (lf 131956429430990) (lf 131956429430990)) (node (lf 892973) (lf 7305703368091958116372) (lf 892973) (lf 892973))) (node (node (lf 139275) (lf 126454307012619) (lf 139275) (lf 139275)) (node (lf 62125695672361) (lf 125351036928040) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 8486484176279750525014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958549) (lf 104465953931290) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 9328721978) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 8486367059599694495788) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001999) (lf 891787497707929608) (lf 53332690001999) (lf 53332690001999)) (node (lf 3318163) (lf 855780697364103206) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1080981565829988363) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 8412697182392592056374) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307766132901) (lf 855766401967898636) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244337) (lf 107764891713604) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 125354795368520) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 9150620994035402981440) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 936857584076898324) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 126452897726504) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 126450682888232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 8486529214475047567450) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781943) (lf 104465416192032) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 136348770959418) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144030826654) (lf 8265105209906579554348) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 936845488643506184) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 127556100866086) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1035953267949748324) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1026926274868150330) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643239) (lf 7969732107153134878732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473729) (lf 999907981276201030) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1035947771532460122) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 1026940568519524424) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 936838892513165334) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288604689) (lf 963864884028997643) (lf 3288604689) (lf 3288604689)) (node (lf 12349489300) (lf 1026940568519524392) (lf 12349489300) (lf 12349489300)) (node (lf 12765561280206010400794) (lf 114359545012250) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315186392) (lf 127556636950560) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12416360585) (lf 116553870278667) (lf 12416360585) (lf 12416360585)) (node (lf 140750441922736) (lf 9150666019036560490540) (lf 140750441922736) (lf 140750441922736)) (node (lf 141302345490641) (lf 7969876220142187741192) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 104465954062378) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 116558702215208) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 1008923970718318650) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076843046387410583718) (lf 972878683977744396) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 999906882167226436) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 999913479639646276) (lf 286739)) (node (lf 88859811084653856798556166) (lf 954863187030343734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 1008911876090298432) (lf 14027448523) (lf 14027448523)) (node (lf 15235375275) (lf 7231799298206673846292) (lf 15235375275) (lf 15235375275))) (node (node (lf 1400971) (lf 116558702633044) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 100059450884136) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 8486484175180238897236) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 972891878788366358) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1008906381418037302) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 94562832302124) (lf 105015642742935) (lf 105015642742935)) (node (lf 794717) (lf 936830095480487944) (lf 794717) (lf 794717)) (node (lf 17248952545) (lf 127555698196516) (lf 17248952545) (lf 17248952545))) (node (node (lf 981871590588432522) (lf 1035944469373550603) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530236715075) (lf 1080963973643829302) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859779) (lf 6272559594774731063308) (lf 1859779) (lf 1859779)) (node (lf 3522857) (lf 127556100948016) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3408241) (lf 127557846040664) (lf 1597587)) (node (lf 1333091880732491784) (lf 954868684588482624) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1080987069898670224) (lf 8855401031261475225664) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177957) (lf 114361558532116) (lf 16175177957) (lf 16175177957))) (node (node (lf 253963) (lf 136349911933048) (lf 253963) (lf 253963)) (node (lf 62126769446929) (lf 954868679756480552) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603593) (lf 8486511197877514797142) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147479) (lf 114361961234458) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220741) (lf 119852807700491) (lf 1220741) (lf 1220741)) (node (lf 2039993) (lf 963864884029227052) (lf 2039993) (lf 2039993)) (node (lf 6376087639) (lf 855774098280972296) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1044931881713664038) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 125358554259588) (lf 8412724203990356328502) (lf 125358554259588) (lf 125358554259588)) (node (lf 1062977070778040484) (lf 828747003226963980) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424567) (lf 118760007991384) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 981901277469032532) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 1008922871206674504) (lf 1744981) (lf 1744981)) (node (lf 202317723713644) (lf 936859783100186644) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1433735) (lf 136347495235595) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 981901273039798312) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 9150621008329054142554) (lf 16711885015) (lf 16711885015)) (node (lf 1693419988264583256) (lf 972874282441244704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429642899) (lf 105562444988480) (lf 14429642899) (lf 14429642899)) (node (lf 864796144030826654) (lf 9150548925446248644652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 936857585284857894) (lf 3293455) (lf 3293455))) (node (node (lf 3422904355) (lf 1117018061242564708) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575865442438) (lf 117653516124218) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288199) (lf 828755799320117260) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 118761215950936) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 1117015863360159840) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990909030104334484) (lf 1026943867054456904) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419314353) (lf 855780696290361366) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456905) (lf 1008900883859898412) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1026943867054456872) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 104465416757296) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058409375531192) (lf 130855843250208) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 101165137297544) (lf 123154362794056) (lf 101165137297544) (lf 101165137297544)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942040) (lf 7969885227341442498568) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277083) (lf 7969876238833885413418) (lf 3277083) (lf 3277083))) (node (node (lf 10773348921001831055364) (lf 131951865233448) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5033730061) (lf 1008926169741606970) (lf 5033730061) (lf 5033730061)) (node (lf 136904835916005) (lf 909831587729326092) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 999907981678854214) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1044953873959813188) (lf 1106053)) (node (lf 819750800901554310) (lf 1080963976596946998) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 1116998268757803072) (lf 13893198023) (lf 13893198023)) (node (lf 129757540335786) (lf 936838892378947604) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 86321394720901) (lf 117658213859339) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 1008906378532012072) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 8486511196778003169364) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 1044953870872805398) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1080963973643681803) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1080958476085575724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 8781316786604770230280) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 936856485638996004) (lf 3162371) (lf 3162371))) (node (node (lf 86321998758028) (lf 1117009265149542484) (lf 86321998758028) (lf 86321998758028)) (node (lf 6778593349) (lf 8412670160794827784246) (lf 6778593349) (lf 6778593349)) (node (lf 13134604257418382426180) (lf 7231790286609372577804) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260715) (lf 7969885249331675054128) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3506545) (lf 130857454665838) (lf 872488965)) (node (lf 11745468587) (lf 1026926278626541632) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 8486484164185122619456) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 909831588266197012) (lf 7584211047) (lf 7584211047))) (node (node (lf 647199) (lf 9328607272) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 1026926274868150312) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 9150611998930776129622) (lf 66526426882121) (lf 66526426882121)) (node (lf 974903) (lf 972891879056801818) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 123154631229498) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414163272302936090) (lf 1035922479140896812) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 105784551419033653416149022) (lf 828753600028393480) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 1026943867054456843) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 9150611981338590085174) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 7969687071156861091852) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 891820490707484740) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1080980469271363668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132995510293) (lf 1117009263874179144) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 1071971070456479764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1695919) (lf 94561892663307) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 1080980466318344232) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 9150621011627589025888) (lf 16711950553) (lf 16711950553)) (node (lf 141303956300009) (lf 15570763808) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118209782145171) (lf 963875882702389312) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223011872) (lf 9150566939844758159404) (lf 175926223011872) (lf 175926223011872)) (node (lf 53332555800609) (lf 127555697967112) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 972891879862108198) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 126450682888250) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 7969759128750899150860) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 127557845844056) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 126452897726475) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693858444) (lf 1117019161895043174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 1035953265466703944) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014896) (lf 114361558548502) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1204243) (lf 100059450884107) (lf 1204243) (lf 1204243)) (node (lf 1396180759362289702) (lf 1035953265466703912) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610245001371) (lf 122058542325854) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711431637323710524) (lf 936839992964333604) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118759605059720) (lf 126450682888203) (lf 118759605059720) (lf 118759605059720)) (node (lf 13356277955) (lf 7822284278442500816950) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 972891877848842248) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 104465954111536) (lf 3277089) (lf 3277089))) (node (node (lf 15369281699) (lf 864785696924631084) (lf 15369281699) (lf 15369281699)) (node (lf 1495245658788495372) (lf 1117012562409111610) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1117024664621465828) (lf 7969876222341210996748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227993) (lf 122059750883422) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 999913479773864006) (lf 1597573)) (node (lf 8486322024707295297670) (lf 116558702215226) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8412670166292385923136) (lf 16040714439) (lf 16040714439)) (node (lf 925805) (lf 936839991890591764) (lf 925805) (lf 925805))) (node (node (lf 702640716170477700) (lf 123155772080139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 105557411708968) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571270) (lf 9150621005030519259220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 855775199000576026) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 1116992772475125814) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 1008927827197329564) (lf 1044917586049024008) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227907) (lf 972891879727890468) (lf 3227907) (lf 3227907))) (node (node (lf 120956816359564) (lf 1008923970718318603) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042021381) (lf 8265105215404137693238) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425541) (lf 7969660049559096819724) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391789) (lf 127557308907568) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 116558702215240) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 8486511185782886891584) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143398363182) (lf 936856484565254164) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187975) (lf 117656804573224) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 117653516124200) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769417) (lf 8412724223781565628506) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 101166210138144) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 126453166161978) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124077) (lf 8412670155297269645356) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 1044926382142177288) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195149) (lf 127555698212902) (lf 3195149) (lf 3195149))) (node (node (lf 1297071879269629968) (lf 1117015861950873696) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217821732469624815622) (lf 954868679756480570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400238163494748198) (lf 114358604791820) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3350935) (lf 127556503666756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1035945572509204566) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 1035945568885194824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074417) (lf 936833394954944534) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731789) (lf 94562832187403) (lf 2214731789) (lf 2214731789)) (node (lf 12416606357) (lf 1035945568885194792) (lf 12416606357) (lf 12416606357)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956185305) (lf 15570812960) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860629) (lf 1035933474257109003) (lf 14563860629) (lf 14563860629)) (node (lf 141300197695665) (lf 9150593961442522431532) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212121) (lf 114361961086984) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 1044957170481479718) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 100066027552808) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665352) (lf 981901273039798330) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 135805189808295) (lf 7969786150348663422988) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 130857454469230) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 94568470110252) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 94562832187432) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 1117019159478976584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818463007429755056) (lf 1071957876451164182) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812127763) (lf 100064618414134) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 1117024657037197352) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 828739306377019400) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17181802716) (lf 828759099465662500) (lf 17181802716) (lf 17181802716))) (node (node (lf 10404368998033136959498) (lf 136348770959432) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 8412580088802280210486) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 8191327221019652587528) (lf 6913024035) (lf 6913024035)) (node (lf 3162407) (lf 972878686393663536) (lf 3162407) (lf 3162407))) (node (node (lf 15369281669) (lf 1008900885000749100) (lf 15369281669) (lf 15369281669)) (node (lf 1495254456089477132) (lf 1117015860944044090) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 136355549880548) (lf 7969903243938975268876) (lf 136355549880548) (lf 136355549880548)) (node (lf 3473755) (lf 127558248546398) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p36507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc2e983cea33f1934215434b8d460d2a891d123017546760799198a3371f3c3efc8530fbd4666047828701b1465e15f80d8a32b16a488ac05d07511d7688a875ca24b02ec8928144a3270c3c1a85191882615328c7c0c505951d463a880baa31b018c0a2518b8182031c04f47478e8e02ea882d105041d462609c846e907b216441e8692a30f19c4165512d80c6088c01d80768f4f451c3d3511180c601e439bc73710821dd40e047878382153c214420d81c6089413e820c8ecb0c8418c420d80c61d944038787041a003c00291108ecb018c39d87652259448e8918210a30b19c416351838ec21db288bc0150176445c38d47d78f7e1f5a3a4c749017546063aa8118a2ff03ac161517da29206fa8bdc1d3223945e68a38740a1f301bc87c517785160d328bad15f22e708a43c6884aa2bf1a8c8af5171867a0d528b7c1ad21920cd48b6c8670f6b21643da4797904e1e5a3ccc29506991d163cc88070e8945ae0758267058544de04580eb04ce44da8b4c8470f89459e0f382eaa2cb0a2410b51638da2458637b884510b2215a3c6c8350f191cb639687f0a1f30a2487c515f8d561b428aec32b05c9456e43387fd90b21ff2879c2ad06a91ece8a987b310ca43ca423c849108d1d3e3a780ba8fdb21643f6515982560b9a398c3550e621eca8abc6b50a521c128aac1b106a1454e168833490c7219443190c88eab1d544298734a2a3105406c514f8842152238cc0e90e311e4e11a80bb222e1e4a3c8c8510f2145362ff85e2a29707342dc82128f0721043c151498eea451e4208736a27f019c112913ea28b019405d91250295450e43287b2a28303541a8513f807201da39fc8530e7d41be34986f720de20ea89ec70522771bdc8378862a2734154408513780aa0272898c08700ce073489882350f02214c3c95123a2461e0a3bfc06722611c9e070824b05651c66045804b0139001e3bf87870e321c9c39987d5000d1d2e3a580ba800f001c03d513581760ef43a587d190821f42899c787100e1f52898c1cd041d44be1b8847d078544b603b8003028544ae027908aa253024420780d8a24f449405d47258e4a02ea3b0c8410ec144963b0912390821d2a392c7250e991ea639387a8800f001c1de512190a21d72291c0650a45447e03b910181764404399511d852a01bc18182168ec7209c3b747258e4a1d8c0a1511b8352050a88cc8510efd1dae429876a8f9b21443e6511790a61d2288ac7190e431dc40e0418b811a062a38ec0c10585148e07f80bb0e8e1d243a587190e3a1c843b8876b0ec207040bf85230289444e3b188270f0944460a18077221f1d744288732a21b06fc08c910b8ee644264298754a20f1c9c3c351058f0e02ec393874ea2071d0439087570231063e046810b031d1e9615880bb0f4a44064288746a1ff03340678350a1fb03040618350a1f701bc14a90f983a6085a419c06f052a074c10c472b8e5620ca82bc6ab0e06415c36750f780a241fa82cc08d031d0d2e355905886930d2c06983488f6303541a6472f8e5e1ec287ac4c70dd5077e0ee81df0d411cb6396884ca1e71f041ab50f182aa0c6a864c6ab0e091ca686487b28d73211c39487c506a911fe35c83b908fd43be16982e6a1db1b0c19186eaa18f1c2486350eba13e00ca398c7310f8143a61568b60a1cf075402a8200a1cb10ec26390d4a1c71adc38250e18f821eae43287aaa1bf0cbc17350dd8ab21fb442c8808a1b704b40cc50d98876132486bc51d21ab04b423550d381ae0d3a868c32b02660b9a867c6c1099e1c34866c32d0dd520fe41f86928fdf21243f750cb9002203c3dd47fb90ca1fea864c8651085431e2f886e6a18b1ca43d782f88fe721943f950c385820ae406c46578cae1bfa860c291047942fe380864f217b218c432882c8863156442388491015109e21380c5086142ee35b82f6a1731a9c257843508b142de00d802f074d42161bf9084a16b1c2c37750b3818203142a450b180e20f2c36283c8a15f1f4c856c8270ec542ae1e590a98b8a173c35050a78196034401950a58c3a428e352859d21431bdc40a884910b5427e0eb81d90d41128636284a100e2105c1e5509d80e2105c1e4509b8d82151284cc6750cfe0a3484bc42101b14256084844ca1271a5434d84a2a1231afc376508f882610ba846c06b01de01fa845c06b00fd422608f81f30065421e146864aa10b024420b83ec894f129c34b84a0a107159c2b086fea0f702441bc907aa10310442a3c07106ee0f2a2a2c54701aa151283fc06b01e201fa83ec06b08220f2a83dc40f07d941e620883c8a0ef1114223869f20e60b9283ac6f706aa215c42c87c2a0e707fc0fb8032a0e3138437b87fb20df219442a506d83b608f2835c6a30da21664834c84510272164409506784a6419637b87a1106a2172831c69f0d2e06bc0d88318a0c31a7c09a82e6a0bf141c271505d8212044c0cc505b8d461aac2f5863520b31b443819057908641564328862a0a71c2c194905189ae1baa369c6a30d621b4a827c43f088200ca826c62105521952825c2d120030cf41994f45a0023fbc2dc8f44a093076c147821ea08f187c28783f4a08b411425a84b7181d411660584bf1851410e8218b85097e2e7a821c4b5096e2e22820cc31188212cc60b503f85521884129503d841208a2367c6a30d9d) (ReplayFast.packedGroup 6 0x49be284926ea2d345a41ab528f867e24f2946c13905d54a2e31486fea5130aa412b52878f421ee2301c6030dfd4a0e04280890a0a144c28c9282a50b0214044851d0a2e4a0e4d8926f131d4a0640084e6a4ff05ac0cc527d8b0616ba93dd1610d9d49e6044808307f549de0f488c8a4eb104c21280d8a4e71c4c37f527185a20cea937c43709cd45561489154a4db019c3ea87d1220e49ae3a5800b041d49a604484070e8d499e1bb83c8a40f06fc9038094a4cb015c04f52638e7e1f3a03dc3bd234601ea930c27f1bb5052e032847d109242bc0a5473d807e019406f8095107e448439e525f8b12184292ec51b033d380601e83d5077a468c03c4dfb9c0216e46fd525b85160d6c8c345418a82110c27d5259835e042c0c345738ae61bec2b65257812a481c0e052558222061a929c0ef24a30144845524f86420562926c4430a2614e427d524b84020b5417351f786ee12648fb51fd8c5647f2924c2c701ae10aa923c56b0dfd491637e856ea39716448e545d58baa176c35052438a3a1bfa920c38307021a8291fd089074d48f606b842ca47710441e5426b84d6028291cc35f0dfd48de21b84e0a46b03041a3523381d6484a918c2d305c948be163922d8e220d928c3c0f3230d48ae8f18200a45301b40da80d8a44f19bc37f50e1a1c20d52912c0530141488e1ad8346a443160c2d6521f8096027a339c3770b960f2a335c6730cd61bfa90ec0d70851484e02a9212a437014c04f521985860b2c3188274a42f09a430b869d05cd485614581b9234d484e13380a0a12f06e484b52118c96483e2c48616a41b0db41dd520b8c860362904c10302b1473e0da806d239d481e39f8772a40b42241d55203806e45f2900c5110ded47fe21091daa12f0a6484b51fd8b06185a8fdc5890bcd47e63148616a3ef10741e451e1a3c204623a2c0e7007e090c3a251f5806e01da889c1452226084a8f9c145215a00528f8c411085147be33686670dfd47b606180c1069947ae0768195013d47a68a18854a3cf0c7c1a851e586ee0e9a8f1c031075147868908752a3bf11f40a547218e8e1c828eec4550235476e14c864aa3b305148c1817ea3af0bbc1a351d5892a21628e9c41f0a8d46be3168270a35303a4895518d85320d328b7c0550141452e850859aa26716a41d551318ea604620a1c0ff03461d043a187610eee050c0df82ef225f0d4c1a35103a2060252891d14700f9446e1bb83a8a20b03b40504745812a1d1411a50ab8dee1f241ab508986fa0dec350504580aa09b4050504180ee443c88d503f85320d3a432c85b101a156218ec7e910b50c5618a86990639218689983bc8a4706ac291485f80ce441242ec0672245216603890aa90af06a48b7400780d2001a250c4a10945214e097908890a301a48a54849880a44ba420d045208120fe0d291ae906b01c48d4482b834a4632106c1a5041920a6140913080f7018c03d407780c601da03cc06300f101f6031807c8b371a942cd417d810a05f211ac087046905fe042817e877f01a41df43bd80d20ef204ac08301290eee03483ba878701a41e143c180d20f02109c0670425083e033820e8423019c108414b80ca052a0a2c0650289051e0328146829301940a4414380ca050a22fc6a708bd1176353845c88b71a9c22d43e781120f9a368c6a30da11b5635186d488b31a9c22c4827868240fa2cec6a50b39165e35285968b331a942cc4823909220fa40fc849103d1f6e42487da8f5f21243d7478b90921e2a40ac8491029203e42c88568fc721643f1479f90b21e7a38fc8410e3d1fde42087f68eaf21043ab474790a21d1a38bc8510e2d1f2e42888228f931f2c3e447bd8f961ef23d1c7cb0f451e3e3e5878e901b203c4064801901e20023f8c80f0fe11fa640787e8904320d441047e7906a1f9a3eec8350fb9205e41a88168d272194349481d90ca20723dfc7bf1055201e40388288efb201c3be47f9904e1fe23bbc8270eed1c6e429871a8ef7214c3bd46f790c21bda42dc85f0ded215e42b86f690ab215437b483b90ba1bda391c85b0ded1a4e41d8692802b1c8c00a471f8e3e005238dc71b00291c5e38b8014a2fb038c031917ca23703fc032911aa39b068c8e651a1882246828b2c06f22c9439628e90e4a1eb1b0487a50c1811e430283cc07120f10fb604883ec814b022c05240a18116028210bc06f042d087e037821e843701bc10d421980de086210ec06f043908f6047823ca0db023c83643cb80e20f2a0acc06d02b1027e045809e813b022c04e40a38116028a0c4c08d0311061e0468186831b02340c643cd80e20f321e7c071079d0f2603883c8a18f1afc863509d86fe4272846c04f21194746078912aa09301bc82451cf853245428bed17d00ed473604280fb02f9472e2c78032a3931c5437f513f807203948c0913e8f4320d43d051c781ca44fa8e2c6c10dcd470e02580e9211502ee04580baa383030c32551bf8b520ea28dec24103d50f4603883d0a377092c0f551b9888614023cbc62d04e51dbe3cb876ea36f1bec1b151b58a522d128d9c15b05cd1da64288768a363020c070824b008202528d7c0f9028546b604681b3234d46ae08280328e9b074c10040bb847e028203fc74d0175008e011801d00fd46a6079841101b1469e07991a5882603623acc8270eb1468e3e68732a343)) (q (ReplayFast.packedGroup 6 0x42341b453498122023c3129348a69b1494271534b812202348dc5349a3fa244a9a3c6fd0335243e48184bb121d4d16045808d0a36066a9a1c08b011a4d060958196a67f1cb422d533d910e04ac443808b011a065a99dc6c10dd54ce64118868a66f032405e82c6a66b1cac41d52a1a5421c8a999c7ff08b14cc6351927aa65f0a3c0ed8218a65b0a24993532b80ae0282994cad3072e2af20f0c1e103c61a82993c1d30431466e20183710786466c1f3532581e610b2991c067038e1c5a990c40706e216e41e1531f81fe449298ec089080a1d1a98dc5551af14c6611181c703d54c5e09782eca62b03ac12f80a0a62706c40c353118d661c0a987c41f079d4c36338930b882210aa984c28704ba4c1e0ea823ca60b1874947486390c6210a981c59d20d21b4217ec06d05f9435628d84c5087643524b8c39d072a25c2980c6a322c31b4c1a09160a5ff194497ec72b10954bee8ad84e2a5f30fb430c42fd80e2129a17ac2f50d160bf2710c27d04fe38823cdc7bf0f354bde14582c2a5eb0a2c1a75179a2f202528eec04723b94bce047829101b14bc614a82168eab0f6422a875500f14bbe07c80ff1b0d1d563aa811aa5db044482c51838e361cd2892c065224905f60d4817d23060512975c05d00654ba62c592e78d8e1a82972c0d7018a008c10c52e3835e042c0ac52e1883a0f3a3f2c4170fc9449e0d2912702910d1e0d88291068d0b3607580a0858b0b3406182c4a53b4a7436952df885615c296ec28b06a14a969528368a577135c85a52b7885615ca952d2150ae94a3e2bc8598a4f341548ab502b903a2042805c80d10d93dbe3f788689c07135c6ffc51b0add275e197836493a31c3437f49b98a321bfa4d8c51908d1263e36185f312bf1c2437448f3888613f2453c105030d139e34c90de84cb229c13288f31362139c4eb895f09ae26e24afc4ab010a0224283852509ca1ff495248f38256139c4eb88f312be26e4286898f09aa4b3a4afc8f309ce275c4e292ba91e7145c27389d711e6274449ec709251523ce28b88f3127a1bfa479c8f312bd271626892ce92bf186c93c48f38c361f9c31589c50c5a1a9494788f2927b139c4eb8085010e1c344af861f24f21f848a1893d1bef0cf419b49778842192a464c40f01da10b23f2c37f0795099695b826487f71a9c288883a87ef1c2437f43af8c5e19fa132c3fb04ca0fdc31583a5874a007c1d743f784ca25dc1fd898f0fca26e425c83f709ce275c04188c925b61bfc38484271c0523264bb83fb131e1f944dc84b907ee139c4eb80890dfe1c24213902a84cb25dc1fd898f072a25dc1fd898f0fca26e446484b907ee139c4eb8083010e37dc7b782650dfe1c24213900c919325dc1fd898f0fca26e425c850d07ee1a9c27389d70112021c47988c9138a0e643128dff20163dbc30386ff0e1a1c244af89d125af0d04154927790763c7639586549bff37fc46489c512ee0fec4c787e5137223cc25c92770106371c02b83ae919325dc1fd898f0fca26e447984b907ee18ac96b858311923c746ff85ac9193139c4eb8083010e17cc4e888c90c420a9c32a82550f3e20ba6ffc05d12ee0fec4c787e5137212e40448083074e0de46ff910520553c7604480831b8e3c742da92db80ae4b661bc83a6a5af079c93e81e709ce275c17686e10dfd4b462f9927c8fcb25dc1fd898f07ee139c4eb870b0fca1bfa4d1c69d0b651ffe3f8885a8fcb25dc1fd898f07ee022404287ff24de26c428884e713ae1c2c041861b072a0ff43f287ef2172268c958c5390add4a3e947883aa50b1c2c37f47ff87f6263c1fb86a70a22200427389d70e161bfc30d862d2562216a219c32f0dd50fde28283f7250a229a1fbc5050112020c3ff87e7072a0fda1fdc4e713ae02140448083259e26c421986fd0a0a14644dc84e50ffe1f9c1fd83f70c46187c1c589c513a2160c2f985ac88674b3c4d8846b087610cc4d188010d6a14bc4368704a59f145421e846a89cf139c941c84522bd139e27389c50c464b4496789b90e1e1ff4941928aa59f143c968862925ae1a8c40786ff0e224b3a96bc7e325ad4b463f184e7138a274430e92d125af141493c52d58fda204c2cb868d08b14b4627389c513a218743f192b70112020c968898f25a714441ce83fca5a31ff43f18089010610cc237838b07f110ce0428089086610f421d89b113464b0629784e8a55710f423744e7a2be211431587b509ce1bd495544e7a2be21143fe84e713724a0c42386a325821c8c37f8713259f257c19e893ca59707ec17544e7a2be21143fe87e3256e139c4c792cb072a25da966c32b05d94b2e95b915f108a1f8c3fe84e7131e1434044808307ed4b260fd85ae89cf021404480830a1e139c27289b10a2a11bc1c583f6a58f055436484a8a58b1b2418c52c3887611b2960c61f255e274295fc43b08d54af616982e8a57714444c752b98d92055418c52b78256229a955d2ab12794ad629084fca567211c36852b1a51e23ca957c70f0dfd4ab62c18610a55702140438336a5531c4c1b252a78fda14a4952c8090ab1139629284e489cf02140448433087a139c4d852a38d561fc442686cea5431fbc22d529f8d561b3c94ec84325374154382529985220d3294bc8450d9d4a5638886fea527187c1fd52918b0e16140195197887a13ea15bc2b7232d) (q (ReplayFast.packedGroup 6 0x141c89e503b873e1c6a193c6c3064e224a81cc6330dfd3ca621a84589c030db47004ef59dea089c7944ef780de01ac69e8ef7044e3caa7eecfdd095a12e44b54fdd92de12bc4ce4fd5819a01c480e85b91fea40fc8184fa380e201b421d84a49cf740e48c38fa2931b0cbc4c6806b1fba35544c68fdd00da01c42538fd51f8e39ec1eb847912d53f7606880cd00e201b42a585490d82110c2524fbd81a23d7e05f842893873d7c81485b92075263626790ff0dca0344066806f0a963cf487f898d019a03442a586e500e23f448528fc70b723f724c6d0ff0dca034406684d5099e152c06880bf004a005c7e8842f0be217cc4ba898d13860eac1cc8fbca1ff0cbc9dc80cd01a2133c2a580cf21fe0d3c7d850ffa77243fc3868364a773033c066806f00da0c54361889306994ede87193b586aa4ece3e4886e9a9308846a453b18a3a0e9a9d7c25d05854eb628b86fea75701bc03593a99af63d6c1118f20a74f08941118efea74b18cc0fd93a393460b929d0c5810bcd429606880bf21494e7e00e8216a73b09f442f4007800e083a9cdc111020e06629ccc517033d4e5e1b683d307754e560e39393850a083a9c8d0a707954e3e20f83caa71b162430c538b8ba64c9a8c9c29523254e261bc83eca70f09fc070874aa70b13d482c538383be085a9bdc065035a1d3a9bac44526d30e1c35052d9817e02f41bc805b006519f627b90848cf319e437c867ca44b0bbc1a88d5ea41f06a48ecc0ff23b13f2e0bd83349f8301b403581709bb301bc10c802901b1274e42288130b2d271e21d89978d921a8249fc623127d25fe21f83a892870c84877493f872e165a498c6fd033648940cc492b8fd2206248fc5af0b5a017496c49198b0608dc309491590761f9c1ff491385ae049c17544e18a0e1494270431d8a1e0c74823490b8c4a0d040f482a504b5236626992ce916f0244047920e91670cac12488b3116d234614e865091973f046ac83d51f95231669b8f3307aa3cd2459d36326b622cc2fc8892916f09249b188b726b617da45bc0c90052085c1249363065622dc48c88cb11b2274a45bc2490122022c04788d1116e47f43168617118a09cc13a86150aee187414e81e70c6a194447c8598916f245412488b70da2211440980910116023c8fe862d0c2e271c13a85770c3a079c2cc48b7819200a410b82490656024404788d923fa22dc30e8912916f22dc048808b011e47f4316891304e609d414e81e70ca24c1447cc815106122de048808f0c6a22da468c0c90052085c19589d9123e234446cc2091e7d22de316861491571afc449c70d0dd1221e38684d50dd5092644988ab128e242c19588f90d621b4444386a311b24dd4422880f1286236406480bd0116023c45b82c7054e37641248f60910f24ac443893692170cac44988ab128e1a8c47c88d926ea242c498893726ee24ac422880f0116023c7b582491bd124c64498887a68a221a495c50d0a0e24ac9b4893092170cac44988d911f2032400c8029042e22dc4858209127e17b449d820103d2032406383511e15242e46c808b011e3c8c6e482431e4a19c479c48938656242c389889320a222ce06580c90122023c34a86bf26fd224e4859345112622ca485c8931156242c045808d26f622ca485c89311560cac4cb80cb017a00ac00c890b12fd4d0e0f4859ca4f736a41f78e86a407068c90151638d7e1ba2852c65d085d243e34f82e6921710a41d383951f712356265933a91571c344554893a686224c441489b8d5e12c493d489391aa4d0c44993691136242c358833f0d46142c8b148a1908a1b42449c8d52686228444948ab86560324063835106c9229682a870291270cac487889312160cfc35185110e46205442d87f10122023c8fe88a5073a1bfc31488ab214a165c0f389038d1a0bb408b845c9143235448193431142144c28286fd05a21ac419f86a30122023c4858893113610dc30b857720dd4e061ce8596a6e31fc422c53678c5e1bfa481c8d50656240c00c8029269204cc10082eca693024404791fc92170244047862523fa2292481d3431216240a487c0cb0192024404786f90e224d9a485c8930a1a12ec358833f0d464dc2481c54f067e1a8c045808d2692220c9be890f1206143442d87f10336065c28b811712154dfe30b86190c52192a9bcc6350e054db6320867691df203c472c8450da9235646a937911ca21fc358934511de12ec28686cf108a1fb49b65379811602349bc851d10fd4de69bc887ea6ab4d5437b536d811602340cd81970a2e045c9b688eaa6b7022c047863326b54d8e045808f057a4d8a9bec08b011a4dee28e9379827206729bbc6b10da14dd6048808f0c4a47f449d53738a32131495f49158d621ab448a53718c4e49ea6edc2470482376a9a5c0cb018e0244046934b0a9613fa6e1cdc304863c029b7c6a322c54db621b845a9217116c21b890aa6d302440468515087a140299ed33d2686009c063815926d20cbc459536b8be61b9a9b4c8b301960324048808f099e4cec37c870926cf484430a536590761cac32753638c6209ca9b0c83b102e165a9afc27326bb032405e82caa6b707ec13a533da6864cf409e888326b31ac416882f926a21b4289dd13b0e054d5e41d872b0ca54d4e3589352a18b431443453558f7a454a9a9c2f90d9e4d46397884ea69f) (ReplayFast.packedGroup 6 0x1c47218fc307ae3f3a1afc1ef00e20dcc1af8d331a2619bc810806b131235ea699c1ef06e60d7c06780bf0cd60b2a693d00707b2409a2b3c3d507ae405a1b9c52100e21bfc2b78fbd06e6344c9e486692042159c4c4c3d7205d159e72c8d1a86e73ef4035835b0ace262468d83310bd20dca68dc06b1aed26261eb8ff48acf3ef40389021066217a22adc52105fa01c4036806b1a4e35bc98d8d1b08ee26721b9c3d71af507be0f7855b06e634cc4c483d507ae159c6c190150ac240322b3cd331312156c1b985669a2f073442f45678ace15d41eb83d501a202fc37f8ee91a2e405a4c4c1ef0ab60dcc699856700e226246aa83d91c96400a6aac071203926261b980711aaa2624813477f85021dfa6aacd3307b2156c0f783731aaa15842b380711312401c37f8ee981a202fc9e4842a931334cc2ad81ef06e635542b089889cf7034405f842a932712dc25789929cbb08c48254d5581a202fc038902507b24014814901f1b06345a2b3c0cf00e21c4c3878d551cba39ec2b38f99230e40a273dc0711a263e5272ec70f0e26033c1eb8e5d0ace344c7ce4e5d9cf640b26aac70f01a202fc0378d5507ae3974774842b20593ba638980cf019a01b42b38ee91d1e0834177834f1fe939767ae85671ead3556038806f1aaa3d4c2b382f29aab08943858e5c9a670dcc2ad81ef00e201ac6aa8d6d00d635dc721806b00de0f4c69e8d6505c634cc72587130e1e1c2c6898d4704423976466886390c6457a725cd830ae9390e0358d509aab156c0f783731aaa390c05f80d10856392c05f80d108564f248414e4b9c963966038806b1ca735cc1e98d6a9c9715848f74e43817e0344215856100d647bc6c04d7f802e44146b8c6310dfd35a6110939c9aab01c40358d7f1ae20f4c6b48d551b07009400b8467074d35560358d831af2262606880bf1a2d0dce2ad81ef00d60dcc4c4856302d63552689c0cf017e0b2a4c4c37300d63cb40f7497192e20e5c4c443738ab607bc1b98d129c4f034405f8e1d8cce10aa1b9c3d5071601c41b985631c390dce03883729a27156c0f78d130ac605ac26993c71f7138760b58fc69a27344c2b484d31c3938867f3925b1f25387606880bf278e406468bd1ef0855344e0b58fd08ab707bc2ad812b1139342631a905686eb088c786437382d64f62179c07100de3d3a0f7c07103de391c035807103de392c03683730ab607bc179806b00e234340378e1d01a202fc21786711a12389a179c0711c9907be06880bf05e60f5c0f78e5b1caa39742b1842883df0bcc2ad81ef1f7a0dd47294d09844a23021bac3d507ae38fc72880d1019a0dd470b93cb22650dd60378e1f044623020f7c2f307aa0f5c0378025002e34241ba8e1f1c7e394470980e309a644cc1d58e170b2607ba684ce591c86246e012801709a60e9a1bac06b00da0dce2b1817085e701ac68a806b12360dcc1798d0e86e701b403584cd02e10bce239806b1a0e3412178c5b9050a1d2c3e883c300220dd41b9914505e60bc436786931085246e0358d1300da05c448d85631a1d246e03593bb1a25156e06880bf00d6153c2ad891b0852343a683c06d00d6340c0d280d1017e10bc0378d0700e234340308671214a342468b8e2101ce102c2dc8fa30786003400891249f471f4c3e890ad0e9600240a2491b8a9e246a7cbc5810b5d3d4634d8695094935266a48d3e9237156c7de898d019e03340358f511aee12fc25c84b3132626a47d186c9244a246a7a8c06b1e5b05ac6a84ef98bfe17f42c085b28bd3033c05f86690bfe18cc163455ba7a617a40b593e10bd24f4c7a883d71e5a1b54426884f101a1f242ad85590dea1414171806f1faa3be48f78f96a2fb15e42cb4f9781c601bc0368e8f1eae3c7c0d2803b038e01dc8be873306a644647cb83549fab038c06880cf017e01bc036842f1d1e3d5c78f81a50076088c0e3807722fa1ccc1a991191f2e0b2c7ce4f9780de3d5c0368e8f04fa083410782ef1fa93cb67a883d70bd24f4c4c680d1017e01bc796842f1eae0b8c78f822311993cb67a883d727c217a49e9898d00de0b8c4668ef99df2088c1138f570ce23cb277ccef91e3e08943388f069ea317a44c68f51097e12e409989929ea34f844c680d1017e01c4037901d1ea210bc3388f97044a233403893e320394f869f080d1017e01c42149020a7c30f5c9e985e902d6034405f8429205d17a606880bf27c210a472a45e58bd21a542f253e181a202fc03893e10852391a9f1c6d5109a20342ac850523dd4f86012801707aa0f5c7de8e3f075201bc70f898d0b52385c11193df919a1b542878430a7b736240d28d84a7a7034405f93d3085238ba9e9c06d00d605dc9e9898d09b211949ed53dd9f7e0f547e453db80e23ef49eccfc327af0f547dc53d380de009400b84c927a60f547de8f391daa3ee47e980e3075644cc2c98f0d03df00ec0f75133804a005c89953d5801a0f0a9e9c0711f7a3f0a0f7c1c7044644b439a877b03dd4f463558700a79f11cc2a553cd89ee15229e5c4c90a954f2601280170c5e0ea28c4c51d23114c7e0d4931ea78f009400b83a6a78b145437f4875a24a132443a53c3850a09f46ac865f1a8501ee009800500f54f0631785aca68718949a1447f886a11fa9dfc2bd06d14ef6035806d02dd4eee06880cd0a954ee60d28746a1ff)))) (q (q (ReplayFast.packedGroup 6 0xf5445f93c7202122fe072803900ee1cd48848733099a134c1ea80f900de01846aa835f10e222fc7a48ee1076e09f49dc4d5581ca00e403b87332232448407c806f278e0f547a48ee11e2e09f441581c70772083a6a7c44d0d41353668688629a7f1c2c2ba4d258a42218a68cc3571a2b1f14687c84722bd26360f781171f811d6e05f8025002e0ea4050898d0b2608fc3ad877d03d934360d6847d0289342e39a9109131b009400b898d074d33fe83d888fa59e0e9a1afc98d22650bce1258094828701c40a18ed305e60d7c7654527817e005c050435f80e23b64773925b1dc90bce0f7814306be01c40368e6101f201bc89f8ec2828701c4036888f02860bcc0d28e8a85e70d7c0f780e3007201c4037806d1e9e3a2c7ca80f9238e089413e87330e6e44842a7882b05e640744388526931b113c08d4143931a223c1af81ef00e23f0c67f807102863ad403880cf017e0b0c16586312042033401089811a0f145c82c498d911e0d7c0f7811700e201b4035816f131a3ad40a18cff86b63faa0a1c06d00e23a2c01c80cf019a01840a18733224233fc41f414380da01c4745806f1e9e038c06780cd017e44b478d82c304ce08fc6fe809502863faa682c6e51339263601080cd030d149e0d280f901c600e403087330e6a1ce4890874722121ddc415811b038211cc227854f0a4e263426c4d0383de045c9de4cffa3ae3faa447c0d1017e223c214489584463c0a447c1ef111e01ac08b806d02e215a46bf488f83de045c036806b24ba05c425584d3099a135c4478895115e1abc367884b0fba0e541ed49bf819e02fc91c82c2932706940e0435f80d601c41af8d6c91971d5c3b6472d804a005c28c83a686bf0d7c038806b1ae50d7e73d81ef06be045c6878fc086bf034405f84291aa90bce23b84b3096e26344df41ef80e201ac0f782f30e5a34544c9835f119605ac68648cb919601ac69f48cb80da01ac0b58d031a0a11f4683435f81a2345405f8993085e1cb41af81ef00e201bc036806b00c2005c6858d4f1a6e34646a684091aae06b423e836d214a19c44658d430b720f0c3eb8d2519fe47ac8f749938e5a01ac6a8872d132635ba699c65b0dfd34ae0358d289a3f01ac6bd4d158e5a0bcc0f78d151a3e01ac7078d2b0ad6386c37f85211b053496041827d01c21d4268fcd150e5a01ac6924d159a661cb41af82f303de01c403581a71a2a353c6a684091aae0db46a885691a3e35646bf8cfe9ab3034405f806b00c2020c06f8751278610aa68fc06b00e2353c0368d1908fa102406880cf0fae0f0c2db85b91a3e35626bfc56b01a202fc6bf842a9a2b07bc29082f30e5a386c708806b1326360c68a497181a202fc215862f12e1386e2b48e0e9c2f01b40358d1c9c231cb417986ff0ad6383e0b58d6e9b071be437e8e270ae134fe0b58d149a3f19743254d1b80da01ac68e8d1b1a3d34ce39682f300de01ac69e8d3f1a3715a42b58e270dfd1cb61798d1b0e5a34cc6b3c56b0ad21bfa699c0d11ebe1cb639682f300e23f0c0b58e468e6f1cdc03b4d1b8e5a346c4c980711c8e389c7264d1b86be034405f807127b238749ee4d118b0216b2396c1ef05e60d7c1ea872d1a2205ac68d4d1180da383c23e8d109a37346c39683d506be07bc06880bf00e201bc03693d91cea3ccc2158e590ce23de268dc72d07aa0d7c17981ef01a202fc03884731a2205ac266842927b1344620480d1017e01bc03680611c7e383c70d8fbd085619b40d685690ce235fc7128d9701063cb2687c56923dd1cb61ea835f05e601c49ee816b1c890d7e17980d1017e009400b83a708ca0d7c72a84d308510d7e1798025002e0e9c23283a90e5a07bc06880bf00d616a426984c90852343c037806d1c22387c70b847d06bd26a639587c90ca21bcc1aa499d8bd2260691c92271a251cb603889810e5a391a4ccc35b0cbe344a396c72d132705ac17945bb8c6e16ea4c2c6372621260617989059f7a15a4482472d804a005c39683a6920b3ba4923472d85e611949de455b804a005c1b9c463074d0bf634f869909510bce06880bf004a005c179837305fa156c39683a70a3210a2396c07100d615b62b68d4f07b23eda2b6c3d707a635322adc2fd05e601c40358e311aa63f146c183d51f750bf6179850503de148417e856d0a2614644c9832f06421cb42ad852f1309156e0f7852105fa0bcc282856d0a2614640128017074e264c2ad832f06421cb4171806f00d610d422d87f1109a241446683951ace3d2c1118f18920b1abc367472d930226644d48905086e1b4c1ca872d08b1264e1978993130212f44d4456d9f7a0dca2adc07100d6344472483d51c810dce17981ef0a420bf403883731c8615cc2b6855b203a01c40368fdd07b2400c745846708ee26022b6c5210ae60bf4035856d1fba0f5c23a83d31302119c6b2456d8a420bf4037806d1a363d5c74782e308fa3c7c1afc223117d0bce0f7806b06be392c1798d771aaa148417e806b08ea15b4699899c9aab01c40358d6c85e7148417e807100da3d4c1798d551d163e5423b8e509ea7148417e806f00da0f5c7ab8e8f1cb23e72796c0e5044a09f43a391250e66000c03b4e5988fa394611288be9c973ef40f785211cf61c3c2b74e4380e235bc72383d71ca135be0358d0e9a671554694435f80da01ac1af817686e7) (ReplayFast.packedGroup 6 0x2634030856b002e01b406880bf0852398a00bc56b00c2340c0a181ef0bd2038c01c806d01a202fc0378025002e10a42e18e6b1d260e9c1d486e508c6164c2d4899d1cce39c411181c7225a1cd439f877b05e607b405d8da88bd301ac030806d0ad63ef468e456b80c2050c2f4860307aa15a42b5806d01a202fc37f8ee91c3a3a22301c0611a3517a60a180611236170e0368e1707aa3a1a2afc509090710dc22c43b5838e35a2105c6b90da901860f781431a0626341058061076a24140358d290ab6120c6a38d051af5120e0358d75080602240378d3d01f209f4178847308fa35e448d93ba876b0184105898d03de03e40a1811701a202fc037806b004a005c48283a707da113c2318d3d1a5206942418d47076a09f40738d01013e066427b8d79081211f443a4483802e018401283a9131a0e9c2c1862b08c624141058d03019e01ac91c84831a0226048b585ae8907005c030802501a226341d3844f07da2414105814303de01ac1da43b78c8217921dac03f09b603e469481a502361d4c89087691a1a05fc6bc84f71a450ece27b818886e712a426c435f8ac6152a178c1a501ce4492030c98d0416018406880bf085215a42b584d30dfe034405f806b085625c48f78d6a80c3050c10583b300d60d7c6a3827d1a0634ac07381a503de03e403082f1076a0dcc0358087010a21cc6a08d230e220c948aa8366876b033c066806b06a60d346af42f18286082c035835f1a8e340c0f782f1076609f469580e71a560cac0d280f900c221cc1b9c373037d0bc6035820b0286347c4c68d0306a60bc42058409080635f46af8d791aea0ed42b2855f0c050bc6035820b06be050c6a3898d1a0607bc69583b304fa039c68f86e5034a03e403580611aca011c1db83730382153c17843b790f20ab443842f181f244943a384730ea60bc21dac06b01a2033c066840b081235f46bc8977207e17242e182ff0a96120c35043738eea1dc43b08747076e05121afc20b131a340c0f7806b06e634ac68f81a50dca17a41da835f1a263be411f835304ce340401f80df240d0ed6035820b131a0dcc6b2814300d6082c0f78d03131a0dcc68f865f1afa102c1d985b90dca0a7407c836d133a1cb42f68737076a11f468690af07850ed6105898d095601ac6bc855f076a4f7c460473780d6005c04380831a824c5468043b583de050c1058061076a0e5c4e5472d8286082c0f78d03131a0dcc1d98d1f0dca01ac14e80610b7221dc46389d51aca0ed607c836d008e457c425878d045e071c00a90ad1a990ece037806b1a790dce06880bf06e619ac73d435f819e02fc163420b86be082c0a183d5131a01bc1d989051d810ece1af820b02860f544c68d0301a2033c05f83b3120a3b8c3728671230e17a4217856924710ece105898d120a0d7c0a183d503de263468180f91dc63b2437291c7044a1ccc8908d4d11990dce2b4842886bf082c0a183d503de2634681806106be1cdc7de80e3004a005c2a7856309a60e9c0d280f90eba3434710901886bf038c105814307aa26347de84d3131a158c2a781a503de03e40a1806f278e3d343ae8d0c85e3266408d420b82860f540f78039131a340c07c80d1019a01bc396820b076a038c17883731eb63d2437283b300ee26747958ef71aaa0d7c2648753224234342a58f5887670f54037875b1e910dce07183d500c21cdc1d983730dca20fc3ad899d1f2120fe896889c8eb700e407c8d0a86e70f5401c80f920224eac1b98f208767018439b80bf076641147cf8267137d1cde0d280e301f2471c112827d0e66451c890911910560ee41db926a8767069407183d501f201843728737133a3e448e3822504fa1ccc8a388710e9644841db882a85e30f5401c80f900de0bc41d98df51b9a381c1af86e50eb21ce44ce91c71bb90ece1ea806f07663d6c39b8f488767020c071803901f201843ad807723c20694071803901f220fc4158207040a0ecc1db911685e3038c01c80f900de018445f88af1eb60bc479048bf81c60344066806f1b9a371489687332242343441593cf1c0922be37280e3007203e445788bf00ee1ccc39a9121221220ac08d84731333113c26c48bf933a3bda457c6e501c600e407c806105e21d6c8e3889d933a3c123adc03901f24602178c08305e10ed61ea803901f201bc0308ee11d8a3bb41da8dbf0106037439b8ebd05e3071c178912d0766460a39bc025002e46fa1dac06f1d8a00e405f83b51d7a0d7c822875913021ce48e38ecc876b01bc762803904460dce0e3875a85e3071c111808301ba44b4399912122324c8c0a283b5016a083a105c1ef0286340c4c6872d07aa009400b820b06e63b82105c98d0ab62634681814307aa4044372806f1e920694071850503de00e407c80d100c2009417885170a3a0fb426c900908e602242018371105644943af87670e361f5c10583c285e32634681814307aa40443728cf900de3d240d280e3095602fc0308017013e37d4041889d115e1b54426880d0ab2102423e8f2d05e23f8c7c8899920251cb61ea80d1019a009401087370a261cb428d855f03120fb48078eb1201211f426f920e8e6f135c269854f07aa22fc39b93c7133a404239bc03900de3b347cf8f911e56038c0d291331e0a088c39b48bf89a60f5445f8d55853a01bc1128f5b1dee44cc7a448bf89a6)) (q (ReplayFast.packedGroup 6 0x10e429792fb0e094fb629790e2a7d70a945684f5d8e121b0c1918f5ca7d301643a6510f8a3a443a654c5250a5232a28dac52523694f9e09684d508d534161548d04a7934f2432a53e5855241349e48354a7c723e432a53e1841216f29efc139033d4f7661a834116a54f66018844ca7a7045c255845aa79f0a5c9c153cd818a152a9e5c12b05d54f2639587c6a78f035421453c3854a40f29ddc44520e520de41b8558885b035421653b985520a9c55753b5855a2c6a9abc2a906824d5a9d5c2a9054e2aca9c9c32b22b14e1e1538650a70b0e2c77c5371888a1a829b5d1090f9d4da619190eea69b04d40ff82eaa54f12e495390b8a6670e5425c90dda1ba157a41bc80d106d4c8e1568a84a637015c0ce531986521bb2986c2a90ca14b9e40e882c956b0aa455a52d1854a4eda55ac2a715694b0637c8368a55b0e5485c529d82f60662935c8430da1499e14b82168b6316042d852578c5e3c7a91cc51124713f561ca8fd4a48f007401883a6a473143c2858c8aa44b1604973521f8a1e313a903c437269947ae35886ad1731475e153825283df1adc0f751c7976a12e45c851bf8a1a14246625185a30a30728d5c2a506a9461625f8c089bb72e5425e8b88996710d47af4c4b9966376c6259184996746fc8d58cb2a38b141c64951bf990a326c25b8c4ea35712c425e8c5aa3270f242f24cb398ea12bc6595185991212cc62b5183850e03ac16351819fee155476e5179833e03a40b8516b81ae031416346af8d5e1ac45cf510b8236442c0e050698a3a41a28aac5ef0dd944fe31783f6a2674ed43815127a5fe457a887c43b098e11a2852c5e70bc6428620f83c8a0d3135483445bb877216ea836c053013941a60968470a0cb0a948ba50458a16143c662458d8d8e1634350503f8a5e149465950298d361a5c814502d8a1e142c6195029842a17aa813d0690d9d409602d83a8a03318bc2c085ed0b59405e36286a0a02b143c5374e319c62155c2a8900f86ae4ecc8714e318da6387442185531c6129b62878a6c946b143c51a5009854a41d235cc6b90da1401e2f48678886310c436a50058c4a203a40cd37110313f9e311839d1ebd3f7640a87c49fab10dc7af4fd1873a4b52349c4350d253c8679088189f8f00748b24fc18af21ab48354fb7901a3eda7dec4bb14893ede29485589f3b1b1c18d4f99899e47127c9c6c10e124daa7afc6a726653d762f886e8925712f436943fd87fa24ac2cd4f5b8d5a1b427acc38526d13d4e25884bb19593d3e07982c29e9b0e9c2d94a518a22143c5284f4b80aa027a7a4c29d04e13c863f8845e91cb4b544724f1f8b0217b42d74f1b881e106c33d4f198c46034278bc01712dd3c1685085989e070a6433d4ef78d7e17aa77ac6c50bd53ba6048904f08d211ac1bc812500653b9e35a852f22793b6606a834e9da70244234846b06f246aa766c01712f5252e00b894a9d970a44764c1b106993b1630e88ee9d8745b43824ec1805a416275ec17b03353ad622280329d631adc3814e9382f60672747c6870d9d3a26362849e9cf7432c9374e758fe22062738c38706f216b2735c1e303aa16ba687cd0f10d1399e25d84bd18e5398634d8695093d396631b90569cab17bc2c08e489a2317bc68847ff8ffe1172728c6b30c6e1c02726d3050ca208842de4e4b81e60b2a724c6bf0bc1320e29285291905312e25a84bf1895391621b84e09c87111c3504e418a5e32ba71fc52f10c538c682a90e28ae31c3c2b84e27931205da712c399217138861e485ea9c3f033c0194e1da2d21b4a70dc05d04ed385e03291269c2312e425d8a4c9c1f12e425d8c7a9c0f1aac9b74df5855a49da445c0171115377625c84ad1815376e25c84bb095a318a6e6c6b3041207ba6e2d1531b8745b43814d838d6e4a726bfc0df24ad0bce07382f28b771acc2dd4d7d9bb6370a6bcc083270d349e07181c0829706b40a5474584f61d12240c6af0901159e2b38d269aeb00ec98c4d7381e64c320bec0ff02f935be07991849ad300fc04a4d5988724b02272c50709c921461418850909301a4424473783661cda1d9c1b30765246638893be910f18b448c43318662221a6aac1b5232535360dc903e9a8318bc968426b81da09aa69ec62b255922be0d988ae83db171c0f648d58e162352695c12b128534a602991ea9a470a3c8364d1f875211a268ec5b9000d346e210829301b1344e20e848724cd342e0e982169a0b419412b4d038f3e095a680c1e90c4a4a3a67cc289043927560e9821a93a718742cb49cb8b0618ac2d749bf81ca001a4cec69f0635266607c80391056443c03c498d86da0efa4c4d20902f101ee07680a2800f01ec0034981884206e42a44977943e0cf45174971867a28c2240c4b1086a120248dc51908d524160798572919b1b2436383cc918f1b1c2c085e0918335ec4c49020917f0e7464f483f806e20fa457c11327092276074921e912b07541004879887a13f243bc58d006521d61bb907890e7172c9c748718b52017410082631ace109a41fc0dd22f201da3aec11309f241623adcef5044a225239bc41927991cb63848603865e1ba22f4c2c30c620b2a2e1c51b0ad71c3c6b841ef8c6e1c0c43487af103e0bdc34785bc83db1a5434d81df051208620a1c6230b2d0346356857913a61b4205dc62320d501862dc9392802f) (q (ReplayFast.packedGroup 6 0x2b64565839528c1091616e82d31f620d2c76692090682219c6788f671eee09144074d479a8e3e441ea8f94a7a34f4434e81fb279551e691d938f0cf14f46317802527a151de0c084fca8eb2e0c5c484bb1721513633f944d0ced34ce83994571a6551ce0fb8d2ca8c71b1ca2586a0a4fb515c3504d3382460b9a012c025047e34cc93e85a303ee518c96d8d2ca8c7515402b808b0a3a0e8409c932b033202fc06280eb006619e40c183ed28c549f6317927ca18b1adc86290e2a8e303e4a37c1a522494e9e1bb94569a5b18bca2f8d3c9913322469693a71de151b61528250a8d70a941145469897e2f32a33c31b021e1a82a30caed0abe2b62012c057004a0b34a3054658d92390aa30c02528aa022c3178d330cf219fc37d946125b60de420d932b0c124e2405f85af027241cc0c18198a8c718bc2c186171cd6517aa30cd330c5e0094a2a867900ae022c46e945d03ee168ca2fc6170c8a08f2a2ec5af0d3a16142c382eb28b7048c0195459966612ec5964d33804a015c04585a91a664b6c99580bf1dd1515e16a82d7006523be35188eea8970b64a25545580ae4412a29cb3b16be12e45a15451836e05daa27c443287934ce2cf80250c5e34f430b865b0c8a34ca766cb5f0a4a2d5a699c23d0062015c6994c899d9a3222a14d4290c25513620a8428a8970b6c0195449882610a2012c1fb004950c67c78d63044a3d1a9d8c01711754b2614b82189e5b019c7965227a44e16ba2aec50f0ab9481e2948caa9907320c9034337867a1c148b683369dd30e84096896b92260bac16a8032804b015c012862f0b0634f4309888716d64b6c1bc823912d6244c8534ecd844e088469b496ba5b6026402b808b271225ac774496f82720bb24b5d2db21b2005c766896b12de4abe29488629dd3147406c8ee9030211940cc4d33a7621bfa012c62f0b0600942d785171a6543c66ab8f830673089479f402586720094667c1fb1a81009631683390b06009428e86ff0cb64b22092c51d209e00cc092846a804b18b42c1802525912dae28d92ae837748e45b58c40804b0ce43218641285208dc2c1862d0cb6197c37f81bb004a1c025dac5211a1d009628d808f046218d404c809b04c2470c0ca85b31e9a0e2c01280d905d60b4c0b88153189650c20ddc62d0672197c0dd870183f609da2adc7072622333c2928cd68a8f1b2487841bb8c5a0ce432d86ff0a3612ac3218641285208dc04782310c6a160c04c809b04c2064c2d98f4d0716151c2ad837b01b206ec29087011a562ed20ddc4d902a606ec9638348a8632ed420f542b82560bb29cdc69f062d4b1e96384d89b870cf46e18336a38f471c5cd5185a30a305c61284b9188146168c284bd0976303a5dad0572412219c3da8bb51736412c5f252099d621c0c3598bb8976b1ed43f6855f17ee412c5d64b6b96d650c220fc70106962daa19cd429047208dc2c1862d03f616cc2d783390bde192c0628421083e0b2c13b809b176a42dc28e8441024a1bfc36f846a976b470c06a90a706f60e849cd81950dfe1b8436b86df093e2ed49048176a7370cbc1765207990a14bc6454c899e4a4e9c6a143398c5a07ec2c185af0b66322419c4d078d961a82644c5fd216e172428e844127361a825dac05b176a0e9a19cc12b0671120e28b81810a010ce6a1481fb011e08e431685830b6616bc2fe84830672172404d85cb0b9a51240198bb585a642225b5cc3b0a4a3102380d2390e01120e11b862d04ee0b2c060819f1a0e065a19cc1fb0c5a160c2d79429011e08dc2d985fd0b9217342e586470c1a08c431a8099013610ac8e1838b05d60bb434f82cf06721c5437f85050a2e14740c983a7004a036424185210a8a11cc3808d0f16d61adc758886710d21ed43fe87af20960be45f28bf717fe05f49034b6b975a2e6c5c8933317691c0668794311881120e1a481bb02a6059424145658f5e21a2241cc4b1fe90ce6215851b0dfe06640bd83390aca06cc0b8806d01b10ce6a1e85730956134c266942b0672416ca0543398672415c7588c8910ce1ed43f6904b0abe2fda19cc701067a0ce482d87b719122eb43f784828e032dac3808b6ca8570d2ca158c48a893416c76654478a364a12a22c10702121a8297dc6ab25f5510e28e819ea88341640cb543f8df60662a1ec51709f550ee1948316a853160c3169429259150e61689437841242eaa1ac2091e8d50ce15693b6a85318b40fd82710cbe50a2a18cc3b184a4ccc60b542b98621ad4a15542f889613f2a16c61f24ed50ae61d852f0c3e42faa14c27504e20264a13c28d0595509630f94238a2241d2a10c61f26dd4f460fd85b29a1f343c9e8541f8c5a507628d92729913324c9f78c88a837302425b8c18a8331b142f15417a5c605c2a0ad2e30331237600b88dca8271acc65d5235818648d2a08c3770799500608b9400a81f04ac0cc52fb8d6a1adc5d147018d6a14bc21c92fb0e015036062854ca817142c2888c92a813144464a54078a3a11aa804c341201150169c98c3ca80712d464354018126067a9ffc71121860da29fec6c50d4221de2c58876a7f71634019522b80ba48aa9fcc03104014b461a092d0a2631c5c89846938d2620429fbc79f0f854fd622292e8a7e71434292920722b6438a9f8c2a90d714cfe99f86d49037206c3c7903c914b229441653ef8d6a) (ReplayFast.packedGroup 6 0x16e47e449bf84fa26fa1b7c61b0c2100561b78049002954360ef821a8ddf42d43778709085d542e01c80fb01c605fca208078a72f10249cb51a581e201ac0dc91a4aa13023c14780d8aa0f100c1b883baaa0b03ec0d1817e83c708f40f18610aa0715540d38d26aa03042c1d9475580721d528efc1ad23bd53fe0788563289153f62c1861290f3145443c54fb84121702a7cd10704250c7630f831c9f970b447e554f79f6a16e47d454f587c61842080c10101f2116aa79c579017553c61ea9010a5fb4bf436854ef85a20bdaa76c6310e220af433b54eb908a1fb479454e98956415aa73c637130a39362bc861d10ce21a44358813103e1cac72654e5854e188489354e38d5a1b4442194e1a0aa2612a6fc2ad22e1275e38689d685e700fc17944cb8d82132aa52c62929494f9e28e93e69c071c2c7014d6981be35a27b5c5131ed550be28b942ea97b18cca5e50538d86414a392c0650e49485e12e92168a4702142914fa380ca3e8a430c5b910c20182a6ec1a523cd536e3c2873900ee0014107531f810a4c7aa6cc04f21d540163529004a9af15648058704a9ab1a9440750db82f6436aa69c50b0e45132e26586e6a55b144495654d18266532aa67c05b074d53360f3859ca997134c48d5169a2d21b42a64c52521c5531e3098d230bd536062b38d80a98b055c18d52a78a1a4a9aa32d44b28c9530e34b8699022903a607480a0a97316141d085aca933142c2888c1aa38f145c8e34e1f8192387aa20c76b0e69504e3559412a44f14842b74f4d8c5e160c7a6521f83720d328e3d43d0a0215040d980d89dfb144490f4ddb881e10a20ddcddb238d0096012862f037607ec13b8efd244d3ba61d18ee89dfb147431781bb03f6009413b94990cbe52e42cf8d3d0a2e4e2477e80d52881530621e844120b152fe94c81b1033552f62c381f50b5d52ee16d9058a40f40fc9038cc4a44f18bc2c19226a913161ca4454b98c5e52de2c185b2a6e31b249b854b58a522192699c1ff1a6552ce0e98546a9630b4c97454af8c8a3f5433d541ba83612c425e8c0a9ed714e447942479e1e37a41238f6aa95b422c0b854ab825a2362a54c24106a9529e1d0843f08dd52963208612a9471a2c3824e438d8a390aa4cd4990b0a16baa4ac5110a1e326aa44c62f2911017e094805e9d833b0411e548d8c5e16cc02d8efc9ecb0244a4a4f4d8b5e247c92741bb83760094783c12b033d3bf6317948d1e99371e6e38f651bbe091c7834dc79b8e09041258dd69b8f371c1218efca37346e427f94a18826152aa4fc52111e5526e05e80c9058552662d785b50d3a4d341d3548b817e033c16145e58bca506484e542f830650ba8c9d41923254d0606b94a09fab0a1c14686129e3f160c3178f1f0c823b369848612932f247c69e455b850e08f220fc209186d06eea4581f72936526428d851d0a2e1bec012862f0b06527c9b6924f123e0fb41c294a30cba18340dd8c4b230a265c1a48583083e1cdc9a041bb8c6a0f8c28d851d0a2e141482b81bb1faa3b341a0855b10ce21bc3fe87c923562b647228aeca94719ec3098429018608f2a45c51d004a522a9e3c0c1278d37867bb8de104963c2a9b6c62f0bda4db2a4dd4990a2e1474a4d471d81a61c72a4dd49b2945510600d81292881528e2c1862f0b6616bc32f8d3d0c260de414383ed2943031416154998e2218bca4c86fea93f18bc3218f1b1a79526628b8711004a5262a4ec0c301ae10a433d549ba61218bc2c1924f0c26197c48f5499a72604ac19582d7032e0d94a4bc1b120b152561bc8032a92718d41a5549186f23c6c1f6548f865650aaa34d46917a612f45f05469897651a2a46c3790b65522e28b862f0b06522c2d98379216e3d341f681352919522ea458d3ca91b0354a20548b8c5e160ca2f9489803a00c47a6548781ae08f2a42cad10412325a8f3c0f90289149e15e8276804b0094a4281fb00aa1c4404585270142030c06080c501d64ffc8f38366a90b0094a43819525993b365ab8b431d9a5212a43c62f252909161c283ec804b022c3178025048a147409c846f08e21a6c34f843d087e11042d982e720e649fc0669058a853160ca144fd596be0d047ea4ddb9bb612fca3a53bba776265a7ead23918ea326c66286271fa951b61a0946ca77751949dd5485a6662ceaa41c34123553dfe6a98f7f044a3cea122c62f16d60912a06c0c1281913763da883d09ba0cd2a09c6b528255206226810905cd51fe0aa8547258a51f614a8218a8f706440bc53d1883a0f2a122c24527a2009431785830b6616b402a80a10186160c28b862f03ee1bfc11e865b0c2551ce23e931ea6eb12ac2538c4a848b09149e880250c5e160c2d9805526ea493aa30c33d06ad4dd605080c507d9493e2c19472848b009431785850b5a091428b86ff0cb633c2904c33d22a5265e16989969fef0cfc8a94cf187d634f2122c245189611148c2803127a2007c31780250b0a406488280a10186030406291ed047a152420fcc4b0956184c8fe86350fca127c354834b0e06514c437918106821f248d58af4848b00c49e8801f0c5e00942c285b30b5a00bc80c91c3220a028406180c1018a03ac8f6823d0a92184c8fe86350cb61bfc0ca824509b23ebc92784d902e1091620f9239048a4dd435487030696219c43787ed0f923fdc76683412356))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c03a800d00221c9414195ff1b2942be8578148ac8311f41e0563f85de58260699609042d58f67d18e17010e00346c783c30b6e4cbab1dc0d31286342ab1cd54f1b1558de1778216ac6b217caccc747000a5662b19c5d31b4558c6af98cfaac5f09ecb16d12f1b2158ae0da8158abff57fc6c75113851e363a005c0090016444ab13cda501ae030c205840d1b3a36646d083c50b12529497c8539085d216642c8da2a25f03cc6ce42b184f6090489782b0ac1711cc23e960aabd3069c6c453958b9a368a8dec2ef0f0b488c6c9478188e603c4b138d9908221e049ca85b72bd241f23c0c06b0f021e143bd90ad028a000c9778d95011a44ac0d892f31b1603646c7828b237a36429cad3952c5344ac6c5562788e603c414285b90816589c99095e50786366c6cb836b081e01441d393730851589e3e987d5215a441c0a29625801e083ab11c0f12256362c11096219b2636446d1925b1b29587e2e992e50795587600c961b817a422ab0cc65f1b4558460399610ac2f0f5c6ce85631b3d584eb0996112c2b05946c9519d84fa0a046c8919d1b1d0d7e20a835eac2705546ce8d95061a0c4cb098d990816469414c8da4ac27490483c561182f20c146ca560f86fe41e2975d08925d558366c983071b093a7e13c827b04fa09fc6c78d8d1d3e3692b05c1591b0958260e981dd05d5581e062908aa34b10248d28da0ac0b0a546ca5603860e364a9cfd39f21153f1e7e3908aac03342c6c5479b850608d43cd863eabff0a3cafec3031b25345e0438d16abf706840d381a51b42361420985630916152a42ec21110ba44640009598abf308841128d8b19f657de8e88d9cabeb367caf9c16d1b2546962018d9b1b3a02448d255f19b0e068c6c455ef844e362aaf6cd932bd705840b28cfb07ae367aaf4c01f20fd579e0b08d92abcb16e41b6840b078546f60e491bcabc7099ca2a500d8132067a6bbd00d07aa35daaf0c48d090a1a82aefc0e3037d51de28b94769c9f393c1f78d9cabbb069423c8148abb7007c1e555d981f21c921d6c05d0759575e35f951b8c82546aaead1251f46574e00883baaba33c3c79f82231aad573e67c828f294913b60d984ed031509663138258ab9b18a47ea86450ced572e19e8a1cab9345c455055c7868227e27b7cf6f0abd571648f83a4aaa713acaa955c38876405aae0c7c922e1095e3d08256a57b0c8495e55bf8122023c8fc445b886a12c422d47298da61ca482549b98e1e26e23ffc6230ffd1e5e045808f0f2d56f628986feab7718b445b538d8122023c9c655b98d321a742f052d78c424b5aadbc0c9018e0d324afc6c312bd4dfe06580c90122023c9bf55b5805600641d455b38886140aad8c69905c956162c09584ab5f18c41fb50d3ab5e1c542a586c321a556be3608714ab5b143c51255ab84ea56a6075809e83db4cbc0f68612a3b7106c8ed55a78c3a4cc2ad2d3630491568e07c81ad02894c0e30e9302ab431f343fa51a3a346541aacfc0ed2b3b103c215559b84fa083aaccc73300ed565e2bc9360a2d31ac48b455958c462452ac9d1c302e156462ff9418ab1f18b4ac6c5890c254f8635d93e0ab17549467c8676931f0c8c4c74f49867a412c1aa82311e91562619e9074ab0f0f8c92f5585851e17aaac1c4eb0dfd5606a228032a52f4b5494b557f8d4217ac0ef957ea3c700748f1557f852a0c2c10b40a580a60292abec2d505c955ee16295798c6607ec7cb54658c6616ba9f1d46500654d469f1859c9a931ac46a4935122bd55de1ca85111e5f188c4724f098842106492f4efb888609126a4c20929dd34d677d8d491a693bee77d822504463c2277dcefb044e3cbaabac06301ca09ec03f42b1aa9e089c1585573807e037c3138094a21703e40d2910a81d3012c074557180aa4412ab7d3730a321314ab6c05b08d155ae1688332a94b1624a5241eb8f021dec0f555698a3a11baab3c6370d6642faab2c64124bd4e6e34b939aaac7074c18792f09a3b102c68e556188220f3a398c731209547ee8fd864aaabf41e400f908a90c3102c1b683d310c14bf697e8654aa9f00ecaa7555d807601e2aadc76b02fd556611294daaaaf00dc04a555581fe051211dc6490476184a0f0c1e1047949ce3169272aaa710649c44e9f83b6173410c4e9b86fa0ea23d3c1e121810ac63d382b09a433a7c690912d1d3555462e386a0aa9f089c03b554d88f21302aa5c37108060ef2aa4c03700f1551e310861d166955162bb8616aa87030406a842aaa83043c0ac553f8a3254faa9dc01b2a7554fe2698574aa7b021c0428dacaa7700bc1d455398c5a511aa9bca450a4a290a8c0d1811fe954d62c085ef0b5d0a3e0ed828f042d54ce0778289059554c620b837f07a154be3a6831f85a60c7c02c82e6aa5b0034009885e935318dc4c282ad10d626a4437552b851a463c84354fd8c5653f2a94c6f904e1549e3188270aa4b0a5c10e552382aa05da265c70b09955486a2b8033023e0b9a4afc32312bd4cfe21a84b1267d52ce19082d3296651fa99cd3390e09547e28b83f6aa3b1a7c34c84a2900b04e496745378a6e05fc3b5880491f3193c47c8142aa3716242f14f1b9e36190c308551987d613ea982c447094944e64c291392609545e18f90eeaa2b0c7c918551380ba3d92a3fc32128fd53ae25894eb0da9544626f8e9caa1f) (ReplayFast.packedGroup 6 0x46f69118d912c46008c8de526da44636440878d85035a051c6cc847d205203dc146965324d9488e0878d85035a051c6cc847d205203dcb0192231b4a49b68839124a447580c0878d85035a051c6cc847d205246962dc95f90e9d441e04380892c12363a3a7d26d2a5a0f0a030c0610e9d1e160b68cfa80c301846d28021004e008c1468785225e03623c2c0612ca236923a7c7851b2a0bbc3a796568f0b36443a78e4f1b1a051c6cc810f1b0a36543c291a519f608346c447859b223654b0180611b4a043c6c281a9010a051c6cc902901ee00840138023228a11cc23e84791b42367c84b835f2be603d23a7c3b500c3393c6c6810f1b0a06a404281471b3240a42dc840b00c21d3c6c895f719f658fc6ca474fac460186011922300c2580c6c887851b2901860a38d990816393c6c6810f1b0a06a4042806520521d3c88395331b2257e4afb80612b3233eaa99cd931b2a54cc911c1471b32102c7278d8d0b72043c6c281a9010a40a407b82ef0e4a052e0a38d99021e361407b8021004e008c06d80d91b3a104c2078da10296366a727c02d1b2a0a54afe82168ba303dc8148724828f043c6c2802f028e06b40d48da11b0e10742e84147ac52051c6c64859a44636420a3d0292baa21642db8e4f19f63654b1f814705de595e0118350ac7f0a2c1488d911b1e580c1128d16ac5358cc42c4e4f821e00bc00d8e4f211603141e490b1088e57cc25155d59b2a575467d840110b200bc0108027004658a406c92f30532589c83c8d9cac5303c46ce55d5abaa21646d185d31b1a0894af8cd951b22496c6ce55d5815602dc20088590b6e043c6c2902901ee00bc1e48473028a42b4a6d963eaaa3008401395d490b300bc42c83ca828f051c42cc4111b39051e00d8d9d028e41fc67d414790b23644b01802f079616dc1e49029028e42b4aac963e90b3367401783cb07920084013802310b203cc41a91512332589a0a3c10f1b0a03dc239814690b3588c0878d85205203dc0178021004e008c06c80db1b12069439280851b0e1746088811310b10f46177821a821f595c08783b59b4a0c1e14c8d94821f595c08796231b21043e1da8d8d005a04340878da31b260c1c10d85d12aa10ed6afc96032be2595c06b810b1b0e021401783d11b421034b2c8cfb2bee36641da85b707950ed6b0180c3076a58a2afbd6030b720ed4afb8d8aacb357c4033810b1b0e0214814874f220e59646cc959900c15966b2b80d7005e053c1e443d1805e0f442058d9d1b32126483c43d180ce580caf896570216361c042810f021a40a4017874f220e365406b82911b1e073403083d11b3157c608595f087a312646d190a907a1595e6ca802306a20c146c9525b9b26496c6d156538042009c01180db01b2594620a8d9ca33b467430c56478bb2177c350519d8c5a08f2814d02904f200b410b9647205300846c68d9d050a369401184152339163626d908485b30b64814858cac3b102c2038d9d1b32366c0488834877b102c2dc83bcaa67008c911486181e6008c035961d22a236949298d9723a2362ca998d8d038e21846cc88352c470a2c6ca4861a5de3684b11886100c2367c3c481630fae361423e95e4aa6703cc33895331f8e0c946c95151851a4542b25c22123a2362ab22c0e300f1590e457957eabeb0a0c11a52efabea368c03592ef1b225874aead2151b294bbe87b91d101e2104c7278d9900d6008c6cb836d07a657546cd809101b2364c74f8d8901ce0a746c581611b0a069423c96430816369414b82931b1a363c137822125dd590e7d183baabab393c6cc8d9707a63a7c6c480e70112100c6c981611b0a069423c95d4a5df090453f4e4fa5de007c83f837f06ee393c6cb52efa7a24bbcb1fd6331b194bbe6ce841d079212643c08da510e6368a3c0cd891b0a0694b118780804736746d18d8900463634b1f8d9104fa039c977563f8ce2550a977d6431b4251ccb1f92eea8e71024b298d98a5df51cc67d80231b1a019c0d0807f215a579c6c296452ca2592c9775651a8e633ec0d0814508ee57d2a39c0231b1a019c0d08da31b2a06d40d881b91b1236146c392ef1b42038c04294731b32594cb2890ad1056364c239925b10ea36446cb827d044a595601e911eaca3368c6ca81b91b4206c46c480e328e63664b298d87010a008c6c6806703421ce48968d8b2ca201fab29c40d080a3694b2a8d9aaca3008c6c680d3050209f4b2954739b2a06c46c380851b12038c0dc8da1036a36149778da3004636340d080d3081211f46868f2d28e642b46c882810e72363c89696511b1559561bf8872aca7363c6c8965184ba35bab27c665085d59361408d912612363a398c33d0e6158fe042964cac77162430685e2ac1318346cd560381ce3622affc0e52a9d008e01196032c11008eaff8d8500463622affd5f32bfd008e67d8023007658ec6c540238046038cb1f90412c9b361cb25c1b11b2957fe0b995ff2c11008eb258022a4331d9c3eb83c08047034c10b80c100464862b25c3211b2559262058da4a433034c90c821d2c8f364caffc3031b29486690c8d85036a365290ccda30b9a36942e98d99081633ec90c95ff2c8b3684b21c1b91b29486667d80c101a6085c14781d31b16089c6c8921919f6364c1138d9106b63652affcd9908fa36942db81a105de05243b387d72c82)) (q (ReplayFast.packedGroup 6 0x57b403e4211821e001c06181550422366424a849d2705084608781551b22001c06d80c3060e33ec10887332a9e5802108c10f1b2211cc003830719f61f346c995eb060616dc1e0840b272a3692006c4090f9a001c06d830719f6018c1e1800d2bd21d1a087d615060e33ec00580232c220562003cd9d0422001c6cc810f0b6e55841da885d09324f6a087cda5000e3664208802300e236549798d8f0f02363408795f104fa0c1c67d82250efe1e243df919f0c7d0ed61da8d9b01121004af887811b1a09f4b0183b51b3602241838cfb00c6043c0038d99044a16dc84096551b2d100608795f10f02363413e830719f60894b0180632c690ed66ca80071b321044038802325e621243f2410f800e36646ce810f0802369420383b48803008c0038d9900e2043c6d284071b3644a42008d9525e6589c84e410f90c236846ca80071b3201c4087909690c336540038d9900e2008c20684051b3a36946cd82992251001e0058023000e02dc4308d1d08e6584c0ac485dabd23682003c7811b1a36746a6830719f657c4112827d10ba580c00383d71b3e57ec6c4485d8f0236346ce8d4d2be209f41838cfb044a580c005802310c23474239815905de21726a6c5b9137d34766a684091a3a36826a6cd9d2be21e046c6827d2c0646944df4d1d9b3a104c1838cfb1a3a585c2144d1d9b3a57c43c08d8d04fa0c1c67d82252c0634744df48619b3a21844dfc2111b4921861838cfb2be21e046c68d851b3a09f411296030046347420591a507ae11cc23e8d9f1b42158ca504781ac0a1e02424d4a508551e0603795f1060e33ec0118d9d2252366c4248d9910c21e02424cd9d00de008c20880d90056368c2e9923a8f033674037802307c61e046d084132a1203644248413060e33ec2179617117921261088da30cce18523c0cd9d2be208446d295e904fe0dc420180892c060c1c67d80630016008c3a587d1137e21243c083c2937f09fcb01830719f6018c93487330b6e4c9cb1c4861844e362c6c9917b1b29044e0898d9c90bf0a1c9d74859839a1e6a3d2c65f284d1df63be873a8f0b077c10c4781ac1a582a183c3071b451d3e84592e52bb50f4613f874a860f367418388611b210c1e1e882111b4a579c078908b003e41e4b0f830687a33a7cb0182111b4a579c6c28d8925de368420681a51b3241fc23e801d00a23e8c6cb95e506da36341e185b707a258f2181cd9501864c9c6c580db00460c0c82482b11b1d19ce112960322450ed63f28d9a868f0f5c1ec8d992102365a183c7811b19084618380f119f6044c6c88da3082a19746c983b51b1a089413e96030ce616dc2e58d990422367c37285ff068e001c1ea8d970b52362c0e3820f22321cccaa74347a8e6368401087848423368c2e58d990b6e0c1c0788cfb0226364420a865d076a3634112827d1b12580c1a3807d29b626fc3998777016e51cc88c81bf1b4208441a982ef1a9a3652339c3071b46105432e91c0876b030c2e6864a860f10546d180230ce6044c6c8827d1b460ed46c98d892c06197420a83071b3e1b9421785fd0ac616dc2e58da11b3251cc0d3874f08fa1e160b28d84860f368c6c981131b220ed43c28cfb082a0d1c20a8023117a4ec418380d88f0b41fc0b69251003e367c0b08d9710e636149778d99094e0f4c23c8abe876b105401183b51b1a0894b258cfa8ce736341dac2970b9a37621a3c3d907ae365c3398d9882970ddc4394147834e4c72030c0f322a100866c48cfb00c20084b104113a4b63652030c10f0046018414691a6821f002c0148019005602446cd8da3080636642e5939080430c1c011806f00423632030cd911b2a362467d80611b1a008c18395fd06a1018618380230043083417783511b29002e01781471b3201846c3800b0802102420180211b41002e0058d888043052c6cd400b876a00846d29107001636840898347021e361481480f728dd00860058da1076a01846c380210f0a36448d68d9c8f0b051c6cc8e4f1b1a16e40058da1076a044c1a3810f1b0a40a4afc85d10e9d0ed61a38e4f1b1a051c6cc83b5060e36942dc8d9505160a446c88d8f2bf21dfc6ce87890fae4c84af28d9b20f6365a1dac3b500c2361c0058da109ee366c26d83471c9e36340a38d990b72466a1a3c00b1b420d1cb018d9d2aa236421a3c10f1b0a0d1c2e8c1a51b110d1e7278d8d028e36646ca834705160a4414c8d911b1e369404381cd0b7257e49ce434788e646f40878d851c9e36342e88d9305de36540a38d9908f2367c032902900461d2c8a391df068e21641128784868f393c6c680611b0e043c6c28065205200b468b885f1b1e071c86083471b164c2411f83530f4a36428efc209077201f4b1845d188e617440878d85205203dc39291bd801636840308d870042009c01180891b36106427b940d01b117460058da100c2361c01180d70ba202246cd84f70a99174608785d11b09451620c814b89ee0fb2089c021004e008c06d80d908263672005c02d001636346ca82952c6e002c6c68d95052a043c6c281ad028e366423e80611b0e044c088902901ee00b48ef87670fae052c8a28087011200346c78d9b078616dc10f860f06221a820a5c02d029616dc10c400b801646f46ca400ba44636440a38d9924da36942dc9623021e36140d6847d205203dc0a5800b2289) (q (ReplayFast.packedGroup 6 0x15f41e08b510a5e360a1e0c6c5056215f4200835d041a1444351869529d60e2c2d6861b22c2226c19f83c08afb083415886c5096210062008b3c86bb083471f857d15ca1a5c28b857d0efe457c42187ab108a1ed415886a90b6e2a9416883d105ee20a4543904b06b915f634b8699056208343bf8e3f0ce6145c2be915f108a1ed435485d1073e0f449c98b228ba321143f685d08eff1b1435f8c4a8ce7457c42287ed0efe08322bec57d06bb457c42187ab20aa21143f6820d027e0ac435486990ce60b440a0935310c611f429794050b9e1b1436386bf0c6613647f68fc506920d7437f85170eff322c9568c648ce7457c42287ed041a17465f092ad17a515f68af884320aa083409f82b10d7e1aa41a990e30a5e0e7c5fc8bef0bda18cc28b91c8873f210c82a90e30a6a213c3e487ab108a1ed4168833d22e2454ca30814126a60a841558522841b04fc3628cad041a30a41cf85ed22be2b74658884f055a1f248b88be6873f1b1409f8cad15ba0e7cabc8b46873f1b141068c290d520d1e1a091ab060f4acc3e2413f8d5204fc450414185f211dc871413f85621a8c36286a90f6a1fb41a385d1060e0b4433984b1086a1b549a9929f20ae20f44218141027e14bc2be87ab05ee0a143bf86f508b653ac1cf81190ea61e443b4823502fe0cea3bfd56b22a608d43b7817e8ce70ac418382d10d8a17443da86990d2e19cc6518517077e454c0bd84fd0efe1484862477f90ae4762339c6a30a12188c40783bf867a0efa183c6c5056217445f387ed060d17462e88c8310c517463da8be105a2145c34c86972726307419e833502f64ad443144018d32320c9c98c1d25a22b421e8cff702f64ad494f43c18d324e4c5e243478d8a1a641a38c850a2240141a083bfa72630a21a3d15f109e1f243f68699060e0c0e9c98c1d29062b42158c6c50d8e2e7c8af884510261fb41588baf06062c1c3128347076b1a6434b81392ad20bac1adc38b29990c0e36382b1175e457c42287ed0d8a2e7c1818347972a0c1e258820e860b18b4ac782710c6a2342181c6c722be21143da86c5173e18b492183030e222df4a52823116de37dc431817b0a4214bc43c8ba4860718b492186bf06090ac635f8025056218cc1819243060b083438a43038d8e2e24362915f108a1fb45cf92ad17290ac636386bf004a457c425872b160e2ecc3108655054e2a5a13ed43f06d1083e21a839d0a221162106c6992725044e0918198821f07e409d82ea80fb46fc8e28c9a80771a7434a83168047039c1e840218df6067a006c1b1032d002e14686650591001e02b8f64800b192c20d86168007001417780211b1a000c003962f222500161838003000e00146c880f504fe26fa002c003000e0014b178d8e800b36540108d8d000a00346c2830719f6001c06d800b0046076c03e8d87208200ec6c5825d218101f698990c120b2145c80640219b2601f41838cfb000e036c0108d8b225a1cd43bd80031b2a09f46c8835b058a08fc6ba407d80060a146d2827d2c323642010c00304fa5932002c003060e33ec0028d8d04fa0a1414082231b2236946ca8d8f1b46362c6c9835b0cbe0974162400582263652001c003060636441838cfb044a01f46c64003800a0c1c181800701ea00846cd8d89041e36640068d8519f608346c680030e66448488c909d0fca11cc2db9625105500860068d85060e101c2028020800736241068d8d001a36141838cfb0606001c07a8d91000a083c6cc80db00ee043c0018d97210221d42db84732ab242b4415420d841a001c0619601060e33ec1818d91041a001c06d80c300460c146c782b11b290c161068005041e3664b19904880fb0c0c6c88005060e33ec03e95ee860700141078d99000e031406180232c3a36946d185cb0cbe421a106c00505de0c0c6c6800d1b0a001c1838cfb1b3a03cc6c4820d1b210c0e177820f1b3202dc0068d85000e036c1838cfb00fa362c6ce80f31b22553c3999121029211cc8d08da2841f00346c28307081610246ce80219b4a00846d0407d83a6001c06182191b464e2c2e696491b3100166ca80051b1a01f4089d5fd000e0c1c67d90fb1b16089cb16407d801a36142e88d95000a363403e800d1b0a001c06d830719f6018c88f800300761c946c582ef060501f6003800b0046021c04480851b1e366c6c381db2626430482c84f1201900160068d85060e33ec0898353000a1ce43bb8d89034a577a002c305000e036c1838cfb00ee01f400080048227365400380c300460d3203ec00d27b500160898d91060a00346c2800701b603141838cfb00c61d1c3a5911f1e5a1ccc3c1800508e601f410783b90b6e0f3c6cc4305800e0c1c67d82252c590c0e0e980070423030c10b410f860e33ec01e800701b60c1c03b8cfa8027074c975400d800e44bc087800d1b32123c6cf8d910422363413e830719f6089400380db0606367400983470eee16dca6d4303860e33ec6c882111b1a19cc3ba8013821e00346cc84991b42123c6cf800701b636240d385550386364c1a98d95060a48d2006cd910422363413e830719f60894087847306061ccc3e69119001a0ed46a6820f00260efa1dac30701ea001a006c3030e6636441088d8d04fa043c239830719f60f5c6ce8d9f1a9a122c0068da086070c1c67d8d9104223634112800701b6) (ReplayFast.packedGroup 6 0x4c36310930ca2e7188c8b94fb7895e3eda9edc1a32a15328e01e8ca286bf06e41af53bf881259029ddc61d2acd4ec604395749e3718a478d51ad8a3246b288cc0f32231433638690cc9bff1c4c6ff518384be460a873c26121cd3f1e0778fc6a75f013c3a653a78be2575a005c0f300154e7606e9548a72f11d49cb45278c62149a8cbc515232d48863159220a72b18a4ab2538b810654f29bcc43b2add063e0d7818ea6af03b4932487183aa21c2999c06b29b14ca616d9466a64318a4a2f531d86824f9297fc62126ad0ff631183fca5df04b4a2152e58a1a4cca95cc33d06694ad631494aea527143c94952b386ee0e042374c5998b214a463250eb80b243aa952c0df038106a60d49554a543090caab4d7780ae0de41d44d6d83624bca4cec697133935966b68d7707ae0f4c6b24d6da03a400c1ec8d6c952f1a5434e8a969d371c3474d52979aa647447e75279a2ce1672936c50f073a12ec94b4e8f826608ea405c6a30e464cc440a8687127d202625f89811012202c40988471d1e24fa87ac6a3098f143c311880e88d3131c23490f4a4d314a4a6b525b8d82131c37352238c62490a905c6bd077215e410485bea3bf14a489e50278d4250641679026a3b31afc72a93a11f2e0a5c6854fb78a1a3eda7ccc7091f31475e01285faa38f187c32751c58d7a0ee4a7d51c1a1c60ab478e886a9c9b1acc31b8e4d1ca146fe35392a0a37b1ad48b893b30e0946b6268846aa34f1c4c28d92a5255146960968178a343134c86b519fa5fe1b428b9c5111fa142f638190bd0ca545863108e06a19b1afc86651518c6e45262bc93e09eab08247aa512f897a55da1dfc711077d448e31091d6a2331054b2741eb8442071c125804103d5444e1909521025e43ba883d1c707d203642a1c54328ed430635286a718a141063608efb0d4140a630b86110526192a452c8a50c9d0d7631b835c8f27021c3c950178b02405a813c203217540162f98fa28f0b0c6418d82950f093e8e31785ae9e5b1c246c84f1785160b1c06092dc9d6b0c8c9184e9f865e50ac4fc4e9b865a393e17286990dd538fe93c87ea9bb315e4415446988764afc234805b07520ddc0ae84a49b4b0b4c9dd4da386923dda6d0c12b02f1367e31594b69b3b1a3c17b4d9ba96654526ccd3e92461365e2bb868726f2184a6cac8ef0daa4a7c42785530f9251826c9c3291b23133c99d403b8076178a107c4ad041d363e8e591f89b1b0e741cb8c549b170b4c3504d898a2244f24c0c50f0ab1196678385170a362602295c6630cb21bfa218c4bf0a5610c26c3c5cd2a4936166a689f7067a27d26a6c341067e286a038c071274d06360c3818d036613ea68ed24107911fde99487f7072a2b1268bc135024621da3fbc39d265102ae26087f50fee1f343ba83bb016e02ac0e04cfb8812155423a83bb2b421302656c40f07d9328e1ec950322925912645c0fb0ea9066e0cd80530331321602c8055033904260848eb497df14f42b98411094d2ece387832b277d2ebe16994b127f52e7e38490f496fb4a440fd81d0968f07ec4b54a97a4820f324d1c1fb041b1bf410689a305d5288e387928a937f189c3118b529263185c47cc41b27112346813859c914318c4498489b805a006c10048618be618a46a0805d2441217636882ad22e5215e3888631057a19fa424c645241520f6a2b82ea90570e740a1431f863e54523c4c2d3064204bc174478183f204d4175477f85a60c8495c4673864248c22a3c2d30642151a2bec2d30b024eec92b453587164e9223dc33d144511de653852919810fe66548cc287a31a5c34f831887834b2430943bf857a0d8a1cfc63108550d7630e857911f10c0e3148d3d1d361842009c06f00250ac61408d168477132495f420d87420e8c233896a83a318cc2d9413f8c6a53f207ac13f05621b1434c869701ea2f9c28e820d0daa21143da813905ce11ac1df8fcb24fd03d60e8813f0a3a0ac434b90d709560c0c1ae8521285e13eca3b8697027e435c25586d5108a204c1f480f517f2188c1da40f587c61a5c09f90d709561b54425872b0fba21143f186bf23120e2c5e989371e2e1a5401283a30c562ff42138f650c3e08ec32a83e107f2036414e8073012603d21aec2b1027e1a5c86b84ab1b050c0e36a884320aa4fb45f741d1827e0ac434b81d121ae12ac36a929f0a5e1aa434c939318660e7c57241d1827e0744181929e83a304fc0e88303895620120e8c13f0a4221e40bd86970a3a13ec29a82b106060b4435186a90b6e1b549a99057108a210c23d86350f6a20f43d583d106760bdc0e8879b0406193435f86950bfe1792181c2d10d2e083436a9057253e211431a85210f6a21e40bd8672841b12ac86b413f85621b1434c8697027e08341ae83c10a2e15f43bf8be10f1211dc871886f0f9255e41818b3c88ef0b4435486970a4211dc27e82f902f61eb43da8ff70f011e2636a88450f6a0f443c0d57916791dfe158820d09621b54421905521c614841e085170d2e13f40bd820d09621b5442787c90d321b14158813f0afa0d743bf957916264e4c5e2948315491dfe25890570c6a1b5442287b505a219ce19d85d1846253f22bec517192a2fe47a986d5253e211429087b509fa05ec8a9833d28090f06106813f0d8a0f0464a8cbf1ea61006297929e87830d74abc820d0562)))) (q (q (ReplayFast.packedGroup 6 0x13c8458f7301e23a2c77281a5238637f40418065016a036c39040b9817213cc027908b03a6084417780f1211a470c7ca8dfd203a3b940b48e470e7a08fc1218d231ee102e602781d304220c84027908b238603c46f2804f2116030c993806b017a074c108953301b603c417786c70b8e02d42798e09010602e47098eef01f2102c39281ad2aee3bac185953d1c56503205cc08303a6013c10882ef211603c406d908d034a02e47d08e290816576205cc08303a6013c10882ef211603c406d91c31c5e102c05c823f0486348c7ba4e2f834a1c9407c8e2e9c1301cc0b38169252d377e2d4894305c6536a279ce7f1ee6013c0e982111286059c73c40b5a11a02d47b1804f2116030c993806b03a6084469180f1238607ec0e98f630d8e250c17194d92a9e3d42131c1d3009e084484580c3264e1b1cab1917b061613cc0b94149a09e55bc62540b5816a4ebc69194fc816b01ac027908b01864c9c05e81d3042216dc7378263016a013c0e982111286059c0b48fd8817340c47778e0902d21cf472b40b5817202d4177847902921d9c3eb83c306d6444a131ce6f00d6013c84580c3264e02f40e982112a663e6c05a86c70b6e0bbc078908d04fe098c23c921907a63e2c7c8917b0b525362131c27f1cde01ac027908b01864c9c05e81d3042254cc7cd8263047e171c36382ef211a470c739830b1cfe56046ef4e7f809e074c74282109ce709fc9308ec71f1a1cf40b48e229cdf423473f827f1cde39ccab181631f1939ce02781d3042242347398e8582d2250a737ce7f04fe01ac027908b01864c9c05e81d3042254cc7cd82630b8e1b1c84684ab1d0a39bc8bd830b2b0205ca742c27f009e422c078908d2ac63e2a73fce7f1d0a558c0b08fb49d0b013c84580c3264e01ac05e81d3042254cc2e386c701e2470c742917b061655fc0b9913109e60dec7464e7f82c605b473f4f9b809e422c061958f264d3dce02781d32aa208427b1cf731f360a0c7b14f7384f609fc7b950af835a11f485793beab0313cc3085577834a3b72801c4f720b136ce04180891b6513ce04886a1070a44c2122c4f3083209127a8cf51200555d6535852f14c155bea0685729ea337f41f7901a931b408c4c69012894b1b242528f510d3e38aaab3c2a5055a2d9aab2c6a50d4e3272aacc2ad055227729f1d04f08dd4dc6288839d2b293b3e1b691349c574dc49f14ddf9bbe3b3c39e8e2aa26b01a42059134aaaf1b1c3b25555826211b23b2c2d30ec955460ad8942aa9f024493d9112aa7b1a84225c44b2a79552628d8198aa7b1124019527b870a52c2746d27b1d192b7625884bb15b954ce36381d30bc2162c889552d86560d8290cc40b24320522a87caff151a0aa455d550b9c96035c99254fb877212bc7f654418b06509c814509588c24252a1fc61f072e0fd24f5c50f13d508d60e6828104694e66a8294412a114cf631685910472184a3a7d61f0ba600c43a780c30431346e0478d1aa45f06c492a51a98ce203cc20a842a885b0304216516f9f9a37a41f78fbea12750fc8495137897a12ec5994e65834e06b473250fba1f63bb2108c211211544c6035804d2b01440e3fb8fbea1f7155481750f98a2228fa2fac5f51fad3f7e34b869509fa3da637e86129cef3f7ca878f3e9a9b144452c4cf3809e492a38fd09d0bd501b6717916f19e6496475580fb010a01b487782ed05ce4cf40eb82d71a9a3df489b930921f237947b48f39007e0734033871f1cee43ec6a8910306d600cc02e8fb906da3f0c8868159091e1d547e7510d81a603040da922f0e39440e07d8085226143ee1768d4d211a3df273bc0df1da91c7e01f806d047e07e4a2b836b0e3e1d046b48ed49a9b0b9c1768cf321de4cf48b792591d5601b47178fad1a9a07e487d94571e720dac8818e7701ce3b52881d16f1c5e00fc6f2950b1e9539de033823f01f6021473b8de504c23da40e691309cef03ec8814d4d85ce33cc7d686990d3e0bb4717916f24b23aac07d8d4d0f4e37947b4803f01c2090c8814d4da2de0154a85809c99e738bc73b8ed522de0bb4173869f0d3233cc6f291a902dd33ce0d280f919e600fc06f8119221a1d5c1a987410eea0254ab981c1047e353428794fb20e9065e9cc8196a2df3eb417382d705da54948b79212aa4b065c0cf8517292d484e8778348a2df542c90983690e221c348b781fb0bfe3f4aa85c0c3018243bc1a88facaa1300e40718076a7334e640c754fb81f2038401f81190eae1d0404a82431ed21e9c7d654db85a643bc35084612409536602e81d300de023c14782d321de4bac09392049e43021c13d874a905714441ce8f211055535e311862716c5533632f94fca96f187c42a54af8af224faa51c23903c951ce68e85eaa5cb1494972546f8d66149438250e1a1c250e282fc7b50ffa0cd4348905ea197432c27254678c462dfa405c6231015518620d83eca80b200c40087bd10da5012781c34d05163c0aa2fc2312b1d510e11894a4a87f4f447a854278c92497aa0cc3d1052a26728fac0dd23e926c621d89b08d17215489e91430d164ae2a02d4a32571128622184a0a7f71ed47e544a189f6110c479925909410bfe17f8348a7db10343cd53e9821a58aa0c6c18d0a014f96264909d0792035c850869d0d321a7c308862d03c21862098c121026200ca952c1a32549) (q (ReplayFast.packedGroup 6 0x1c4c1b445df8a4237fa00bc0170bbd25d610482f6819f033c175494b82724a3434f9568924704e4946869f08d5243e3168612840f0b4410382f6802f0cac00b48ff8a26288a46ec515255523663879366917705ec90446b989b60fb22f4c4db02fd033e34f846e819b0d04a54904a817f04e410f406b8c5a1bfa00bc5df0642177c00b806b065e25ea035c06b002e236447f86b10da2212c3c680cd053a005c45d80bf03ce217c81e94a512e9033600b88ff0d62252c035948b0da2213c3e488450f6a033c05f85e9019901ae00b88ff00d6005c45d894b11ba0d3e152834100df1ac435c406b802e22ec46c88ff0d62252c366863100d61b44422884f0f6a1f2403780cd9e92248a037c017129607ec2fd94a51cba248a035c0cf019a01bc035834f2861236600b89791296005c47f88bb26ee0ab442787c922e2248a468c6b126dd22ce86b869f2519222e36787d7a2e621123c4c633288d1d9e311926c8e9f188cacb473d8272243cab445dfa77a04ac44545d78d5a53ca2b2c13311b1127602d931a88c70cfc50343bfa10e184a198c61b05250ba61df856521a20b5c34f82e902664b34195833108de017401994a724950cc619883bf093a04cc868869f0d321a7417492cd0dfa145423185ad0402007c14983ed0836035c11e8612871335eca78902086630efc868869f02660cac9668389066211ba1c4c05d0b52492a198c32b02664b3424e833121de434426493e90e4a0d8e37d8368866304cc868869f05ae0cac17492cd0662544c2eb846e86630ba4099832b21de4b34868869f0d320cc41b191650aca0b5c34e85df071217fc2fd865f0bd50e262d4838920e50d8e8db836308de1c442d485fe8bbf127409990d106564f9495985d78df60d921dfc565093a1324868869906620b5c1748133259a0cac0fc81fb0066175c959873d077e17fc2ef473d8df60cac87792cd27d20da4392d08d02dd177e1958fb28baf04cc96685df21a21a742eb82691d99177e2eb813306564b340fc856521a20b5c34e82e906d21be437d93e32a2618422ebc133065643bc96690d10d320cc42b281fb0bae17744ea85df0e4a030406293ff23f51c962ef8133065643bc96690d10d320cc424e81fb0bae1324895872527d205ba392c5dd13aa1a641df91fb0836485c1b045df86560ad414c83608bbb1a7434c869f0bce4f3cadc45d7923217fa2b2c49d21a21a64198869d0d3e04cc19590ef0056032412493e5270622cc9ad93630bfe179a24ec133259a434434f846b06561272279c05d2495129619f89f88527184430b829303c1127637d8369211a05e2185c62711dd0c061cb88d085d30b548684263a13a34f210fc51d08e10856a22846121d5077e2c381d30b5d0776026908a82ab298c2978a5c821b05540b940b983be02e41858215021a17642ef80b503ba0ba20efc0b9016a077c1e480c5042f1e24845421189b2312c7eb41df8efe02e20eec04d2c3644c205cc74f021a02e410b82951f6502e63a780b9021a07741e491c30bbe077c221908522dd077606b80c5273d043605a8167021a1a7c17541dba26e514a0a4cccb0a4a3352086c10d051e0c04b23410d82ce02e40b6846d021a007488e91c302c217642ef85dd016a1d3c0ee86f90dfa591c0cf83011f8e085c1b380d301ae0f2492a84a302923dac97c41498a4209bc37c86e703b618a46e38a05029227da0eec5d90bba184a0edc1bb204e05362b290e2821b01ac84580bd018a0f24086802d088e0844a259646821b422c06280bd00d600cc0ee964703b60f242ec85dd08864be205cc74f016a01441bb80b9211603140b3816d0796098c1e440b986ee014403580b9043e043410a908b017a0534019410d86ee02e410f849d079203540ac810d2a82591a24ec0b9043e01443a780b500d60f1c252421f86ee50441e5849d092a035c0aa81df043d02e61bb874f016a02e47e384f3209250449e883cb20fa51e406b80d5043e491c21d84c921b2128c1a886c117de478c44e94bd2302091c5ad8b5f29c62d72279c0510e9e02d40359607094b0ddc1d385df0bba0f2421d84c904c604840ef938d0065098e1d392bf0dfa3e5c1d440b980a2422c1bb805100d602f4062944b07960f2410a85d91c5502d602781d3211608440619327016a1b1c05e806b05a6490488940b583a6013c108908b01864c9c7b98263009e422c0e980f1016a0844061932701721734a8b8169205d098e027908b23da555a0a4d5591f4902e6027908b016a030c99385d70b9a074c10884ab0d8e03c405e806b05a60c84a9e8e2b0d4242440a440b583a6013c108908b01864c9c36380f1017a470c03595330b8e02d46ef80b91ee6098c36385b705de036c2528e631dc236fc777847906da0f4c041840b215e44d498f8eeb2aee590c74c44a5817a12ac25286c70b6e0bbc06d80c501821c94279873d08f257743b387d7131a102c9ea8e16931b404c1e9898c8e7b16dc74a8da91d0e020c1e98ecf03463a04b218e5e89e712ac2b984f308ea102462d899f07a6385c743472585de153c2aa854b09e73a4481a8e0508f2102c0418e1684c701ac02781d30422422c05e80b909563dcc25280f1018a030477282630a9e15542a5901e84c7013c84580f1204601ac0619327017a074c1089533017212ac2e384f3080e406c1318fea89e7) (ReplayFast.packedGroup 6 0x438c0bd852109fa1a7c9c9481998a231e440c86210a2223ba2efc27d00fa076c2ef8969171e3054596c6d520ae4a7c1688e1d108a213c20693530f6a1f248a9956b06aa0a0c073852292d31aac36a90571cb2211442786350f6a1f244458b83234e314ca2f956a8bbf31e460886d51032213c26ec2a92b8109f626e807c83b7076c52681db141a274c03e8a3f148e09f4255903d0976291428987132561076e0ed85df17b51ffe25589688bbf31ec62b85df0bfe0e941ce8fbe8bbf0cf41958c1683b701f428b84dd067a0cfc3ff84ab170e177c095832b259a067c0cc947b18ca076c5964c65825640348954b878956506c29f918492e7567c92e49698656319a3ffc33f0a2e1b5442287b510321f5c4b48b8318aa2cb41688e5920ae4a7c3ff8c5290331b5442287b50a2e25cc63c8b8b166a0b4472c9057253e31dc3ffc6350a42563c99e942f0462379419d809b026a3a4a26ecbd5179a137425584b128d22f3c29fc12b0a72493492e959f0ae513765b4827d8d62222a03ec27d149a14fc13e840100fa430426e87ff1032291c51f86ab0976292c16884ab0802187442a913d20aa450c29089850e0655ac31a8231170e319463487130b123da42b74b87880244f4290885520aa12ac21b906f2a6e1c4c9228d96903309f450647ff97aa2f6430e8e0689bb10048608b870d621ffc1689331148e187462a84dd18d51ffe5ea95a717b114fe13e807d0ffe12ac50e84a5147e40f47088a450e260cac4bd836925ba0aec06a853f256d1ffe13e8a0d0b2b1ac451f888b148d09f6860881904fa315c63d8c81172231b435b861d086e142489e85250ffe31d213ec81900fa1654195827c89bb137494f4595970e1ac48cc86ce89bb1b3c42287ed0abe142426e85951c0d2e1e8608b8f17162e1c762427d895604aca15817902e642340c7827c98cf4d147ec8dfe90331bd4379807d1032315c63d8b9117b631b419f84371676319c43388130fda0e742ce845d03ce045c9664c67a992507c63a4819a2be210c3d5807d103226643588c4d05a20be409e8d25095637fc625951d2725313625585df28d1266625581bb0bbf177c431481980fa457c42190551332211437a86f31032319c71e8fd1189938f619f915f108641543eb8b2d2992507c62747d78fae457a633d173179926665ea8b8b18ce0cfca648b35283e31ba03ec07d149a274c71e44019cc628fa03ec3490802266425590c1025644d48c28e3d18f63204565807d1beb18746fa4e3da332457a4ccc5ff1c7910061a485ff080211cc7fe89991f6538f683e9111074a0e747f4499982ca05b40b58edf1d06358c71e80e3133146de07f8536a34f31546048b2d05520d525c3cb830a122e1a8ccc847108a4304709880f0a22534c6265111979a0cf46044819970620645c744018bfe444481e85ff080244461a491111ffa312c0959134a22304ac888517b98da3b9c6314e879d0e551c63c503da07a28fa521cb911a322dd2200ca4d14861004520516f8c8e192406c51358a3649740cc91c3031e05c2888c34909b2153c28d925d0332470c0c78d631c7a3a0c76f80e300720694888471f8e3e497a898c6a526c140d6a9d9034a2530174746511d864243aa889c38b2605441e09992c2a1d704cc87750d18a1e2912861c46f019e110421f81f903e600ca4e9d5cb13a62ef2857c51d08d611c421f83a92133015c0cf50978a3a04e4848c923043e246c02e897ea0fb2f5419e8c1081d703ac1654e299c522ef41a08b0ea0ef0b7427950738d361a7ca39504f83620662824c51d234204b4269856f115e066281eca4d0962290240dc0eb014508560f48d01054a206a00bc017042940d600b93e29a37005c68d5027802e54f2225c017089538ae00b8e2aa047005caa7501f802e5552174c01705d1407600b90ea8263005c098501b802e441a6b6c0171ad9404e00b91129fb3005c8d34d8f802e363a5a3c017168d268e00b89a28afb005c2be483d802e20f25bec01716f9042600b810890ef005c43b4fc7802e4ff268bc0171a2d083600b820c9f6b005c93e4baf802e2eba424c01710913e9600b9128800f005c0034fa1802e4baa7cdc0172a25018600b80609f2b005ca314f91802e4a427bac0172a413dce00b945c9ecb005c7b24d33802e34ca6d2c0171b49049600b81249ee3005ca2b4ee9802e3ba24b5c01712d53d8e00b944a9da7005c7694f51802e4662775c01725e50ade00b82b69dcb005c93a4ee1802e425a767c01724293b3600b90c29d8f005c84c4853802e214a74ac01720e53a4600b907681b3005c06c4033802e00ca746c017209d1ffe86087ff022e497404993708fff43046fe87fe9d17571c5164e878c4a187459c49d3867a28b240cc6f5073a222c34386891032274a742cf5f0d124cc273fcd2b148d050e288839d0ece1a1c3448819028539e6a348bda9ce70f8c9ca4e0f9c1e31ba737c589298d398e2848a429cbf08c43094e5da1da4f4c9b44e57855a2b12723c1e71d6938be01693d89c530cfc19e8b1a9c2f03b42154e138c3e188c63c42c981d60b22704d5831a7938162fe891e9bfb315c1ce8c7a9bcb005c22595190065377e00b91ca9b8f13249674dbf855229fa6d4c39d181104fe118813e97df18a433d4a5d802e04d4a2d482b8af220aa4c6c435237d25ee19592a892f3))) (q (ReplayFast.packedGroup 6 0x2cb62858a4e959b03049e64a458c52190433a4a43887a1a8250ece8d1f292836a018c9493632b3425a8ad093330d0458949739b320b9a4b4c8191da525262a581b30a01249e9288170923731742588c50920329740cf4819aada11aa402c6fd0df619da3ebd379098a0ea44d845df837203622cac2a522e100ee363828b051a00ea29fc62105525622229c2d312860c8442982e4888b11147e3407d8726293403e8453072631ec5c88bdb0b2a31d4388853f18ae1474945453f85a214fc6368517251514fe35286b72992149421b886726721ff42bc8e451ce631fa229c393149a0e4c3eb8c75182e2f6c63d86a51722206462b86230272147460b8bdb067a2e4440284530a7e154c0cc85df21c52066352850d0c46201619e86b70562477c42a913d18da318c8a1852112351ffe913913c8faf0e4c52685958f6601f21c9c7ff05d20e4a252c4c513610e4e03e87ff0726165451f8a47143a201428886231c0e2ecc25245958fae0e4c2ca47ff872601f44e987ff141a20644808a2d148a34642aa88629203274c36a929f143a210c2ab95369033206428c870f095634942b74819a53e1484269870f0a3215ba3ffc3930ffd20167de8a3e8fff274c523862321f2381a3ebc39314191b4e3118e0687270e4c174807d07261b4c255812b06564b3448c8cf302f11b4e03e83930da61f5c1689353027a04ac19592cd123233cc0b747d78fae2f545e6814317a51f5e1c9807d0fae1c4482447d787261b4c3eb87ff05a24d4c09e812b06564b3439289788faf2f545e68c4d0a361b5442287e30fda188c1ce851107fe500422f46d387262e2c3558b831332222a296c3eb0c210e4e03e87d7072614b440286d3181e4abc86c8c0a8da7206436948fd98b214942978c5a903312ac096821f21ae110428e937d1246067c02e90e71aee363a369c2d10a3a1b4c42287b521b64ae2402c07d100a0e4a296c07d072620145e992af21b22f3a1c9c7d7103223f448083930a59246e28b88f39f9623ca296c6a32506188c77e880e87270b4435886f30dea444419e894d129246146078d830d9e4d4c95785210a4a14b44228843181630343da87ed0f56145c479810105ee05ec19d81cd028a1d7c96a839320752406628907d1822383c59648fd903201f43eb88fd0a361c3c6b88e2891fb146c387812b033205ec8a987b70f7a211c43786d5219212ac913481980fa1f5c3588bd5179a1ecc73c888a8faf01f45c58b690fae20645c492af21b22e1240ccb690fae201638790488faf2dd43d9833d28ea2e243118d948f671c3c0edc51b251501f60ed807d1499177e0bd88670f6a454a2abd0552286438c290847122a50ac629290fe80fb076c03e813917b60ac428e8c7b190218743528b910d6e114c21e9569033e06646bb817b232e454c2908ec28a7f403c3d9852108e305ec43c4453827231b486c917b0a0e31d4228c4d322690ac619e82e9182d076e03e82e90a7e114c03e81db148e292c09984ab259e0ac4a9b88628563146448d84710d3e0e2c35891672605076e29f86b108a611440ed86cf109e1f245258e59145a43cc158453f941a114e29f807d03b6114409c85df0d62147422986ce8a7f01f40ed84510a7e1f5c5c7861d05d2155a3ebc1390a3a12ac40292bf226a410a2abc6d5109e1f2482b863d0c764a7c5ba890111fa290c6ca9171034e0abc390453f827214745c5915f08a721149fd819888a328745ec81db00fa0ba45b486b117aa114c25586d5109e1f2409c851d124e2ef4228929f06aa2f4429082a9087a50bc8cb83eb033e2c3cab491e3013600ca0edc07d03b60ba44e9427d851e17920edc07d03b61bcc09c827d0a7e0cf419f85570bbf12ac85745578aae0ba460a45578272147472c86d520ae4a7c42288430c6a14844099055076a155c2ef843d232e55a46bb819e8bbf2cc42ef8c688aaf53242978557166631c42efd58f0b120a3c8a645578a3a43546059273165d14fe03e81db04fa04e435886f317b2114c25586d508a221145e88813087a0ed4ab4838b22fa165c5eb85770d1e04e421e956907161b5442187ab108a1f8c3589057253e0bdc31a85210406465c2f583e3213a411c86a8bd288a704e428e8923043e079c88944518daa210c82a929f299214bc5e990d5179d09f6174907c83b701f45b4833d05d22dd203ed0c100fa076c13e8c7b19022e445ed8a4d18ae187490087bd22a605ec28b940e84fb09f451f807d04fa076c228853f095643042588a470aae177c733845318c1177e30e85df0f7a48022efc4bb22a605ec81e8f6b1489155e25581bb170a114e28984528a7f12ac5e694690962144c5e784539ed614e492684a124b20dfc2534451948e1f5c51f42b185a21aac82b86d31c3a2114421884f1b06069c3da87ab0f921034ab582f722e2039c158427d80fa145c2ef84ab04fa04ac195819f238605e213ec5df04fa076c03e84db10321aac2288b8318aa3024168861d22d223441a5915f10c6155c0d3840d108a210c3da90550f56454c0a091b705f111462ef84ab00fa12c42288e670a7e3182228c07d0bbe12c44b481db10320d2430e83a511a204ac22984511c6925a625581bb0a7e2e1240cc4ab18a2383c258886318ba14842b9812b12e649322efc27d00fa076c2ef88190a2e1b5442288430f6a41543eb8b8322a6) (q (ReplayFast.packedGroup 6 0xcb4386836886870cac34683692a5a1c342ff85fd226a07dc0fd8343204608f48fe468d86564c2436e868d0bfe17f48fe81f703f6408c9a9468d8656275c866868c8dbb4c2419586dd0bfe17f426c91fd03ee07ec38990231e2d1b76984832b0e1a275c36e8c550d1a0b842c485ef0d420e149de8f16870b162431695bb10a60e1430b45278e22215c2938d291ae137e63fb8d6b9dc63acc6fc92031ad545063888c55865645041b24ad595e2315456a53d5a69e4d8a99fcabf157a4cfc56543ab8b520eaa9e9c3ef1e6d350e7bd8f7907aa350a9e7c1dd05d94f361958e5287574fe41d553bf86563f4a9dec32b2a2e0b4ca97815f06354ebe8468979042144d619589792a5a136489a53a18516550c1a85353a26a4d4c1b0539f8e263c5a63fcc4b06563f5a62bcc4b084e40ba415cc5718fe20ac63d538d88224c929b1d23126c30bb4026935fa11603be06180c101de0d44a9652dfa4624b7c7af8426a5bf48c426c85630e2625e44bd856901e63f1496f535382ee4434713534d9f360de40fb83aa9ca71c349a78e52a49349241b4514185ce0c340b7468d8e1a1a3487691348d1b17e40fb81ff03f60a2c16380bd1eea00bc0608cb10b4e1c3436e868d02b227440b782e12282147a9a2c05b00ba0bb2729ce9b02d20bb22b3c5671ca54ce6209856ea49303cc92451df996e14bc6654fc39f864f5c6a84ca99aa20f5c7e143f999520fe2727c13105cd354e6a98fba99630cac4bc871320a6135c727908d1ebd0fe6658852f07f1450636e85f903ee16848134fc581ae450241bc8370ca93b561b491a91da91af635e91de9ebf0cac89a897a9aa7354c1ea8fc48d1b0caca8a951705a607dc0af8e3d28fa0c6a2cbc6a71076205c1cc85970d1a3d7a78bc3691e2e0d9298dc5172071298e287850b14c54bce28589fc93cf27a428489e692ff04b44bf52eba5d221dc7ca52d5873a307295bc50b14212dc619e8b7096fb2df45054b47968e282a45dc8bb03314ace047808b26bd117640987ed0b2e1a3422e52b18962222a955d1c31a6d42be92a90ae9b530e5c6d452a98a1628ca849c5051d1d2666849833d13314a861048cc692d7146c095925d12d6066294bc12b2a9249749719592a52304cc4d1527d8d9a00928bcc519026650548bc496b81d2505a067d4a7019e0e8c4b54b59a9062d62643d1c324a609da48dcc87123549d60f9883c9347268c9ad81fb12264b2ca5383a31ee145e628d84d3043e45e4493497f8a36067c04d91a109a625fc10f5093a1262c8a939cbc1067e2c7a2b5c5130ad525be10293ec89e71cf4279435b86b625ba936cf7105c949861528b4ca49707dc9e55245854e2c7a39ec73d26fa0e84699523d87423dc2917c2251eed13ce4b7813909e61cf2913c355053a1c0290bc3d51aad485631385111d0b0e547424f73a6b618cc2d7869d269a3dca5bec33d14112d1e1a089f29227244c5be81d10d3a043a2dad35b0c6652e4a5e85b507462d1a626c581189900ee144803aa34b134c8d241438976050a8ecc0dd25413ba67748edfa6fa3b7a491d37d124542561bd90949b6702146d951cb8d465592186c30d27d1050635a8140926324c4309511f80c6447a234c6c108d114de0d58536a37f17bc8ec501b8886406a869c1b921a500560448014a36f0b4ca3f51378c5a50a2510ca2128a5268e9ad89a296fb4d6c5be4d339a6641222bdc38f0af6165a510d459226e12fc59e497192e22882588cb11163a0cfc5df4b1186820cf45884ee9a6fa3ba2839c69720e5469e7f88d6307aa3fa28ccc6c50d3a46647b844618d42422423094ce86b70d6c39e5199878a17aa8bdca27067e28028b3ca27067a28da8a6c5110a1e2b4276fc139129655a40ff8ede859b099c166513582ee4444b1551138a1627a252ac51114a92cb62888b2c94af144452b511182f2040c0bb4f5382660baa733c11f05d52ece7338bb29c8314445294a0d9ea6283223bc4770a4a390287fc50f2811436e4f1834113b92e665d884bb1731435e91781b1215f229c1735093867e2f1283ec50f0a222e52837d10d06ca06e4254504985ca0bb409a8f70a0872974175503d94ba3dc4173503b837206d4253500f94ba459a7ecc511145d38c637a8e309427143c5094fd18a22283a7e5c51113cd3306285850f19813ef60a78c4c98cb31941384f698a323a3a76fc1f71d193b4e1d183a10065248e28e8139294e248c23584411d290e4e36683929d8b215482a90e30aaa42aa761c50b14d13a4e0768f4a9d0704c411d4e798a162992594cb29067a0d0458b4b2996520cfc5e4418d8a260632643c4b7097a321a733c33d06822c52731c8770bc539662ee83c51ee138f60b583649b074cbc6c14e3580aa01640cf4e1d8b024e841bb90a49c23189c5944e0fa87a49626ffc44b09f536662878511192d363e288850f19310c9637e86f9064a25e41b2856f1d9e15d2380c6330e01360e10c828904e12b76061923c93632b744d848c7882210544634b4782622d1a692c425084648a268cc62716390f0699783c099e7190c9c44c6b8c4e27e2632cf4b04e5316617484d898ab4a9c56f4c5183ee404a626c585212505d6190817497a310d47f34bcd872a189c7af4bb3964a0cfc5e34b898062007c10045438886150a5c3c03104792e0e0f18614966305cc0bb804d20fd) (ReplayFast.packedGroup 6 0x545c2a381d3023e00cc36482e9247e109c7e1888c84df0274867826e878b1c94254428d874a0cb2137c26f036215b2137c1b104de0a3215dc32b013a123c0b7428d86560a26213806c84df09bc0d8809d10361604144805905c207dc0fd933708890a2640d82e90656027417282890b621774a674289813a0cac172881b05d204bc14483c5299e3dc49d28248851309bc04e832b03620ba4362881b05ca1a7c144812f05aa1604a2285eb0f4e533c2d28f6500560a3415d916f02a612a40dc84271f590a36146916b0ab648423d3c12f05ca0b5434f86c50b0251149d193a50df21e9c1b2481b836217fc0d88427277d179e17295d105aa4592137c1b1084e0cac03681b104de15b619585fd084e3f4a137c2e90362109c195809d023e04bc13782e10ada023c05e8249258231922b6c6c510ee3f1c2228e9103a617fc87885e70ada12144cb426f825e0b9416a881b1eea023c045826f0491206e17282d50d3a1a7c097811f013a1b141e285dd0bfe0d84abf87a705321c048c583508f4f1b143d383268e4b057c24f45dd878a1772295ce9529721bf4a5341b1813a433c195809d18fe0af40d89515063e0b4c364852b247e1c9436495152a46366c2be93bc8e4b00a41009019236d14ae36482d30876271c84f8583040106c6388832b06ca06c406a92dd18fd0b1e36288770bd506c663f82bd04920b0415c832b01b244340d8872505d906c6195922d058e31fc15c82c1057a092406c82e918aa206c388832b013a0d4c0dc81b1195256cc28f9367252a14ac03e83a50cd21df42468485025e047c1448e6307962e24ae88df899533bec1bf8ca921621e9a163cc7f05720b0415e824901b20ba462a87110656027491681b903620b1cad9851f26ce4a5403e83a50cd20e22163c32b013a1c4415e82b904920b0406c8efb20de1a6417280590d2a047c9a693090c52184c32f8389058d32c69a28070995352943f24c5598fe0b04195809d278e31542149449081e0ba428f90af2b6531fe388832b06d119ae2ba856f01e619ac62cc4130855315e96581fb0d3a5192144c28927053156335842693a30ddc8584997918247943be45678ace3602455cfe31abe0f547f548578b1211167218445006520ae2c495c28efb40bc80883d91af5033e10680ce8adb0e4c565409d8ada0cac729832b0ada02743be8979211a50aa3bec09d18b204ac195856d2a2e0bb4173908d05ae0d84b1581728dbb54541a84367804254941b3456d813a1b74386856c8dbb1b7404e8c590e2615b236ec68d0139186630c83a52b6a478c09c88b3225211aa346c32b1b41190e1cc92a68c3314741d2456d8256315204ec2e9013909f6320939504fa5292293c6411cdd140e6548fce81df427407743bf851e361ca7e43859ee2393a1a2c56d1aa50d0e84e90a10c310c9e6cf8f6523f903be9878618813b0274077871106564f52077c09d065603bc9b193cd06564eba077c09d279a17fc31583272a2a3be40779250864f02749e6832b269e474438984d907090b1e7a6807c84235294a7e85fa813b0844388862906a60cac1639141025e0c9ca8a915d1396149c1b483650d3e1a6434e82d52b4a435c160916505263dd404e95d106f237e2193c211058e450408f812f06561c44314891906d20d9416083270686190c3328641079e4c241df8091269a21249108389068a01f21dfd1f923fa1644100434390a6023c44a8ddf132d0c9e108871106560da416082c71962224c34a83270cca3f4a193c6290cea376c30842c786560844163915d259a0b5c16a812f0e2218a448c83690cbe156c42942c786561c443148c5506d2016408f865f2612214a108c2c72a2a0d4c195915d259a0b540978343064e272c89a91652ba208444bd83a52b521fdc86b8d6a864f0b1c1a1832b25be54541938f5f070b312c7e74327868617fc163915d0d321a7c315869d06560b54966812f05ae367c7b282931a7a08fc96f84d90e2617f42e6832686870b1c966812f22ba0b5416b86990d3e0cac38688931d3632c471e90d7068617e43158d9f13a23d9469e851f23fe140a1a1c2c7259a3a6c3868e3d0d1a0a2c195915d0d32224c16a869d068642742e5919d0c210d0e16392cd1d361c3471e868d22ba0b54a8a92f106561a64449869d0bd646a478b823f22ba0b54a8a92cd1c7a4bc4193c32b1daa35440718f391e1a44b43be8d74800b00143094325a13a172c69e42c786560b1c1a18327064a25e463f4325858e0d0c1939309077e4c240bc805922220e149a9874d040200a401885910dba0c947ea800510a50c961928c56870b4c2402c862d03e60ad415d838510a6421c002858f214d0e1602c862d10a60b84add83850c8e1754975842b118201f2163c343064e13644bc9309058e0efe2c1862b123e47f2163c343064e13643898c55023e016408b897912f60a2c86b930909560e941df88570402492416380310b2203141e6838900fa3a1c87c933f10564ef484386ab25f24cc47ef8a4b149245ec2908e4c90af0e9426c84ab0c5a359c4298635261e0e2482b882a90a7184c30a80911bbd0efe3898c5500b225e49848589077e1d3410080311e2e1b7636390a4877f0b84316958f2b76214c1c28d670baa52c4196c38900f90c9e196889311560c9c34a870d065a275c3468f171f8a4c2431683be8d1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3362268d4d0199113613791cb0d561b444228a55101d0aee8ae844d05d61b2c7a985f7025e377c15d45f785d617dc172826f069236140b58b2d1ffa0334632891a889b0bac365813310350aee350844d1c5e3d6415d4e639cc6543a40dc62b0b06206a7afc2a504153c5e2b3865d1ac93c1618d815f12853bee7c8902698ab27ac5368c5503d24bca3cbc0bd01920b2c3cb4ef9a6923a546cf44b18962341a771c4c92585351650381e914e934ee3ad8d3b04423512721d1cb20ea390a76cc62328ce08246214ed58b121c7a731d5671892559c7314ecd951a2b6457f8e6f15753ace1a0825327ee520a74dc11f025e00ca6aec6211ab93a4628b81830225252e16a924a86d30284995894a86cb4e4c095832b259a0b5c1b483652466549250fc61f143d252e02a894a9d0f187c3138b409cdf1a9c96b4b9991de2e649b74e63854e2caa2dac1fb0bfa16d23b3cbbf178a1d9c5e34e53867a2782727c6271615393611082f69c8730946228c41186210d42568fe699672b8c6598ad897a3142c53549b193622f4271ec3250bfd389e0f4832c9c47086c4ea957c941f45f450788108e5308c4394474f873a1d3a1c2c10f05ca07cc1c24dfda69237e658c8d9e8d27472c6228abb0d263092506c68d1b36188c5064d9b8d9e21143f6845b0c4e45cc5a44d818c56086c1df81de9517187c3138a8a8d272cac5c08c4718622f2c16886bb0af21a4c68049b193622bd457184ad15b12f4657d8ae317a22b626bad307291208f2507c7ab28711f2e5078f290abe296a3bcc7cb0ef135ae74694ca9abb0a9c8cf4d5b8c4e187c5b34c55a02a31545364d53873a326a4bcc19f12f20662683cd071479353e061842e9037206c2d946dd8dba37f2694c6a5229534960288f648e4b08e43924d07867a28aa30ac6130c2a163c1f64cd3a88a00ca660d1990ad9287e3118cd2941f283c50f8729145d32c61d08130903742246a747a790361e9a296c853011e377c296803299531a1c1964c7f884240a2632c6a30e464dbc40a8687270247aa5ccc6ad0d622e624bcc05712f11dbe0d180ff02fe1dbc11a4a578a222f82335c6230ded13163529596864f131450341e58b06079419344dd8a2e4bb2066c4dd19ba1a9406644dd819a1a943358c0316c6311426e886e824f0cf440786f70f861ef47a440cd911a049c48c8c65101e1c8c37b87c310ce20543de898516ce31245dd8c07019a4a3a52ac34b14aa18dc52b4c65988e337c96b8b6498ab3f04660491992322d8a627cf8708aa388a5c1c7e523a6184248cccdd25ae3112093c12716ce18745b1488d923222325b0d30f2ac219d24ebcfa50c290b363f282cd105700c441542b58b220ad215ccb6113ae0ae25b0cfe11ab60f5c7f24b3fa8a2389a58cc3a32479275e1ec83d31ab9271e1a48fa686cf0d9c23749979fea3f8c1e98fea856b377c15a808f10a525ee1d286dd1f4d25e60cf80a10182416248cc33f06822f2a449c0d71db1223658c833d1655215e34c91588c03187c3118cdc856b377c305860101920ad2415c58f0575206ea6b84bd0d191df6817877d20211a36311868c8f4f188c3138b348efb0f4c81044b192ee12c44b84725ab5609c236ec397072a3272346c627167d14e629c84a08cd733744c28cda8bcf00bc0c645419b3e18ac7b282928a7b135423586fb0dd513161a08a3c86cf1a6c9bf8e8c86c3377c3208d0680c318a4429404fa6ae550c030804e86a30f349e8951c865b1a9478242cd87964e3c3f280d717050aee31493210c210ae66b083d51fd903be1e7948701dd06361f5818c856b163c42990a70c950a361f4854084df187c311862716c1049e310862519b90036195800c813b18bc2d9404f8c5a09da006c00d013a013ca8a80b50a8d013e0068127009e4d7a093d361001b00346958126801b049c195809d001a1334633400d824e0cac006891904de07eca15426f813a433c093832b013a0ba4095868d02de17fc24784270519092682481f303f240f2006c249024e0cac0068d33003e00bc15a836106d21bec0958367209e09ba15ac249024e0cac0068d33003e04aca15816f059a065a006c00d024e0cac04e812b285605bc1b083690042054c02a826f86a2030c050400d824e4e4c15a826f17120924093832b0e220b847b88055001a3f141b2400d8e223b34006836484df049c9c982b5013a09bc867807c84df09bc170907705aa080402a869905ae0ae404e90cf0bfe0aea160c33f23d23fda15ec39d189d0ae6093832b057217fca9289d68573224c19642b5a91e049e15a8127065602742669522856b049c1958979056a0af412482c10572049c389832b013a0d9426681771a4a48a429e8572856b049c19589790656027409388d5056a1c940fd85ff0e260d949d08fd2856b049c389832b06d2049c389872506560b9404e88d5056a19ac26285e7274a4d6c2668cb120761b722f3c32b0bfe0e942f391028e4b0cac9cf81268cd725ec09344c5898a1464335456d916e215a231c46314550aee15d877c863f16a42fd426fa2d64c920d8c2e12481049e04e826f2a2a52cc04e81b1084e09bca8a9517063e15b409382d30d9249042a3811f03a6591c0198485111a174c4cb412785a61b24920843b024e427c41593908adb09bca8a809d296609bc169809d27ea0c7ca8a832b0362) (ReplayFast.packedGroup 6 0x17a2a5c129213114ee29d83e9232d149e99c857489d7471c1fa863529e912c621d84c9203d11862c1862b0c2e33cca7e43c781ae1ec21b9c75b1a7634c209bc51d026e067a176c54b2942108433d42938a1e49da0b5c84b0e5621143f1816a84171b3497e829d04ee09c404991c3051e0ffc9c28d3483e30de469e41bb9e163cc41108f76831b1c3c338857482d7411c8e3813587c6082a038c00d008a34ac02286cd031a4d6c231802527963dcc0e885fd0d320efc03887152636416c2e590851a7901c634c935b02d604d4038416b8a364d6c34c819f013601c6038905a81fb026404d804fa2de14b2022c18d0c664d6c027925701fa1a7c34c869d03a22c645c18045001a1b34255915f0696218c42786350a421f2469e849f25b6506c2589226808b03f40c6935b0d3a074458c804f008a52346848d3c808b063407e804f26b61a74a3281d116320b4c00681bb207218cc92b8b830d9a0d2434f86992a1a193411f859305da05ac28f829306c238ec7a18f131fda0d2c0e38285008a102c2dc81f10ef218fa1b0c16506e50a4e29084eb052506ee319865b0cde34f496d827682d70634027925701fa0b4c35586cf108a1fb4319935b0d3a07440068b8316321a7c34c856b144624c4282823102d606ec24f85212aa60a4e687820b8c6a34f20ddc38b0f9505ae1c584cd0f9503f60c6804f05d60b9492b863326b61b342c18d9f01fa1184a46805b170642dc34b8d3d0ce605740b5863506c22ed425340fd9b3e016c319935b0e4a32c2027c18d26b6013c0e8869d0b0a161c74d82ea809f00340c686731396160c14983bf26b60d2407e81bb00b61a6416f80710bd6013c7d641bb823e016ca32935b29463a6c7b290890b9234f207ec18d28ca0a4c94886cd257a4b2c1678699077e03f425586ab22be218c1a5905b1086148431a8325078e1eaca8e8d3d027a49649c482f91ed606ea07ed2bd031a51941df92cb0d320d24149929107164d6c11f86d5108a1ed43f6820b0abe416c2e5832500e2221c69e83c7006a014402b93890e020b2c06080db24aa3dac528845f08b203f408c87530eae1d643b487410e72025469095051b79082e34c82cf26b625dc1a5905b0c6a01c4ac7805704621c04199829d04162efa149c18d28ca1b342fe418d8d9a0634095934905d6252c231869f0d320b5c6cf89cb0c5600942a082930bfa015c0cf8517089a191c9c444638d3a16142c39042831b19cc0c644578e1e56f2137d3410cf5081632e907b1a7906369a486cd019904ee25e855e819b033409d800d031a08142828d8522be211442788630f6a1f2429090931fa23f64a4192f311e627d2102c81b1b0a188c8af884f0f9209bc106845722be210c3d588450f6a0d2c431840d0c9a1aac6a482d12ad60bdc10286270f35115ea338331a9062c22106c627162906360c685051d1e3f2a0c6cd850d564dbc0c3c6230bed04ee00680cd031a04ec6c286ab0da20d2c43188450c6a14843da94fd030e08c4ab58fd11c0e079630f8e4e827707946c286ab0da20d2c431884f0c6a14843e481870276381c7ec91ab13e9061ea7e8d9f0b0652246ba844d216e030c06980d70886061c7b584fd08521bec95a41e59b0a3f2c53e8a8f0c4e23420c6c0cd0266083474740ef8c52149a066c0ef031a033400681e48577144c27e41e58692353423194d70dba1a4c6a281e4819b063407780cd059e1a7c15d8bd10aca405215dd4d725f6118c09994cb05761a9453a42bb8dee44f451587bd0a42481c2388334838b156ca66418d81de063406681c51a9a0cc497d82cf05750cc63538a588577118c37b913b0f7a18d4a7e8231066628aa0f2cae315b22b2c2578cb2838b189c503418d9bf20332077c00d019a1a740f280ef0d3e0b3c34c81c50692361416b82d522be381c4228843109e29447e58fd11fb2390459688130f561f240c690bb06aa520c74d822113f6167422b8e14838b0d2419881c52a620aea2fbc62715110aee1d2807d0bf61e9c8d38fb302da3ff2077c1e5019a0b5434e86990d3e0ba40998d85299603bc0e286ab0da24dbc4218a132b5a155c53141c58c3609bc198909d0a4d03be355821b01de361415d81c51c0d0aee368884f0f9217ec1a482bb1e2a3d1c11083551db10aee2fd8ff11e8e1b441a585b9108a2bdc87a8af083cb03346fe82d705aa1a7434c869f1b3e272c31583bf05260794a49871e83cb18ac702834b10c618d429094fd089a35d41f480c301a6061c27e86fb0a260aea0e2cc55142656b4097c55724d5033673380cd05d63d4c0e2915d025e21dc0f294d71a9a118c2fb8349074a1b747d3816b02ce0e9403e82b9213a4e520e2cf5305d603342db86ab22ba04bc6c288770d1a14147e58fd11fb22cb4368834b10c621144278521081a1ed43e48de506aa520c0e282ad13ea1e6cab5468da2ba045c09781e50d56206c34687a71b35206e6c28e0683cb367c31589cb077e491c23081e51eca1724a1381e28d270e9436e8f108bef472c1a482c512323b347318f0120ea07a4595444da9fa34f411e80d727110aee21492b48277189c30f8b16819b457417586cb057604ec2fb80cd10361a4c47f8d4d29ae3614226481b9b0a1aac08b88ff14a228349b740cd9b0a03322fbc6cb05d6160c2308d9e827704ec6ef8a42889b26c450382a51c85)) (q (ReplayFast.packedGroup 6 0x4e242c195c50a2a0edc4bc94fc876f0edc317922101220de47359012876f18bc9108379081e160c4e593892b8a10f41228879091242c41db8515112a1b2c26a81f712d122564e581f70c5e160c910840f271257141bc851501223a0a244c6a1213e04447cd4245a442272c02e809106f2160c44a8a552942091450e84891f69295638795cd1dc928762079221271218bc2c195c5259e488431785832b8a554c4bc92210122160c31786131cd632c244ad2212aa622544bcc66126cd225606989cb0b0618bc309885f83f64c1a3a5c62f0e9616cc87b92530cf51d2e8e8908d0cf51a5e0718edc8caf01a404484030e9507ae0e381eb0442566a322cf8d1e8608946b0421f8a3a4b3ca03821f088225e2237c65b0cad11362268a1708de16243638d8a88df1b1c2c495bf0c8210ec52a8589267a04dc50e444d8b264e5432094a5051e18a428e81392516436476a80210d2e35dc237423d9a2e113202ac64510be015432091d680ab217c0128bef0c52075444a805900aa08f49848d95004219ea5f7c85f004a146c5f74e53a71e48ec33a46458c8a1bec42f802517df38d444a485f8e12217c2f9864583aa08f498486450c5219da42fce851ca6003438481d510be08f43228bee9d0b225402c80551ca649740ea921d0479399e37284a69ca7030c9834e4f9bbe18424d8c68f1361365e352850f098e34a437b88670d1e1ef44d8c9b11b2d36263538d889c8747f43d8930687e31a9431388130f3e203c9a183f104b539061189122892f0cf441d412d825a4972248c4970922427a71dd57104da420a713c6c10dd938862e5930e81c303847904e15a1b24992708d1210f9a11f420495d31a190b2e06982ca9bff37fc15682a7163937fe5a082a518450b2e06082ca9bfb08dc13a426984d20b12541cd7515062ac41548ae09aeb35d49228c2e9bf30a947594de581ae463a6dec51d2185366e7ac83ec8bef3f542fb4d95818648720e8d2cb03f61a740e84d75855a4982325c4150c95351679a84091e79055e877805903ee055c6d24d3ba53245dc1394af98bde1ba2544ca89054a43a2544ca8905522be25e6ca61095e2932137d561079e4c3c1374435886a2f3269ac1fb24611a6e8778b2d2461106620c854885030734140879282af1a6c2c2815690ff149443f41578d923d8c0ab80329a6318cc2c381f50b6534b612e800487a350641e84b158d922c52690c61f1c211c66315941c814b1c640524d178c1618346964d0f80ba00ca684d30729f933ce3109335270d15662948558952f2a5ca0885ac8ab315648058e50996718dc85f4ca99f6e21b263fc1d3078131963638a0a9437074c50d4c558c5a0fac4fd89f497934b0413940a5814a05e2424c629109219d2263c6a5098d2ed636394a51a46546a5becd1703e6409a596c6c30e123d74375815f14270b4c5098764962b0b6ca624af78a1e335a3a7c6a50a221d3a547c61d0b2d29b631b936494b7143c2888b3c92970e744a5415182a205da52ad395213a03ba51ac23913e904de04d8136945318b493d925e94374b24996867a942f49ec9ca4a1390660c6a506c51d025a4032505c0d7053238821e8c34d07a128262888c1c940344e46cc427d8b1209f24ffd0d922f127ee63f86108e271c4c1b249f58a2e50bc27f49df8d564bf24bbc6251c4d04be2c9812e92634c2433b4883819a079c311915f109e1f244418d850eb5220e2878a3513d6520c4ff487f8a52296a09dc399027504be066862303ce457c42288130b3a0e5c1c940cd80e20334097888310fe29b47034883801a01c4066916690ff0334038887f1c82159473c487f825e381a38fd10b05f1082e39494a4828341543d58140825f19cc097861b019a01c450a89310d621b44422884f0f6a1f247a48a26825f00340388a37019b19cc066800d16fa21fc19e86b10dea1bcc7298d850c5a457c422884b109a204c3f187dd101a04bc4bb871f144a26e41058a2890ff00340668d850c5a278c5be86b10da2210c3d588450f6a04bc4bb887f05a20d2c6a48a3910c60bdc31a85890a42080cac7925f04620cec0bd8879146642142978ef512e121fe066800d16fa278c6c2862d0d621b4442287e30dea1bcc43f820b179121fe00680cd16fa04bc4bb8d850c5a1ac4368884d101a212c3ee88450fc6204c4dc8bc50e3f1c7c4e9412fa25e274a066c6d30a1e277c09788830d621b44422884f0f6a1f24282835529060ab4066862d0dfe3d24512870f14510336366887f0199220e3668a13256e220c8af884f141203343e4856b22e20ab450b49e182663b8a4efc00d13be1ac43698fd925521b4442185571435277e0068a0a936308c4800412f8da63f2c28589df13d21ac409789e093031a6c27e480b897e202a4a5c39718a516ee2bc85ba9263189c500445d822e117248dc01d24e91ec631587b0923307ec7b9491383f6244a482c65d1e991a2e19e868a91e71a9c9b848d1867a365240dc5811f791f2e491909689ff13fc6f247b181ae51023d3c6b524d11de6288839509d51d6e654936e8e3f188ca57871e8eb318dc8e3471f8a1e12fc4c083970a4a14a41fa919b07b51b761ce859c8d2703c4a2644ff811a024427f4451825a1142346d26526ae55ba2fbc2cb281a24122e4c5111579157e28884bd1d09156e7b28dfe82af055c3c2405f8136) (q (ReplayFast.packedGroup 6 0xcf457e8bd9098e2f3c66f90f30f8241543e187b51026336c30e85990c5a26c2263cbd915fa0034623833d19ae143466f90f30f86166c2638cda8b3717f448c450d804a336c3118bd90c62336c3528cd7001a311c19e89d9193e143437b8723101e1ef440a8867136222fc2cd49d999b6335c5ec800d188e0cf44ec81391b7a0e2c6cb4bd995fa00346238b650b2a1f0c3e088130f6a41545ec86291362009466d86250b312f665b2800d188e2bf415285950f861e7c3e09055067a276466f82c5104e1884118825b01262f642c194fd23fa18d48ed91331d6235f4a098da517712f660068c4715fa16543e182a5067a0fc466d4bcf8e1e076c53b4b8f8d4e16d464f4b858d6e0ac259ccf6f29912cbe02a94a4938b41ecace842723c60e94a9d92d913892be60718720916f22dc8b74ac98b520e9255fc00d05a629561a48a1d9fea173650e8d5e852f173414b9326898711d41e993970fa61fe42614a4b8d7205fa520c0d50852170caa145df8826177a50ec3d71fd527ee26d85448beb312c26c85f48a6f137c29b49c793f613ea4bcc00d069125b6a7e8d3d210a56124b4c00d16e914f62678e26857704cc15d853c912b1c2c82848798c424e1a402c9cb2442017431581f71cb215b20a0c80502823204525889506822ce42508878912b0504640915f112a213c3e48ac90282320425091ab167122560a08c81149621e6695839290930a3ca7e41bb8a5e12220a0c87918e6050463c81bb0912455c43384c710922f620ddc1bb219e292c86c814118f236341d2832f138d21e626b870b02820cbc85a86eb10bb1afc2fc4849867a20160068c148c130cbc8754141828206ee6958a4a821b133c0864141865e2e3c5ec82d1001a0d24304848903761f0482a814122ae3ebc26b8c7283772b240068c1506922f6419791710b2a0a740dd4609959200341a48b8f065e1b0426791550c1231f2328c6bf15f106ee59c81fb0c6654d471181ba829b1adc0a682f68bc316042f786bf214a342c06b829707923952250c1fb00e1122600684890ca20d2434386350bc2075655f81d518be00346058651069226a463084a10d351a1e55f81d518be00346058651069226a463084a106961a6c63146518ca2075424484a11f6617ec331c69b0bf119462508abf03aa317c5c286098412388c79844898942003455f81d518be122469a8e23170a08241a48f30891300346058abf03aa317c5978341054a12245c290e1179d12260068c0b157e075462f89a9290631843e2898f108e1222250c32103aa2afc62f8b85065e318c6a48bce89133d6c63141d5891207542508b8483ab2f3c19e860918c2075431a8eb110de1f248798abe89432afc25086630c12318462e861d03aa18d41568651105e20b440990550e061a1c72385988943198c30484a118c11cb635f85f10e59198e0ea863512da2014363800d157e302c3318b2f054a2124631807103ce53948ba8c61040617b470e901890930b4c36385810bde0c8c9188af903ee07fc91286f9204e16b484a9368900b18246308663165e2afc1538b8503aa18d431086798d6e42f2331c1fb2af217bc0388c628c1319040ea43438c5a563c1478ed484c71c2433b41d583aa00346058609165e0d0455f82a50686098c62e862503d2520c6fc87c704621caca52904d18c10d0e0068c0b170a01bc63141d5801a302c55f86c703aa318c2f0862b00e21aac3318ed503ce17b4101885d18c1075616986c70b121a840068abf12da0c8c7ae8675165e35d4162826318ba07a477f81d506860802131c2631ca90d0e8308a4083ab162401882d903aa0d0a33ac3230b121b1c877933d14523ad402c8cd28cc71b1c0068c0b157e1604abc80710bc62cbc0f3820320c9182631685892b1e497c147909d1dee318c0068c0b22be21143da8609170a563c118904b179d1826366867303f617862508c61157e318c62e915f108a204c425878d0bc22cbc30485fb29da302c8af884f0f9221145e7833d22e20a744028a23098e316a304d15f108a204c425878d0bc22cbc318896d24be49ec22945e183d2340462f8629001a1b1c76a8c0b040651aa250cc63157e317432683930bfe457c425872b094218d431b8c5f0b121b1c2f185e10406427492f862d165e0a9c0f491748943187432882ad0913003460542bb8d3e437a12ecb55054a2baa122c521057504c66358e06820b024431781051ce204c41f692211396035c06280d508361184424867904ba1c4416141318c5e041412286790c1216bc9e0805d1ce219041d78709012212242508663087a21e40fb8fb51d2a04c4365849b2985198e3178e71020a091433c86090c5e16bc9e0805d074d12863178105048a19e430485af012239c46284489820a091433c862f1ce218242d7848901223142244c185020a09141d786fb0e12009433c862f1ce2190430485af278213e424486cb123e1cdc26484a088af07f40fa8032876f318c63a8c1717b60c2629491bc848b18bc2c185af0b060914331862f278a247a122d30929f90616082862f0e1e19d420d86092782115c9c44105812218bc20785832442272c122938906f2041438784252b8a573443c8fa5030a3a52082c62f2442272c2079389048a160cae28d95085210f443c80f109120edc0e98f9b020a042c685830902dd0ede317840f2442) (ReplayFast.packedGroup 6 0x3c469b80171e8212ac0d4824d1c3203dc0af8e690e6a1dec3999121006e031405e837f213a1f9443990b108e612142ea90f1028a041c007901d23763bc20a3cebf002e3d040d480db01e234dc39c87770e66018c0a3829f037d0b864538e9c853f03cc79280f11a6e03b46e482a1053e20fa126c7390eee1cd439f873300c633ac6b49573038206fc8ec824d0a1e0a7c791860d10ca051c79b41a9834e069479e8f311cd2122c1af40f79e6a1ccc89080171e8203c469b806301da37240798f2501ee100c6a28f370ac60b84239848b1cd206a439b8e9c85c30d7c79840f78e661f348a380e11e623c8c07b847306be3cf4163ce1102be39a207bd5070c1a3cda00bc0f11a6e03b46e4803701b6005c16388c500f20b1c79a840b01ee3cf40798f2504fe03c469b806301da37240418ebf01b61ccc186874703463a72163c2c71e7603dc0d8cf3d0ac6121c56640f781e63c9413f80f11a6e018c0768dc9006e020c75f80db081a069c3a487470e7e1dc488f80f71c3235a415281be81ef3afc0d380ed1b92020c0788d37081a036c0798f2504fe0b1c79d801700c635e48a38f3f0626231445f80bd00b2057c73482e108e6121424682f1213e03dc0d8803285c341e4ab0838105c242a2189d39d1a6d0b1e06d80f301e203b46e48ebf002e3ccc69b803707b2591416387350e7e3c9406191d9012a3c8c11f9306861b1ccc00b8f3301e63c9413f80f11a6e018c0768dc901063afc06d830d0e8e069473483ef1e6e13dc0c7430d8816101c79a867d1e6d0b1e39a873f03b23c9200bc0f31e4a09fc0788d3700c603b46e4803701063afc06d84911e6a102c1638f3b07ae591439987350f9a1d1c39f8f31034e068c0d28f3d1d3a39a400b81d9a3623bc200bc0f102f2042c05e801708e6126c24983bb06d6407200bc10b01e2030405e8989061a0c4c7d0908903b2427c00b84f51c5d0b1e2488f35081603cc792827f01e234dc03180ed1b9200dc0418ebf01b60b1c3b787490e7e22fc88f890180ba0ce42d483a9171208fc6b48e1908ca2b2245fc0831a6e00dc644911e8edf3afc0d38f3d0ac62b32163cebf058e069c0d28f3d091639a2163c4911e6a102c0798f2504fe18d40788d3701da372401b808301b6447c0788d3701e63c9405e8339191216a402e83a9005e0b1c26785fa892303cc792827f01e234dc0768dc9006e020c75f80db018a02f41bb8875216211cc2488d13091e121479e8e69081a069c88f82f1191203dc84f8d0e892321d4239837701e63c9413f80f11a6e03b46e4803701063afc3b791f71cd212442038f3720f6451426d920f1d3912460d2847306ee036c05e911f05e2322407b84911a1d1dbe0788d371d7e3cec0798f2504fe018c0768dc90106036c79e8555081a069c39041df83be499a231c46320091b5e352861d10a914b6316801f005e00c4ac786110a5a0d0c14790851de91aee162855b865e3dda12dc70922c507f63e490f283eb3f74680419d801a07f48a6819d292a07d4152915f109e1f248b88900833b07d400681fd229a0a9428286f5033a079c0f490ff227e363c1aa87c70e56272c2f788790c6e36620cec1f5001a07f48a682a5047e294428286f10dea34ac83e83551bf21f0c118879f0f6a096c049890121c248246cc817b294a067416283490a073c041718f76893b1aec31b913283eb003424e923909b607f40fa94950dea41f435886d1108a210c3da87ab12024d64825920929de1dbc8b441f583ea296a24ecd2b14a107d691c88bf03e90c16361943a857b0cbc12441fd8a1e28220fad14d1b1e0af487f863303ea41f40fe8d111b9a36620fec1f520fa0af487f886b0a0a294481c934b229a363c24e830503fa007c844855b0dae1b6c8698fb2860b1adc52886f5060a50ba24ec2bd21fe141452890391dfa109c24e81fd83fa0e9a24ec69d06ee07ec24e41f5857a43fc2828a5126960b4c0fa449d8c6616bc37086df190e140a0fec09b03fa28020fac6c310d640e424e818303ea3bec04d8a019b3e016c010486ba48e34c20fac1f503fa3bea24ec6c3093a07d46428583204d1276361849d247e367a24ec49d1b3d0af66c782bd0a0a4d2c5288eb510d6079c50049018a1e295a435c6c31d6a4da4169805916f90af68a68d8f0dea41f435b82bd060b1484a19850f0de21bd46c48c1c857b41f45288d8f229a28d46cc86b70a0a4d2c37882bd03ce29dc435872b285e2764182825f0472240400f84fe94ef14149a58a510e0618d4316858913b24cf4ac7861104be0fac48042bda0fa29448a68a351b321afc35b8505269618b40358589057a21ac38186352b1e184414783eb2c761b8412442bd8de2205c2ce850f072e0af251ac6b729cd27663168277235e026c51a48bf94b6205628295ae808b3a5402246e79a2a16522dac6bf0dcd11fe257847e8a1b147409c90c2898f30140068c4715fa131c0f38a770a1a2d940f48cdb1dd2327c01286a719be144496b450d898e079c57e800d188e0cf42868cdb0d4a188c2da87c310ce45c4879829d19be549c3188bcf265e335c57b9157024e32ec2a38bb88b6b143466d86230d4a2bf40068c47067a203c57b8bcf19be166e15693c921e5143653b8919004a17f2263ca7715fa0034623833d17b2131c5e78cdf055a14345c785b5284a327a286c00d188e)))) (q (q (ReplayFast.packedGroup 6 0x554c2b940f381e6036e029846703610046005801724ca37240ca80491e76153c20180db002234da06dc00b002e014c9328dc900923cec0ca80ff08ea3cf42b08f3880a7012479d800b032a153c0298f351e724d5c6e480db1e6e06940ec8d37273a03fc39c847508f21ddc79e8e69036e3afc95282e083b306940298f3501b63cdc201800b1e724d5c6e480491e7606542a7801182b639a475f80df0021069602980f39e6a3ce40248f3b07ae02da06dcf3900a63cd40248f3b21ee34dc1eb8f3921ee34dc1bc800b26ae37240298f35273a1ce43bb87f901b6113ca6740db80923cec00581950a9e55342608e6908ea040c79e83b301b63a7202ad39d049d014e79c841100b6065400b911b11b210aa024c04900aa014c6e493d3032a0124266909c80ab07647994053802e002c90d40499e723cd40ca800b0ac63cf40248f3308ca057c26684d71cd211f479f8ac9019a2982024c1951d7e158c79e81691a6e038c79a83d5007a01e4163873280173ce402a8f330016372475f81911d3a068c0ca851b0a9e005c0248d37007a038c0e08775228e01e479f88c523de4c2a024c00b1b92014c0ca80170092104405085c30855012679a80551e660db40b48f3b00d2002c6e48ebf03223a740d1808500a6065400b80a10b8606941358267262a420c7788f231e7a01240e493970f9e03cc38d41a58a9e005c79280e703821dd43e8939718b23cf202ac00b1b923afc0c88e9d0346014c0ca80171e72069402a80b7a1ee34da02acf350a9e038c0e087750eee451c02a8ef12aba57fc1eb8f251e7609ac6b34055a8aa578c1308e3b1e4a3c8c6a293b080173ce405b8e9d1d7e015469b800b1e66016c0ca82431e7611946b383a50b4a3cfa121c08d002e069479a83d7273a1cd439c873f0eee540c79e8f31082635b47678f2323b23c920d2c8750822235488d8025085502de04981950a363af2008c1a5132611e4008877080ab002c14f8f3280873d0413f8f248017002c06f8ebe801706540058f3b016e39a40b480430716153c00b8d371e723afc0d289931afe1dd48a3939d118a3cfc208842b1ae6015479240b7861a002e0058e69016e092c74e81950a9e0f649ce87390eee036e9528ebe816f002c7348103035e3afc1f78f3702b634dc65190031e79002e005847308f23cd41f78f392c1e3cda005c1950956319c05b87d300163cd479c83ef1e6e42142088195002e23fc21540b7832a153c3bb89931d7d002e1b683d30086153c1dd95071e7202dc2058f371e823afc6bf823f00163c9412180da861b057c79d42f187de37220a2c27901b100463e69121077600440a2424f9b92005c90d424d80e605da0d4d2332ba106560ca81a91e66005c90d8dc9049e3ce20cacf39049a005c18682f1032a109c45083f685e306a41788f32861b06a4799819105e33724127c01707de4f1c6ca8fa51e6d093612781a91e6604cc26c81691d7e34dc178824f02d206a400b824d11890bc601e80e308e6005c03c87330f9a3ce48f894491e6a351490642ed8bfe3cfa127cf3b05da06a479981dd1a6e0f64127807d02660bb479d85471895093e178813303520bb40ee8f331e7634dc1ec8c4b033a005c675812b001a4e942a3906d230a28846e48f3125ae4bdc0a08f2520320a941278b9915950bc60d48f331e76077469b83d9025600349d28e8a85db0bb418682ed002e4cec384908f1e710bb679e86cd1e763afc0d48f33002e15542618f35049b47c479c41a9802e016c1268f3505da0bc479d83131e7a11d40d4431385e20bb4186cf39294206dc59842f182660bb426c83a51e72109c2f98f3e85db09340998017299e0dec79c9449078a1a6479f8ac905c903862fe85fb0ce2038214fc05b002e422a0d4c48907ae06a2126c05b026647920eec01703b9092e0ad8d368353422c69b40ff87ae468c9ce4055847e090c1258f2300aa3bc207bd3db1d3903ce07f815b1cd103862d48c8881b718347914017802e3ce201bc1631cd1005e06d80f301da03c47928dc91d7e34dc041803700c6005c7a080e12bfe01e48fa8ef101ee041c19c8f7f0cba06a479a88c5120216a4438873f0bfe3c8c4e2827b1e6e100c3a441a9802e3d040798f2501e234dc0768dc901c247d419c814b0b960a7c79940e1802e3d040788d371d7e03b46e480f31e4a036c39a873f01c203dc0838f3b049a38640d481d91e663cfc2e5829f8fca4f4a0ecc46503630ddca6741a9918a119479f8ac903b1051e7108f3e820f0f641eb8f331e7e052c79a40f7834e06940d48f3d1cd23cec1ec83d701ee3cca070c0171e8203b475f80e1034e068c0d28f3d1e623a74734865924b103de8fb8f3481c303cc79280ed1b9203c469b87350e7e038407b80170c1a3d0207bd1d91e45038679b80e1020e3cd2070c0f71e761ccc3e69147002e3d040788d3700c603b46e480f31e4a030420195072a96038423984750b6e3cc47918f3d23fe1814330842505d9041e79b80f70e721ddc00b8f4101e234dc75f80ed1b9203cc7928147020e153c69341478672052c1f78f32820f3cec00b8f4101e2041c79d8ebf02ee2b0c24c85551e79041e9878e210d0e176c3768ac3096a2b2a07bc0171e8203c469b8ebf01da37240798f2501b612ac0d4824d1c3203dc0838f37028e06c2083c0db01e63c940768dc91d7e) (q (ReplayFast.packedGroup 6 0x58c79d40b7802e09ec13f8f311e463d0404791ce8123002c70c94dd016e34dc06d8090816f42b439c87610eea02a413c800b1c3201dc7998047001e069c00b807300f254244628f3f0822010c217854f03860d4c15091871e49010e338865d008501de005807721ee05ba03bd0f71a6e01dc74e808d035e037479d80b709b6063a06ec0e300c600fc79b800f080a069c04480170aaa090c0a28af8816f02dc79a90f71e7e01dc74e80dd007e3cdc1b890f71a6e038c031800f080a069c04487490fbe0f9a06ec10b035e0234005801704f2036420a8f4104fe0a0c7928f311e4619c49899183032d02de247887480ef34dc071800b1c3200e4031803f1e6e003c20281a70112137c9cc95050ec61da43a1807f0ee209e40df835305423c948c38f4f035208fc04a8dc8801f3cf403b803f1e6e003c2018f35080e3d040558499028d02ae0058172801f003c798403d80c60f6407191010079003e03b800b02f2003c7998f3d0372005c79c84131dd600fc79b80ab1d9e022c17840ab9e46002c70c80171e4a474477881c90e8a3724214804b0855003e79c80b71e7a06e400b8f3908263bac79180771e7600fc79b808900163864071800f07ae041c79a8f4110ea47dc141847328e239a2007c0e30016386401c8f3d0372005c79c84131dd63c8cb2287350e7e003c6e4809523b208fc792828b1ade3cfa007c73522121ccc3c8800b1c3200e40dc801708263bac791808b28aa3b8411f8f412bea003c08c4091a386372203bc0771e7901ee06f80e32556372203bc0171e72104c21485631e7101a64a4854480ab17c412d403f807e3ce2025c89d0b8603a201fcebf0046005c02a909d099a47c2011c00b007e372403b804b00f6008c0ec8f32804701ec1bf841700d23a740118f3d0356002c70c80fb1e7647743a98769149501ee0118f3d1e763cd40058e1900d23a7407d803f1b92014c0bf8f3280ef008c79e83e300ed008e03d8f331d7e002c70c8f3b00d23a7407d91dd0eae3ce401181b701e501ee01f817f1b9101a60348f3880ef34dc03b80e31d7d01a606e84f9007e37240348f3d1e7601eca3b889d26ae3afc69b8ca31e6501ee06e84f100164b3c00b803f1b9201a479e840f1e760f8c70c8fa50122227403d93571e9634dc03b8f33019a039422a8a591e4a18b494295af2649024606e803f1b9201a479e8f3b01220f8ca178ebf0156068c69b80e300ed068e02580e9006606c499e40ab8aaa002c70c836b06f20dfc7998f3508aa0f4c23a80aa81bb01a479e840f1e76002c70c9389210a0fb47998f3506d63afc22a83d319f501a627b81b3228a00bc82c403f9e76002c70c8093007e3afc06f80dd1e723cf40348e9d09ee41ec7998455034639a4885854f0e6d068ea80925d0e6d01a675f80dd1e7a002c70c8f391e7603ec0d180f3036e008c3ab91dd00d23ccc3b9907b0ed617a206ec3e301ba002c79d801701be069c2aa8f39038206943ba8f330fa24e5c0ee8f3481bb34dc06e807683bb105c842842b11fe10a203bcf3700ee3ce207bc00b1c3206bc07b8ebe80ef005c20784290a9e3cec0058e191a6e00e412580770e661ce43e687f903ba3ccc1ec845504990776005907b259e093c0ee86292b8a160c1d2424f802e5672125cd370016005c127907b259e092cace424f8a9e3cec0058e1900723ccc1ec845500f21ccc39c87cd0ff209369cb84c11e6a11ccb07424b83ba18a4ae283a50b465742121c00b1c3200e420784111e6e3cd41eb84750467468c03c41dd9a6e077477880170c9a19c432e8f2519123d04072827f2bfe1cec3d487270566372411f932a83bb005c2d4823308461c3c33381dd0dfd08ce2d4805d00160e94ada91e31d1a46b417641dd885214641d241d986f2223c842419580163864239848f2b4639a20bfc01724ca02441bc82492655036e0058e1901f200fc8f094dc8143537473440559e6a103c00b805502fe34dca7f842b08523cf406d8dc9009602842e1889c82ff038c0bf87390eee103c00b84290a9e158c0e081a71e7905fe071800b1c3200e4039840f002e542403c88c508560de479f91950ce2322202acf350016386474e80fb0346015469b803901c606543ba8773228e1dac03c817f01fe23120cacf3500aa34dc0718e9d0346103c00b878680ab3a74207800b002e53fc2148f3d0ad201546e4804b0332027a034c00b1c3203ec79d819523ba34dc0d28f328047005c7d280231e4a0a2c79840238016386407d81a30eda05fc26d80171f4a06c47a08023210a3cd2011c1a3010a01a4205802283630a6479841a586f2014467f41958016386479c80f301c6540c6458f3d1e6647dc83d8f3509b60f5c9ed40ff89b641ea079c00b095605ca06dc54f1d7e020c20480690016386400b81a701be1c840e082790eea3e943b081af1cd211f48f340558016386401f8083081201a42a780fb03563afc06f92a51afe1c843b9823f04f21dac0bf91cd09b608cc6568b871e45014e9cb936b23b9012607c8d0c806f11d423e80371e7500461d7908d1f45002e00580551cd2004479980491e76056c69b83d900a5002e00b800b032a486c6e487390eee0154734854f1d7e4a9492c8e9c80ab04f402a81dd1a6d0156024824c80a7002c02a403d807a5912008c049032a014c28980db1e6a03cc0088f3720f6) (ReplayFast.packedGroup 6 0x12e2c285b28047012c0ff802301ba1c3c9b685831e360f3c025886100e2007431783c1098e16cc02880250141012e06e802301ca012c83f908b018203ec08388ff2819041e31785730ae205b41b18d3b1f5903ee072908b0e1e41fc2c1874b0c6a008c07d88ff281a53a42b940fb81ca03ec387907f2a7e17cc012800d064e3534083802314b229845038bcd0869041e07d85f3004a293407d85f30e1e039483f953f004a43e40068e8b0261039607d85f301ca041c3178b6b001a2794745810b0cba53f4526807103ce457c422879f13f20034118862704a60a94516410b81f61c3c06e862f0cf618d42f980e516d60d2c526410781ca03ec0fd85c30be601c452640e581f617cc06e870f26da008c2c18f1b079e18bc511851b0a3203940389489098e0f0405040e58e1e03740728a230ad203ec011936d0b063c6c1e785a9001a3f0c1908349115502864f880a106e50396387928b01ba1c3c9b680230b063c6c1e7862f0a260394a7e8d3d29220ae414885830c5e217c2d940e58a32144c28d80dd0e1e4db401185831e360f3c78b88f90d1a039207dc0dd0c5e1c3c33f84250b0616b4511851b0a261464932949101cb03941d340f39ac60f5c7f840e58e0220aa06ec0dd00464d24317870f16d603942f985ed0cbe07b484e80f3003a006c00f80451df2131c02d81c5207215ac965955327120b4c7e295751e8903ce072865f29fa18bc06e8583261216cc1bc83a70a32134c0c640e5830a03762c1862f0c2e34f432f93091395008e07981fb249e18bc38780dd0b064d246d28b6b01ca0b340c285a9099a008c8e885750a0a00341a481fb1b0a265c0988a4c804718bc5b5870f01ba03cc0fd85832692369400682cd249e0d240c285a9099a008c15c89e4804703943178b6b01e607ec2c193491b4a1c3c06e8c7f249e00341668349030a16a40fb81c5099a129401182e3144614146c28645057204c452c8c1716760a9462740238692008c07bd22f1a9503ce26686730b0618bc2d985af16d603cc32e82050a2633c429c40f38b061c3c06e862f0b662e0c072807116d623fc4dc80f308c2522411e8c87157e2932079c70f01ba160c00680e500e20d2431785b317062dac17282eb02ce3fd42e68a4c81cb17cc26540e38c5224c4a7e40dd9e3e4db206dcad5158d036636286c10bf502de2c1869f0d320b5c2a040b38b12397a055c6a52146216c89881e70fe2240a054cca922ad028653083b914990246361931880870ef42dc94f90fa900fe384933a807b00fc01e8323001a307434d8c9900862cf401e803f064634d464a8ad1033a024204fc61d29aa1f0c879407f9c46002a01ec00d007901ee6889535237e01748f2403d80fe326401f872d192e027c64a8043167a01ec01e409f80862cf40fd807f1932350401f407f972a00fc0218b3d013e325431981fb2a6a01fa04fc19d183a2b44048c2ad0c3a1a94ac48be0811b0cbc172407f992e52140f7407b807e2e544ea948500f30cbc005403f9936003460e8043167a01e401f819d0da501e62508c948087010c0068c1c808706740218c950d4a189c8048ad080874fac0218b9517c20d0435b9133027e1cc203bc19d20e9010e0218be080a704fc8334043868206740218c990c42014c7038c9a80a7010c64c82a906a608fc0ce8323058a33b429f404380862b441a0819d131e3d7464a8c97008f15e44bb404399361b9c568403d983a06745f0833d007a3264a7086d6807b2b4401e8c9b0ce62e546a48be0807f0cf45f0403d9d6a30745ca86310d4a0674311812717c100de1a082a52265005e87d9032802b3a6c173400f81f614da005cebf1e7201dc799803f1e6e0bc401e801500ee003c0d3803f1e6e002c70c80171e6a01ec32b80470ec200da00bc03d002a00fc79b800f080a069c0448017011a123c0ca8e69215a0194021807e808f00540058e1900ee3ccc023800f034e00fc79b807b0cae1f448a380792a0e014c69b408da0f2007c208808d23e210ac5b5809e811b0e7c8824037918a058c01b80a08087038c955403d9e7602443fa800b1c3200fc79b800f00ee3ccc0218e9d011210140d38015007a34dc22a8555002e02ac05484c107a60232054c1af0a4200fc239847525c63cd42089079079e0e049748e0f2975024601f8f37011201dc799800f080a069c00a803d1a6e005c3e69397011b3cd41f7841123e210ac0258dc8808703ec26f91dd1196541200ac017002a11cc0218d3700a6557c79a4053806e003a021c07300ee005c02988c51e7e1044021842a80a701dc039801508e609e40058f33001e005c0468f35082241e401580d900a605ba046c00b1c32011c05480790e6609e401f8f37080a380470885b71cd202dc792808d0cca192a046cf410c723cfc021814080a700fc79b81af2a2203da00ac0a90016386403b8f33008e00fc79b80911cd2005469b8053011a3cd44628232811b09e400b8411091e41e401592291e61014e0058178802b024473480b71e4a09e403b8f33001e148401f800b1c32005407d8e9d011a06bc41a818f24b23cd4a27848907a6036a00ac0911cd202dc792908d1de202cc05480771e66003c0d3803f1e6e014c791828303923d0400a91190eee153c0e04053812239a405b8f2504f201dc799800f001638640478f31036a20d479a805301b7))) (q (ReplayFast.packedGroup 6 0x118c0a081d5001a2ab40ec8aa1016e29fc3c48633033a187c09340b780f6279417288bd2092007c018823f016d01ee05d89e5001a2ab40ec81fb14fe0d040e481cf0b4e17cc0a0807b288e0a4c56141c993ca07240068aad03f629fc1a080bb03aa2af40ec85110c4e1bdc3e481dd00f657220eec70910ae1ba20ecc9e501761a9435381af157a0756197873c839f02ec0fd85f314fe18840a041c9865e02ea0e0d4fd0462209a05dcacb0176079c038807d001a2ab40e08a7f068202ec56581e700e206bc3558623019a0b4c9b7928d0b91070656580bb03ce01c40d78623019a003455686a322be210c427884720aa1f24550833d219245c4a698521053a276456040bb839218b40e081af15961aac0068aad22be02ec42288430f6a41544d88aa083932b2c0068aad038206bc3118fc1158e162453f834107260b4c3ad86c70a22142c3508abd087a2b020e2c5e51a79070656584a114fe1aac0068aad13ca05d40128140835f2f540d78e7f00f906be0d7872d001a30440e081c506922e2c0d786310e120cf45628c77287243843d6872f0f5e0a743da886f0f8a412c9888f49046218d44ea82730cf60a6c0768e931482275a0e2c1af03870c8c34d41c1801a30445628b350b2a1f0c3e287c10f6a1ebc82a81c303822e2a0e1c1af05a2412ca1b8231294a31da0e0c1af0e12414c6c98c6f22ae12220d7c1c11cfe2f5419e8141171601f435b82d11c26291c0d781c3033a430439186f72b1242ac89d913d0f5e1ef415782a30c760be42919152838731bc87281d50282395c18441af97aa01f470981af0282071435f81c318ed07163858602838726a456241c1801a30420d7c14106a606bc59a82a922e21f14423915f18f60b14829835303630d242ad41af828217fc0d785050a3243040988ac4835f18b494240e381c6272a0d1c61f0e561f9c40b893f072e15dc275418d8bda09f203ac5890e1218a42f88a4500ea19da0c5c2411f8105d6368884510961e7c3958827027e4c3208cc0d707d903d619e86f70f7a1a2c95c8df70a62073c3c940dda9060d0468187c280f705046df8aac80eb3f547a7405380a62ffc03a8bfd0232067403b800d00e207ec589899922c101d6552805317fe0464a348bd300f62fec35686cf10861fcc42588210fba1e3442287ed0346067401e8933126a03745f384d908b60ee423f90b909020e341cd80f9035a01d41ef8b6f027a045c039817480eb0ee410491c5045608a42df827f081a01d42bf911681bb014c5ff811928d201ec5fd86ad0d9e210c3d5818d00a62ffc03d8077296601c203dc11900a62ffc0ce803d00ee24dc80c838b29d62f9c0068aa50afa03d2029c07700a617cc06e8bfb131e01ea06ec5b700ee014c2f987090c5e2f4c7cc8be716c20ee406e405397fa062c5898621154a0a9c0d18119007a1a9c0ce8077001a26640298cf2835717bcabc418b83162ff455282ad06a6068c19781ab1dfe542c78641ab83f601da0d1ca2503ce01dc0388bff032f0cbca154119838604645fd8aa5032e003407a4119832e2ffc552811916de1ac4367884b0f1a01dc00684a100e22f1458981e72785065e0cb80770e1217cc317925b2972263c0d181ae831700345e2411982322ffc304818a834b0ab432a418b82322ffc2558077154a062c0d7819782660cbc144418ba19a06aa08cc4ab17a612dc5f38e8f00ee10ec49b818b0232405a0c5c07700e2062c0fb81968317145486c843b005e206c090814f03161a641a89304831700bc08a86a109da062c25380d52161065e49b8ed3220d04660998b1908d901de0e18aa5001a01dc5ff915f108a03d40cb4077954a00345fc8bd3038606c403b803d03821cb45f3811917f501de03b81a483632a9400680770361070e6958a2483832a9400681c117f2070c5ff84cf065e14f401f80770bf1070e5b7803d0d6251a444541c1801a2f1455281c117fe1284a348b1313323d7a0e0cbc5154a06ac2678bfb1f2626a45fe41b98f5620420d8c1af034a2a920d7c1af17f22fec5b78aa517a652bc408832f103a2e7c9058be6835f1c245fd8b6f0be618bc92d8bd3152e2f9c1dc8aa52b163d5203bc1ab17f22dbc5e281af17fa187415680770c6a19e203bc1af00ee18b42c489370c2618441478ef706fe0af451241af8e1217c43148641274e573c33b4077933206ac03b8bf8835717bc03d957916260b145e282a506923e3a07acbc516de2ffc35880f517f212841a38b1281eb2ffc2c48bc516de1ac449b812f0da2218c1a580f5109e148431a87c929062c4c316933d121e184414785eb210a0dfc28b89f514ba026c0cf407796de2ff45e282ad00ee01bc5ff40778d7e01dc0d4c32f057501de5e28bfd055a18743528076834b2ff45b78a3517f501ee384862f203246fc1bb81a324b601ea0d1c5e11f2d01ee317807a832f2fe45e98bfb102652ba0cac6c10e12133c219418d97fe457c425882117f62dbc1048bff22be213c3e4818d0b7a18d40068bc50692520c58984a1267a17ec10d8f46831b36745b74185923e390a0bfc637224d059e011842a828f15643788cb2828b187431b85bb25ce193a098c2ad2b1104662888e251cea52ba085c5ef0b6903ae7ea80ea820f4524815917c81f71a9c40740e58be6009206ec32f1f91028605080cb0a990286a0691911d8d) (q (ReplayFast.packedGroup 6 0x164c366812f0082147431181b726fa04dc8c4838b00fa025428784bf02861b5204ac5930d9a00340db8041025e003c9be81372312188c1c580d10c5a1abc02986d1108a213c40987b50f9216740f38095187e3d245d840958d9a00340db8041025e147404a806a836f188c0bc800d025e01040db8b23160e2ccc35883970da203444258b5b0e5611345ae8655055a0aba0dbc0410d5604bc2c983930a1e188c28e83970da2050e42287e307fe024c9ef4137888210f421f8347026e00ca04ac44d0e290106020803d073a06742c98623049a0e4a020c0410b260e4a020c623028606740bc84bf10120e5c40586d51e3206dc422884b109a11cc40987e30fba20342bd859d07ea0ffc1ed855d080a037c020809524c60f0a0a1c19d001a05e4366918506be050c58e8b771812188c6d4862d0d6203443678c21108a212c3f181a307ea39cc611435f801a1b348c2819d25aa3cbc01e4301867a412ca7790f3105106de19e86ab0da2210c82a81b7007a455c5ee41b78286014a0c5c51713b238d44fa4189867a014a0bcc18905d205e20c4c189223a05e20c4c189036e05e411f8593031640b428e81391d2223748f190d925de152c0518acd09fd062e0c481b702f218940c5833f1c0d062e3558625047e164c09c8a9f043e0e4c0f484ab060106261a08179036e147435586250da24dbc4228843109e1ed482a87c902720d7c2ca917103124fc40548199089a05ec578818b1bed0d7e355862506824dbc1a8c50f00a506de11f8882831323442a890c882f300340bc83410b260cfc355876682f31aac0ce862526dd048686c84a526e64de400783a1024205869a4863308ae1c94019400f8266003a079c3772049003e264937321b2447421d92c3036e003c253818906d5003e961953b21b210ec88e9373036e0dc423591e301e606247308161001e34940bc416180fa031437e816114aa376c20a86108313224c1bb841107520174066918114dd03ce961843b223a0d449b981b706e2478cada818902c203cc1bb83a906be0adc9c692f5062717fc7fc40f39d120d2403e85fb01e63ff20c4d2c3259e4e2421d81b706e2003e961953b21b24b3c0c4911d08e60c4c7538faf1da23ec47d58e2d0aaa1014007437181aa054c1b5c4a713a2128a0dbd2cf25864dcc859836b036e249a1b5d2cf26e6152420e911d1126453c85992c3289210ec23595530dfa0dac1d48051143a01f21b5c37d0c210d4609990d9113a022c88e843b26e613246e38ee306a254ec8f1935700ae42cc01983771d1201f42fd88c086d33eb43368fb286c740e4234435f899210ec00f881909621bf470d43519c2a3b8a1a3c031067318b42c8823906190cb65db8cd5170a332a189d0fd1f8a0d2496e92651dd62f22186c61328c2185a16dc44705b6591c58a4309851e33e413842f18ace47bc6b242ed833a0b86311832c859b197432542118bfe17ec3208210837706ec63642c794e60ab451b4285816e050415393b480870a1402142bd86ea354215dc1fb05c90ad600685ef2af50ace19e90aa855f2ad4543415d9d2e3f5c0ae8e5a854712cca5a429f8d7e25b20a3c4b3028d0a6e9be850c85074aec42e889481c71c242f980e284f71444a164105820a34f213bc623102614441ce845d24f109ae15681ec84cf07cc13b41f583ea520a12dc61d072e4d42072c0e51231093e6118b1d0c422abc6ff82c50b0618ac12d85ef184231fc1278f2b04122ddc1918f7c849f308c58e8621155e37fc12d824f084d096e4ef8c24849f18aca238a2e849b12f447241478d6a14a40a3412d8a5e4eea054c9ef049a2bfc0548139065e0b9c34f93e681530034127824d15fe0cbc0a0812d15e62b5c25c834901523ebc2678ae084a70b940abc1570b023692127cd2b13dd0936126800d157109360968af3049a12fc05b424d8d9a04b41a9871515e64a7c2928aeb13de4eb430d88d11551092e695929680eb190403a40378d6e00da0efcd8703bd0436194810c848718b46fe40a386d2028a0ecc34103b1090622485e6847b34ac4ff42338a1248da115c029123503f631680fc843712f490a42059c7a17f20f7cd2b12d507b630f865483b3188494441cf8b120ad20e4c6290599056602e83aa825b27bc28d815900362bfc0e4812d15c213346d0412d8a36056400d8aff016e04b456b8d2b153624ac42287ed2559006e38588d5003507268e180b71a562a6c0968ad7125621143f684bd0a3614441ca845f022e067a096c159234a470c09641599a56146c006832f15fe4a0c095819902f62a6c55c87b524122aa200dc4d720a634fc2b78b3f20fe2cc400d81b702b102ee4098dd8816f02ec19780bb016e079c03d81c9028206bc0068aad039e44e456386bf152618740ec89e5025606a444a921315422b0c0ce833d0d7a3b1424481dd899e3eba0e7cd2b13c907264f280bb154207240068aad067a01ec0d78623016e079c0ec8abd0fee144437b880f1a521ef44338629136107263849223065e13ca05bc07b035e188c05d80b70282279475a8a930d6e003455681d90c52511ca8f8ac31582073c15840b781763ad4549800d155a01ec0d781d90c3a072453f80b70c5a049c55041cf867a2a820e4c00d155a076496b80b793ca02ec288850f157a2b0c26888b280f702ec19789e5017601ec75a8a93117a) (ReplayFast.packedGroup 6 0xc3068d230c1e001402780ad0bca09943f289c2815b181c0c986ff0dbe1b84074404f800a01ac76580831be50016001806b000a013c058842d081e1d7405686bf1a9e0782056c2650eba02bc56e81e10d8218dc05640b18c0e000c9e38d952a3e3b02027c04f00d63b2c0418df0809f183c30380030c1a01ac0c98191009e02c437f80af01aa038c07486e1002d03a6074947a81c71b7c77640d58c1a348c2aa80d501c61b7c37186d92c76427473b826481c740bc3708fce81ab1554267810d06923fd2002c60700061834035800501c6064c02786ff01aa3bba071c083000600143068dc10c1a020c2aa8e0b010638343728dea81ab155481886df206d02b629489a680d701ac3068085010602b46dc804f1d7102b603586070006035405682871e9d02b605680e304c62322071c085010636ea056c0850106013c6d580e319c236dc2aa80ac81c7021404186e51b5d013e207804e81ab021467380ad1d763a6404285551d6e1b9475540b18e1219ec95a917e815b000c057870901c602b2057c0850106021c058406b810a021c9c5806b015e3a92058c95b00a623b44dd8df7250e0762057c8c9081e18a430a86130a2e2602056c0850106021c4ad899900a623b44db8df70c4a1ee43de87a10dee0764282928b137501ae20d938b010a021c752804f81da10a2002c0850106021c4ad805311da370c6fb86b30f7209943d0807503b226ea001c00500d6000c6d980830112021c6ea8def23da35b2002c06b0006020c04480d71b663b246f74003800a000c035804f01ae035420b834d0162063c057404f800a000c035804f0d821b0c35f83492a6202c40c780ac816301ac04280831b61013e002800300d642141f68d9b005e013c0c79497015f04dc056c0831be637b46d3847d133e14944cd404f80d602140418db105fe36ba002c06b010a020c00280c1036636cc6ed8db4800b000c0358419213636cc82c92ed115e00b435085490106022406b8421083a162400282648013020c04383291b9d00166fd82191b95000e28b806b010a020c04380031b5a52fc6d8400380d6022404180870302000c6ea92991bdd000e39b800508861b040c18181015e145cad7806b0102020ca2783eb015a406c0278243046e221c999901d075a000c2678008800b001456680ad818a060c0358081016250f41f5862d0a2e56bc0cf812913ea099c11c933d210e02b413a40b180d6145c04080890106021c27c8dd5047202c42254005810201ac28b95af000a02c6094819e809f18b40448083010e22dc0278dd50c16271a027c62d07d218348438272800b18b40c18181039e013c019826704724cf47ea88b70009013e3168183039e0604018804f18a902be21e93e6815b1afc80e406b80d618c4a8f870924460674056812d0fd602bc4ac892f130e0cf435388550c4626bc89b82611a8102be384808501121394292880110da02bc4a890e3086e397447d40af810a022427288030f7a021c6fb892925ca2492056c0850112021c4ad89ad00a600f473d8df680d708fc05380ad015e02c40428089010e01ac088812512b626b4029861f0a1637dc07a87bb0d064a02092c089010604b43f092928223075c4dd406b80d6145c0888085010e3a94757826104be0a4490f89d88223232421691b880d701ac37c8709022204940c081830133026404d81cf0c22185c11c8d1b13e90496088806b0e12064411f80890106063c092812d0fc24a4c0ebc0850112021c4b089411366432c6fb412d810a021c8a1812d12b237dc497412d8ff6021404484e4824b029c00080ad015e02c4042808912b626ec4d680530c3e142c07a86a719d233948858ce28223044403587370e121be40c8809b024a50bc27c89f507d2073c0eb909f20821b0c36d86d925c605ca092c12500d6044413091370322064c04c809b0e6e04dc2878085025a26bc9f789a0826f063c84286c105fa12a46cd80d50eb904b60c78347210a0984384812d04ca1afcac786470c9252b438486e30dbe47ec05a816e825b079c2db812d06ce0de488a412d8a1e0224041857907fa0e744c88983025a261a092c06b0222098489b87370e121be404d823f014e02b405780b1010a256c50f89b70d4a04944d6850b01ea014a092c95b010a021ca1784f913ea214c029909f0c6a1aa46e1411180d61cdc3848191013602040428087024a04444ad8a1f136e014c352833d1bee1ef437b819d0a1604dc4d6956923c627d2088c08100d6049438488c90df2064404c809b1aee0444018802f0b1e0fac1bf9059031e0ce430683712386360c2fc838905e10dc672486df29590ce638482cb2a510446040806b0e6e1c2446486f901360444a94833913ea37941f6433981320ce499e818107d222dc84341118326026c11c82370c1e00cc764905d02221a8436c9180824b026c89b8d9f139608e41bc86df024a0e9a178d3a9016d01ae0c9806a84af54e400684d7288e186c3e5825706e20dd4074851b06e6431c1788d3f220a007c91d4375825649721b9c51b0e1634fc2938e1686e30dc41d24009814e0024041808719fa375c3aa8dd286e31c2c2d285ab065e0daead886e884af020c043894d11be02dc4b38341054a095c1fd435f91a61adc19b42af924223dc96888b4849b008c4e641b79426050e0af90ee81a33c0c50d8316812b))))) (q (q (q (ReplayFast.packedGroup 6 0x4eac9918b20810f043c7464085865e2252041c32f05050196104804d865e01fa024c37f070e17aa00ec01d01e23f4a01ac4952c8d007600091c31bd2422c8959251009a3c3c7df8e33003a3f6c01a8fc9081201243a0877500ca3f5c0b18e7d1cca3b5c07c847d01be0bcc6b481bf224a3e0c11f835304f20b0a032c36d08aa0f4c67d8ed6806b000400e8fdb2116013471992511f7e44ac7878035003e470c04183cb079202e4239800b00ce071c0328fd702c639f47328ed701f253748f9875f22120e4408d40659e1e37a42db800b03d63e0c7ed84ab1dae05cc0d3855502a635fc7a88246803b44aca1580012116013471992511f7e44ac7878035003e006400e8085010e3f241e48499090e4f442588e7d1fae16c405c806501f211548ee8a53001628fc3a981c7071e1c5a043d2511f7e3f4c042912b010e53fc7eb408789560f4c37780cd149902162098fd2810749447df91c31bd23f4c20783ef1f9901263e88761272e3f5c0b180491cf902063158e0880eb1adc6e240638c3e367c1c5831d026a4d92007c6a724010026006800e800b44ac10b400380ce018c116400180022114040400180061ed400080750942021c00480830266079c3da80870ffa204c002835300021b340428089001e188c496859d1ab20e2c46e892e8107000404182eb0d3e0b4ca6580948107000409c80cc80eb01d43da80870f3e0014041800911ae242c45a4087800a021404380a680eb1e7c00280010106021c03881e70012235ca3688b480131ed400480048007000400286a300ea02bc28880b1000601c447883410c4e203a001c0850f3e079c05687b5000a021c00140b1810a1ed40028001010e128405340af8f3e00044c5807103ce02b425088e2815b001404180870682096203ac7e300ea1ed40028085010e37dc49440a79bee24e2040d15f000101d604480830c464b4a002c00d0009013e363944524f600ca002c0010106021c002896100ea236c31088b9054e457c422879f04aa079c0f4804e80eb2224490800512c201d400084a112ba00048af884320aa21143da861d0d560b4c0408085010e0d2c19d89850c6a1a3c1328a29267a403c83540758002021404388fb0d621b4442287b524e22482002c0050e1e076c444404f80e22572002c001000a257404a8d2b11110016444927d0001000e6fb88d6800300340008889009e21f4041808710f60a9400186f101b9000e000800d1112013c43e807511221a9c00288a910f60a941a080030106021ca4190750f8618943cf88a304a2079c6a0407580ea135400140758006000403a88a90e120034444887b009e21f41528341218e43b4132888121c2221203ac001001a222443d804f10fa0a9404180870c420372027c001014e227c03a80030e16013c0008899010a02249378d591122225c28c8362814f013c000808501122264272807580ea200a027c00d0002013c444406b8d4a19aa027c04f00060004442806b067a1ef43da886f0f86455c44b887b21e60654454404f8c5a000c006804f015a256a027c62d0006013c0568052809f013c04280871bee1ed43e1833d0c5a000c05380ad8e1656f2053d0f31185013e31680030002013c053856b113d029eade89ba80eb1ef4035c001001a021404388851bee2222027c7090e1626ea001c8b10003000c3ce9143001a00044b18085010e37dc4a240038002013c47a8003001a258c041808703b2276c01189cd1216233a027c001128a003400089630006013c8a1833d00d626ac09089950d4e144442a94b70c4609344ed406b8002013c3db87ef00d62654956897c80d70004001804f0f76200403594ab136901ae0018001001a0214044926f132a04846ac89aa809f00344b18009810a021c6fb40058682020c0438004800700040018d2b1239000e006800112c6270404388cf000623d415287311289000e000800d12c6000c4da85170d6e233c0428083010e251419e8731066e0ab429489db1356039474789cd11e62652000c00d04ae0002002c6211a09000e042808909ca456ca64400180020c8c0008005010a02240418de300123aa2000c005000602140448083010e0d24027800111ae3ab47b68def032624f44a082a91f120a1c1644001800600140278349010a022404180871bee1ee43de8ead1eda37bc67a87a110de064c0c88e371db600048718705015a1acc0ec826500ea245a000c085010e37dc3de886f0f76200404485210002243427291571212513c48340018a4202140438df70f7a21bc3dd88010f721e843db87af01121adc7588635000223b4272915711d2513c473400185a20cf405380010106021c0ec806b033a154c227871e80d71bdc30d862507ee078c3d889c8809f021404488db1242256c47d833f22a61eec3de880110de1394871915712b21484a278954800b000c04280050a4201ac02788db124223ec19f915322da438a027c06b009e00142908003010a02240418087015a0abc6fb83370f721eec34486b70f422004274860703b22424a8f8916815b0214043835f11ad01ae02780050e6e1b0c040808501064da4091832305a63ad46d78f591d2a439a027c0050e6e0214043804f06923a8a027c085010e0ca4750400983224da2002c06b001206440029369065e0d240438f668013001404180871ba200241a4400580d6) (ReplayFast.packedGroup 6 0x1dfc918805903a60114419401d816e0034adb894f11c2526c1528f768037151c1698013002a006c08d8f9d0d8e0c5c0da800d078e4a641a6829920e64894108401ba1de001400d80151a5600745268071035e05e44fc401d800a003400d8e8b022e122400a8013026613640ac8c4b033a3eec35a80a51bce0fcc998898d14b1006e00a801305a600341738d35246201642fd85ff03e61b1c7ce8317020656dc50b8032802b0b4c361801d24620b9c02c801b062e0034adb81f30636040c0199241036a34d40098b2d0bf200548c68ef6803700749188013052e34d4006801b0df21c2495986750bf1006e00e9231000a34d40d782d30d86004c05b800d003e034c99380550b8e0504350906300521bf4136934713a628b404f801b21a100a600e9231003e031c16982e700b207cc00980d3264e171c02782970c21007e36182d3001a007c3cc8318803f1b0c0a186ea803b1b0c169800d003a0b143848f5d05ca004c00682c50cd219c438e82d301a10076002800d006a001400e81af016e00ec0f4800d00521b0c00982d305de3bfc00f831b1cda20cc14a82970b6e174c1a6921f1f0a3dec0d08f8108fa486200fc01d000a06bc05b803b03d23bfc5c4889b001a00a48f683c7003e1b0c00982d3061e06d4914800b25320a647b081cd00ba010c8ea8d1c80873e141778f7b05b2010c7d0836d1ef1017633180128077003401491ed078e001400e801f0d8602dc16982ef16362c3c02e81e7171200ec8b887c50f1608a4101831b036a48a494c827905323d847c28235039a1e543c1821310a216dc1e58f7a80bb001474f403b800a003401ac69b050900a600e86c305a625cc18b401f801a00a400c808b2b6e2384a4d82011bc10076002800d131e0b14142801d2b6e3dda00ec10d001a263c1628005050a0b4c17280130d86001416981ff03ee168481390530a8a23f47c0401385a60c84172832105a60b9c08f8059223a0074002801f0282004c04880b7001a3f5c01a81f300763e0c156894f182e21dc715941a807700ec7258fd2803b007c00980911a560c8400280b705a60034a59801d006a07e40fd82e7223a17d408f87971bbe18b42298c7f21e209042fb4035858a0a147c1401f800a007ca59848900260244190800d223a00747eb8c4b0e1e0544062862911fe3f2405084751fb5007e5da81f320464e52009c05d12be0c84006801f016a074c01a82d305ce447402c811f02be0c64adb8015002638ac80c84d90e9a18c46b38fd280bb007c02e80b586420b4c782405d864200d40e9801f05a60034173911d023e057c18c95b7002a02e40098d2b000a10040a080b7001a274c91081af013e28b201ac01f064206da00fc01f06420b4c17386c70d861b2434a8321000a02dc00681690266057c87884d9062a0a2c01a82c504d234b201ac70f251615a47e9401f86420c447d940058642017401a801f000a0d147e19231128602d40af811f0266016416980c90186035ca0c842f25d62cb4a5984d8816b057c0998059001a02d4adb91ed0bbe0d342168b2d258e13644ce81d3021102d618a9557264d01764a18035003e00141a28fc30ad202d48f7805c816b414c9188059023e00d400f8005068a057c05e8fc31ace02d407c85a7118e03d207cc5ff00b902f60028035003e3f0c00680bd0182109405a83d1175d02d60028035003e17f402e4005a46200d400f82d3001a001407c80b50222043c877815b02d23e743be811b8bf6008c2fe411185a647b4182410f800a48c405a8547159a0b4c07c801f05ce056c0b4813326ea3f3a02ecfbf242e3f2201ac673021e0c8401a813d003e0b4c02e95511286045c099815f240a1b0c36385fb0235043e01a832105a646cc01a8321027a007c169800d0222043c84486c305ce19cc08b815f063e046e7e48d5707ae0572087c00d021d044616986c72112043e190867318a216a4adb8fb280b7387c10c403585a6003419080350d861b1c02d91ed078e0b9488e831f1fa60e9407ac1670851016e19080350d8e1b0c16982e5063e0c847d940358eca0c84169800d23da00140b7813300b648fa00fc0350706007c169802b0062043c715802f07024bacab092410d8600341908fd301ea17ec15d862f06d209ba087c03507060e0400f802f005600c4169800d1c564bac1e383ce806b0c8401a4045888a16041004035808a043c466923b20f200d416985d91aaa5784598410f919a48ec83c8035001a56dc16d82d31f3a1254087901d05c9043e006921281f303c4002403585a64b1401a8316808b0b4c0068fd3008a03e485485c50ba64e6c4ce81b5092a31941a640f981f20b4c2fd83cd0796032c12940f9919a0b4c3848f5d21da0f3424784850f0901167e9804501f217e41e683cb019604360ab8eb481f33f4c46682d3001a42a42e285d327363e740da849514160d32022cfd3119a0b4c00685fd0bfe160491285d305764ca49cd82c52b6e3df469980451cc503d636185cf0bf903b64ea830881d3143c310834125fe20ec03186350f42079c0e040158d3a162c00a40dd858a4d74a9580dd03e24e92071c0c122b2137478340dd81ba49b40f98f7481bb07e498b40d5a4563b8a062c3cf2ac24c3c5b080d7018a401a05cc1d300b2409a058c1a90266139a057c7090be60daa056c25d1871029e1ce8ace8113)) (q (ReplayFast.packedGroup 6 0x2c4013807d0e1a304c00f8141033a314c353807b055a187cac48bd68053028403e4027801a02dc01481410026009c6e68b74805302dc03e8027013e00340098b75177a50e401487ad001a01f400f81af0d4a1c240478623101e09dc4e992431811009e05b809f0b6e004c05781af0af2009c0f380a504122da419e82e0804f004c03e80b70b6e01941a98013069202dc03e8027065e3c2a057c07d003e26a40a040a58026013403e409f8a0a01f404f80a5016e00340098b75160626a4ad78140814b02dc17785b700ca01f2050c32f1b21027e0508141013e003400980b713522dd2050c09f016e01f400f81af03ea004c4b4409f816e0bbc359808f00fa082404f81af003e050431b8879054e20c4416878b0f5e207c82a822927c2170472881e70aee1a3c1d885210b5e0bec1df813d08fa002c7338488813f340410a88110f5650e40068bbc811f18b4314808e812302c403e408f801a0b141428013001a06c403ec091001a38a4009808f094201f2048c091011e004c1c9409d90f204fc8914091811e003400984a100e201ec0f3809116362dd4358809d028235749bb8635108a53f43cf8e40813b0034048802514590246047807b094202440a0802522be213c3e4948313f1024603d915f03fa213a047c00d182e023c19e8bda811f004c03e808f0282003460b8013172202dc87987c30f6a1adc15691330c6a53f4118904b17b5023e0478b3b001a004c05b8c1717220a9401b863517b601f42e88730811f023c526408d802a0232047c01301ca01f2015c4bd00550236a5e81fb18ae16bc2c28e9a810327cc1048a0280f30d2c31a8104803f00340e1801f199e17cc38e92f5065e3eca02bc87f02a9007e66785f30e1218bc33b867f0162241200ac1fb002601e494880150cb619bc380805725b60c0a00ac0230be600340468025252201e400f82bf1ae2147c33887a5053a18cc643859f00e217b41a48d3d17060204a4684ef05d61a641b0849f143a005200fc63300f200342f98c870bda01c40128023011e1c04932923513e20244779801f1e4d024626382091431023631980230bda023c03c8c870119023e9978d87043a33e4a94949c811b17cc01285f30bda01e4046800b01c20af2046c0710be627c203cc09d0b0a34c49ad8e9b03a100d603c808b196a18cc4d281fb0942131c0468913006a2c641978384811b022c65a80790942131c56f81fb0c6600344358d83065e4e9405780dd190e3222045c62300262e8403c808b197218c40068c2d0d4a02346578095098e297ca8f8beb194e0cf45c2408d80f2170c52f408b95be003461682ad011645c45f5408b95be003461682ad0c3a4f2203ccb4b001a30b456f94830f862d2c0068c2d054a01e465a81e906820fc203ccb4b00f2008c65c808b09ae092c52f408b8116131a03ccb4b00f2131c355830715be0034616859517d5022e03881e70d5600340ba8c2c80f32d2c52f800d185a0d0456f82a51a562e8403c862f276e547c23b40799696003456f8cb9058a0cbc0068c2d054a33b43108caf06820a4a025c01300770164610803b184a2ddc0328aae807700ec36684a1009500ee02c8c210076308c58e8621277205fa02ccb770076308c02c8c250d6201e460f861d25fa022c9dc8b1c811700ec6118079183e18746048059184a2ddc35892fd053a0e5c98181e7025e1b44421905510964324316852103462764a4c407980b230942508059184a00ec5bb86b118461b44425872b0b122c74038824f155e4ee40f3887922ea18d410181c480b3016460f8079181200ec21383a5072e0cbc7dc407980f254e4517407980b2307c557803b1846302458e8dff03d2096a02ec70b065e194202cc5ef0d7e254c3159221009e077c4028e1c809f160442485e28097307c612804b18422ddc35886d1108a1ed409780950c5a2efc1a582d10c6a5634118833b02f604acaa4404b8076308c5bb86b10da2212c4109151155d00ee01d8c25009e012c0ce8b111a32381a027c03b184a01640f3804e80b3012c01e80590a5230642928c1b0a4200ec612895300b703344ec85170a860a3415b40598076218c612404f80b2128460f403b8076308455781c3009d016601d8c2100b201742bc86f30b3220443d5805a80bb012c01d8c210af20bb202dcb77177e50e4557405980b2070c61240598076175c610404b80b2012c6124059807630845579053009f01945bb403b8e5a309401d804b8046307c021c70f0026076c097403b8e5a00ec60f9257184a12845978a2e807730940098094806b0e8402540118c5e16bc011908d0d260042015c4bf007900a610485b70d321a7ca868078804f07a40f38b03001a2dd401382cf0d3a2da44d4833d028218c4ad78505005208c419987bd00d500a63598271053a44cc31a890e804f079c046401f844e34e2000c0010e410076000937a803700043a8401980021d2200acbdb001a305c24483b7237a15ac0dd401386420b4c172801300b243ba009c01b00260a5c00a80190bf64cbc2d385a10c250066002801300360a5c0e98019003e0b4c36385c70d42409c74694810026006c14b82d30d8e00547ac8013142e34f42ff4019811e0064013802b003a563c02d401f8036005400982d3001a007c69a92310bf607cc0fc85c71c5656dc3bf401fa1de006c00282d3003a) (q (ReplayFast.packedGroup 6 0x316052800d00b200ec0128c34817b029402c803b004a2d4a052c059008e01bc314803b16d6025204ec84f0f9200340524059808e01bc04e8a950d62003455980bd00b212840388a8503ce05d204ec047017a0164037800d018a2dec9bb884510961e7c39584a100e22c840f3809d067e2f0a062c0bd055a011c8af884f0f921aac1aa86f325f902f602c806f001a011c61c80a9175602cc1a78b5480b301bc006804700b230e40548bab0d621b444228843109e1ed482a87ab0f923ac48719483081a2fd46a4904b10b253ba02cc06f001a03140448059017a2b9a02cc00d018a02249d5804700de187435586d1108a212c421884f10261ed441090550f561f240648b7b15664544a49805881930ab454a898506022a8a062c0c5008e1aac368884b0c3a3c7202cc62d007601bc02386ab001a30dc2c4958f24be0a3c84295910bd6309c1da92b100b10316037800d008e30d45738ba726ee213c3e480bd27ba0d5205ecba7008e4ddc42787c910861eac42287b50d62003461a823f17e2352418040b58b0618ac1868025260e046472140b38942011a032d15f108a1ed41a580652ad502ae1cb8020808f00ec0598047208a502c046c13909a6087a023c0b316ae2bb402382a50155011e05a80b316ae2fdc19f808d19962bb40f486230d4a011c8339443098d02d60598b5717ee0cfc0468ccb15da188c3528cd1054e49da059c03b00de02d464990d9016632aa05acbf7016a2bb40468ccb0c461a9401d8511017a3344098948f187502f60378bad016a2fdc01d808d1996188c3528631291e049c61d40b5811a332c05a8c93073a502c0f38bf70c461a9405e8817092e02aa05ec08d1996188c2ce40b79c7e083a05ac03b21b232ac00980b3801a2eb45fb803b18760cf4228808d1996188c3528cc5208a1af2047c579127e0082046c03b011a07ec57680e51dd23344649940b0c3e1a9c5fb8131015502365ab808d19a200ec04787190191023e04780ab801a30ea047ccc50c5602346688b5700760d4c07487150d4e490c649408d804a00ea037cd2b0075019e5d3801f1755019631a80b28077008403780650076332c0068c3b00262eb40338bd10d6e2bb41cb808b8d4a188c03590752262428c397868f1c990196010803b00ce02c4197808d0956019425784b9011e022c65288d5197d023e56d88d515c9022e1978013011e015401f808b009a08245ce408f80420e641978283033a330c30e80aa80cb0cbc058800d002600ec0338acf191a012c35280650d7e015444a8c91033a37d2046c0b1011a293a032cacf17260194647408d865e02c40108067011a023c4f38a8f015201543a78ae8811f0234197800d0026019c5198a11016a43cc5348055011e01fa05ad1730f8502b63118596811b00ec5324089811202b201dc0b5252202d49ad863300de00ec05b808d19a102de009803b016a007c0d580a9199a01945d5403b816a01bc03380b70042004c006861f017a2b3c6498b93007606ac156849d191d02f603380b50d4e0e5413d8915053a024c38040b78a22293a05ac0b700de003405a8bd11d8602f495440b5801a004c05b806f016a03145ab80c9a63a30ea05ac2c516aa02a461c825d016a4024063c34919dd03160068a33017b003404480b70026019c05e90f30f8e1cac0f640bd95162a5435b90bd0c6a18dc14f8ae8817300340098aed01522a545598089093a1adc8998ae90c6a17bc35f804e816f01bc00f8a6a814b2b9c5f88b530b2a30d2037c0a50d5601bc05c80b725e63b0c88982a725f902e605b8a630046010c73c40b780de019c703406f814a019c03786f10d56508405ac62716a901be05289bf0c9a01ba057c2310c3618d4ac640a58942004c0978ba7001a0072037c00d0026019c250806f031a27a4508807103ce128403380a514660a944fe40a5a2be213c3e4917506aa107a037cc3904ba01bc5d54091a9261842047c20914cd019e23d800d14650076177812f146e023c177812f0d621b44422884f0f9202443da89ed058e29c4a5282312096289a00dc7bf100e006c00e806705e9023e177808e8123459c1aa408f825e1ac436888430f5627b4a1c8a2680fb0a3cac6404580e22b243668021002607ec0fb81ff26920b741a4808f012201142fe81c900fa05b4455865d1b2a3422048c02109b201f410283250391023e2d3802102360114192807d02da359c455407d857241fc4cb40299f5200845648fa707aa3eb48e88d4a804f25ec010c02700fa0084385832f09ae1bac35f8a490042023ca23807c8043004c00680a5145a0294048819d009602946078029069202bc01084891bba1e9a010c07d005206ac0d780a516ea1adc4a78c0f011e1cb40a0861d00423034a6488670ffa39141f1925f0c6a2292010c07d0b121afc0478517275a110c2a186a105aa0b5c07e8021049214b41f588b701c61402010c2df004102be03e872d050a1aea052c0b7005201f4197805502820ab41a98da3005201f4197805506a6542c16592f51f5900a6048819d004e2e340068c13005206bc3528c710d6e02dc31180a5067a2f5a052c027011e01f483a82b1055a31a4524951f0281027e352807b8c4a4022014c00d004e31c401484890a5201f45c68c1322ae219c52487ed00f6075419792d1033a314c59b84ad0a6a3ca2014c07d0052) (ReplayFast.packedGroup 6 0x12f435586cd007700940c68fd9007612f48af88450fda0e5422c869122be210c3d589e312ea28e201dcb01168e0c2a01bc019006e01e40068044806f00dc8af884320aa21143f6801900e20b740fb81ff0c56160c250800d0d9a008401d81e51d0e189c30f8eb1255a18d45a68d3d0ada381201dd15f109e1f24425872b034a520c5a08b290abd00de8af884b0e5621143f18019094201c435581e70c56160c010802b01522a2c0ba8779150100ae00c84a1001a1b340108025004627ac86d802b11de189c4ee401980320254097823d004200643668095008617fc00683a522be2114409812f0c460e5c2ce8fbf03ce4f2c17f8fe8803b006404a812f003a52ac0108019001a44bc025401d804200640068003003a012c25e92a30275007600c812f0272006404a812f0a36134c84840198076003400c80370a3a4df409c829b0c5a067ca9d809b1aee377c048401b8d3e021a00cc047001a00ec010915f1086213c82a87ab0f922ecc1aa8357009e007400c84bf22ae38c486c8b4900364c02027c3311531011e006803b16fe00748af884320aa08f486c8c3d22ae30aa01dc00d0d9a008401b803b00962dfc55b84bd0d62457c42288430f6a1fb43d580470c5a4a7c82b8bc70c6a103416893592872081c17b81ad1886080c2c4958f24be019411885e50dea0cec2ff81010c9a2dac31f8c3d104a1494aad4047964a2ecc10d403b801a008401d804f008e1ac4368884f0f92210c3d59055006e45a41aa8a89003218a45b584bf033a23bc00dc1bd151219340738eb121c610c413f801b0c7e061c6a4820c808f013c0068021006e00ec35886d1109e1f2442187ab20aa21143da823f06920e940238be315a63ac4871904b29de43cca1c896e808f1b3401084bd072a3fa42ff82110e52011a027c04f001a2eca027c33d0de60034010803700761ac4368884320aa212c3958aa7008e069460040479d6218d499e90e30a4224ec3168b6b00ee455c2928be9000627d40fc805a807700dc5cb8a9922be12f442787c916e2244494f905706ae0d54a418521034e18d4206829d01ce09fc5848001267a14940c58002806f007450a4019951218a45b58b5915dd001631581df00f9000e0068003008e001400f8c3900de2dec01d801918661c2c26b8e030216148435b8c372a7232cc3108b208033011c002801f0a9e109c0108047001a000c00c804b097200140378b7b006e133c559902f0bde30dc1048d811ead00de010800d0006011c002801f1872309c01b8147186d00de00280470bde0cbc7e94005801a000c61a80051872000c00680470e12006402580a1001a000c613804700de008401d864318661cb426b8e03186e0d2497094fa800b00340018c35006e001402380b1074900160068003184e011c0028c370d7e008401d90690096190c0428c32806f013c0068003186a011c010803700960e64267832f001a0084001804711aa3eec25c8c32809f0e9401bc04721ca00ea002c047001a0084001803b028a00141ae8c270716443c025400580420e641ae4003800600dc573804f16a6520c3e3872b000a011c8268058809f000c01b8005008e006402780598e5a3322027c047007654e40018037191a1a9c57382ad00de2e9c35b8005033a2fc419e81310e6202bc8994037800a01bc02381ab0bde019c02e803711d6201201bc0670076011c0ea805900de00142f786bf006e18d40274067808e007c00281ab0d9a2a141a080b880bb011c1a9800500ba151401d81d500b2007c0d58089056a019c5a891b5065e3e02033c19d25a20fe47378c8280b301bc023800500ba000c03381ab160a188454a8b93033a1a9c0988b6c800b01bc0018047065e01fc02c800525422e9a002c047065e00ec1a9806f069200140cb405986a601bc023803b06920cbc0cb800315ce001600f80dd03f602247bb4003807634ac0018b6d007634ac0018005008e00ec3528353152a0d245828625054a07a42ca900903ea1f0c2828ba90f3e1cb448582c50126140c0cf400580420cf40018047000a01645d280b11726067425c80ac80b3011ca9c803a80070d4c17780470692016400180890d750066058804680070164023803b00060064a9c819c8033164c09c829b0c320cbc26882888007011c058807b0c461a94052813100060e745ef400380f6008415686230d6e195445291c1105e20c441c863d0c76204c3f1878b0f9215eca1f83ff00060d641f381a701be1f7c00c40a580f6016435b8c91073a022c19e8bf480f701ec56d8623008e1a9401d8aa3067a1af4a9c8ae480f701640548623007608fc35b90d9014e0d7455186a5067a203c42a87ad0f86450c1804059808e1a9401d870900b218c403d95af24861414053862315460cf404ec80f10aa219c8a189b1226101ee177807b0b6e0824026804680f7011c02c881500f6016402386b7007656bc28e894b01160cf45f9407b8e5a011a02cc0470e120164282928a80b301ec023803b00b2029404f809d16a10296023803b15ca027626b81ee80f7065402340598a9e1a942a28059168a01ec56d4059808e0bbc1a98529065e0d247d84047808e0294059823f00760164012809d22bd02ce05980bd014a011c2508bf08167011c037803b00b202f42e180a5018a02cc5d38cbf255e329457390d91a92323466384bb0415)))) (q (q (ReplayFast.packedGroup 6 0x37e002860081bb001444640d1800a398a066c0051a99032600294d6818b001481f40bf800a405205ec005115902e600289bc816b00144b240b3800a32f2057c005174502b60028bec814f00145e540a5800a3102050c0051891026600289f0812b00145374093800a29e2048c005140d023e0028b80811300145cd4087800a2bd2042c0051685020e0028b66810300145af407f800a2caa03ec00519b101ee0028c0680f300145b94077800a2f9203ac005128d01ce0028b0c80e300145dd406f800a28f2033c005145501960028aaa80c700145a7405d800a2b8a02dc005151901660028aba80af001454e404f800a2982026c0051431011e0028ad8808b001452c4041800a328201dc43d000500de316827101d609d201ac4fb000500be31186dc80570e540104029805200346224029805229d457d802b0006300c19e87b319ba43cc3e4802f21aa011464e85090c021bda017cafb180600a453a87b319ba0ab40158cb723be46f2014ca750056000c1a98cd5029200a465b85451a561ad421c9157176e219c43487b50ffa13841f18c0306920cf4017956b05a233dc37e82312a8a208a018c031045500ae53a802b188a145c6018035005200ba01ac02b180631143d9803b008100be65b803719a900ae389802b19aa00d4601402b86ca00ac28b8f0680570cac37c802b139e0924017844907d6120c04c402b8e2200aa016c02d206900d65b180350a1e2d8ca6b8d2b008e0ba48e54047976e1adc2a7833f05820cb435e913d02f6145ca4f8cb6805334ac5db8c03008e33541a989cf006a2d8c86c91cb033a013400185170886150c014852109fa05ec8a980750f7a18d437b8601267a0a3415b818a805300a4871404d99aa436464e8afb05a2011c239852529924fcc9db90c510ce0a8415587fd263e0f941194047867a300a022d0d52395010e30c80be808345c457d82ad0b2a33742b58b628077337419e89cf0f861f043e487b520aa2614263858900760fac300800f193a10f42ab8bb70d8e3e545219379059e32dc19a86b502f60914382403ba49a32dc35a87050e06148431a919706de003c64e4037a2ae00a643387b5005100d66228afb29061f0482a87c30f6a1f2462283410a9e189c287800f101e327434086850e0a4ae42908471029100ae31893ac805334ac09588bb176d006600e8029003e30ac0208ab100321eb2014c02b12e200ec00e8043185630bc01586f312ae00d48e3882f105a204c82a80291d62079c75a8b78806b18d431b80370069010e0158971007600740fd8196807749cc015c01d005630bc01d802b185e0074021872d0069010e55882090b6e0bbc026801c808300740e18b7915621cb401a9439178100ee0e18b7880571934015801d0076020c614403b8a1e00ac615861d0c9a1a9400e895714da0a4c9b28035150618d401bc6bf0cea0d0a015c02b105e28c400e801f185e2ac430f862b288e0754614804b033a1a9c00780630f46079c0fd8b1f1506448c09f86528057007400f8c2f0c3e18ac518944703aa012c0ce80fa803b00146184019803a0064618401d90261cb404780348033188c00c8b1f0c62204c01581e7019a00745b58d2b0081006640981e91a02006401a402b80323f0401a401d8b2600a409c835b03ce0bac169801d065e30c200cc813003230bc30e80ab0b3900a62ce838b053636a200cc72d1862010c3968c3112ae05e404a8b1f142e114a002c013003201c42c193490d9a00a400285a9005606340118edf03fe07dc746800d0266237477186cb0a8a1a8416e921300ae3ec2015c019005201c400285a91dbe0efc0ff934903ee128400686cd004217f401d8037008a27dc35586d110961e3425082c500e216a476f934913c60a9c0154045804200640068029000a1b342fe803700e2079c02286ab02e901160108019001a00a400286cd0bfa00dc9a4807103fe07dc1df803b0b523b7c25089dd09420b149a48071055a00ac3c7884f22bd00de9a4807103fe07dc1df803b09420b142d48edf0d5602a4368884b0f1a28ec01582a5140900ae2d481f703fe079c11780731a86351c1718d6b084d0016014801900e218ac9a484a1001a1b34910807929720e2c74a86ab0da22114421884f0f6a41543e4802b000a00dc51d8e91016900dea418b0b1d6218d4a7e823120962c5a002c019001a00a403c922107164d24038862b29723a5401584a103fe07dc35586d1058a32c400282ad1ad6109c7cf400590961cac42287e324420e2c31594b90b06348401b84eb0eb205ac8e3850b164e2c8c31a8003000a14ec8c94037854e1952015c4a100e21aac368884b0e5621143f181e70c56160c0548a8b005600dc27589e30a163a44001403781521aac368884f0f92210c3d59055108a1ed40f38175130a0c0453e402b952205d453d40298056006403884a10d9a00dc01485fc806f18ac2c1818480530064002800d006e01c40fb81ff269200ec1a48028807718ac19285cb198100ae01d8037003212843668025031a36048af800b109e1f240159483010100ee00686ab00420064250804b097a1b3c425872b108a1f8c366803b094200340108d210c56160c2508046806f0064315858309420034010915f108a212c3f1872b006e012c0228d21008f14441ca855f09d62ca2022c021001a006425080370096) (q (ReplayFast.packedGroup 6 0x674000812b2a9205ec90487b50f86144402094df008d000e000807d02560cf400880030d4e01042cd804680070cf494e93548003000403380250002019403a8077002a001431880110b86014c007839d1a5601e405b80ad021604ac01880170006053c07d8114802f00440128015000201dc2e1819d001e014c0158005073a34ac05b80ad021601e403282cf002e20443ec87e1003a05342908061006900761ce811b024e088c01740178022009400a80050002019403b85c3001e0e746958079059e005c07c869900a602dc056810b0d6e0d2403a90550f561c0c38282f705f218d42908203027a466425183a5004e07e40b6805e802f45f40dc94368007042c3c08fc7006603e408386350006393a007c5c300a60054002839d0026005c03c40018026009400a800f0002472c008823f009a02fc03780bd00510006012800f002a472c00280110056170c000804b014a00749454001833a0044015833d101e1f0c01b8087000200f201bc12b033205ec072400f804a00548e58011006e0674007804b067a011442a802b228634ac09588bb0111003e0128051002a001405d839d0022144408880e9001e1ef4a52823106661a3c8984051804a01442888011073a016c19e83fb102e1f9c8be80f9272a01861f183f480b7009431886ff006e0294009801d80b20e742c98011011e0d2405b801d141e03e4a5286c5051e546c1d2866d1fc500de387810d1ae100960128045004a00dc008805b017e038c35386f70f7a203c3d680610026023a02dc0e30d4e024405f880f0f8616540334025804a00440158037000a01cc8e580050022016c35b80dd006e144440786f70f5a1ef4030839d0115018606e80a7287255aca2180f880b7016c01291ca80b7004401580dd006e018400280730a22016a039c0850096027c511819c80c30374011819d00b7016c695807880b7004440787c300e600dc2ca8136806f004402c804700b61a9c1a0800f0a221ef404c802b00ca00dc6958056806f0d0440788671d620b04ab5863502f608c4089819b00c1004600880e10192189c01280908023032c30f861b0de6037c00680b9010200441a480710d6e160c05481fb006e367c64382312ad61cc43db87af019e53ba008c01101bd033e11082251a5d032e3118051800a00560fd80151395005e08d8b38802307ec33940098162005c0088008802f005c008813301a9005e0588017001a033c86c8133017e03a40658ee307160142067cf69084d01460588011000a08ec771810f01fe1314094401793c202c400b8011001217fc06c85fb00a203ba065c011016200240644051802203cc0a5823b0dfa043c2c6925e802f02c40088005223a005c00681331d1e0bac2ee80ba802f132400b8011025d005e88390d9205e00443eb80b108ce0ea40288d7b0246408404a81710932005a008c133134604cc06580b126e60044213800d01a20b147cf40cb8266032a008c1330022032e4f085a92692033a008c1331dc6132409992bf0df64dcc31794b90746043c07385a3002205c409993730c5e52e41d192bf0df6043c05880e7004a053c06586b902c2493a065c0cb0a55039e31792571f46394c2c3881b189a39848538153023103962838525067a03ac82f868901cd02e630f80a08103187c03d407d8056147428d81110c46187c002802501c2010403e81fb1b3e0e2c009811b167201c2015c1110a3614740158081020a04ec07280b90d4e1a0402380850e0a4ecc2ca413b809602943538b85026f34ac0474105810200ac088851d00ee1a9c05c40e5810200ac088851d01ca02e435386810082011c38293b321e502e6282913d01720412072c02b0222147407291cb000a02ec04080b98a0a215482a913d0d1204da01ec03d010e3624353843702621acc838807d1ce603e2040c02b0a36044428e85050a4a0294029803d0d4e04ec37b87c9010e4024879808100fa039400280b9017504ee31186270c3e001404080e500f900ae28d81110276149437e851b02760374379851d022214140158077027e001405d80b7015a04ac695803100f24fcc0be90c5059e1e042b6413f814e0194072807b055a046c41b402b8a3604ec28e81110a0a0cf40259185005504ee0c480a48173044421b86230a361a94282806b10aa1f2482a813700031494299853101720294159917105420aac00041378a0a1bf483887070c6a561a05dc0f9017603e431180e90a0a03d605584c481771414088851b0a3a02ec02980770d6614946ec929b102102ee31180bb014a03d419e84c481771acc31186a5056251bc19e88670176012a09ad483015104be21d88191a3d01ce69580728057149401590dc825b043c01a4129a72a03e2010c3dd0041049e1f08020824b0f54010412387ae0082090c3d90041047e1dc8020823712e4010411989b6152208bc4db20b1000e1f580028223145c001410f8a2a000a086c5130005042e22180028087248c0214109803e0092082c6b301f103aea0284e2819b143c04340bf81d603342b280be82070034037410180ae1af402e40fd8546008207dc1830005039e433870480530b4435b833d101e215489e958905661eb48a185330a62039c17b8281209500160028028804f001401340f9800a131a07ac0051aa503ae0028bd081d3001468340e3800a0c9a070c0051ab5) (ReplayFast.packedGroup 5 0x38c93b400780020014001851d02123ba476f823d0b564722002c003001e00040048011000a03144fd800700260d240178fef1ffe18c484e8e2124be17ea002c005001f009c00e40058006003c05f80e9002a18c403380bf000a188c00b800501560062007c0010076000c0088017000e001400491890716004c02192fb069212ac01786310056006c37880cd00421c14290800f1aee4bba010c86710d221bc40987db0f921674010822722e1006e00b80050c46006619e86a50139005600880050d4a000406f885b0fd202ac00c83f501f20f8c31680148033188c07a401180221c3c00085190006004c6b88027017e0374064800925f6001435284d30ffd004600c800112fe004200cc0df0006005c00286a5004e037406880bf20e9005e0818001002e25fc001800100120064052850f10821e9a00bc0050006188c000800900321a9406e8017014a143c07e4017820602340004007804a009c0128001053600a400b800300260d24016953b005e00cc911829b141a494428e846f23de19bc09c937d0062006ca03829b089e01b46af8e391ff63e2c977816500721a5c13f80071d0204747f995770eae195a019c01304f900be2138312805b0094000937d027200c400d91a08057000409c937d0062006ca0384ab001202b402983510f4d005e07c811f01f2000400180090032018c02e89a9016618c407c80010012017400180130bf6005a014c025047e009e00084f30012023409c937d0a3a010c93f819f014603045668097298200b48c4811723c63d94007402580ce00740088003000a1a9405f80e90196215482a883b102e01ac3de864d047e000400480ab00264bec8be913d0e0644c42ce84090d1e072c3cd83328023040c00180e901be02fc00880050d4a00040048ee7016602b4098805c8023001435280bf000603a406f883b0e560044032826b00f50046000803b000603a406f80050d4a02fc88e94d1002204c4049401d8122000c03780c9017e001435290090131005e0768349286a02ba00ac03b021e00240078f0900d1004600080090202021a007c03b0259000e1748001801a00040018093001e000c05f80110d4e01bc04c813100cd003e02280039a5600040088003001e01dc03d86a700ca0ab400a80dd2845005600880010006003c03c807b00ca373407c82ad00ea005433c400f814e000e03e80010022000c05080b50096023c02c86a7001e005c03f82c102f6503a00bcdcd01f2005c00ac6350029005e35b88a4802b18b403e925f2b1a0a3c095819f01360984175883d0d320122007c5110095000e0008011000601c404480570d4e144409840038006))) (q (ReplayFast.packedGroup 3 0x3ecc1668fac800f25e400080b101ae030c00280091f5e133c00380010006352c00f872d079e3ea409283a51f4d0026000800301a612ac0048177007e2622004c0d701860014003c42f1f590016000800d000a235426b88950d7e000c1a48d4b1f5e048c0908fa928223e9a002d0530001000e001800501e244ac9e74005802600341a48fac80070cbc000c001000a4a4400280030046001c04a80010012003c0038529009d003e00780070002002400992fb0e0a21bc3e4810329060262007c0070121000e00880e10006034400380e3017e203c00787c3014204d4041401180060b140688013018d003e00380bf0006) (q (ReplayFast.packedGroup 2 0x440048fa702420772004c979000e3ea48408fac800f0004003821d001625e40018d4b001a00240028123024a3ebc7d68fb3230e03dc26780010162036a004c0070b6e08740058979001e004400494f6802355847d6400f92f2001c2db821d00160024a7b87e51f66003c69e85f8801f3cb400040098b6e) (ReplayFast.packedGroup 1 0x20cbc00989791f5a00040018055000a109a001c00112f2000c6a580071f52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36507 : (runProg 6 (evenMask 217) (s36507,get4 s36507 0) p36507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h40 h52 h63 h64 h76 h80 h84 h90 h93 h94 h100 h102 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36507 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7795 u31 31),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z4931 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R Z5574 u93 93),Z1977,Z1977⟩,⟨(R u117 Z2746 117),Z7026,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z194,(R Z4063 u14 14),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5063 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,(R Z5705 u100 100),Z2213,Z2213⟩,⟨(R u57 Z2933 57),(R (R Z7260 u31 31) u40 40),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4323 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,Z5209,Z1369,Z1369⟩,⟨(R Z2346 u125 125),(R Z6726 u40 40),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7513 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z4554,Z629,Z629⟩,⟨(R u65 Z1700 65),Z5441,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6879 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,(R Z7694 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R (R Z7825 u40 40) u52 52),(R u65 Z25 65)⟩,⟨Z971,(R (R Z4970 u14 14) u93 93),Z971,Z971⟩,⟨(R u71 Z2023 71),Z5612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2787 62),Z7106,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4096 u14 14),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1187,Z1187⟩,⟨Z2237,Z5786,Z2237,Z2237⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7333 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4371 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5239,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2401,(R Z6770 u31 31),Z2401,Z2401⟩,⟨Z3322,(R (R Z7559 u40 40) u52 52),Z3322,Z3322⟩⟩,⟨⟨Z705,Z4599,Z705,Z705⟩,⟨Z1746,Z5476,Z1746,Z1746⟩,⟨Z2590,Z6898,Z2590,Z2590⟩,⟨Z3531,(R Z7726 u40 40),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z4993 u14 14) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2852 117),Z7148,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R (R Z5130 u84 84) u100 100),Z1228,Z1228⟩,⟨(R Z2264 u12 12),Z5818,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3047 121),(R Z7415 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z512,(R Z4411 u93 93),Z512,Z512⟩,⟨(R u62 Z1515 62),Z5274,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2438,(R Z6824 u40 40),Z2438,Z2438⟩,⟨Z3375,(R Z7596 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4667,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1790,(R Z5512 u93 93),Z1790,Z1790⟩,⟨(R Z2638 u52 52),(R Z6945 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3614,(R Z7747 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1108,(R Z5027 u14 14),Z1108,Z1108⟩,⟨Z2171,(R Z5677 u100 100),Z2171,Z2171⟩,⟨Z2912,(R Z7195 u80 80),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z337 7),(R Z4208 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1322 90),(R Z5162 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2316 u61 61),Z6037,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3115,(R (R Z7463 u40 40) u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z580 76),Z4459,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5300,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2482,(R Z6852 u31 31),Z2482,Z2482⟩,⟨Z3425,(R Z7633 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5544 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2660,(R (R Z6992 u28 28) u31 31),Z2660,Z2660⟩,⟨Z3671,(R Z7769 u31 31),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7803 u40 40),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4952 u14 14) u93 93),Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z5588 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2757 117),(R Z7030 u40 40),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4071 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5067 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,Z5759,Z2221,Z2221⟩,⟨(R u57 Z2940 57),(R Z7270 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4339,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨(R u62 Z2354 62),Z6737,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3301 126),(R Z7520 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z647,Z4566,Z647,Z647⟩,⟨Z1706,(R Z5447 u100 100),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6886 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3506,(R Z7699 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R Z7830 u52 52),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4976 u14 14) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5618,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7123 u40 40),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4111 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R (R Z5112 u84 84) u93 93),Z1197,Z1197⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨Z3018,(R Z7356 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z477 76),(R Z4383 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1430 76),Z5244,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2407 63),(R (R Z6788 u40 40) u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4614,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5483,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2602,(R Z6912 u40 40),Z2602,Z2602⟩,⟨Z3550,(R (R Z7734 u28 28) u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1084,(R (R Z4997 u14 14) u100 100),Z1084,Z1084⟩,⟨(R u121 Z2126 121),Z5650,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2864 117),Z7154,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R (R Z5135 u84 84) u100 100),Z1232,Z1232⟩,⟨(R u76 Z2272 76),Z5825,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3060 121),(R Z7436 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4421 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5279,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6837 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3384,(R Z7607 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u100 100),(R Z5518 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2644,(R Z6961 u28 28),Z2644,Z2644⟩,⟨Z3619,(R (R Z7752 u28 28) u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5033 u14 14),Z1115,Z1115⟩,⟨(R Z2183 u122 122),(R Z5682 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2917,(R Z7217 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z361 71),Z4223,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5167 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2321 u61 61),(R Z6325 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3119 u122 122),(R (R Z7479 u40 40) u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4476 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5419 u93 93) u100 100),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2491,Z6860,Z2491,Z2491⟩,⟨Z3441,(R (R Z7647 u28 28) u40 40),Z3441,Z3441⟩⟩,⟨⟨Z877,(R (R Z4913 u14 14) u84 84),Z877,Z877⟩,⟨(R u117 Z1911 117),(R Z5553 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2664,(R (R Z6999 u28 28) u52 52),Z2664,Z2664⟩,⟨Z3677,(R (R Z7774 u31 31) u52 52),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R (R Z7810 u40 40) u52 52),(R u1 Z16 1)⟩,⟨Z942,(R Z4958 u14 14),Z942,Z942⟩,⟨(R u71 Z2010 71),(R Z5592 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7048 u40 40),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4083 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5089 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,Z5765,Z2226,Z2226⟩,⟨(R u57 Z2947 57),(R Z7284 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4345,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5225 u93 93),Z1385,Z1385⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6744,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u126 Z3305 126),(R Z7531 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z683,Z4579,Z683,Z683⟩,⟨(R u38 Z1717 38),(R Z5452 u100 100),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6890,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3517,(R Z7707 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R Z7845 u40 40),(R u65 Z33 65)⟩,⟨Z1023,(R Z4982 u14 14),Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),Z5623,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u126 Z2813 126),(R Z7133 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4115 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,(R Z5118 u84 84),Z1203,Z1203⟩,⟨Z2245,Z5799,Z2245,Z2245⟩,⟨(R u57 Z3022 57),(R Z7372 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4392 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R Z5250 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2415 63),Z6799,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3341,(R (R Z7588 u28 28) u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),Z4631,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨(R Z2610 u122 122),(R Z6923 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3579,(R (R Z7738 u28 28) u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1097,(R Z5014 u14 14),Z1097,Z1097⟩,⟨Z2147,(R Z5666 u100 100),Z2147,Z2147⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7163 u40 40),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z5150 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,Z5835,Z2280,Z2280⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z7444 u28 28) u31 31) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4431,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5285,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2455,(R (R Z6843 u28 28) u40 40),Z2455,Z2455⟩,⟨Z3390,Z7614,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z830 1),Z4699,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1817,(R (R Z5524 u93 93) u100 100),Z1817,Z1817⟩,⟨Z2648,(R Z6973 u31 31),Z2648,Z2648⟩,⟨Z3645,(R (R Z7760 u28 28) u40 40),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5042 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2188 u122 122),(R Z5688 u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2923,(R Z7243 u40 40),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1355,(R Z5173 u84 84),Z1355,Z1355⟩,⟨Z2330,(R (R Z6533 u28 28) u31 31),Z2330,Z2330⟩,⟨(R u62 Z3191 62),(R Z7491 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4490 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5425 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u80 80),Z6866,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3469,(R Z7668 u40 40),Z3469,Z3469⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4919 u14 14) u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1942 38),(R Z5560 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2697,(R (R Z7004 u31 31) u40 40),Z2697,Z2697⟩,⟨Z3713,(R (R Z7780 u31 31) u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z7815 u52 52),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4964 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z5608,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7097 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z287,(R Z4091 u14 14),Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5096 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z5771,Z2233,Z2233⟩,⟨(R u121 Z2957 121),(R (R Z7302 u40 40) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4360,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1390,(R Z5233 u93 93),Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z6754 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3318,Z7542,Z3318,Z3318⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4590,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1726,Z5468,Z1726,Z1726⟩,⟨(R Z2582 u52 52),Z6894,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3524,Z7715,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7849 u52 52),(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R Z4986 u14 14),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),Z5629,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,(R (R Z7140 u31 31) u40 40),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z316 7),(R Z4139 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,(R Z5124 u84 84),Z1217,Z1217⟩,⟨Z2253,Z5808,Z2253,Z2253⟩,⟨(R u57 Z3032 57),(R Z7389 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4399 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1472 u61 61),(R Z5255 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2428,(R Z6809 u31 31),Z2428,Z2428⟩,⟨Z3355,(R (R Z7592 u28 28) u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),Z4655,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨Z2632,Z6929,Z2632,Z2632⟩,⟨Z3594,(R (R Z7743 u28 28) u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5019 u14 14),Z1101,Z1101⟩,⟨Z2157,(R Z5672 u100 100),Z2157,Z2157⟩,⟨Z2908,Z7167,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z333 71),(R Z4200 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5155 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u100 100),Z5850,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3103,(R (R Z7454 u31 31) u80 80),Z3103,Z3103⟩⟩,⟨⟨Z545,Z4439,Z545,Z545⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5292,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6847 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3417,(R Z7624 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R Z5529 u93 93) u100 100),Z1833,Z1833⟩,⟨Z2655,(R Z6982 u28 28),Z2655,Z2655⟩,⟨Z3652,(R Z7765 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3963,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R Z5054 u14 14),Z1129,Z1129⟩,⟨Z2198,(R Z5695 u100 100),Z2198,Z2198⟩,⟨Z2927,(R Z7253 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u1 Z389 1),(R Z4316 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5180 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2339,(R Z6609 u40 40),Z2339,Z2339⟩,⟨(R u126 Z3201 126),Z7497,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4502 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1692 65),Z5434,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6875 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,(R Z7689 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4925 u14 14) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5566 u93 93),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7014 u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3729,(R (R (R Z7789 u31 31) u40 40) u52 52),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R Z7798 u40 40),(R u1 Z5 1)⟩,⟨Z917,(R Z4932 u14 14),Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z5575 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2748 117),(R Z7027 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4064 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5064 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2216,Z5753,Z2216,Z2216⟩,⟨(R u57 Z2936 57),(R (R Z7263 u31 31) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4332,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z5210 u100 100),Z1372,Z1372⟩,⟨(R Z2347 u125 125),Z6731,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7515,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,Z4555,Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z5444 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6881 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,(R (R Z7695 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R Z7826 u40 40),(R u65 Z26 65)⟩,⟨Z973,(R (R Z4971 u14 14) u93 93),Z973,Z973⟩,⟨Z2064,Z5614,Z2064,Z2064⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7119 u31 31),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4099 u14 14),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1191,(R (R Z5107 u84 84) u93 93),Z1191,Z1191⟩,⟨Z2238,Z5789,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7334 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4374 u93 93) u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),Z5240,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2402,(R Z6774 u40 40),Z2402,Z2402⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5479,Z1758,Z1758⟩,⟨Z2596,(R Z6899 u52 52),Z2596,Z2596⟩,⟨Z3534,Z7727,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z4994 u14 14) u100 100),Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z5638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2854 117),Z7149,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4163 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R Z5131 u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2267 u12 12),Z5820,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3048 121),(R Z7416 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4412 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1584,Z5275,Z1584,Z1584⟩,⟨Z2440,(R Z6829 u28 28),Z2440,Z2440⟩,⟨Z3376,(R Z7601 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R Z783 u12 12),Z4674,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,(R Z5513 u93 93),Z1791,Z1791⟩,⟨Z2640,(R Z6950 u31 31),Z2640,Z2640⟩,⟨Z3615,(R (R Z7749 u28 28) u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R Z5029 u14 14),Z1109,Z1109⟩,⟨Z2173,(R Z5678 u100 100),Z2173,Z2173⟩,⟨Z2913,(R (R Z7197 u40 40) u80 80),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z339 7),Z4215,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),(R Z5163 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2318 u61 61),Z6145,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3116,(R (R Z7466 u52 52) u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z581 76),Z4463,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1654 u94 94),Z5301,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2485,(R (R Z6854 u31 31) u52 52),Z2485,Z2485⟩,⟨Z3427,Z7636,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4908 u14 14) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5545 u93 93),Z1871,Z1871⟩,⟨Z2661,(R Z6995 u28 28),Z2661,Z2661⟩,⟨Z3672,(R (R Z7771 u31 31) u40 40),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,Z7804,(R u1 Z13 1)⟩,⟨Z930,(R Z4953 u14 14),Z930,Z930⟩,⟨(R u7 Z1996 7),(R Z5589 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2758 117),Z7033,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4074 u14 14) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5070 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,Z5761,Z2222,Z2222⟩,⟨(R u57 Z2941 57),(R Z7273 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5219,Z1378,Z1378⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6738 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u126 Z3302 126),(R (R Z7522 u28 28) u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4567,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R Z5448 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3510,(R (R Z7700 u31 31) u40 40),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7833 u40 40),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4977 u14 14) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5619,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7124,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4112 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1199,(R (R Z5113 u84 84) u93 93),Z1199,Z1199⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7357 u28 28) u40 40),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4384 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5245,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2409 63),(R (R Z6791 u52 52) u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3335,(R Z7583 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),Z4615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),Z5485,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,(R Z6917 u80 80),Z2605,Z2605⟩,⟨Z3572,(R (R Z7735 u28 28) u31 31),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R (R Z4999 u14 14) u100 100),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z5663 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2876 u127 127),Z7155,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4180 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R (R Z5136 u84 84) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2274,Z5826,Z2274,Z2274⟩,⟨(R Z3069 u127 127),(R Z7437 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z519,(R Z4422 u100 100),Z519,Z519⟩,⟨(R (R Z1602 u93 93) u127 127),Z5280,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z6839 u28 28) u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,Z7608,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z821 1),Z4686,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1814 u100 100),(R Z5519 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z6965,Z2645,Z2645⟩,⟨Z3620,(R Z7753 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R Z5034 u14 14),Z1118,Z1118⟩,⟨(R Z2185 u122 122),(R Z5684 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2920,(R Z7222 u40 40),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z363 71),Z4224,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5169 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2323,(R Z6409 u28 28),Z2323,Z2323⟩,⟨(R Z3120 u122 122),(R (R Z7480 u40 40) u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4478 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1659,(R Z5422 u93 93),Z1659,Z1659⟩,⟨Z2497,(R Z6861 u52 52),Z2497,Z2497⟩,⟨Z3443,(R (R Z7650 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4914 u14 14) u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1914 117),(R Z5554 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,(R Z7000 u28 28),Z2665,Z2665⟩,⟨Z3707,(R (R Z7777 u31 31) u40 40),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R Z7811 u40 40),(R u1 Z17 1)⟩,⟨Z943,(R Z4959 u14 14),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5593 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7077 u40 40) u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z247,(R Z4084 u14 14),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5090 u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,Z5766,Z2228,Z2228⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7285 u40 40) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4348,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5228 u93 93),Z1386,Z1386⟩,⟨(R u126 Z2377 126),Z6745,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3306 126),(R Z7535 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z687,Z4582,Z687,Z687⟩,⟨Z1720,Z5465,Z1720,Z1720⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,⟨Z3519,Z7709,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7846 u40 40) u52 52),(R u65 Z34 65)⟩,⟨Z1025,(R Z4983 u14 14),Z1025,Z1025⟩,⟨Z2083,Z5625,Z2083,Z2083⟩,⟨(R u126 Z2816 126),(R (R Z7135 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4116 u14 14),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1205,(R Z5119 u84 84),Z1205,Z1205⟩,⟨Z2247,Z5800,Z2247,Z2247⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7375 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4393 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5251 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2417 63),(R Z6801 u40 40),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),Z4639,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,Z5491,Z1767,Z1767⟩,⟨(R Z2611 u122 122),Z6926,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3589,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5015 u14 14),Z1098,Z1098⟩,⟨Z2149,(R Z5667 u100 100),Z2149,Z2149⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7164 u40 40),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4195,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5151 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2281 76),Z5840,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7446 u28 28) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4432,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1606,Z5286,Z1606,Z1606⟩,⟨Z2458,(R Z6844 u28 28),Z2458,Z2458⟩,⟨Z3412,Z7615,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),Z4700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5525 u93 93) u100 100),Z1820,Z1820⟩,⟨Z2649,Z6974,Z2649,Z2649⟩,⟨Z3647,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,⟨(R Z1126 u94 94),(R Z5044 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z5690 u100 100),Z2189,Z2189⟩,⟨Z2924,Z7244,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z370 71),Z4235,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,(R Z5175 u84 84),Z1361,Z1361⟩,⟨Z2332,(R (R Z6549 u28 28) u40 40),Z2332,Z2332⟩,⟨(R u62 Z3192 62),(R Z7492 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4492 u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1674 1),(R Z5429 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2505 u80 80),(R Z6867 u52 52),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3470,Z7672,Z3470,Z3470⟩⟩,⟨⟨(R u90 Z895 90),(R Z4922 u14 14),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1943 38),(R Z5561 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2703,(R Z7006 u31 31),Z2703,Z2703⟩,⟨Z3716,(R (R Z7782 u31 31) u40 40),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R Z7818 u40 40),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z4966 u14 14) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z5609,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z7099,Z2772,Z2772⟩⟩,⟨⟨Z290,(R Z4092 u14 14),Z290,Z290⟩,⟨Z1177,(R Z5099 u84 84),Z1177,Z1177⟩,⟨Z2234,Z5772,Z2234,Z2234⟩,⟨(R u121 Z2961 121),(R Z7311 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4362,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1391,(R Z5235 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6757,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3319,(R Z7547 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4591,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1727,Z5471,Z1727,Z1727⟩,⟨Z2585,Z6895,Z2585,Z2585⟩,⟨Z3525,Z7717,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R Z7852 u52 52),(R u1 Z38 1)⟩,⟨(R u117 Z1062 117),(R Z4988 u14 14),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2112 121),Z5630,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2833 63),(R Z7141 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4142 u84 84) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5125 u84 84),Z1222,Z1222⟩,⟨Z2254,Z5809,Z2254,Z2254⟩,⟨(R u57 Z3033 57),(R (R Z7390 u40 40) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4400 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5256 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2429,Z6811,Z2429,Z2429⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z754 u80 80),Z4663,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1787,Z5506,Z1787,Z1787⟩,⟨(R Z2634 u52 52),(R Z6930 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3595,(R Z7744 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5021 u14 14),Z1102,Z1102⟩,⟨Z2159,(R Z5673 u100 100),Z2159,Z2159⟩,⟨Z2909,(R Z7168 u52 52),Z2909,Z2909⟩⟩,⟨⟨Z334,Z4203,Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5157 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨Z3104,(R (R Z7455 u31 31) u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u76 Z574 76),Z4443,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1637,Z5293,Z1637,Z1637⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6848 u31 31),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3418,(R (R Z7625 u40 40) u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z849 65),Z4723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5530 u93 93) u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2656,(R Z6983 u31 31),Z2656,Z2656⟩,⟨Z3654,(R (R Z7766 u28 28) u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4051 u14 14) u84 84),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5058 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2202,(R Z5696 u100 100),Z2202,Z2202⟩,⟨Z2928,(R Z7254 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u1 Z392 1),Z4319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5181 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),Z6713,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3202 126),(R Z7499 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,(R Z4506 u100 100),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5435,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R (R Z6876 u40 40) u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3489,(R Z7690 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z908 90),(R Z4927 u14 14),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5567 u93 93),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7016,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3733,(R (R Z7790 u31 31) u40 40),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,Z7800,(R u1 Z6 1)⟩,⟨Z919,(R Z4934 u14 14),Z919,Z919⟩,⟨(R u7 Z1992 7),(R Z5579 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2749 117),(R Z7028 u40 40),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4067 u14 14) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5065 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,Z5754,Z2217,Z2217⟩,⟨(R u57 Z2937 57),(R Z7264 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5214,Z1373,Z1373⟩,⟨Z2348,(R Z6733 u80 80),Z2348,Z2348⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7517 u40 40),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z638,Z4558,Z638,Z638⟩,⟨(R u65 Z1703 65),(R Z5445 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z7696 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,Z7827,(R u65 Z27 65)⟩,⟨Z976,(R (R Z4972 u14 14) u93 93),Z976,Z976⟩,⟨Z2076,Z5615,Z2076,Z2076⟩,⟨(R u62 Z2790 62),Z7120,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4100 u14 14),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R (R Z5108 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2239,Z5790,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7338 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4375 u93 93) u100 100),Z473,Z473⟩,⟨(R u76 Z1426 76),Z5241,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2404 63),(R (R Z6783 u28 28) u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3324,(R Z7578 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),Z4604,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5481,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2598,Z6900,Z2598,Z2598⟩,⟨Z3545,(R Z7728 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1080,(R (R Z4995 u14 14) u100 100),Z1080,Z1080⟩,⟨(R u121 Z2123 121),Z5641,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2855 117),(R Z7150 u52 52),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),(R (R Z5132 u84 84) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2269,Z5821,Z2269,Z2269⟩,⟨(R u121 Z3058 121),(R (R Z7418 u40 40) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4415 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1585,Z5277,Z1585,Z1585⟩,⟨(R Z2448 u127 127),Z6832,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3378,(R Z7602 u31 31),Z3378,Z3378⟩⟩,⟨⟨Z811,Z4675,Z811,Z811⟩,⟨Z1805,(R Z5514 u93 93),Z1805,Z1805⟩,⟨Z2642,(R Z6954 u40 40),Z2642,Z2642⟩,⟨Z3616,(R Z7750 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R Z5030 u14 14),Z1112,Z1112⟩,⟨Z2177,(R Z5680 u100 100),Z2177,Z2177⟩,⟨Z2914,(R (R Z7200 u52 52) u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),Z4216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5165 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),Z6209,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3117,(R (R Z7469 u40 40) u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z582 76),Z4464,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5305,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2486,(R Z6858 u40 40),Z2486,Z2486⟩,⟨Z3428,Z7639,Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R (R Z4909 u14 14) u84 84) u100 100),Z859,Z859⟩,⟨(R u38 Z1873 38),(R Z5549 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2662,(R (R Z6996 u28 28) u40 40),Z2662,Z2662⟩,⟨Z3674,(R Z7772 u31 31),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R Z7808 u40 40),(R u1 Z14 1)⟩,⟨Z938,(R (R Z4954 u14 14) u100 100),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z5590 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2761 117),(R Z7036 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4076 u14 14) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5071 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2223,Z5762,Z2223,Z2223⟩,⟨(R u57 Z2945 57),(R Z7278 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4343,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5220,Z1379,Z1379⟩,⟨(R u62 Z2360 62),Z6741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3303 126),(R (R Z7526 u28 28) u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4570,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1714,(R Z5449 u100 100),Z1714,Z1714⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,(R Z7701 u31 31),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7843 u40 40),(R u65 Z31 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4979 u14 14) u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2080 u102 102),Z5620,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7128 u28 28) u31 31),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4113 u14 14),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1200,(R (R Z5115 u84 84) u100 100),Z1200,Z1200⟩,⟨Z2243,Z5796,Z2243,Z2243⟩,⟨(R u57 Z3020 57),(R Z7364 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4387 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 Z1433 90),(R Z5248 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2411 63),(R Z6796 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u102 102),Z5486,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2607 u122 122),Z6920,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3574,(R (R (R Z7736 u28 28) u31 31) u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1090,(R (R Z5000 u14 14) u100 100),Z1090,Z1090⟩,⟨Z2131,(R Z5664 u100 100),Z2131,Z2131⟩,⟨Z2878,(R Z7156 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),(R Z5148 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2275 76),Z5829,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3071,(R (R Z7439 u40 40) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z522 76),(R Z4423 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5282,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),(R Z6840 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3386,Z7609,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R (R Z5522 u93 93) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2646,(R Z6966 u40 40),Z2646,Z2646⟩,⟨Z3642,(R (R Z7757 u28 28) u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5036 u14 14),Z1121,Z1121⟩,⟨(R Z2186 u122 122),(R Z5685 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2921,(R Z7238 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u71 Z364 71),Z4227,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2325,(R Z6493 u28 28),Z2325,Z2325⟩,⟨(R Z3121 u122 122),(R (R (R Z7481 u40 40) u52 52) u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4480 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u80 80),(R Z6864 u40 40),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3445,(R Z7654 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z887,(R (R Z4915 u14 14) u84 84),Z887,Z887⟩,⟨(R Z1919 u102 102),(R Z5557 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2693,(R Z7002 u31 31),Z2693,Z2693⟩,⟨Z3708,(R Z7778 u31 31),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z7812,(R u1 Z18 1)⟩,⟨Z958,(R Z4960 u14 14),Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z5595 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7086 u31 31),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4086 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),(R Z5094 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z5768,Z2230,Z2230⟩,⟨(R u121 Z2955 121),(R Z7286 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,Z4352,Z436,Z436⟩,⟨Z1388,(R Z5229 u93 93),Z1388,Z1388⟩,⟨(R u126 Z2380 126),(R Z6746 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3315 u127 127),(R (R Z7537 u31 31) u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z696,Z4583,Z696,Z696⟩,⟨(R u38 Z1723 38),Z5466,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2566,(R Z6892 u31 31),Z2566,Z2566⟩,⟨Z3521,(R Z7713 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7847 u40 40),Z35⟩,⟨(R Z1046 u53 53),(R Z4984 u14 14),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2086 57),Z5626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,(R Z7137 u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4135 u84 84) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5120 u84 84),Z1210,Z1210⟩,⟨Z2248,Z5802,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7378 u40 40),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4395 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5252 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2418 63),(R Z6804 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,Z5492,Z1768,Z1768⟩,⟨(R Z2612 u122 122),(R Z6927 u40 40),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3591,(R (R Z7740 u28 28) u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,(R Z5016 u14 14),Z1099,Z1099⟩,⟨Z2151,(R Z5669 u100 100),Z2151,Z2151⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z7165 u40 40) u52 52),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5152 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2284 76),Z5841,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z7448 u28 28) u40 40) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4435,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5289,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2461,(R Z6845 u28 28),Z2461,Z2461⟩,⟨Z3413,(R Z7616 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5526 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2651,Z6976,Z2651,Z2651⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,Z3939,Z160,Z160⟩,⟨(R Z1127 u94 94),(R Z5045 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z5691 u100 100),Z2194,Z2194⟩,⟨Z2925,(R Z7249 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R Z386 u80 80),Z4247,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5176 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2334,(R Z6577 u31 31),Z2334,Z2334⟩,⟨(R u62 Z3193 62),Z7494,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4494 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1675 1),(R Z5431 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2506 u80 80),(R Z6869 u40 40),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3471,(R Z7681 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z897,(R (R Z4923 u14 14) u93 93),Z897,Z897⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5563 u93 93),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2713 u100 100),(R Z7011 u40 40),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3725,(R (R Z7787 u31 31) u40 40),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R Z7823 u40 40),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4967 u14 14) u93 93) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),Z5610,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2783 62),Z7100,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z294,(R Z4094 u14 14),Z294,Z294⟩,⟨Z1182,(R Z5100 u84 84),Z1182,Z1182⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z4363,(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1392,Z5237,Z1392,Z1392⟩,⟨(R u126 Z2393 126),(R Z6759 u40 40),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3320,Z7553,Z3320,Z3320⟩⟩,⟨⟨(R Z703 u94 94),Z4594,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1729 38),Z5473,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2586 u52 52),(R Z6896 u40 40),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3527,(R Z7723 u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z4989 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2115 121),Z5632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2834 63),(R (R Z7143 u31 31) u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4144 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R (R Z5128 u84 84) u100 100),Z1223,Z1223⟩,⟨Z2256,Z5814,Z2256,Z2256⟩,⟨(R u57 Z3034 57),(R (R Z7406 u40 40) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R Z4403 u93 93),Z493,Z493⟩,⟨(R u62 Z1504 62),Z5270,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2432,(R Z6813 u40 40),Z2432,Z2432⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z768,Z4665,Z768,Z768⟩,⟨Z1788,(R (R Z5509 u93 93) u100 100),Z1788,Z1788⟩,⟨(R Z2635 u52 52),(R (R Z6937 u31 31) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3596,(R Z7745 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5022 u14 14),Z1103,Z1103⟩,⟨Z2161,(R Z5674 u100 100),Z2161,Z2161⟩,⟨Z2910,(R Z7170 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z335 7),(R Z4206 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),(R Z5158 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2308,Z5860,Z2308,Z2308⟩,⟨Z3105,(R (R (R Z7456 u31 31) u40 40) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z575 76),Z4447,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1639,Z5295,Z1639,Z1639⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6849 u31 31),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3422,Z7627,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4904 u14 14) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),(R Z5542 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2658,(R Z6987 u40 40),Z2658,Z2658⟩,⟨Z3656,(R Z7767 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4055 u14 14),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5699 u100 100),Z2207,Z2207⟩,⟨Z2929,(R (R Z7255 u28 28) u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u1 Z396 1),(R Z4321 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5185 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2344 u125 125),Z6719,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3207 126),Z7508,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4507 u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1695 65),Z5436,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),(R Z6877 u40 40),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3495,(R (R Z7692 u28 28) u40 40),Z3495,Z3495⟩⟩,⟨⟨Z909,(R Z4929 u14 14),Z909,Z909⟩,⟨(R u38 Z1949 38),(R Z5569 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7017 u40 40),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3735,(R (R Z7792 u31 31) u52 52),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7801 u52 52),(R u1 Z7 1)⟩,⟨Z922,(R Z4935 u14 14),Z922,Z922⟩,⟨(R u7 Z1993 7),(R Z5584 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2755 117),(R (R Z7029 u40 40) u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4068 u14 14) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5066 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,Z5755,Z2220,Z2220⟩,⟨(R u57 Z2939 57),(R Z7267 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4335,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5215,Z1375,Z1375⟩,⟨(R u62 Z2351 62),Z6735,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7518,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4559,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5446 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,(R Z7697 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7828 u52 52),(R u65 Z28 65)⟩,⟨Z982,(R (R Z4973 u14 14) u93 93),Z982,Z982⟩,⟨(R (R Z2077 u100 100) u102 102),Z5617,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7121,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4103 u14 14),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1195,(R (R Z5109 u84 84) u93 93),Z1195,Z1195⟩,⟨Z2240,Z5791,Z2240,Z2240⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7353 u28 28) u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4376 u93 93) u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1427,Z5242,Z1427,Z1427⟩,⟨Z2406,(R Z6786 u80 80),Z2406,Z2406⟩,⟨Z3326,(R Z7579 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z4611,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5482,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2599,(R Z6908 u31 31),Z2599,Z2599⟩,⟨Z3547,(R (R Z7733 u28 28) u31 31),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z4996 u14 14) u100 100),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5645,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2863 117),(R Z7153 u40 40),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R (R Z5133 u84 84) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2271,Z5823,Z2271,Z2271⟩,⟨(R u121 Z3059 121),(R (R Z7435 u31 31) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4416 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1600 u93 93),Z5278,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2450 u127 127),(R Z6834 u40 40),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3382,(R (R Z7603 u31 31) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5515 u93 93),Z1808,Z1808⟩,⟨Z2643,Z6955,Z2643,Z2643⟩,⟨Z3617,(R Z7751 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5031 u14 14),Z1114,Z1114⟩,⟨Z2180,(R Z5681 u100 100),Z2180,Z2180⟩,⟨Z2916,(R Z7210 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z342 7),Z4219,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5166 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),(R Z6273 u40 40),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3118 u122 122),(R (R Z7472 u52 52) u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4475 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5310,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2488,Z6859,Z2488,Z2488⟩,⟨Z3430,(R (R Z7643 u28 28) u31 31),Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R Z4911 u14 14) u84 84),Z864,Z864⟩,⟨(R Z1897 u53 53),(R Z5552 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2663,(R Z6997 u28 28),Z2663,Z2663⟩,⟨Z3675,(R Z7773 u31 31),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z7809 u40 40),(R u1 Z15 1)⟩,⟨Z940,(R Z4956 u14 14),Z940,Z940⟩,⟨(R u71 Z2007 71),(R Z5591 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2764 117),Z7045,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4082 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2224,Z5763,Z2224,Z2224⟩,⟨(R u57 Z2946 57),(R Z7283 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4344,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5223 u93 93) u100 100),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6743 u40 40),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u126 Z3304 126),(R (R Z7529 u28 28) u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4571,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1715,(R Z5451 u100 100),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3515,(R (R Z7703 u31 31) u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7844 u40 40) u52 52),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4981 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2081 u100 100),Z5622,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z2809 126),(R (R Z7132 u28 28) u40 40),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4114 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1202,(R Z5117 u84 84),Z1202,Z1202⟩,⟨Z2244,Z5797,Z2244,Z2244⟩,⟨(R u57 Z3021 57),(R (R Z7365 u31 31) u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4391 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5249 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2413 63),(R Z6797 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3339,(R Z7586 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5488,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2608 u122 122),(R Z6922 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3575,(R (R Z7737 u28 28) u31 31),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1092,(R Z5013 u14 14),Z1092,Z1092⟩,⟨Z2136,(R Z5665 u100 100),Z2136,Z2136⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z7158 u40 40),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4183 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5149 u84 84),Z1235,Z1235⟩,⟨(R u76 Z2278 76),Z5830,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7440 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4424 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1604 u127 127),Z5283,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3388,(R Z7613 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z828 1),Z4688,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1816 u100 100),(R (R Z5523 u93 93) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2647,(R Z6972 u28 28),Z2647,Z2647⟩,⟨Z3644,(R (R Z7759 u28 28) u40 40),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5040 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2187 u122 122),(R Z5687 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2922,(R Z7239 u31 31),Z2922,Z2922⟩⟩,⟨⟨(R u71 Z366 71),Z4228,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5172 u84 84),Z1341,Z1341⟩,⟨Z2326,(R Z6497 u31 31),Z2326,Z2326⟩,⟨(R Z3123 u122 122),(R (R Z7482 u40 40) u80 80),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4486 u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u80 80),Z6865,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3446,Z7663,Z3446,Z3446⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4918 u14 14) u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1931 38),(R Z5559 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2694,(R Z7003 u31 31),Z2694,Z2694⟩,⟨Z3710,(R Z7779 u31 31),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z7813 u52 52),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z4963 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5596 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7090 u40 40),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z284,(R Z4087 u14 14),Z284,Z284⟩,⟨(R u71 Z1174 71),(R Z5095 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,Z5769,Z2232,Z2232⟩,⟨(R u121 Z2956 121),(R Z7288 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4359,Z440,Z440⟩,⟨Z1389,(R Z5232 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2384 126),Z6747,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3317,(R Z7541 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4584,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u38 Z1724 38),Z5467,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2581 u52 52),Z6893,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3522,Z7714,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R (R Z7848 u40 40) u52 52),(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),(R Z4985 u14 14),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2089 57),Z5627,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2830 63),(R Z7139 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4136 u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,(R Z5121 u84 84),Z1212,Z1212⟩,⟨Z2250,Z5805,Z2250,Z2250⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7388 u40 40),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,(R Z4396 u93 93),Z484,Z484⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5253 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2423,(R Z6808 u28 28),Z2423,Z2423⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),Z4651,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨Z2613,Z6928,Z2613,Z2613⟩,⟨Z3593,(R Z7741 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,(R Z5018 u14 14),Z1100,Z1100⟩,⟨Z2154,(R Z5670 u100 100),Z2154,Z2154⟩,⟨Z2905,(R Z7166 u40 40),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z332 71),(R Z4199 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5154 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2287 76),Z5845,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3102,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z535,Z4436,Z535,Z535⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5290,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2467,(R (R Z6846 u28 28) u52 52),Z2467,Z2467⟩,⟨Z3415,(R Z7623 u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R (R Z5527 u93 93) u100 100),Z1827,Z1827⟩,⟨Z2652,Z6978,Z2652,Z2652⟩,⟨Z3651,(R (R Z7764 u28 28) u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3955,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1128 u94 94),(R Z5049 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,(R Z5693 u100 100),Z2196,Z2196⟩,⟨Z2926,(R (R Z7252 u28 28) u40 40),Z2926,Z2926⟩⟩,⟨⟨Z387,(R Z4315 u93 93),Z387,Z387⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5178 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2336,(R Z6589 u31 31),Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7496 u40 40),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4495 u100 100),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1689 65),Z5433,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6874 u40 40),Z2507,Z2507⟩,⟨Z3472,(R (R Z7688 u28 28) u31 31),Z3472,Z3472⟩⟩,⟨⟨(R u90 Z899 90),(R Z4924 u14 14),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5564 u93 93),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2714 u84 84),Z7012,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3727,(R (R Z7788 u31 31) u40 40),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R Z7824 u40 40),(R u65 Z23 65)⟩,⟨Z969,(R (R Z4969 u14 14) u93 93),Z969,Z969⟩,⟨(R u71 Z2022 71),Z5611,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7102 u40 40),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4095 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1184,(R (R Z5102 u84 84) u93 93),Z1184,Z1184⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨(R u121 Z2963 121),(R Z7323 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4364,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1421 90),Z5238,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2396 u102 102),(R Z6762 u52 52),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3321,(R Z7557 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4595,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1732,Z5474,Z1732,Z1732⟩,⟨Z2589,Z6897,Z2589,Z2589⟩,⟨Z3528,(R (R Z7725 u40 40) u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z4992 u14 14) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z5633,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2848 u53 53),(R Z7147 u40 40),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4154 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R Z5129 u84 84) u100 100),Z1224,Z1224⟩,⟨Z2259,Z5817,Z2259,Z2259⟩,⟨(R u121 Z3046 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,(R Z4404 u93 93),Z509,Z509⟩,⟨(R u62 Z1509 62),Z5271,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,(R Z6816 u52 52),Z2434,Z2434⟩,⟨Z3373,(R (R Z7595 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4666,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1789,(R Z5511 u93 93),Z1789,Z1789⟩,⟨(R Z2637 u52 52),(R (R Z6941 u40 40) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3613,(R (R Z7746 u28 28) u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z1105,(R Z5024 u14 14),Z1105,Z1105⟩,⟨Z2162,(R Z5675 u100 100),Z2162,Z2162⟩,⟨Z2911,(R Z7183 u40 40),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z336 7),(R Z4207 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1317 90),(R Z5160 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3114,(R (R (R Z7459 u31 31) u52 52) u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z576 76),Z4451,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1650,Z5296,Z1650,Z1650⟩,⟨Z2481,(R (R Z6851 u31 31) u40 40),Z2481,Z2481⟩,⟨Z3424,(R Z7630 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4906 u14 14) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5543 u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2659,Z6988,Z2659,Z2659⟩,⟨Z3663,(R (R Z7768 u28 28) u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4056 u14 14),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z5700 u100 100),Z2210,Z2210⟩,⟨Z2930,(R Z7256 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R Z5190 u84 84),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R Z6721 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7512 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4508 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),Z5437,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6878,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3498,(R Z7693 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u90 Z910 90),(R Z4930 u14 14),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5570 u93 93),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7023,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3738,(R (R Z7794 u31 31) u52 52),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36507 ok36507)
