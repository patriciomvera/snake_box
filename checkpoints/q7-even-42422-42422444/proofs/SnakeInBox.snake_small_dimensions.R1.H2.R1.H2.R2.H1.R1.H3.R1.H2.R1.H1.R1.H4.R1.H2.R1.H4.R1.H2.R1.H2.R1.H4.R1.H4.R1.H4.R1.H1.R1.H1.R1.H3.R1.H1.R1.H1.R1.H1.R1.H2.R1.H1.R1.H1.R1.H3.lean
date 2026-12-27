import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436144742) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 1026919677798563892) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 7453205266386399789082) (lf 5033746499) (lf 5033746499)) (lf 1035953273856082082)) (node (node (lf 106507) (lf 1026930672914726923) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 954873079279550536) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120453641) (lf 972886378143219782) (lf 44535120453641) (lf 44535120453641)) (lf 13503521126143398363182)) (node (node (lf 10805715085) (lf 136351925076026) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 1035953265466703958) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14966972619) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 8265042150715703230492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 32439015923739) (lf 7453205258689818394636) (lf 32439015923739) (lf 32439015923739)) (lf 123709622493385) (lf 3244351))) (node (node (node (lf 1597573) (lf 1035913685531148316) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 7379562422871689527354) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 792723701350400036) (lf 55531042054213) (lf 55531042054213)) (lf 9003074083391570215076)) (node (node (lf 95118293082253) (lf 126450683002891) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 8412724213885960978504) (lf 26941055082509) (lf 26941055082509)) (lf 119310502125705) (lf 62129386946608)) (node (node (lf 14161207443) (lf 13690912844) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 1117018059967381604) (lf 132504104607889) (lf 132504104607889)) (lf 1728595) (lf 3260685)) (node (node (lf 88521223348365) (lf 8486313016404165951532) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 972854492306014220) (lf 12953559227) (lf 12953559227)) (lf 122610245066907) (lf 3195211))) (node (node (node (lf 2483134469) (lf 918833289358835764) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1080966172667199546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 7453277332776530870314) (lf 117111478853765) (lf 117111478853765)) (lf 1071983720075411622)) (node (node (lf 253963) (lf 94568469331996) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 1035940071327055948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 927853687049044106) (lf 1859763)) (node (node (lf 117110136348821) (lf 868438) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179428) (lf 7305793433487435923464) (lf 3557179428) (lf 3557179428)) (lf 48384216547348) (lf 3211543)) (node (node (lf 6375596059) (lf 1026915279752052780) (lf 6375596059) (lf 6375596059)) (node (lf 1432179320012783646) (lf 7305658332095684329492) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15101321435) (lf 3277151))) (node (node (node (lf 319495) (lf 102263910383674) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 105560230510656) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 111063023288394) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 60480320782378)) (node (node (lf 1433759) (lf 136350985551916) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8412724220483030745172) (lf 7449600047) (lf 7449600047)) (lf 129756131049668) (lf 16712106200)) (node (node (lf 50031738724379) (lf 16107044970) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819259559) (lf 6272559594774731063308) (lf 12819259559) (lf 12819259559)) (lf 4353854988144777773126) (lf 3178789)) (node (node (lf 10625612834976808796176) (lf 8043681235024925491252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584112) (lf 882786896194338836) (lf 4362584112) (lf 4362584112)) (lf 15101313240) (lf 12080734260)))) (node (node (node (node (lf 548869) (lf 16107233392) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8486484157588052852788) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 972862188887408666) (lf 15235326147) (lf 15235326147)) (lf 57731139018789)) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 1008916274136924232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852101) (lf 122052770775120) (lf 48933703852101) (lf 48933703852101)) (lf 16175194287)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 1080990361923141718) (lf 132503030849709) (lf 132503030849709)) (lf 16040845519) (lf 3318163)) (node (node (lf 18143888236557) (lf 8855337961075482624028) (lf 18143888236557) (lf 18143888236557)) (node (lf 32438948806682) (lf 7453250294686092181516) (lf 32438948806682) (lf 32438948806682)) (lf 123159866671304) (lf 3178821))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 900822185827434554) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 828755801064947750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61029942616135)) (node (node (lf 112711552835717) (lf 136348770959446) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299260428) (lf 8486529204579442917448) (lf 26391299260428) (lf 26391299260428)) (lf 972888033719779464) (lf 132507124990128)) (node (node (lf 1220629) (lf 131955086458956) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1103463281961631756) (lf 3557187619) (lf 3557187619)) (lf 5839151123) (lf 3211535)) (node (node (lf 720662262378037388) (lf 7379562415175108132908) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559221) (lf 675621314945531924) (lf 12953559221) (lf 12953559221)) (lf 122060489179290) (lf 3211601))) (node (node (node (lf 9463472261) (lf 1026919680415924276) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368627269638) (lf 9150666026733141884986) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125907840311429) (lf 972870984980430890) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642343)) (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 9150611993433217990732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1679437) (lf 2007269)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103915996995733) (lf 891787498379329544) (lf 103915996995733) (lf 103915996995733)) (lf 119311307530389) (lf 3326231)) (node (node (lf 10805829787) (lf 8486511174787770613804) (lf 10805829787) (lf 10805829787)) (node (lf 1581247) (lf 7305676346494193844244) (lf 1581247) (lf 1581247)) (lf 14967070879) (lf 3342697))) (node (node (node (lf 1368199) (lf 900825487919087680) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 8043699260418551283784) (lf 11879620745) (lf 11879620745)) (node (lf 927851487757353094) (lf 130854232637544) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175177901)) (node (node (lf 1187857) (lf 12080300084) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 8486529211176512684116) (lf 16040468655) (lf 16040468655)) (lf 129756131000460) (lf 2007277)) (node (node (lf 85232590831888008332066826) (lf 7379508363183486566428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465954128022) (lf 7231790286609372577804) (lf 104465954128022) (lf 104465954128022)) (lf 48934106603593) (lf 3227943)) (node (node (lf 123705863954589) (lf 8855337974269622157364) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 891794097059708948) (lf 106115691421873) (lf 106115691421873)) (lf 15101264032) (lf 13422911560)))) (node (node (node (node (lf 548875) (lf 16643981323) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 9150593965840568942644) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 101165808025632) (lf 14161633475) (lf 14161633475)) (lf 57181383196708)) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 1080973869248593992) (lf 783720904639398026) (lf 783720904639398026)) (lf 48933166948361) (lf 1974385)) (node (node (lf 1812111379) (lf 13422477384) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 1117024657037197398) (lf 12953460909) (lf 12953460909)) (lf 62128917192781) (lf 3211529)) (node (node (lf 17594132414476) (lf 1035913683047989276) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911276699) (lf 792710507210866700) (lf 105015911276699) (lf 105015911276699)) (lf 1117015867454554312) (lf 3342661))) (node (node (node (lf 1597603) (lf 981879286095626284) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 8486403096093294919738) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853827) (lf 891813892429758502) (lf 117111478853827) (lf 117111478853827)) (lf 61029808136231)) (node (node (lf 7527046280383705464964) (lf 1117012563684425818) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 1035937872572366920) (lf 103915460059301) (lf 103915460059301)) (lf 58829979623499) (lf 974931)) (node (node (lf 10182836931262867980292) (lf 125358553464916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 828743704423596040) (lf 12148170899) (lf 12148170899)) (lf 14295916739) (lf 3326223)) (node (node (lf 846764701413179532) (lf 8043681230626878980140) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685058205) (lf 693635713455046676) (lf 12685058205) (lf 12685058205)) (lf 53332690034775) (lf 3342673))) (node (node (node (lf 10000375941) (lf 864793392365174842) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 8043681241621995257920) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 104465953521726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454227529)) (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 9150666036628746534988) (lf 3288719399) (lf 3288719399)) (lf 44535388872717) (lf 8121147479)) (node (node (lf 1252017190627065862) (lf 15033253984) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9002839869819446395028) (lf 972852292208951304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1098997070630109332) (lf 3277083)) (node (node (lf 10671579287) (lf 8486340042399976734772) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 855785094202769428) (lf 12819325087) (lf 12819325087)) (lf 53332690018337) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 1026926277485690944) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 918844282260521032) (lf 96768164659336) (lf 96768164659336)) (node (lf 1035941177349128326) (lf 909834883848290372) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1080994217999302828)) (node (node (lf 5435957261) (lf 12080463924) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1117009263874359380) (lf 12819226791) (lf 12819226791)) (lf 6376005711) (lf 16040845503)) (node (node (lf 102814874558611) (lf 7379535384781250838556) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 7969660049559096819724) (lf 12953526453) (lf 12953526453)) (lf 66526426882121) (lf 3162411)) (node (node (lf 123708011454609) (lf 8486421107193269551156) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 972858890352525332) (lf 106115288670369) (lf 106115288670369)) (lf 6778806307) (lf 1106006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1035926877456089140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734143692867) (lf 7453250307880231714852) (lf 46734143692867) (lf 46734143692867)) (lf 130307497435301)) (node (node (lf 81000834017446539126980612) (lf 116557561544788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8486484168583169130568) (lf 1417261) (lf 1417261)) (lf 57729796874249) (lf 62129454063665)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 9150666047623862812768) (lf 132503030833297) (lf 132503030833297)) (lf 101553901283135817486237712) (lf 3326217)) (node (node (lf 88521223397517) (lf 1116978477548781596) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221082) (lf 972878683977744396) (lf 855787295844221082) (lf 855787295844221082)) (lf 51683154083866) (lf 3260743))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 8265096210403906191418) (lf 15369281669) (lf 15369281669)) (node (lf 117111747322053) (lf 999900283486847014) (lf 117111747322053) (lf 117111747322053)) (lf 131407143297191)) (node (node (lf 139271) (lf 126453166194790) (lf 139271) (lf 139271)) (node (lf 103915728511117) (lf 1117002666804592712) (lf 103915728511117) (lf 103915728511117)) (lf 113813212455107) (lf 64877763379250)) (node (node (lf 117108525670547) (lf 14630469718) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 828753600028393480) (lf 12550824099) (lf 12550824099)) (lf 981901281160872082) (lf 3277077)) (node (node (lf 4228128799) (lf 8855337969871575646252) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 6272631656766815633428) (lf 35738356244527) (lf 35738356244527)) (lf 105784551419033653416149022) (lf 3342681))) (node (node (node (lf 13221666949) (lf 981886982677020730) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 8855337980866691924032) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 108863999836230) (lf 1630279) (lf 1630279)) (lf 13282196226605860044872)) (node (node (lf 1302667) (lf 116559775957036) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 116555346788436) (lf 4228243499) (lf 4228243499)) (lf 130305886871749) (lf 66528373178456)) (node (node (lf 10671546515) (lf 131956697071716) (lf 10671546515) (lf 10671546515)) (node (lf 12416606375) (lf 5682263784414951669772) (lf 12416606375) (lf 12416606375)) (lf 52232775720983) (lf 3211553)) (node (node (lf 14966579351) (lf 9150449850652492824628) (lf 14966579351) (lf 14966579351)) (node (lf 1564847) (lf 999900282278887444) (lf 1564847) (lf 1564847)) (lf 53332622901280) (lf 3219847))) (node (node (node (lf 13490004101) (lf 954873081494143048) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 8043735289215570313288) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 999906876395864132) (lf 57729259987013) (lf 57729259987013)) (lf 62129856929839)) (node (node (lf 3288604689) (lf 12482953274) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 1026943867054456918) (lf 35737416622125) (lf 35737416622125)) (lf 7449731147) (lf 15973728446)) (node (node (lf 120409073901723) (lf 7527172387765978988572) (lf 120409073901723) (lf 120409073901723)) (node (lf 2039993) (lf 675616916899020812) (lf 2039993) (lf 2039993)) (lf 66526963769417) (lf 3178801)) (node (node (lf 8265006124671624773776) (lf 8486457135990288580660) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194036617376) (lf 882787997316579350) (lf 869299194036617376) (lf 869299194036617376)) (lf 15369789635) (lf 15033524320))))) (node (node (node (node (node (lf 90117) (lf 15436177510) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 1035926877187522612) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 828753601236353050) (lf 13356277955) (lf 13356277955)) (lf 1876069)) (node (node (lf 221195) (lf 1026930675532202056) (lf 221195) (lf 221195)) (node (lf 58827831861283) (lf 8855392028460266979400) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745223) (lf 972888577166475338) (lf 57730333745223) (lf 57730333745223)) (lf 16175194343)) (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 125351439925334) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040714443) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 8412616103305648078876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 7969732107153134878732) (lf 34088820293674) (lf 34088820293674)) (lf 136904298930389) (lf 3277119))) (node (node (node (lf 1138823) (lf 1080949681804935196) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 864793388808405050) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 972878685588357156) (lf 55531042086981) (lf 55531042086981)) (lf 1099008066820014244)) (node (node (lf 112710479126669) (lf 126453166162006) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309604) (lf 8486511190180933402696) (lf 26391299309604) (lf 26391299309604)) (lf 119310502109321) (lf 132507192107185)) (node (node (lf 12013756563) (lf 123158993305676) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 9150666049822886068324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5839167571) (lf 3293453)) (node (node (lf 103914654638229) (lf 9150395803058917769260) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107381) (lf 999876090070286348) (lf 12685107381) (lf 12685107381)) (lf 122610245001371) (lf 3244363))) (node (node (node (lf 4630618117) (lf 954862086377865268) (lf 4630618117) (lf 4630618117)) (node (lf 1324083581831888902) (lf 1116994970223034426) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907571875973) (lf 7969786166841337839658) (lf 125907571875973) (lf 125907571875973)) (lf 62129454243941)) (node (node (lf 385035) (lf 109961632350236) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 1080976068271849548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300426) (lf 1728691)) (node (node (lf 117110136283269) (lf 16107044950) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 882780299124572168) (lf 3557179412) (lf 3557179412)) (lf 46734747664404) (lf 3227927)) (node (node (lf 4228112407) (lf 1035922479141011500) (lf 4228112407) (lf 4228112407)) (node (lf 12953575611) (lf 747678908983590932) (lf 12953575611) (lf 12953575611)) (lf 15101321423) (lf 3318163))) (node (node (node (lf 581639) (lf 1080966174479351866) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 1080969471202082880) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 12348883024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 58830449360938)) (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 8486511196778003169364) (lf 11879702699) (lf 11879702699)) (lf 112713499443340) (lf 16712106168)) (node (node (lf 50031738740763) (lf 16643981418) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819259543) (lf 6493920523659648335884) (lf 12819259543) (lf 12819259543)) (lf 4353854988144777773078) (lf 3195173)) (node (node (lf 10625756950164884652048) (lf 8265042163909842763828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362584096) (lf 882786897804951572) (lf 4362584096) (lf 4362584096)) (lf 123709958062240) (lf 12483387450)))) (node (node (node (node (lf 155655) (lf 16107266160) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 8855419039062914973748) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 828753601639006240) (lf 13624729795) (lf 13624729795)) (lf 57181383442500)) (node (node (lf 1269899) (lf 1117002668079775816) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 1026930672914841672) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 1071975465952804952) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055)) (node (node (lf 792721505079361672) (lf 136352327729216) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460911) (lf 1117019159478976598) (lf 12953460911) (lf 12953460911)) (lf 62128917192783) (lf 3326211)) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 7969759128750899150860) (lf 105016045559979) (lf 105016045559979)) (lf 136354476007636) (lf 3195205))) (node (node (node (lf 1597579) (lf 864785695783780396) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 8043681238323460374586) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 828759099599880230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029942616103)) (node (node (lf 112711552966797) (lf 1035947767908483083) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1026930673317609544) (lf 97318390292645) (lf 97318390292645)) (lf 118760746303624) (lf 16175186096)) (node (node (lf 46732801122323) (lf 136353133035596) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482931) (lf 134702523793446) (lf 1482931) (lf 1482931)) (lf 6107586627) (lf 3244303)) (node (node (lf 846764701413228692) (lf 864785692227010604) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559213) (lf 6272586620770541846548) (lf 12953559213) (lf 12953559213)) (lf 120410617757850) (lf 3244369))) (node (node (node (lf 10000343173) (lf 1035926879670681652) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 7527172407557188288576) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 972878686393663536) (lf 125908377182341) (lf 125908377182341)) (lf 62129454243913)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 1035940071595622476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 44535388921925) (lf 2007253)) (node (node (lf 954862087049461892) (lf 136354072559706) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 7969885227341442498568) (lf 103915996881045) (lf 103915996881045)) (lf 117112149942421) (lf 3162395)) (node (node (lf 10805829783) (lf 9150593961442522431532) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 765693307493105684) (lf 12953575599) (lf 12953575599)) (lf 1008928926708908190) (lf 3162479))) (node (node (node (lf 1630343) (lf 918839882200645639) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 8265060189303468556360) (lf 12416491657) (lf 12416491657)) (node (lf 8486430125394151096454) (lf 891820483728162884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676941)) (node (node (lf 1140957193) (lf 123157382692916) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 9150611997831264501844) (lf 11745452199) (lf 11745452199)) (lf 1695823) (lf 2007229)) (node (node (lf 85232590957989897477251082) (lf 7527082315773431414812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101167016493206) (lf 7305577262904345001996) (lf 101167016493206) (lf 101167016493206)) (lf 66526426882133) (lf 3260711)) (node (node (lf 123708011454623) (lf 9150485879449511854132) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 909808493958610964) (lf 106115691389089) (lf 106115691389089)) (lf 1859683) (lf 13691347020)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 8486529193584326639668) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 7453367399271520305184) (lf 15235375299) (lf 15235375299)) (lf 130307497681093)) (node (node (lf 42334217805837) (lf 1117004867103031372) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 1117002666804428872) (lf 837765199746654346) (lf 837765199746654346)) (lf 57729259970569) (lf 62129856913489)) (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 9150666044325327929434) (lf 11879686289) (lf 11879686289)) (lf 62127843418129) (lf 3227913)) (node (node (lf 15944663597068) (lf 1080949679992782876) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911211163) (lf 882806691430170636) (lf 105015911211163) (lf 105015911211163)) (lf 1794139) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 1035922481624170540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 900822187169611834) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 909828290939273254) (lf 125907571876035) (lf 125907571876035)) (lf 131407143526599)) (node (node (lf 7527046286980976582794) (lf 1035951066443415563) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 8855473093253559795784) (lf 95119232770189) (lf 95119232770189)) (lf 99739700883462732043010058) (lf 974899)) (node (node (lf 10182981046450943836164) (lf 126458065109076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1532083) (lf 8191020976244990836744) (lf 1532083) (lf 1532083)) (lf 14295916691) (lf 3178773)) (node (node (lf 1302559) (lf 8265042159511796252716) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 6272613642368306118676) (lf 12684992669) (lf 12684992669)) (lf 53332690034767) (lf 3178841))) (node (node (node (lf 11074117765) (lf 900822189384204346) (lf 11074117765) (lf 11074117765)) (node (lf 1892519) (lf 8412616123096857378880) (lf 1892519) (lf 1892519)) (node (lf 8412670170696942895236) (lf 909834889216999492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500738633)) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1008922871206690900) (lf 4228259887) (lf 4228259887)) (lf 43985633099844) (lf 7986798679)) (node (node (lf 10256777031044682629126) (lf 131956428636256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 74773770665992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1098995421161226388) (lf 3293467)) (node (node (lf 12819095707) (lf 7379562419573154644020) (lf 12819095707) (lf 12819095707)) (node (lf 1564859) (lf 909828289731313684) (lf 1564859) (lf 1564859)) (lf 53332689952801) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 1035933474257109003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 8855355999663247949896) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 972885277557784644) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 2214731785) (lf 131953475846196) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 9150666041026793046100) (lf 16040452263) (lf 16040452263)) (lf 7449747535) (lf 1949918)) (node (node (lf 120407060603027) (lf 9150422815860589019164) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 8191020978444014092300) (lf 1515701) (lf 1515701)) (lf 53332287332425) (lf 3195179)) (node (node (lf 864779649745649808) (lf 8855355988668131672116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194305118384) (lf 999880488116797460) (lf 869299194305118384) (lf 869299194305118384)) (lf 7181492323) (lf 1138774)))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8855473082258443518004) (lf 1351717) (lf 1351717)) (node (lf 46734412128323) (lf 7969759141945038684196) (lf 46734412128323) (lf 46734412128323)) (lf 1099008066820260036)) (node (node (lf 81000834017453136398098442) (lf 125353386082390) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 981894677043822664) (lf 26941055131685) (lf 26941055131685)) (lf 57730333745161) (lf 62129789796432)) (node (node (lf 14161191059) (lf 13422641224) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8855473108646722584676) (lf 12953460881) (lf 12953460881)) (lf 101553901350691461298487312) (lf 3178765)) (node (node (lf 103914654638235) (lf 9150666010240467468316) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844155546) (lf 101164465848332) (lf 855787295844155546) (lf 855787295844155546)) (lf 51683154018330) (lf 3293511))) (node (node (node (lf 2483101701) (lf 837768496066019380) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 9150539925943575281722) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 101166210678822) (lf 125907840344261) (lf 125907840344261)) (lf 130857387704486)) (node (node (lf 253969) (lf 1080990361923141643) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 9150666034429723279432) (lf 130304007577741) (lf 130304007577741)) (lf 120410416455883) (lf 2007251)) (node (node (lf 117110136283283) (lf 15033172054) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 891813890416492552) (lf 12550824083) (lf 12550824083)) (lf 1744981) (lf 3293461)) (node (node (lf 6375612447) (lf 9150485875051465343020) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 6493992585651732906004) (lf 35738356244511) (lf 35738356244511)) (lf 12913153249393756454942) (lf 3162463))) (node (node (node (lf 13221798021) (lf 1026922978950807610) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 9150485886046581620800) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 108864000032838) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459)) (node (node (lf 1433739) (lf 11543429164) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1080980466318360660) (lf 7449468971) (lf 7449468971)) (lf 112713566560397) (lf 8121139304)) (node (node (lf 86871553228934) (lf 136354743648356) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308711) (lf 5903624713299868942348) (lf 12819308711) (lf 12819308711)) (lf 48934106488855) (lf 3244321)) (node (node (lf 14966841503) (lf 7527172400960118521908) (lf 14966841503) (lf 14966841503)) (node (lf 1564831) (lf 101165002719252) (lf 1564831) (lf 1564831)) (lf 53332622835744) (lf 109960491499527))) (node (node (node (lf 13490069641) (lf 109960491614280) (lf 13490069641) (lf 13490069641)) (node (lf 58826892337187) (lf 8265096218100487585864) (lf 58826892337187) (lf 58826892337187)) (node (lf 40136939708425) (lf 909835983359918150) (lf 40136939708425) (lf 40136939708425)) (lf 62129856897071)) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 1035951066443415638) (lf 62126769446959) (lf 62126769446959)) (lf 6375989319) (lf 15973728446)) (node (node (lf 120409073868947) (lf 7822320292945868685340) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 6272586616372495335436) (lf 16711622837) (lf 16711622837)) (lf 12691792317210438565960) (lf 3211569)) (node (node (lf 1008911880453079184) (lf 9150539922645040398388) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 909809595080851478) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 15301927012))))) (node (node (node (node (node (lf 155653) (lf 1106026) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 1080962874132316212) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 765696606027989018) (lf 13624713411) (lf 13624713411)) (lf 57731139264581)) (node (node (lf 352267) (lf 109960491778120) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 9150539933640156676168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 999910174930747466) (lf 48933166964745) (lf 48933166964745)) (lf 132507192058031)) (node (node (lf 10805715081) (lf 116561118134336) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 1080989262411497558) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14966972615) (lf 3252619)) (node (node (lf 1286173) (lf 8486403079600620503068) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 738667311682322444) (lf 34088820293658) (lf 34088820293658)) (lf 136903762026697) (lf 3309887))) (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 7527172404258653405242) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128261) (lf 101166076461092) (lf 46734412128261) (lf 46734412128261)) (lf 1892455)) (node (node (lf 112711552868493) (lf 131950455947350) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 8855446071655795523656) (lf 26391299309580) (lf 26391299309580)) (lf 118760746303684) (lf 16175186156)) (node (node (lf 14161240211) (lf 125358016593996) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9150666050922397696102) (lf 1466419) (lf 1466419)) (lf 6107603027) (lf 3326221)) (node (node (lf 103914654638221) (lf 7379535393577343860780) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 7305586274501646270484) (lf 12685107373) (lf 12685107373)) (lf 122060489244874) (lf 3342667))) (node (node (node (lf 4630683653) (lf 98961818288135) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8412724206189379584058) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 792726999885283370) (lf 125908377247941) (lf 125908377247941)) (lf 66527500755045)) (node (node (lf 647179) (lf 116558702215196) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 8486529206778466173004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 981896882577490058) (lf 134155586912434)) (node (node (lf 810733704834072708) (lf 16643981398) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140413874196) (lf 7969876220142187741192) (lf 29140413874196) (lf 29140413874196)) (lf 48384216432660) (lf 3277079)) (node (node (lf 6375596055) (lf 1080958476085805100) (lf 6375596055) (lf 6375596055)) (node (lf 12953575611) (lf 6494019607249497178132) (lf 12953575611) (lf 12953575611)) (lf 15101321375) (lf 3342687))) (node (node (node (lf 1122439) (lf 1116994971498381370) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 7822338331533634011208) (lf 12416508041) (lf 12416508041)) (node (lf 127007083520195) (lf 118759604682840) (lf 127007083520195) (lf 127007083520195)) (lf 16175177957)) (node (node (lf 1695919) (lf 112162266251316) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8855446078252865290324) (lf 11879702695) (lf 11879702695)) (lf 129756131049612) (lf 136905573990584)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819161239) (lf 828743704692031500) (lf 12819161239) (lf 12819161239)) (lf 1777753) (lf 3162407)) (node (node (lf 87046201075363972919820304) (lf 8412616116499787612212) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738289045536) (lf 891794095449096212) (lf 35738289045536) (lf 35738289045536)) (lf 15101313184) (lf 12886040640)))) (node (node (node (node (lf 155659) (lf 16643981319) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 8412724202890844700724) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 747685504442744864) (lf 14161600707) (lf 14161600707)) (lf 57181383442468)) (node (node (lf 1400971) (lf 954875280517398604) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 1035937872303800392) (lf 102815948431523) (lf 102815948431523)) (lf 44535120437257) (lf 16040911023)) (node (node (lf 1204243) (lf 112163608428616) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 131948912394326) (lf 16174686383) (lf 16174686383)) (lf 53331750395977) (lf 3350935)) (node (node (lf 18143888187405) (lf 7822338307344378200092) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 765688909446594572) (lf 105016045559963) (lf 105016045559963)) (lf 136354006204616) (lf 3227973))) (node (node (node (lf 1335443) (lf 900814492802809900) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 8265042167208377647162) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 855785095410728998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273252903)) (node (node (lf 6346382602072256233604) (lf 1035947770391609434) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 8855464086054305038408) (lf 97318390292621) (lf 97318390292621)) (lf 118760746287240) (lf 16175169712)) (node (node (lf 46732801187861) (lf 14227783764) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 5460866824533992112136) (lf 12550840499) (lf 12550840499)) (lf 6107586579) (lf 3260687)) (node (node (lf 846764701413228684) (lf 7822320301741961707564) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 828747003763834900) (lf 12953559197) (lf 12953559197)) (lf 999919527894007962) (lf 3260753))) (node (node (node (lf 11074084997) (lf 98965375500340) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 7822320312737077985344) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 101166881767472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500755017)) (node (node (lf 81605370723245044590002182) (lf 126454307012636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8855473095452583051340) (lf 1433647) (lf 1433647)) (lf 44535388921869) (lf 2007221)) (node (node (lf 7822230220957683957892) (lf 125359358771296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 891787499989942280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311307415701) (lf 3195163)) (node (node (lf 12819112095) (lf 7379535397975390371892) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 828759098391920660) (lf 12953575583) (lf 12953575583)) (lf 1843297) (lf 3244399))) (node (node (node (lf 1122313) (lf 918839886428602432) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 8412634141893413404744) (lf 12416589961) (lf 12416589961)) (node (lf 1035937878814244998) (lf 7969885260326791331908) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676909)) (node (node (lf 2214731789) (lf 125356405981236) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 1035944469642133588) (lf 12819226795) (lf 12819226795)) (lf 5436465227) (lf 1941693)) (node (node (lf 85232590957989897410068490) (lf 810733700605444124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104465954029718) (lf 7453151215494289850380) (lf 104465954029718) (lf 104465954029718)) (lf 53332287348809) (lf 3309863)) (node (node (lf 123705863938193) (lf 7822338320538517733428) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 999880487445594132) (lf 106115691323553) (lf 106115691323553)) (lf 6913040483) (lf 14228185172)))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 8855464075059188760628) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 972865487422292000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307497681061)) (node (node (lf 80999653353768227677749252) (lf 981901276328181844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 8265123239698251857992) (lf 837764100167843978) (lf 837764100167843978)) (lf 57730333810761) (lf 62129856913457)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 8486529217773582450784) (lf 16174686381) (lf 16174686381)) (lf 62128917192777) (lf 3260681)) (node (node (lf 17594132365324) (lf 8855464061865049227292) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816351084699) (lf 909828289194442764) (lf 102816351084699) (lf 102816351084699)) (lf 52232909840411) (lf 3211591))) (node (node (node (lf 1089541) (lf 94567328989228) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 8855337977568157040698) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 101166210482214) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526567)) (node (node (lf 7527046286980775231620) (lf 1035953265466703883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 9150620998433449492552) (lf 130303739125901) (lf 130303739125901)) (lf 99740291179273090748661770) (lf 811059)) (node (node (lf 10182981059645083369476) (lf 131955623329876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466531) (lf 666607518621007880) (lf 1466531) (lf 1466531)) (lf 14698569923) (lf 3195157)) (node (node (lf 2214846491) (lf 8486403088396713525292) (lf 2214846491) (lf 2214846491)) (node (lf 7084401006900703232156) (lf 7453205263087864905748) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332690034719) (lf 3227993))) (node (node (node (lf 13221601413) (lf 918836587893719098) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 8486403099391829803072) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 107764488208452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642313)) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1026937269984608340) (lf 7449485359) (lf 7449485359)) (lf 43985633099788) (lf 2039929)) (node (node (lf 1252047976952643590) (lf 136354475212896) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9002857885867424645268) (lf 972852293282758664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1098997070629994644) (lf 3326235)) (node (node (lf 14966579355) (lf 8412580087702768582708) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 101165002522644) (lf 12819325103) (lf 12819325103)) (lf 53332287299617) (lf 3252619))) (node (node (node (lf 1188989884648439812) (lf 105562445267008) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101166882275464) (lf 9150503904843137646664) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453701) (lf 107759119499332) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895)) (node (node (lf 3288473609) (lf 136351522422836) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1080983764853276758) (lf 16040583343) (lf 16040583343)) (lf 5302214727) (lf 1949886)) (node (node (lf 120409073885339) (lf 7379562406379015110684) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581241) (lf 666609717644263436) (lf 1581241) (lf 1581241)) (lf 66526963769429) (lf 3244331)) (node (node (lf 1008894837821505680) (lf 954862082821095476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869299194305118368) (lf 828753600967917590) (lf 869299194305118368) (lf 869299194305118368)) (lf 7181459523) (lf 14630871130)))) (node (node (node (node (lf 1204357) (lf 85771235803164) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 9150620987438333214772) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505150531) (lf 765702103586127908) (lf 55530505150531) (lf 55530505150531)) (lf 1099008066820260004)) (node (node (lf 81000834017453136196747268) (lf 125353654517846) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 8855419050058031251528) (lf 26941055131661) (lf 26941055131661)) (lf 119310502125765) (lf 62129789796400)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 9150621013826612281444) (lf 16174817457) (lf 16174817457)) (lf 101553901350691461298454544) (lf 3195149)) (node (node (lf 86322065875085) (lf 7379508371979579588652) (lf 86322065875085) (lf 86322065875085)) (node (lf 846779546229620890) (lf 891789699013197836) (lf 846779546229620890) (lf 846779546229620890)) (lf 50033282596890) (lf 3342663))) (node (node (node (lf 4630585349) (lf 864790093830291508) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 1026922976333447226) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 1071957877524906022) (lf 112713432342661) (lf 112713432342661)) (lf 127008761233574)) (node (node (lf 385041) (lf 131950724382826) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 954875276960628812) (lf 103915460010125) (lf 103915460010125)) (lf 120410282221763) (lf 2007219)) (node (node (lf 99516339626117) (lf 15301640278) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 101164197216264) (lf 1482805) (lf 1482805)) (lf 48933972254741) (lf 3326229)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 738671709728833556) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 12913153249393488019486) (lf 3211615))) (node (node (node (lf 73735) (lf 1035930175722176523) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 954868679890862144) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 1071965575314260038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 60480320979018)) (node (node (lf 1695883) (lf 123156845821996) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1117009263874195540) (lf 4228243495) (lf 4228243495)) (lf 130305886871693) (lf 8121139288)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 6051198665889813790732) (lf 12819308695) (lf 12819308695)) (lf 47834326425623) (lf 3277089)) (node (node (lf 1318945) (lf 7822320306140008218676) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 855765300040679444) (lf 1581121) (lf 1581121)) (lf 53332220182560) (lf 10470121500))) (node (node (node (lf 900799099506311300) (lf 981894679258415176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 8412670170690432434248) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 972886377069412422) (lf 48933703852103) (lf 48933703852103)) (lf 110620845065368920025317422)) (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1080987063388209238) (lf 62126769446957) (lf 62126769446957)) (lf 7449731143) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 900805693153017884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 7453178237092054122508) (lf 1531963) (lf 1531963)) (lf 12691900407449987498056) (lf 3309873)) (node (node (lf 1008911880453062800) (lf 981883680853770292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4765294659) (lf 82470352060438) (lf 4765294659) (lf 4765294659)) (lf 15504007363) (lf 15301959780))))) (node (node (node (node (node (lf 286725) (lf 1138794) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1116991671688151092) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 101165405372442) (lf 14161584323) (lf 14161584323)) (lf 55531981545509)) (node (node (lf 614411) (lf 1080973871060746312) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 981894675970048072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 118754235842640) (lf 57729259986953) (lf 57729259986953)) (lf 16175194319)) (node (node (lf 11879456905) (lf 12885606464) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 126450951569494) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16040714439) (lf 3260675)) (node (node (lf 18143888236565) (lf 900805694495195164) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820228122) (lf 828753600296828940) (lf 34088820228122) (lf 34088820228122)) (lf 136904298930377) (lf 3350935))) (node (node (node (lf 1204363) (lf 810742500255236140) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 7822320309438543102010) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150469) (lf 972867686445547556) (lf 55530505150469) (lf 55530505150469)) (lf 65428391796839)) (node (node (lf 95118293049477) (lf 131950724382806) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 9150593976835685220424) (lf 24741830492172) (lf 24741830492172)) (lf 110514207752328) (lf 132507124990128)) (node (node (lf 7748434236364146507923) (lf 126457528238156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1117024657037197418) (lf 3959857203) (lf 3959857203)) (lf 6107619411) (lf 3162383)) (node (node (lf 103914386137229) (lf 9150422824656682041388) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 675621313334919188) (lf 12685107357) (lf 12685107357)) (lf 122060489244826) (lf 3178833))) (node (node (node (lf 4630814725) (lf 981883684142137396) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368157466630) (lf 8486511182484352008250) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 117111747289221) (lf 101166479114282) (lf 117111747289221) (lf 117111747289221)) (lf 57731273498697)) (node (node (lf 385055) (lf 10469687324) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 8855464088253328293964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 981897982089117834) (lf 2040053)) (node (node (lf 954848892909928580) (lf 125358956118106) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557064724) (lf 882780300735184904) (lf 3557064724) (lf 3557064724)) (lf 119311307530437) (lf 3293463)) (node (node (lf 6375858207) (lf 1116987273641639980) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 828755799856988180) (lf 12953575599) (lf 12953575599)) (lf 14967070927) (lf 3309929))) (node (node (node (lf 1237127) (lf 900825483422728203) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 918844280918343752) (lf 12416589989) (lf 12416589989)) (node (lf 127007486189767) (lf 122058139566174) (lf 127007486189767) (lf 127007486189767)) (lf 16175177933)) (node (node (lf 7600842271574581133446) (lf 116560312827956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 9150593983432754987092) (lf 12819243183) (lf 12819243183)) (lf 1062962225558880396) (lf 136905573990584)) (node (node (lf 85231410240267290920763402) (lf 9150359765465805717532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465954128038) (lf 7010429357724455305228) (lf 104465954128038) (lf 104465954128038)) (lf 53332287348821) (lf 3211559)) (node (node (lf 10625756967207516225552) (lf 8486403092794760036404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362469408) (lf 8191246162823429537812) (lf 4362469408) (lf 4362469408)) (lf 123709958062240) (lf 13422878792)))) (node (node (node (node (lf 286731) (lf 16644104312) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 8486511179185817124916) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 972878685319921696) (lf 15235342531) (lf 15235342531)) (lf 55531914428452)) (node (node (lf 1663115) (lf 981896878281670732) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 109958277021768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 57730333745221) (lf 1080995317645164718)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 136347495776342) (lf 132504104607919) (lf 132504104607919)) (lf 62127843418185) (lf 3178761)) (node (node (lf 17594132414484) (lf 8855392004271011168284) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911276715) (lf 7969786150348663422988) (lf 105015911276715) (lf 105015911276715)) (lf 136354476007624) (lf 3260741))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 8412616119798322495546) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943860034904068) (lf 882806693175001126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 65428391780423)) (node (node (lf 7526974222789667537028) (lf 1080983766665396314) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 9150611991234194735176) (lf 130304007577771) (lf 130304007577771)) (lf 1663051) (lf 974947)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 5534689829625983565832) (lf 12148170915) (lf 12148170915)) (lf 14698586323) (lf 3293455)) (node (node (lf 846763051944411276) (lf 900814489246040108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 7453178241490100633620) (lf 12685058221) (lf 12685058221)) (lf 1826911) (lf 3293521))) (node (node (node (lf 13221568645) (lf 1080962875944468532) (lf 13221568645) (lf 13221568645)) (node (lf 1433767) (lf 900825484362317888) (lf 1433767) (lf 1433767)) (node (lf 7822338331541218279556) (lf 972881985465417790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528037642341)) (node (node (lf 1187979) (lf 131951865233436) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 9150621000632472748108) (lf 3288719403) (lf 3288719403)) (lf 42336231399437) (lf 8121147495)) (node (node (lf 954862087519248516) (lf 126458870415456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759956) (lf 909801898499457032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1098997070630109380) (lf 3244315)) (node (node (lf 14966595743) (lf 837768492509249588) (lf 14966595743) (lf 14966595743)) (node (lf 12819325103) (lf 792714905257377812) (lf 12819325103) (lf 12819325103)) (lf 53332690018385) (lf 3285391))) (node (node (node (lf 1188959098322862084) (lf 981890281211904064) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 8486421118188385828936) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177416278150) (lf 891820485338775620) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15906480301)) (node (node (lf 3288473613) (lf 126455917625396) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 9150621005030519259220) (lf 16040452267) (lf 16040452267)) (lf 5436465223) (lf 16376496316)) (node (node (lf 102815008792731) (lf 9150395794262824747036) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465551376534) (lf 666609716033650700) (lf 104465551376534) (lf 104465551376534)) (lf 66526963769431) (lf 3326247)) (node (node (lf 123708011454621) (lf 918833285802065972) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 81370840432660) (lf 106115557105825) (lf 106115557105825)) (lf 7181475939) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 9150611980239078457396) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 828753601907441700) (lf 1613893) (lf 1613893)) (lf 125909316706469)) (node (node (lf 81000833945388945089052676) (lf 1026937272601968724) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 8412697192288196706376) (lf 837765199679471754) (lf 837765199679471754)) (lf 48933703852041) (lf 62129856716849)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 1026943867457142880) (lf 106114751766673) (lf 106114751766673)) (lf 101553310987325458780586000) (lf 3293449)) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221098) (lf 101164465651724) (lf 855787295844221098) (lf 855787295844221098)) (lf 51683154083914) (lf 3227975))) (node (node (node (lf 872488965) (lf 1080958477897957420) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 9150485882748046737466) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 972878685722574886) (lf 125908377182403) (lf 125908377182403)) (lf 127008828350631)) (node (node (lf 139275) (lf 126450951569419) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 1080973869248757832) (lf 97318390243469) (lf 97318390243469)) (lf 99740291233317385788735498) (lf 679987)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 675614717875765256) (lf 1466515) (lf 1466515)) (lf 14698569875) (lf 3227925)) (node (node (lf 2214846487) (lf 900814490588217388) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 7969714097152671875092) (lf 1564735) (lf 1564735)) (lf 12913153249393756520526) (lf 3277145))) (node (node (node (lf 11074183301) (lf 954865384912748602) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 900825485704495168) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167501956) (lf 107764488405060) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13282160193960349040712)) (node (node (lf 1695889) (lf 112161729380396) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1035944469373567060) (lf 3154468903) (lf 3154468903)) (lf 42336164282380) (lf 66528440295513)) (node (node (lf 10256777031044682629126) (lf 126459138850916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308723) (lf 5534689831825006821388) (lf 12819308723) (lf 12819308723)) (lf 52232775721031) (lf 3178785)) (node (node (lf 12819095703) (lf 8486367063997741006900) (lf 12819095703) (lf 12819095703)) (node (lf 12819325087) (lf 972878684514615316) (lf 12819325087) (lf 12819325087)) (lf 53332622901328) (lf 3187075))) (node (node (node (lf 1188989885118226438) (lf 918844284475113544) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 101166882259080) (lf 954873077937373256) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 972885278631592004) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929871)) (node (node (lf 5435957257) (lf 109963645616186) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 1117012562409111638) (lf 1450033) (lf 1450033)) (lf 6375989323) (lf 1818814)) (node (node (lf 102815008776339) (lf 9150449837458353291292) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 8781316788803793485836) (lf 16711688377) (lf 16711688377)) (lf 66526426865737) (lf 3309867)) (node (node (lf 1008911880453079196) (lf 8265096207105371308084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194305052832) (lf 101165136936982) (lf 869299194305052832) (lf 869299194305052832)) (lf 15504023779) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 1035913683047514123) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 9150666023434607001652) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 7969786163542802956324) (lf 55530505183301) (lf 55530505183301)) (lf 1099004218327990436)) (node (node (lf 86321394720901) (lf 126452897726550) (lf 86321394720901) (lf 86321394720901)) (node (lf 24741897609229) (lf 9150566955237920948296) (lf 24741897609229) (lf 24741897609229)) (lf 110514274869385) (lf 62129789599792)) (node (node (lf 12013723795) (lf 136352864600136) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 1080989262411546724) (lf 16174686353) (lf 16174686353)) (lf 101553901350691461164236816) (lf 3244301)) (node (node (lf 103914386186381) (lf 810742496698466348) (lf 103914386186381) (lf 103914386186381)) (node (lf 855786745484361882) (lf 909804097522712588) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610245066955) (lf 3162443))) (node (node (node (lf 1409392645) (lf 900818890849321012) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 1035930175722405946) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 972868785957175334) (lf 125908377215173) (lf 125908377215173)) (lf 130857387475110)) (node (node (lf 647185) (lf 136348770959466) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 9150539935839179931724) (lf 130303739076749) (lf 130303739076749)) (lf 8043708269824413548682) (lf 1859795)) (node (node (lf 117108525670533) (lf 15435874390) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 101164197412872) (lf 29140413874196) (lf 29140413874196)) (lf 48384216547396) (lf 3162391)) (node (node (lf 4228112411) (lf 1008900880974135340) (lf 4228112411) (lf 4228112411)) (node (lf 1432179870104141854) (lf 828753600833699860) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 123710025195727) (lf 3244383))) (node (node (node (lf 188423) (lf 1035930178205564986) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 1035933474257289280) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 111063023091786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 60480320978986)) (node (node (lf 1695879) (lf 131952938975276) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (lf 130305886822541) (lf 8121024600)) (node (node (lf 50029725442067) (lf 136354877866086) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416508055) (lf 6124985642184786214924) (lf 12416508055) (lf 12416508055)) (lf 52232641372183) (lf 3326241)) (node (node (lf 53330676293661) (lf 900818887292551220) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 7453367392674450538516) (lf 35738356162593) (lf 35738356162593)) (lf 123710025179297) (lf 11543863340))) (node (node (node (lf 1138699) (lf 1026930672914726919) (lf 1138699) (lf 1138699)) (node (lf 32438747488291) (lf 8486457146985404858440) (lf 32438747488291) (lf 32438747488291)) (node (lf 57729796874311) (lf 108858631127110) (lf 57729796874311) (lf 57729796874311)) (lf 13503521126143666798638)) (node (node (lf 9731940489) (lf 131953878499386) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446929) (lf 1117015860944044118) (lf 62126769446929) (lf 62126769446929)) (lf 13893198023) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 8043681221830785957916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 6272613637970259607564) (lf 34638576050203) (lf 34638576050203)) (lf 12691900407449987481672) (lf 3326257)) (node (node (lf 1335331) (lf 1008905279020646452) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 6272613645666841002010) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 15435874311))))))
set_option maxRecDepth 524288 in
private def p28624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1546365855088d701ac235407d80ca01f2057c089015d02b604480ac81670224059415b80ce056a30dc6c90c35188e36486228c3f1b2430f46218d9218822aac6cb0aa9153e365854e8aa71b2c2a9434f8d9a0d3a1aac6cd06a90d36366834c95cb022c572417f811605fa0bec08b02f911b6035846c88df01ac2374cc18d9a330265fc40b197d32c60278cb09a6306846984dab8cd61bba69bc0830222061c0b34d318202022405780ad03e634c433783ab058534c60808089015e02b433782bd857a1bba5dacbb50312061c5b64bb59702062c5da4d0985a603e41ef83008ee734c43b947858cde13823c0c1cf0bbe07d2238c06b08e11db669b87698f861e123a9c7530ed90f0616e81bf06fe34241e087690faa1e023d2c7870f491d2e3eb874a9b53043c0a84c9f8396039a396c08d193d09160308244819b1cb4066470580c21c126d3c527194134ae69580989b4b0c3407347398f9e1ce26d1c6970a3136861ef81e09b3f1e4c3874d659aca079a25bc401096d367616b8d088f431f643d04727811a0b8c07344c3811e130a039c05d019a1c9c3eb870f00e6001c68643198632039a263c08f098d366e03482e501cd366624685169b2f06fc041811302ad365601b80989b2713b402e84010902117a6c8c7a70a31363e08186ac8e631cc40664d8d819a1c9c3eb870f00e5362e02e8152896f196c25b4d898ba632a26c3c7130f5536161c086b89b071c9c0664d8186fe0f02686cd0d048935ee02e8d7a9aff0b7468e4d7d81e601de02e80769af700ec0374d7980ba349a6bbc05d007a124c0384d7587be0c1a6b9c5d30a39347602e8d370f861db41218013000e347269bc05d0e2e1d1c69b47838f9e1e0a68fc019019a347c38047778f861dda6b8c1151adf019c0ec815a8f1b1f543c6479d8f0e1e723a9c7c30ea534ae69580cc8e531ca40664d2186fe033469081669953033428e8ca90e4d1cd601c805d01e6061c0388735026135b602e80eb012a01c46b5c7130e3d0a161bf82849ad3149c2d885989acf02141424d658e861d6a6b1c7b10f0e1c926b0c7770f861c8a395c08902060adc39547098e121ec2397c72f0199357e19383429abb0c9c1c44d5b86ea0fca6acc25b06cd355e130836e9aab07bc1fb4d5384ba0dba6a8c6450db534a60808d288e6b1cd43ec87108e1b03fc3864d0381a6036468147718fae1dc26a7c7d50ed134be3ad87138faa1c4a0abc05f019a34bc0ab4d4d864e0d026a5c7731a620c0a6a4c04b19911c763ec871c9a0f341c181472b80a602b2382c0cd0e561c143b482489a8f1f643b94d3d80c234f26a2c1b50312033404b8d2b8e4e1f5c38d476581de0a84181470d811201240564709819a1c3439846ff8eca1db437f87090e1e1e6c6954d438e560332695cd2b00e53506066845f0e561e5e3ea87969a7f1db43e1879a9a7b08141224d3b834207ca69cc0e7004e056a69bc06f000a054269ac095060234ce38e8d318fb21dea696cd2d01991d0e3ea87429a5f1d0c3ea872a9a5b1cb466181508efb1c243be4d2b8012117a694c0890342340a39fc7d70e7d349e0378d05819a341438747518f9e1d423b5c0610ed6033268ccd190ec934960de81509a471f5c3b2474d8fb21d323c9c7d70f2534863a68d1f8fb21ca2689c75703c51dae689872e8303022c0c047458e8a1f3c3b54d1d82a201bc68dc73f1a331f5c3874d178eb234563ec87349a1702346854cbd811e32f2689c2431a231c243b64d0f8bde1972686c76d019a1c243974d0b85da0a4a0c1c08b030534261028242830704740c14d07819a1de4682c7d70e4d340e02880ac9a03022c0c14cff863a1ab267ec6830de9084e36584390a9d084610882130d890cfe10d833e99f7028c2744cf98d9e193436c4cf782c2063a679c6cd19e533d617b83e08dc7148c2a043778d8e0ddc3714cf386560d3a678c6c70dc533be106803299db077c1f146e18d8e1b82675c1ef0bd133a61cc839b06720a42190cce70d890c3e190830f01cd339e016802f0c01339605181ed0359338e10b82ef05213386176828e99bf0bac1484cdd8cd61114270452d8a4a14b421480190f121f5c37e4cdb8d92153a66cc5230a7d335e00e802f089d329e1cc839d011a0824176829085630824158828e959f141465b4acd878a0e62564c40b194d2b1e04784ff0816131a562cac5158e190c3278ace958f2b443228acc958b2b2456386491589335666a8b5108fe2d2a66acccb16a6120c5a44cd386061d943eb877899a30e941ce4ccf81a6035c2e54ccd87561bba665c49508fa2d32234c06b08d13326032810500f9331e0048005000213bc23e855b08ba054c662c79919871f3c3a24cc187460cb41a640df81ba037c019420d841608343624cbf80d613fc2344cbd8a02131a65dc50901cd32e608d8538996f073c2e54cb589da146a659c105039607d2658c10500ca128c03e47bb8fae1eea0fec115028d07de0fe80d303ed1b9e2c386e68dcb1b1c3724caf87de32b608483229957145c3c98ca98fae1e9a653c08f09fe12fa652c6cd046e188a651c3b30ddd32862588596993f0bbc1494c9d841e0a3a64dc4b10cc13266258859c95cb04940bf4adb95b62b942b58afc95b715bc2ba8ada992f14c42998032992b1b74649c6b3068132462d88c8f8a4e165a646c2fd0545) (q (ReplayFast.packedGroup 6 0x196c6a54eaf806e133404b4ead8b2a12ca755c0570295358616b865b1ac13aa66c385189b5f36bc38f4ea79ad602526e8c0451ba119fe32d867e9d4b023417680e69d47043c0898b589d43048c6804e9f8e021c4274ec05b00651dce16783010ee6359a74dc2cf04060a6c1434e9989fa18a422f4e8389fe3a0a74bc32b07620d3a74ac39319c13a4e08180b09d230f0c19983969d1f02ac0d84e8d8bda1832745c22f0699053e08b817c8293053c00e81489d131afc30d4e878a5e084a742c52f0a9d3a0e205846a88af1994356444d889a008422b4e818d82188273fc52f0aa139f6196839c9cf714bc2a94e79863a1a9a73bc43f0aa939d61d486ee9ce70cac1a84e71888a1882737c5af0b4d39b632786da9cd70c941a14e698a821ac436e4e5f8d5e182a45dc5fb0bf200ca18cc52f0b490c261848318916f0e9437748b58d121a1c45048b38d12039a455c6d10db922862f2889183da07a4073485d8aca1b7240fc85d1156207c45985c1010e021445b86f30ce61982439c43f0a9d217604180870b3a149c450481f916e22440418087010a19843318e650ce61ad445a86f507121b2445d885d0dde207c43948bb810602141db8387078a2172448c8911cbe22ea733c2090521224673388910cd622dc73288b49ccf021c0408e609ccb021c0428e5c9cc70c441f94e618a22135240fc08301020e9c40f819183be064272fc087010a199445a88b71cbb17bc3314e5b8a061a3a72cc0610f361e5c6888d43001e091272bc08709f21f2a72ac0890202039a729c6ed09c13946201849d08d1393e02a80ae9c9b130c263840509d1392e38e87949c9310042438e479826117a722c505039238f42d081ed0b95367e01e80f5092601c2609cd9f00e12e065c084d11825390e02480ae9c83074408e817c9c7f19bc2734e3d8b422b926f7c0951bde078a71dc123065a05f271cc1c302a138de08b81c9032e05f271ac0f10086134404c4e1f82fa060409285a49a970a6c1018d4a9a77042470f8d3a9c671b2c3774e318a0e1052717c55902a538b60eb815a9c5700bc08c811b08e218ce31986c49c3f0fbc1f88d290342014415d82b71bf61b2c70f4e2988e2129a713c2e706453896207840d0d89348604282d91a41388e1d8834c9c4334641224e1f87de1bba70ec1a50ddd386e15c81a70e19386634386f29c2f0cac1a64e15894201f2709c4f10f95384603381d701cd383e01b848d09a201c4706cd6b012d380e1748e029c171d0c692476b85ae0814042876a993f019c64f4e0981c207ca703c2db1a850ef61ee83bc9c0b13cc3e54e038646380633386ee82cf0dfc0df81669bff0ecc33482c89bfb076c65d4dfb828e053c08c834c9bf3175428b4df787fa11726fac62508d537ce0ad802f08d137c60f180971bdf1c743ac4ded880e114a6f5c3630d8937a6168862b0d2a19f265dc2f51975379e282846e9bcb01dc6c385169bc734bc0f14de18806377e28284689ac30a7c6b04ddd89a2025a6edc66b09c937662ea81e28e0f054c66187069baf100c2344dd58d8e1bba669c2d10c561a5466982449ba7157c0a94d138f96344a6c8c7cb1b21374629e81329a8b0a646a24dcf8baa254a6e6c40308e1372e3128470857f0df40b342bd857e0af2106c20d0481372668c8d9c9b8f1c4c0384dc58e1e348c1214d3f8c5a34fc69e4dc38c5a37061fe845e9b7f0bd4162c50701cd0b0616286ed058136f621c84e09a970b3c6a582869b771e9c28b4db9834a02b26dbc02d023e0d3c1204db59b3a1d146924db38e8605426d8c71300ed36be389806e9b53100c2294d618082080c04a8d61050d101e20484070d8936660e087ca9b2f01bc6cacd1b1a4934d616880ef00820a8469a4d8b8a1e134a6c1c11502b535160c280ac9a6301446984d3f9a7e117a69ac0811a6934ae0408d2a9a1b0184686452d81da3512295c52b0a591bfe03186fe878301841e04285810a0a126bac0f71b3135ce2788d729adb0b4c6ba44b7810e12da665c2dd1b2d1cd608887348fb302046b647d7836e36a23eac1b71b151f4e0408d948fa3125c66546e78d8e1b9a037c05d00dd01d602e807480e3017403841678106059a121c061048502660408098813b020404e4287810a0a1a0b4c08302d105b6041816c88bf018c22f40958102025225ac08709691176031845c88c7018c231446180c611820b5c08302d5091e030824684930184124415380be054a0aac05f02a9054602f81508967021c25940978102025a04dc08101351f3e28884d28513021414447038faa1c0a3dac7d50f691cde3ea87368f971f5c6c146fd8fae1bf23e4c7d70f951e7e3eb879e8f0f1e1c3e947c78f0e1f223e2c7870f891ee63c387b88f631e1c3d847918f0e1e423e1c7c30fa11f063e187c68f6f1f3c3e0478b8f9e1eda3aec7cf0eb91c063ec87008ec71f643c5470b8fb21d8a00cc70b00311c1e38380188e071c0c00c47018e02006237ec6fd00310ef61bf81bf05b20ef26cec0611b393496089805f1a4934de0da8d3699c702346714cdf811a337a670c08d19c136b62ef8ace8563023415844bf811e12fa05ac089016902c604480b08c3b1b2430e43518d9a0d421a9c6cd06a5130604784c0898b023c2624297811a0a5a147c08d051d0a460468290852702341494c9d811a327214ac08d0529) (ReplayFast.packedGroup 6 0x1bfa7d9c6c306d53ec668d80708dff391c37f4faf98c231a432d8c469d73108c75c47ef90261fbc2b587f29f5b04242f34b1d8ca2192c32a8b1c9f57040c15b83229f5312047bd4ca7873a0aac6534fa78c8619443278ab49d7b2abc75e8aa88b4304942d04cbb80ca03fc65d4fa584020b741214e4381fe390a0fec04b03f93e8e29785a6829f07540a74fa18bfe00ca7cfc5750db13e761ff84cb0965337e1078cde9f37011c245860908553a061d78e809f330b4c07e8ca98d3232a27cbc2ad1f2b01540564f93999a07ca7c8c6cf0db53cfe3188f3e9f1f06640574f8d8a4a14fa67cc5a7098d1f467ad87d10aca33e26f8c03f1be13b562d1817e85630e2c15847779ace1ddc76a4dd3838a374a7c5ce7f089d3e260e281509f0f0bf41f34f7b9ef612342498c7e8ac31b442b04de3836e03cc6f14f85831a03b404b4df1831a37c269dc6bf0aa534c62228e890aa50ad669d8d29056a34c27c1c48b16913d5e23f8f569bc7378c0374f81854202627bdcf7b18d533562dc8c878f8a1d22384c7090a35320610082428b7b1d243e285bc98fb03d416887cb02ae1c3c002806e98db31f4636849b18dd31f62488c8098ef11ec243848518ed1f460358065190e1f4466a8c7d16913356241848516a5321e66a8c8718f93356035806519a93dfe1028d0c990f121c2408c869a7b0b5c69e4c7d80d631f23bdc70b0ef53df65a68477168d3dee24c8c6e99ab33545aa4b4b969631b4640c49319013de6359834298fb31f424b8499190131f663e849b18fd3dde3cc87971986350c00681529eaf11e45a14cf9901e33e436f88010ca63d5a7bac5f70c393d563668f548a5b020c2964c7588f631d27b9c1b71a393dc633780ab09d13dbe1008f4c9edb10042594e47802e001c7234f6b807a01c42158f698ec61c427b3c5ed0c153d9672580969ec719b46664f618cda1bba7afc76308511d16122874502a53d760fd83ad03e93d6e1bc8cf09d1f0ecc7474f5980d601a4341863e9eaf3d4c3fd4f5587621bba740c66d047a3a041a64f5380d601a47a8c5f70c793d3e38a87990902117400480709e9b0b4468646ff8dfe09127a5c6bf0d8608627a4c29705220ccc7a3c3a507313d160e8815a9e870ff423b845c9e83080479fc2df04893cf628b8dc79b8e1eaa79dc04901fe01f279cc4ed099612cc214878d0f453cd6283846a9ddf038c06b81fa9d23136c672c405097d16862d08d00961b0e9c3774b098b2a05b257ac1bd0226054a561c05f038a1cba531c101033202b2520c4130d8927162d18ac8914f0ecc0d681b1022e34021c4c5030826130218bc6d1062e2bd42e086f70de60edc1e9867314822c3435986af070a19740ae84af0b510c5e36786d116121acc3588317076e0f641ed83d31482298c2d785c3114e22940738a41161a0e246508ac30cde3b644e24a63914e229437986730d16039c58686b31db227145318ac30cde3ce2531c6af1ddd0e265868ca115863a441c243178da21abc35886b30d9e0c5c5318b09114e229437b86f50b5e17142e186730d1a039c5868389148233941d183a5074e28144e2899306820d0c32f85990536061c1f34ce586662c342c988a7114a0e5c1cc815d19ca32645614ce581ce3cd414880a50cde3cda1c4cb0d19422b0c79c86ed0cde27141c4815d02c233944c94f39961a164c7488389138a029479bce4d09c93a462c9815d02c2264c0518e4d1e350c5e58488a7114a3ca41e485c50b861bd434680e7161a07c418b8a411d220eb41d58993138a05841c44e9196120f2479485c50dea1a342e188a7114a039c0f8837507e90c5e19983a107ee3a4418b82911e6b00b412b815b06dd3cce1d08e909a7312bc32e48ed91da232c096893080cf019c69c4f3181260652797c6830de53cb636786d89e5717bc3054f2987921bda793c60d1e4b1abc36d4d558dda3552791c1cd1d493c862fb861a9e3f19d42f9865c9e3b0ecc33780ab058d3c6e0518ce50dda139278cc433088600ca78bc05501693c5617b869c9e2730a4619865b18793c46044808d0cda08f41644e219c4201c2787c3b70de93c36047808b0b513c2e3fa85b10ff13c2628885d69e0f108c3054f058cca1bba781c2211a993c0611b861c9dff15d436e4efd8cce3bda77dc5810a9d3be611982c09de70eb4044808b1de53bde047808909c93bd62f7860c976709f45bf4bab811e022c2e085a896ff02345d58b7f0312062c5d94b7f975602240468b61030e2dfa779c1ef03593bc62ba8e689ddf12c432e4ee7811e022c7734eed8fba1f8409687ee983309f42588c189dd717bc13e84b10cc53ba6044808b03593b9e29785aa9dcb149c64c4ee3875e3b8a5ffc669058d0e2613e838897570224046808b16f62ffc0c68baa9c9313d47244ee3845e0b2273ac6cd1ce93b8619383849ad700dc0388d6b0fa53b7e29285409aef35dc76ecd1b02a13b6e02a80b09db309f41c14ed7842a085c3624ed5810a0b3c3974ed3810e13dc3e54ed185ba071c6a14ecf8b9e16f2766c103055a02c2765c1091d9307340734ec789b21bba762c1091d87073c0734ec185c60aac104828e9d7f013403e4ab38ca6193c5594ebd8c9219343228aac9d7714942cc4eb98bde183a75bc4cd09962da275ac2fd07c1304e609845c9d6704045b74eb189de120460984609a97))) (q (q (ReplayFast.packedGroup 6 0x1dda89ec3d319f944ee34186a4a27315ac49d50a98ce21bba535c423084229aa7dec33321523ef289bc15d035544d62b3904aa26714442ee460f882e183a898c4af09c544be2f7865ea25b142437b512b8a02172a894c5031482131a162c06b0589449e203845086f70dec67851258d5a09a425351239c4a11c2890c4231e55447e28485caa23b12bc270511b8a02130a88ccd150f29445e2d79028a22b41b4889c055035d444678c861aa21f389431e510d89623c7a885c2fd0d394426221861e99d30f1467451078a021302882c175074e4312881c6870d494406126863c8eeb080c38187751acd43fe10490e2a1fb19947ba50fb8cca188a87cc5af1e5d41b60d581af020202c27f1c52519313f5e00f8031089d2bfe027827094231b242fb86c493ef08e431147e78fce27ac508857313f51f9e3f38fd70af227723f3c9e30aee27da3e8c7d10fcd2b9e875839695a72b4c7f190ed126d2b4e569906d15fd2b4e5698ae70ae229ea57fcaa70ad22bfa87bc15b06d943d62f986750cbd23ae475856f11d143ce32a89e6a1e30e641cd808d21d543be045808d073543b62b78579122105be1d390c502e205ba86ec9150ae224ea0b7c3a7218a43740b7815aa1d70ce419d8032a1d3022c04481aea1cf17ec10c4ce98736023467450e5878a0fd2871c2e30521438611c861e99d30f14674839b05de1bd286fc4150065437619983d321520dba86dc0e50b9543661cb8ce30d893c163648f04a1af111486ac4050981434e12985f70c7543462b28554a19f057464c4ff782523fda866c257219718f431d90c98a0e11a2810c66b2041431e0ae859ca0e70bf483950c586660f4c1cc50c386660f4c1cb50c18a22024c26a50bf8bee187a262c40509892c7e58f864f0caa2aaa58fcb1f0ca62ada4a0c56f128142f62b286dea1771b4436d50b980a202b285bc445216b19ac30d50b38cd222da858c58f0a9d42be2ff86c4a15b014408180aca157191436c50a999be0e5a853c07d04ed42961ce839905da0a42851c70d09d14286274870d094d42561a290950c1d427e2fd82290c393de67bc86dca13b17ec116861ca137094c1b7509980a213a284bcd0f0ce61bca84ac4170252154a849c1291cd54246297805b00ae154a80bc665202d423e33286a4a117422c571508d86660e7a845c56f15ad418e17b9062a113199c3524af78a4a148c57b50878846108453850858aea420e1108c94a103108c2a1507f84423bd282fc09320bd41f628186f2a0f71f043cd5079825a108c82743d787ae1bda83bc5650dc141d618f86aca0e70f9c83982a899eb0edc67a5073831a0d1a838c31d07e541be2f5821b0c3941b62b58577151141ae18f80e6a0b7416c1f35069863e1aaa833c2211fe541961a383430d6e1acc2a186090db5418e0ee83e69b4b0c7c6d250618aca129282fcd0f055219cc17b86aa94831044520505d84363dd282ad0551a1d416e17b86ac959b0e841998acc8d4f1a9c148505981260a9a26bc09309ad415e02980ae9e5b191479650558ce61a92829c4130c01414610d8610a09f3f6c2a1504d825a39a2825c523084614fa824c40b09fe1302823c233058541160488190a08701f4138501983be4062820c64f0ca627a281fc64f0ca6262281ec58f0aa140ee3278651157140e61ba836ca06f045c0a245e39c6e178a444c7d1111140d60948d5e8df30edc37c50338ad615d457c503182520d0a817c56f15a940b6129863ea057104c2635029876e1bda813c12d1abd405e20990168d4f0b8c3535001842e4002787c6731e1d40962b58577151d408e2ba85771549408621d8f20a03f074408e817ea03b0e9480dc6c90ddd40662d885d8a02f101430d50158c9e1b7a809cf790db540461e986f6a01f10ec7f7419583be06522f6c5ed0c86182a806ccb90d89402e0ef85d8a01303f46c850078a061aa2802c56f1155400e36986b89de304b47785001841218727ffc56b11553ff609685409ff716342f04ff98392039a7fbc21b068d3fd609683429fe704b41a34ff18d9e1b727f7c2330c453fb62b98575155d3fae0ef818e8d4f0bbc3534fe9841e0bac14b4bb7825a077c5db4fe781aa034c14b802d02f93f9608b814c9fc715cc2ba856715253f862b7892c9fbf07240fc4fdd862a1ab27edc6b706853f6616980fd1a0d3f5e2b9857513d53cf607b8f3c9bdf03b46f74d21837e34826dbc1151b6d04d602281349f2319147c84df181da37c27a7c0f71e9d3ce61ff8f389da301847684fb981e6078a767c4f11d9d3ac607b8eb09b030b646c04e2b8a0e38aa7c0c6c11f7132ee0448cba9eaf01047c04c77890e3d5a636cc7718d92c260e08b089c5f07147174ab38c8a2aca6eec0f11bb93b2e1738eca9fab199c3564e0f81e2383a142c2d9050935ce07d8d729adb03e46b644b789ea12da3ecc0370fb13e762768f9c9fa7075476a4f9782063e5a7c2c03f1f093f460e5815a9e8b04747a24fcf8c863a323ebc05f0fad1f4e07587d28b4307542d042b185da0ac2788c3af1e2138f60ea8e3c993b0bac64e4fcd8c621bfa7e5c50905de039a7e4c5f30cc53f1e2828e509f8b04a41a34fc38b0217827e0c1ef0bc93efe0ba8fa29f7b0ccc1b34fbb87921bd209ac53d02693ee61cc839f074a338a6dcc1011b71391e72382469f6f1b0431e4fb581ea) (ReplayFast.packedGroup 6 0x4b44c5526f8c922562936c8f50442256a935c575129d49a65758af30c862bba933ce1d0d49477e02291dea1b30e5471e90d8a4cb0f4c19990c51e8a0dba931c2f723a549863658ca2a4bf09f464644118822167c263525d8d9646161b3836b03ae46140ad4e6387560f24731525b86563a2a92cc5ab029e169292bc2211e4d495602880b4a4a708cc928c66d0c394396222854e9c3b14248724b8b83aa2e2a50cc6c91c3a137c3368eda93a311542c08450934326844e8827d1431493e2e981e4a49b1bb40d651b1809246c2925c0590a9d472633691c8a49319ac3115247822e046c2d3524586e6385a921c6cd0d89485e3169216980b02140418c049f9b13f47e6524181d601c291fc1b901f61cc2896d12d0d1d48f61778296912f193c7954843908620bc1108896a47700dc04a52398c261b1291bc11302d148d61d681aca4673b5c14752318a02168c672522f8a0233926f1c0371bc548b620084f508bd48ae01b8070a453024c470522783aa05f2912c77d1ad91dce101829b0ee5488e0178450a4433b5c6704d65836e35940a8521f809e01f425185e8a43b1e44392521b820a072c0fd4dd981f6376290cc10503f53d0627f840b08e11f1e3158f410ede1f1c32b52179cb2117c90ac011002e34326fcc47d1bf1484e2029106a4231bb4356520f8b82169a906c4ed0a31482e02d8240a4131bb430e513f8c9e44fa903c1411d2d481635f85a70b56104c88352038a0212fa3dec5b902d21d343de5201820a07d28ffc565202947f664b854ea3f30ea48fc51fb86ea0eac1f951f986e2385a8e9c5ef23a618328fbc05b171d47d6318862b18b53ed61688fb49a8b07240be428582ce35141424da381fa368a6c6c05d1b191dfe07e83030a321ec43bf51f3807204440c380f323e305a48d28070a3df132c7cd51ed838a15648c94f4389f63d0a8f5c4ef0ab63d0a8f4c08d05d6039a8f3c4f5080211728f2c111036a05a28f1c11d1fa547860de8152a3bf0ff423b91dd8a7a10a267accf50d511fde3fb87f0a3b719a46664f2181ea01c23fbcf5b0fee401440743b987720f822b1c43f0cda3c82294c10f0a52158a8ecc0f303c234bc03851d78c921b6a8eac56511553a7e74f8070a3a744bc10d82790585474621f8f208dd3130c3338e4c856b1ba415a4d81837e360271fc0ab1c7d473e3368fee9ce319ac7384cbb83b632ea7abc0ef1ead4276336909c9eef04547e84d2d80be34b27a7c05f1eed304e246803d00e11f567a7848119861f5400a8005182501360268ceea39b016466b8146a39718fc31d85fd08d147261198f74a38f012c03e4e8b875e3a2a8e2c68d0de9470e332913aa383186c84f8f18a37f0ebc37751bd80b2113a8ddc2fd07c922ce34388b2a1cb0ba476243cd879a0f2c07350e18b821792780c3a121c934d62fb8f0098970cdc19a8f530bee119478c90e11395308e02a805903512e666258c23173234d461b44e78112023c27351b98116023c2d5419f833e1bba6a9cd5306d11a1618686850d5546de332844913ed46d63328cfea367094c86551b181fe02c28d7c5f9086e186a8d6c665089627da8d5c24b066a08628d4c6c106d1469e1258218a34b1d3438851a3875a07bc0d851a18a5e14cc680519f839234028cec059029505c6019817121e1310e1d881b1035a04dc6214a5d84fa0a8a527ca5d0ad615dc5274c25984a2e6c14f8c46934f268c6a689a6a30f10dc29885529887022c0194c1f811602341ce4c1b8cca18725c7c08f230d2e2e0ed839897072e0c6218b8f053e307a5c1cb8305360a845c54b8397060a7460d490782e6241a8cdc2e3052546666118b990542312a6eec0431bb9465e0e98d00a32b09f46ae5187880a00ca51cd187145a15dc51c51878aea461a8c9c10f02a546461768296850f196c143518f882212fa716c36b1c5a0d9a8c5c53702e6462c8c6d1070b55462e2d285a7098205cc06f518993961b12876c03900e1437687690dca30f15e4513518586d6460e09086c4967711fc24c8b3a86630cbc198803293970cd48c145739376272c2b989bca3070cdc0194c7d80c231f28c0c6b10a7d45fe0b985aaa003400414b4905920a242a8becc97006604e42a8517b81561392627cc4f18960f7c607517980b2113c0a5832b080d45de08c811b0d89229e19b83668143224407380a1114d241e29b85a6920b24142b58906a2eb14d426051738a0a12aa2b4c569126d12e62728e4d097232f28b8c5771259236e46d857111a945be0139154a2db23642b588daa04b4094540857115b12976526857114b915a648f8569128945ae322864f143545a60ee85e8a2cf32f4271515f84f2457a8b2c1750b55458e34b8708a2c319cc897515f895e198a8aec5e10bd2170c448515b880611b28acca1f0ca227aa592c2751d7e09ba323c647164941ae797868319fa170c35583d520d544fe89f86d8a2af451c1a64421884610828aac01b029643a28a9c5af0bc110862108a74a2a31a2437a48b5916a1bca819c56f127940be819902ea29f04a42a84fa18bfa3e826dec6671b7944062ff9100a29b10d42a9514b8ade236a8a4c7b10ebd44de89b8d68a28f089c11a803288cb094c2fe84650c79451633384e095f3199c2744ae195c23ffc57c51439ac6145a8a0c575192a3e3430486dea27f1abc3064777859e)) (q (ReplayFast.packedGroup 6 0x2dfa3eec7dd0036068c0448029004600ac62181a30112022c3ee81a9256649341cd80270036211c94e8ee90296209c1d3883b109a09f43f188490fca21042588c9b1f9219cc869884a8fc72134956808f0ca63bac41f8dbd10811f761cd87e103461f7495987e32572201c1b98cf2900f0ebc41787de8fc7068c3ee92b316fe3b9c40d92ad1ffe20723eecefd0fba202c45e88310fbe1fac3fe87f5100e3bac3f14831811202343348ee2900709f4401480b9dfa0e6c0d180270036202a3eecefd0736068c013801b0fba202e0a285428fbb3bf478887f50fba1f7c45e880b0fc620be13e8806901722f43f58803811e0224046808b01262e245bd84b102c221822a1c847102a210442684b107dd0e6e1cd833d03464ab404780270036150c7738803030a05141f7880b0cce1f946de87fd0ca61fa2415c5650bd1202e3fa87eb0962201a1f7c08f0112022c5da83ef180206345be48038346022404587dd03523ba409483a71abe1f8a2a1c33d0036009c0a585430346022404581a91dda4ab43fe8343064e419442b834719a2210a2a1c1a307360cf400d80270296022404581a91dda19941a186b7064e0d1c10d8623082e150c94b885687df023c044808b176a2eba1cdc1a3255a20ac1cd833d0036009c0a58089011606a47768f7887374ab440586550c921fe41cd8ee7067a009c00d81450fea201c3f4880320420fbc3f987eb1e16369a415d2ad0daa1fbc956880b0caa193c19e802700360e6c0a287fd0aca39dc3f447e5888a139a1cdd2ad101619240d18089011649340d48ee902520e9c1a18327068e217c82e92b68347068c405839b255a193c32a87fd25521fa21f2d2ad109e193c32a8649109220fc810884a8737068c417915503ba4ab40478089004e006c1f2839b109e211c420864f0caa1924424883f109617dc42692530962209c3f281ef028a20541f780931dda2db23f2c83d05fa21421cdc1a303ba0364067839b03e620ac09490e90766202c3ef8f870fc920ae0d1839b22aa07743f2880b0fea1fac40384b106860f9c35a86950cb90e6e1f281ef10560e6c00d8027105e05140d192ad1dda0fbc40586550fd10fbe2c08e768737006c013882f07ca07bc0a29155011e02340458375175a2f1c5e9883107da0fbc1cd8bd106fe216442a84b110c120c60448b65011e2f4c0468bc7179a3be414e8835106212c446b482b83461fe640592ad0c9e1ff22edc3751cc50f960d180d9019e07ec0ee87f910161fac28892af0bb5068e417915503ba03640678efd111a22540f981a305ee20a45ff83e5074e21441f3882b10d921461f3883c87cb20bc44a81a31dfa036406781f3111a20a45ff82f722aa077400d808d011641b409483e5073633fc4158fdd104d20ae047808d07ce21bc438882b10a221d41108c1887cb0364067889503e620bc04581a3003622344148bff1dfa41b409482f7183e0edc0ee83e507c620f21f2c85b07ca20aa5ffc089011a37fa414c01b00524aaa0d1c0d9019e22540f9888d105e006c01481a304820ecc5ff41a381b2033c44a81f3111a20bc0ee8089011a0b0462081290346307c7ee88271abe20a27eed2ad10b620f442483e30c8a0edc67e884a90b70d0c19383470442216a67fc8411abe2152620cefd011a022416080d9019e22540f9801b0116484483648998b02154244accff0dda0dd4951488da36a3bf406c80cf03e6199436486ef07662c34417915503ba1fac446886f10a221d4415883d096209f46a6906f0cc52236332905a905f036406792b503e60ec46208f0522aa036406792b503e60ec4874814118823bf495c87fd2102225444688991fba3bac4175081a2aa4ad406c80cf03e60ec4874812918823bf43fa87eb0a4a4202620d2ad18821ff4327880a98834ad43f29155256a033c95c8f1101b60c8c04780891bb6023c04687df1016201c3fa87eb05fa09f42588c40a5770c5c36e52b9917a1f8a95bd2ad10b6193c43152b5875247e41b892b501b2009c1f6825b21ed4ad61e483f2a2ab03640679155175607d28aacbab0116023c2d586c301b2009c0ad8ee7019e07ec1d6915506e20f241b452b39dce008c044802b004e006c01492b1828e310c0a552af8b5e3ca2956cf5b10254aae18a8240a553023c044843b09c54a9e13e912e97770a7c14e8bba9153369c45452a58de616bc6504ca38cde328a7eec3151fba2ffa951c3c920e14a862f9867504fa197a5ffc089011a2ffa94fc3a71dd13dee2438f7a9def19ac77b4c1f8666307a94ec3b31dd13346046808b06663342904c6c124113be6044808d1df14a6e14d8b62a5332d743048b68a52f0234045929587a64232949c18903c539f6046808b1cf94a46129863d251f1b041b3528d811a022c1d2839a9cfb0e841cd48bd811a022c1d18e7c906f20dc45e827d10c53f763768fdca5170c54944c6690d5937563348dd49a77111469d8e70a44f00bc29a85ab244e1692943c3a5250e0a345735287806605ec87845bf897616fc2d2422d8bf608b47385285875e08bc161516b855a1c3250ac9550a2224aa509d16b1426192450a52838b4632da0aac10f02a94a061008246a4ff3c94305527d862a3f5293dc7930f1149e62788f3c9ecb03c48f384cd1ec949de0e19192a4eb03dc6095273899a3cf2363c6c70d961b3454289eb24e3) (ReplayFast.packedGroup 6 0x91e1e08b7116f62dcc6588b690cae2d7c5ba8023020a18b423c83fd09f6117c3cd87971a221eac69e8b6105de091c5ab8c9f0a062dbc5b688b916c603f4385c6990ff1091e5af8b750c5a0f045b88cb116d211e41fe8b7b16e613ec22f879b1a221e6466182470026374a1e0cb6f0f8e195c5af8b750046041403288ad16d6141c5d98b610e16039c0e681c916ce0f045ac470b8cae2d7c5ba82e916c603f434c8855040a0b5c5b48b5d2532011c14d83030ef6088a136cf350c4a34f43b3870b16ca088c136929a8caf195c3e3ccb116e2013c5ba810500fa127c5b788ad16d5195e5ba8b5f16ee2da460f865716e2123c42a87c68caf2ddc60f8b6916ea2d7c32b87c709162dba32bcb75020a3afc2508b6f0cae2daa60fcb750d2a22f23e3cb5d25321f1a32cd07b0cb13066239849308d6100c5b44c0187fe47ba5d9c507020a01940468f2305de2d9c0738c9f05ba073c0e48b5716e63a8c60087471a2232045d94c019c5e2dc42508cc9004243225ffc0230c5a18ac5b58dbf16ed1d160e1805f0e8a350c0ab8d4f002609123a2c00d001e1d125f5c69720112f465e88b5697c3047c8c14bd186ca2d9a5e6cd1900e12f1e2438b74976b13c46c44bb390aa2d725d7c065020e039a5d6c1b905a61f2a5c4c08505b2350a5bfc4071d392df65b2835f16ad2dee03281051962073c2ef8b6924322dec5b58b6f07fa13bc23a8b750046195c28480e7059a0bbc1798b611a7e2d7a5bdc4a106ee163a5a8c47f16e92d1e22f8b458c5a2dd2469c4f316ed230607b80708caf22b45b88cb116d20ff45bb87790d262d8c1348656915b008c082887500ca13bc03188c10022005c2008b6d11a622b42818b450c5a2d7c17980e70366073c0e68b7316ce173c7cc88bc968b041443a806509de11842ad855716ae2dcc0e58f4500ce38746fe8b5905e62d8c5b381bf16be03f47a648c19182234e5bb877911792306082887509de22b422f845d0c5a156c2ab8b5f16ae2dcc17981cb0a12019a456c023020a21d403284ef0f361e5c68887ab118222e45b188ad115d23063cb87ab10ea13bc2848b730b9e22bc45ecb63117309b45b248af81fa1a6428e48ad8b9e2dcc0e780e7059a0bbc1798b6116be08143168244911b1de45ba4875890211f423a8b2d16e232c45b4430385360c0a438c35f16c9195e3148b69253211e474c907b0cad21be8918b6a88231404208486d83922d6a431c35b16c921860428f7e90bf03f416f84811f99216e0118b7490b3168c56348518c5634f43b7878710b2196c4288b6c90b337a442bc4f316dd0ac634a862b05620214041800f16c22d64669839305da0a6414942b185a201846868f6f1a0e07fc1028b5d05322d841588e9519c20e3c852485584d62d92428cb6f0ef22dac563885510a22d9a42ac1c7037e2dcc2d18b5890a32dbc3bc8b6b081601ac31580c90366008c1688b2910a22d640de81c116ae2dcc2cf815b003a4624124876f240a1ec42648da290a3168c5b981c516ae213e1ae8b64909b000c0078e209097021c2768072909313b4423ccbf16d9210e26490489083168c26347cd9a3a2d5a3bcc62908fe0b5434b84ef0ef2117c3cd87c30d011de634b82d50c5213bc3bc87cd0d011de600b80090d2e0b5407e877906060a64314847f0e26353c0388245165a2d7c12f8b5d0536337c5b047798c520b5434b84ef0ef21f2434047c196c60b5407e84811f9a2d7c3e0825d84ba2d923e0cb6316ea18a4240869709de03f45ae803b00e23ac438b87190f821ec432c90050a3920f62778b6e90773cfc5b548379bfa178241ac3d307463ef223dc47b168a1204639447b88ea11ec5a848338cd20c54942483191b2230409688d2905f3adc5f0482990522fac2678b6e905313442658b6c904f03dc6e387f8904713bc2ea847d0a3920862e18e18903b068440a481b80b6115240bc0eb1ad52056028814c9017132c3fc865b0f521e8425a47f9899648323fac82905911f8e07b84971b8e14723f0cd630a3119fe16d867e8fbb055c7a78543802a11721f7c12302f90f9673a83ad02910e6e083804f00f9068e2408475168d064e129827480474ab4044808b03460e6c3ee87f900460f940c98847109e213495986490352212c40a85f716fe494c13e88268327008c3fc87dd03464ab404480270036022c0c992b3101622bc32a864910fa22b47ba90bf249a10fc0a341938ff23c441f2837d00461f740d192ad0fc619240c982371a6a1bb41a986c323721fd21f2d2b907361f82011c39b0346009c00d859300460fbc41d83e5253e05121f7c0230ff21f740d192ad0112009c00d808b117a218c43086550c92214c42f823720423dd485f8855249a10fc2588817028e0fba011c5930046206c1f2c1a30112022c0d487dd07360f942a1481b8346008c1be87f90fba4ab478887e30c92064c40ccd350dda201e11b92448327022404581a9104222e45d9883280471f741cd81a300460224015801b0052064c403884f1886208a403c1930ff20e6c0d192ad004602240158027003600a432a8649100e4ac2405c2370ff1201e044808b100e2054425883f249a4742403c1411032208411b87eb887e42fa0c9c1290ff2009c00d818502c205140a38f110fca064c3f580930fbd1f9633587e48ff31f743fc47e38112022c0d48823106e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d823c1c783109e2d9a6c0c1bf017a0434017837f10c22d460b684f510e3164c2638b6c8f0704745ac811f10e21e0c1db802d16a236045b04ca797662daa438cca71aca04745ac81bf10e22d7c03080830242047c05e8b29019a2dbc27784ed16d62db43198f409ad713c45b74ca7994e35963b68b6e994f2ddc4388b5f194e33163158b74994f04745ac81bf076e21c45af811f017a00b45a88b6110ae21825a8c2971e8e0a4231bc6370d8902f605e8c8116c60b4c69a4b47805e307a584c153198a479a31ac6350d890e2e7a38cdf073d02f605e82cd021a00bc00e8025004e00b40618b5f05be0b7416882d716ee2d9c5b18b6116de2d1c7658baf16b62cb45a8837d21d60e4c1c58b590522329c1848b5d0de21a3c01d8b730ba6359429b84c716da35ec8d28b089acb189406580bd16521b143198b6b16ea12047248f3d16da13241c44b5196be0b3416b8b61005a0a5a5a3cb5f05ae2d84166802d052e0b7c5bb850316da141c5b584010a122dcc5b782d716c20b745b380cb021a0df41c98b5916121d3c3cb8b51168d34660e281c116ae2d6408e8cd38186056a668c1bb1769310e31582df048a1dbc3c38c4297ff1e745b4876d01862ca442d8b6b09de208c8f58df90d2e2d5c2648b7707122b0e5f0815a90b711cc2ea876d16ea1a64421851e908f1db45b6882909da145a3eac50701860ba442d8bae88d70b441e08b5b01f2141c0db806109421f54312846b1d06379c1fd840316da2dcc5b48ed31d6e1e247cd8b748fab0b4407c8201048a1d9c68887630faa2dcc2788ac3010e211a3eac507197e3f1c2348b6d16d20fec8f78b748f6f03cc038428785b60a1a3a2cf4f08b9091e5ba8ddf0816100c5b48b6f09c620a4245890c8187091c59680c308e61edc3a28b6a848f030c5b787b716d6038c24b848d17fd030e5b7876d018613c45b982471a322cb2123cb6f018613b45b687b716d6091c5b8825d894232fa123cb6f018613c45b981db16ce07645ab81cf16b60754751876d0baa09746b240c396de06cc0618b6703ae074c0ed8b571d462dcc1238b710ab2054c3a487c51d9d091e1238b2d0f6e2dac250874581c6034c3a240c396de1db43ea824701862cb2665c4a10e8b11a4010807c84bb0f7c45e40c384ba2d7c5b7876d018606cc16e870481872dbc3b687b716d609745af80e3010e020c0618b6d16b2102c0e881d303aa2d5c5b38b730e8a156423484a116e1091e5b7876d048e020c001800d16b207440e98b5716ce3ec471c4247848e2d6c5b7876d0faa09745af81b31a3201cc5b982dd05a2174c03b87150eba0f840f348b98f62145a123cb6f0eda1f5412e8b5f0366091c0e481cd165a2d645b3808305ba01ca3b6c0f701f61db23eac6250f6e2dac5b787d5165a0f045ad8ccb093e12845ba8b6916e2175445c87b716d63d045b7825d16be01840d980e116da20a41ff85170f561e9c3c687cb23de0b5c1688b5d16c22d8c10482ab0521332e3db8b6b01c611ba3eac6250f6e2dac0d980e319a2332c2358e8308062db45b480870fa9334612e8b5f05ba2d9c6cb8cd0999718946658b7116ea36240018d6a99971edc5b581b3093a2da401e8d8d1173021c66947d5807a36323dbcb6f0faa2d5c0e58b5b01f613bc0e88b59010606cc12e8b5f00c2075c5b382dd0f961e9c0ec8b730ba622e459684810a2e132406687b701c616ec2c9859516da3634672803d16d122e612e8b5f00c22dbc3ea8b5703962d6c07d84ef03a22d6404181b303ae2d9c16e8d431a9e332c45c4dbf88ea37da665cb6f09de1f545ab81d116b2020c0d9825d16be01840e58b5b01f6075c5b382dd019a1edc6a1879703b22dcc6df8b710aae3b3a3eacb6f09de09745af81b319962d6c07d87d50abe2dcc0ed81d516ce2d6475182dd010634b26dfc47309462dd46e18b68917309745af80d31d7e36fa3eacb6f19962d6c07d84ef04ba2d7c03081b31bfe2d9c0e98b59010638843ea8d430f2e2d4423047d584ba2d7c1688b6316de332c5ad84ef01f61f5445c4e2184ba2d145af4dff96de332c5ad84ef01f609745af82dd168a1d12665cb6f09de09745af82470392073c0e68b2d16b22dcc5b380f70abe332a45cc8b9165937a62378b6a9b7f3e945ae4d979a3601da6c4c25d16be34645b9849b00ee1c3c389873f1da22d9c0eb81d316ae2d642ac8ea323c135ae12e8b5f00c206cc693808316b207443e64d3f9dae0a5a68cc25d16be06cc0ec81db16ae35fc5b34cd39e822db2639c4991a3121b607c80f50edb2d6c1e08b2c86bf0b54639425d84ba2d74669826d165a00ec07a806f0e1e1cfc6688b6506be2d5c6cb876d10da2d62668c1d703a633445ab4d3590c62d9a692c49901ee34662788d8c9a1b1d243ce846099ff09b45964cd399022d8a3b6cc810ed933466928b588edb2cb45b381b316c60b4c3b64c8184c22d923b6c0f307be1db41df4c738d2a0c1a5ffcb711ca22da2428c06b0046039c75282f105ce2d845af8b63010a08145ff80f51e9a214424c8b6e98870b7c2758680988303dc6c64c1f8c722ece283847096f7121c3168e46915b042464f47c789da0ffc25a477b85e6141c347465784c622345b143c1848e09b61328b64848f2dd40828b5f0cae0f045b88cb1048e2dac2508bb319923afc5b08021006a2d7494c820504d9) (ReplayFast.packedGroup 6 0x11d46e0428996c61a64436850709fe2ddc5b68289040e083c5ae8d4b16c10a2627f8b6d0a0a2dcc2838b7710da00941af8cff09320a221afc1c5038e2f42144c05d010e0b542758beb1b1a3adc01a840301bd0926640850516c611c42018b69007a102c5b6824916e2125c41382658d322dd2124cfc70ea62da47a0803d16da2dd46408b630d32209a0bdc2d10e26353c3b7417396ae070c3e6416d82b62d5a05ec02519a501ce061806923d22d8438787c90046039c6cd82f316c62ddc34a84f90cfd00960b68b6b107a2dbc6b28173077e2d7c0b68b6b00e62d5c05e802516b606dc3c1402582da2dac1df8b5f10ea009c012817b16ee09945b98e1d16c60f045968b451f6905ee5b7816d16d60efc5af86311aca05cc0398b57017a0d7c0db8b5b078236220b9cd6502da2dac0398b570ab62dc41df8b5f04ca2dcc1448b59004a009c0bd81b703862d6c5b383c10bbe1bc45968b7702e62dbc42f8b631d8a0fb477741738bbe03540728cb7079605cc7ef417b82da2dac1df8b5f049212dc5bb817b168a02f41df870516bd12de1df8b5f02da2dac05e86310e0a09945b9828916b200bc0438b6d0a022102124c26516e60a245ac802f01ca0924043884116d909261df8b5f00e62d5c02f80bd1a86353c1248b7705de213a124c16d16d602f43188248877f195c1758b61010a02f41728b6310da01cc5ab805f05e22d9c0e1872f0ed212dc5ad83df03860efa25bc65705d62d8404280bd05ca2d8c436807316ae017c1788b6703861cc43d282f316ee03941328b7305122d640b68b6b0faa156c5b885df107632dc5b68593096d1f5632b82e516c621b40398b5705e22d9c0e182eb16c2021405e810d02ad195e5b78d6500e62d5c05e810d0faa2cb41e08b5b036e195c5bb817b1a59195e0b6865716d51f560398b5716de359405e810d0faa34b40e18d349077140494147d582da2dac240826516e60a245ac802f0186021c0018b6d00e214042d184bf0e32172c26487b10b9a145a132c7d516be09940398b57038a05b45b5855f05122d6405e810d1aca055c0428b6107263fa2132c26500e60a245ac812306d109960b68b6b021a01cc5ab8dd30e921e743ea8b5f038a157c05e826104ca2d8c22e886d0022055a132c26516ea121c59647d59aca1f520bdc28916b200bc0168085010e2d840bd8b6c8fab01cc5ab81c502da2dac2af80bd0f072d141af417b8a060a5c0bd84c686bf396490a8462851301cc5ab81bd010605b45b580bd021a35945b784ef1a5909b61368b5e848700f43b688270a322db426489c482db01cc5ab805f017a0434017816d09d6141427f850716e62db45b78b77038a021c3b6873102ae1ec42ac8b71048611b4239849d16d22dd434987f8848705b42828b7300e62d5c27581c516de1db405e84ff16da021c02f872f0f86141c5bb862516ea1a4c340416d805e11a4239828919861c543c18b2d04862d7c0b68b6310da01da0b6c16d10ae0d7a121c783165a0a2466187150e8e344423980bd0ede090c5b180bf02d91e0e14487490f6211cc1e0849f09422d6c5b78b6916e217544238bff16c605b43ea88d2848711cc05e824300e11dbe7908243800e090a144c07316ae00bc0618b290f062d9c41d80c9036e06f45ad8b590782048c0928b2d05122d7c238876f0c663acc3c3c85116ed1dbe0b68b63017a00bc59484710c4a18cc1248b770ede1a5c3c3868085130bc4144483b80e62d5c08681508f0701cc5ab810d1c711d9e426870482db01cc5ab805f017a00bc3b382e505ce0b8c5af8b6716c2070c042816d1aca350a3b3c07316ae02f40868025004e030c0738baf01d204245b78b2d16b606dc0a88d2d1986000c38a80710ea712645ba4289804e009406180e700e62d5c0178b29038a06dc0de8b7316b62d647228123051118de6408b5e86bf2d1c5bb42898c6e11c20b6cd4f1b9634f2039c02f00e62ddc0b68ca70f0601cc5bb82f316be0bbc5b08205017a0a245a2824485131e0c0398b7705e62d7c030811d16b20bd45b382ef16c20dfc1748b6310da2f1c0728083017a043401787671a9e1d345a88d4282db1e0c0398b7705e62d7c1778b61040a0ba45b1886d05ea2d9c072811d16b2048408f80bd165218943198b6b1b021d4c12240738f0601cc5b182e305ca2d845af816d0ece0a243128d3c851305b43b3878300e62d8c1728b5f05c62d84102883b0f060394017847082db04745ac878300e62d8c1738b6705c62d841bf82e516be08145e380e5017a04340178d470e9a0a240b6865b10e101ce1af8b6b00e62d7c3c180e5005e0944238435f80e62d7c6ce8b2d00ba04745ac878305e22d9c1758b6110da2f1c06a8083017a043406184fd0e5e34843be818506be0f741ef81f316b50d7e436835f16e9367608e8b590f0601cc5af82f116ce0bac5b0837f16ce0f045ad83df10da1dcc12f8b5c80e7215c030886d178e04745ac8083017a1cbc3be8d9d16ce01cc59683c116b635b434a8b7480e72f1c08e8b59010602f43c180e5005e01cc5b586310e0901ce23884690c4a11cc0394d9d90da0ac45ba4bc78f06039406a811d16b202f40128027017603240e081b5037e2dcc5ad8b671bfa0f041788b77165a2d7c6ce8b6b178e3f326cec0c310a321445ba4d9796da18947a04d8990ea3f34596484f9b3a)) (q (ReplayFast.packedGroup 6 0x140476140c181822e445c2829b1719099637683f284b3090c4aa89370ace2512124c1d5225509161998ea08487090c89c892e848715d47f0423b85ae2182107c12d0a89081e36691be840310e42aa417b8e6e04ca0b9c56b2095034611d814306a5032e337917a818b0bd4764406181f20182061c04b1c2903060608c45053e3082060c2a1053a307205ec0fb1c2501ce33784e880d33af45598fa71575009602a8b8e801f157c5f6400580d218dc5b2802516ea003c596800501d201cc5ae8d7b0e1e348c16e8b670196035c594835725022dec312886e80e70094168826716c501a65b1802505a62d9c168886316bd009601280c9017a2d5c00280e9001e2cb40348d1d16bd01a65b7883d16d6003c59684f109e62dcc5bb8639049100960128b5f10c601a2012c02516ba08046e2802516ba003c596803b000a03a4037402580e62d8c03480bd16ae00140078b2d0182030c0e281b716e62d6c75981730e1e1c6469187b1004a2dac42f86f116ed009600280bd16ae06dc5ad8eb3038a2dcc0de8b5901ae0344067800f165a0094062817b16d20994121417b80b6100c01981ff048a18946e640c5800a02f45ab81b716b63acc0e28b73001e2cb42468497018a2da20b9c005017a2d5c0db8b5b1d6607145b980e9001e2cb4609807716d221d424b8b6b018b3f1c5b840c380e62d8c05e8b57000a03a406b800f165a01743e58d431a4e31f43878d4f000e01dc122847308b618946f440c1817a2d5c00280e9001e2cb40608d1c80e702f45ab800501d2003c59681091ee62d6a034c0bd16ae2d9c0e1800501d203440078b2d004a01a45af8073010a021c0068b6116da083c0618b6923ee03145ae416d8bbe20ea062c1511a3635ea061c073001a000c05e8b5703860014074800f165a2dbc2468edd00e101ce05e8b5703860014074800f165a01743e5870f16de01cc93a8b6880e702f45ab81c3001e2cb400280e901a2033c0128b2916ca0d640398b5d00761d4c6c64073840e2dfa034c0bd16ae2d9c0e1800501d2003c6bf8b2c800b01a45b5800500e6141468c8b7280e701a45b5800f165a001405e8b5703862d9c03980c3037a2d64045806b038a2dcc6fe8786800b2dbc039806916d605b40028b5f05a2003c596886d018a2da401e848d1b1a21340438d96818b05ec5b0808d00e601a45b5806b02da00145af82d1001e2cb4436805d0186100c0628d43010e2db427f80e705de2ddc0b98625109a09462398cbe82e700145af8cc5103d03160348b6b02e611a40b9806916d613fc5b6808708da1894062417b80e605b40028b5f10da1daa0b9c00f165a05b40028b5f08e605ea062c07302da00145af82d110da1c12039cb6f1ad62dcc0b6800516be0b44436800f165a02f40b98b6700d22dac03584f309da2ddc5b6808f1bf901a65b7816d000a2d7c168800f165a21b424084ef168a1bfa002c16d05ee003c596800505e62ddc5b780690f822daa034c069000a0bcc5bb816d16de0bc45b382eb16c20b34436800f165a2dd424c826b04a22d74741807280d300141798b7702da2dbc34b84f305d62d8404282f116ce0b3406d806910da003c596847304d62d74103888d16d62dd40628b7304b20922062c00f165a017401281c718e61f2c01a87a7018909ae042805d00760a6c10180710e1e1c5c3b8877d1d36359c1588301077619dc3e54073840e05b40078b2d000a0bac5b082f316ee039406d8069004a2db432d80731b3e2da402d803308062dac243862904a22ac2002cb6f00d205b417b800f165a030c5ba80230932039c1448b6b0ef22ddc284850316e62db41af8b7d0abe2c248f380050f3a1c6413542b1859e0c0a136c03d091a209a0b6c16d16c509ae24088c082db2dd431b816d0046030c315862d16ee2dac123c2e9058905b60b6800f165a01ac5b5848700d22d7c6b2820516ba099c5b24205a50200ec5e6416d82da2ddc011800f165a030c123826b16be18fc16f82050e4e039c5b08d6505ce021469e8b671a9e09b405e8b570386215c3b3426d801e2cb4249849b16d22dc47e388571da22dca135c253048f18dc0b68b77001e2cb406182df040a1c9c5b08d651a7a348c387826b16d613f4123426b801e2cb460c800f00ee2cb2102c2df001e2cb42758d65048e2dac28284ff16de2dcc5b686930932212c62181c1038e08145ac8b6716c20e4c760820116b9091e24386fe82db008c0078b2d01860ba45b780e70eda13ac283850316d62db46c9879b1a22392401d8b5d04b62d7c0078b7b16590316019840308162da45b6848b0ff1018616a8d42801f22f45b7826d004a030c0b682d110da2dd41e08b5b036e003c5b584ef08fe485a007c3cb07822d6c0db82d100c22dd434c886d001e03145b884a110921cbc3be8d6d16ce2d94158826b16ee11ac5ae40c5801e0f045ad81b705a201845ba869910da008c0328495176a2dcc123807b018a13cc2768b7716da37f442d8b67244a1eba062c2d100c232a2007c2d116ea021c062800f16da102c27f84b716e2125445787ab1a9e372c12244b7810e09745b643cb87822d6c06185cd0ba62dcc1e5808701062db45ac85010b46172a1e5c3c116b606dc42a83c116b617545b885d316e617344368b7516ba08041e58b6b1f8e141425084690b1210342a943cb89de18b47a643bf89de) (ReplayFast.packedGroup 6 0x44345544173953e05cc5434d819e4a3c1a6b1cd630db122f645e8a909aff108c6bdd0771f1935ae29390029acb17ac3054a6f94da29bc36790ab1ac715ac5334421950a10845574d5991c6088448b4d4fa10626ca6a5c33b065a05126a0c5c10bc134fe9388a84994f170437948a580ca455a1f2c6ed07c9227e7978a30913728a42b58a268d6b1bdc37983b70ce60e0c35a865e9113467c0d8481580ca022440a8033192e203e21a854e9013131c0d081450292046c109480587260602400c55f194d1fee1fe84288fdb199c71947d189de1172032c8010fda1f4403285650ff5200603288010fdb1fb440748018aca3fc23fbc66d24c11f4640087d10fee20040328587101d200640080651eb23d4c44d8565202a2292400d1d500c91fee455889e8fdb0de43f647d19eb62222032c0650fa11fc61d980ab0cde0b2a035c0bb00e10196035806509551fb63e8806b00ca1fc43f687f70b0212a4678880f0fa21fc43f68417087e1fec7c888011eb2202444b88048fe333c43f84d3d8376078a3f8c80f1ffe1fc2103c669040d34d602c911295cb14bc5724c758d8a0e549194b53879a1e6a0d1c1a316a631d463f4b6385da2d8a0d1cfa903462d32698c66b1a610496092906c96431b2c8bb854b16391f4e26687d2963f390c3c2870c8fbb2c7c590903b164d15de0458ff88ae715dc2b947458806127c06b846880231f7400887449a67167c280918e9a1b34340a94d2d89fa1182340c4f305aa1a5c3404d27874a0e5a584c55f1611348e36e86b10b320b1268ec4ed099a145c6b180989a3716042aa4d19992e154a68bc06309fa3502688c6c519ff14dc29a803299ef13cc34b851c87db04241f683228d3f144434f86730dc21bcc2b285af1e1133be2f481cf0bc133a633490c307a60a2c66bd12d0de9335636791d6963315c44a14b1196322c442b38af299a701c45a880390009331664e8d0b06cd32a62b589348e1703f4245870a994f2d5c7258e34990302347e54c7d81063662639c55915e90e460e9839107dd31ae3228f2a988b0f141d083968aef15dc2ba89b29887013c22a4bbb97760012610c6f51c3a1bda60ec085059e350a1fad0dd123d0dc679483c906e20fd260cc6ad09ca040c5f64b6f8cda2dbc84e8f1898270dcc74b4bff8d8218ea5f6c4e51f2a13825f5c0d701c607ca5e8c50319c92f362e086f6978f197433992a4976b140c2604b9187b247125c6d0e50d7e39c2130c26108ad2e161d988d096fb1bb479b4b7b83aa06025bbc52502c23aec2a085d119ed1d967ab8d330ec92dd62ba8ede8ec344ec4f342238dfa1d841114b73862a115a5b8ce4305812dbe5b7861a829b00bc010814c96df22ec11f862296db04040f94b6b8a4a3ff25b4c93711a204b447a4b67a082456216ec6c1066e444216cc2dd05b230a21c4c3890b492d960ae8e6e96c71af43618d3e932b40fc4ca4b618d8218ec1b086f481db06d40764b5f836a47ca411c0fb1045068e23f81a2897b12f491340f581ea01da5aec4f31b452d160168b4496b713d47b647c789961f1a5acc66f201d2d5e2778dbe8ef719bc10346398c721dea068c3af01a12d4601b92409697155c7a14b49830e4792263c1a1098d13e60cb84f8830707440c14b4799ae45e2026c065009905c61d38170968b00748c547c1803a36da2b4c7c10ad117261d08ce887af17241eb4b4399aa464a596ccbf09c92ca60808e4e964704047c742498b46092258ec05719dd03b60769292963705140a480591d092ace14e923a93ef015c0198eab048210dc8fe492f80aa101426d845087d30fa4377448585de399a23dc92f08f6121423e8477168524be5a5892f092212245a4492f98d6125c5a048d3827e04e47d048bd8ad63362446c645156121d635b838490e344742cb486f8ce6434a436c66924c1218e0b7866f161921861ba879a90bf1a0c7dd485b841248f242bc5c71c3121562568dcd095521461d98dd4909f095c10c484d82c21662425ccbf0f0921261299038908f1b247b04841814a12e2187c5c50b860c3c37888b303e20fe21d5c66d07560c44823483d825a063a413c2211d191f5604982a88f9b0b2c16083a524791f063e0857122e11f06487856b12211e9693386ac868b0c9c1a242d787920b5a3cdc3f50ded1e1e27785188f07010c214921d012d1de6947863a8ee706c40d483a723411dbe251844c8edb04fc2a690de8ed706dc0f146a38d461bba3b3c5c30d161bca21dc43b24910fd61fa83f31c3a1bd2168c50105a11d4e71284688e0b007c01681468dff0354704467f827a04dc7d04657919a24cc09688ee8193460436e40bf8af61ecc3da87930eb6117406480bf03c50dfe1bf87728c8f182403a8f69085918de6ec8d171ba118c627b8eac835b06b402881aa8a8b045c0bf44f9822e07240bf44c7820212de02880ae80d301a458e84b70ca6193458d44b7963a2c8c3018b1d0c8d11b60ed8cfc88d722ec30f445b8a221a6a223c53123650f2e8e0909f11763c644fb43538c3e188c36086ed06a50f06223855286bf17dc8844303820609d2180c3b303550bc630e86ed1c2d0bae6288c4706fe301a117c3af045e491216bc3a9065647e41b88d5907e50b4620284c6858b1b4449c42b18b8a0f6c37b429f8d8a0dbc090815a853700bc0108144851349ac845426b811e))) (q (q (ReplayFast.packedGroup 6 0x2772292c569032205cc2928a97153e3cb442f8a988a4b058c0b98525032117b689d8aa28a4b14943338f8d082e4abc43842818bb606460b181730cce064453c8a2714fa2a1414089ad1e0627747aa897b0ae616667c88a7e8ae705847978cfd0b5e0edc43a85988503058c0b98191144e0bb44bd856914f2058414042838bb216bc7968f2f14fd0a065428ff11a4643e453f419182e6058c47b85ed050215cc5698191152e2a7c5288a950d6a25fa0c8c5250506064452d89750d6e21320c8c677154e262c5bb8d3f032227aa33bc5251e5a19dc37c85af201645040c889688df33cbc37989b5156219cc953467793022a8c87c884c85070a0c5504573850217b40b181730cce3d542b98a97153e27844d89085152915ce0b181730cce3d5447b82810bda19dc3f385731e0619fe7f68aa08cef19dc3338f550cfe1b5e4f58f03137519fe2928f8d082e3cb433f91411a9d19fe3338f5513ce43e443846778cce2abc152cff122762aa2140c5ed11ee05cc0b1867f05020bb41528a9f13c22a54778897e854b2b4c15242ed862a1fc478e8209052f0a5c91e82ed0de90a962928f8d0a82105c0948677076602ac71f81af095e431a140c67f05320cf41408a9f14a22a5415285750d6b077c2ec85af1e5a3cbc54c428195a6064629286671eaa1ad452d898b154e05847c684170b3a0a040c846b58cce3d5435a897502c23aec35bc5af1e5e3cb452a46b58a4a3e3420b8f2d0cce3d5435a8161109a16742d784af1e5e138c8228aa28d6b26143418cf519f919fe3338a97155e2a842ba867f13ca3bc4734898302520ecc0558315035e0b1c34fc15d04f2357233fc6671eaa0a0e4c1816105063aea2f6c8f702e6058c33f869f122e17b42b485250cce14fc20b84e1095e165c2d78ffa8d3f199c3668f551c02245c35085650d3e2a7c16290ab22762a62350c6670bc217a425c81011b722fb40108cbc8d3f199c7aa86a102c21a7a350c525131614fc20b8f2d228a26142578f2f0b5e165a34fc5250a7e105c2ce84af228919fe0b1817311ee081c48b86270ad219fc54f82c50db91a764788987209a2ae233fc5250cef19dc5b5898b192a1b7c304853e8cef14944f58969109a16bc7968f2f13cd189e33380ab01960c548038e4c8beb199c7aa897103be17642d78f2d113d17b64f08f0313610a0e2d88a8a82e73d6c0b981630506008c03483c91e520dd42d99291158e378472945b380ca0f24430428382e6245c2d9828313d6176c4dd907f15710a0e44582828b67245c1c0891c870f15ac548438380aa36e21c0c56920290a964d889e112fe1b34651417382e62a0c53e8a850c9e1b6c3688a7682e7058c0b28173152e2a7454f8a511536193c1c08f2b13c2105c3bd89b105fa09f41528e5d05030244898417382ca245c0b987dd123e019403485ef0046193c129838316ce0cac1b9822f06ce26e41db827d070e197c0b08673050226521c1c525064e450435c8317154905ce0b9891e859319bc05582c882e7245c0b9838314b1166e931869c8707293c80a417382e61b6c36f8317204505ce0b28163122e14941c081730dda19bc2cd86730dea1bcc1db85af0b2e4054812865b07061acc36d459ba21626744db8ef5070b086c922417387020e1429290150ad605ca1c2c3810ce6442c34e82f7070a23c44ce8f2b1a1e474c1d4c417095e394a1c0c38124fd0e16366832b22520e1479584171ca61bba1c2c22f136d0e06809853d20290dc64558a8a82cb059451741738de6277c2d78f55109a25f20b2ca35146e226c80a41639eb6058c0b2817314c90a0e1d4837082e729a42928a6d144a29d40b986831e5e16bc53885ef109a25e42cd806510ee1ae419389db04a60a06609867f0c7505ce5378a7482cb059454b817314f105960b2816305020a0c5408a85096217bc331827d135a3e44334913b14fd0a0e1418f2f0b5e14942118ca1157240947c642838a4a0a0c1c28ab9156a17bc25886631a1e32641c086270d71144e3398d0e870b1b5c4464283884644847b38ab0850305940b18a7d155e149455584b1193232842d78f2f15521b3c2f98d851f9105965178a371456289c211889b1f19058e486891302c6144c0b28d7f070905960b185131502421c6bd41638a2617b453e8aab152e12c42928aad110221fc64c8ca102c2058c0b285af1e3e260c3798aa90ce61ad4441865d05060a0455085f50f9e16cc730869f084a03bc68f45ed946628bc5138a2b146a12c42118d892241144e2898a7514e62994536864f1ac6166e3688a6686e301941b845138bda29e45408a7d070b12c468786730de616bc6478a7685ff193c25888971cba343c20e842705060a04339867705fe144c64c859b0d6e16bc37c83848a27058c0b28d1e85ff144c17f86a08bdb17b445e8b751b022a7455b8abb0daf17bc2588525084614fc7958c991cba1b5c6c24d818bda22f45ba84231b022a7c44b8a9a9b0317b445e8b75084636043ee84b11b1336246874d8188463cac6c08ab89b131a4c2694b7595562abc5568a970962149464c8ca102ba05842d7898311062a842ba8b752266398409481dd012206a2441c065110636226c9c0651b131bcc3b386f705ea228245eca33145e28d451b864f224117b66c484230bda22f455d45ed884617b455888971569362654b8aab155a) (ReplayFast.packedGroup 6 0xc842ef921f066a03620d8c26f175e09ca053cf1b1846274204fc5c50b82170c1d982ff21d21bd417982ef014d00a603f85c50b82170c43c89170de21f6c0b186cb005201a4129863f16c21d4a014c16307b20bfc04f8029011a006c044882d0482309204fc3d905fe181407381b10c721dcc125809f0a4906c636592210642311c1b08363048a30ec5fb8db5180d029e36583b324c206c435f86c30a6246840d581af0bbe0af4053821910fd1f6e03f86f10b8a17042e1816310f2245c365835b07b20d5c3a9863f00d20bfc19086390f9f222c41f9257105918e630280e70ee63cec08182710506086c2b286df1dea2ae2190c6cb0aa61b1420b8d6485ff0ecc87480a0857708844dd407f8dee01fc1d986f30ce60bfc1ec85e10aca228448b807f07660edc43c876700d217940ee83210f9d0366905827080ff1bcc33982bb00fe036417fc02310d2221c885882c81b3058c36586ef057601fc06c813902b604fc43c86f307b217842a685490fce0bfc36088711142140c71842ff86d6094c125868f048219c406b8e03214d01fe0b189170d96328c31c807f0fb621a443b88531116221c5d5887d05fe221231cc1630d96328c14c80d90272056c37983d90bc215342a487e70c7238b436083351142140c283876c8c73094c31c806918b6319c5fb8c570bca318c40084c717351f9e0b186f30bc215242b2813f0ce60f6448b86cb06ae0d6c36285eb11a601a434780d700fa1f3c306821b1e2a09c215dc16310f21bcc1ec83b7122e43a42f0856511421d9c281850700d217940ee87cf06421f9c6308c5b17b6319c4bd8bf706c60d9415d497b838a043c58447e787b243a4450835706b60aea3e7c6df15750c864bd87e6857743a437985e10d96328c3e786ef01b21d9c2818319057606bc8d08321232d0aee79d82bb04e11f3e36582250462261c20389d081b3036407087ce836315442a985df036206ac26f8055244634024bdc6df237626ea43cc163054b0504609416382c60a941e28e7d074216ca2ccc1f10bd110864c5901513110a964ca85650dc210845268a7d054a058c542859914f63e4453f8cfd22760edc3348ced02de25ea2ccca8510f2166443acf2f0b8a21d24cec5d9222e33b24cacf5b132902ce08180b2932b058c152842114fa2a14796913d14fd01960328b20930f019468c498580ca32022bbc0650aed260e0328b5293030194688497f80ca33fa4bec065163925e60328c2092eb01945b742dd80ca0b72469c06511a50c3e032830e8f3701943cd47a580ca1e924b8c06513ed25a60328da48edb01943b6446b80ca11aa135c06504d5228603288a0921f01947d0402580ca009245ec06516fd22ee03291f6818b0194062483780ca20da45ac065250d22ce0329188913f019445d489b80ca47f2448c06515cd0f3603283cc911b0194459488380ca38721e5c065079505c60328170910301945c7487f80ca45f243ac06520d50cc6032833090e301944e540a180ca0282430c065228d217e03290ea8ec30194878472780ca3c6237cc0651e451b5e03287268d8f019476246b580ca3a9234ec0651d950c2603283088cff019472a460580ca22422f6c0651bf9039e03280e680670194019452580ca325a210cf5b123e3ffc48842a5854a243a1c3c5690dbd0a967ad82a48703170480842ed9e8a0da2152c917054a2a4c1c08a90854b3ffc48f428380ca45720b2c5c1241e45d42d441639eb6058c0b2852510c105960b1838705060a9433382ed1cea14940b289170842262c81389ea88432b4c79685ed084244ec54644218da233643b086051f3d0bb60b1838705060a9429281650cce2b4c48b82ed15262ae4291853f0a82105c3638d3f09c21bbc4f584af075e397413e89ba85db199c1768f2d0bda3cb437c85af227617644c281df14a90bb633382990ef61a742f786b51e5a1d844be8ef113bd0a960b1816505060e1c33382ed1eaa149415286d715a63cb4210867f0bde1d844d7908313bd1d8629186d10d720c9c3b0467fa00a2a3a210c8ab15110a96557867f05490a0e1c38163084229f414188610d6f17047944283950a293442f897b0d6e29ec0ef8ad305051ade2e08f2f14fe1adc796485f90be218653d8a85200a29da42fc8790cef170442f437186e22aba210c86110e22b4c210853f0d621b7433b4871955e19fc1b848618a4a058a0c8c1911541217e03288b4884310842118a6b200a299a35ac6b515122604420c12d0dc50e1e7ad83868fcf26a44e982211f9e364c52a47dd9c3e16a23e7c06501c622821c3c387123d17d63378ccc870f17d41c386d115210e1e2fa8a83070e3bfc5524387870e4aea35ac9b30ef6278a2fac5f515a61ad22fac1630bea245a35bc5651a811ad680a89168cef29d45539135152517d68ff8d4085032a845578191a00a2a2a0b2cf5b144e28bc0b18a3702ca06442928a2d079233f451886450d9e3e7a0c8ca37144e28841408a25032228b451c85f5139a3bc44b882ed210626920c8c06510ae199c2e08191194e179437b84170d120f6c72a84e88a4b17047fd4281944e108c42b8191145a0a043228a310d06094c8e542818846397c7cf41918b823cbc5188c6b1465058e7ad816282e7019477e86670b8a0c2435488411165058e0b1817303220a042928a2714fa26b43338e751e06)) (q (ReplayFast.packedGroup 6 0x232c455856511fa0d5c4a345e386660f4c808836f0b8a3d140ad839f005a3d222b9cd410aca22ac49e44478ad624c2210c6cb0b023a1c73f8b1b022e48148bb43eb85ce0ba43bc402980520f344ac402992b219541b88023172200a41f582830aca16044558ad487d73ffc49e43cd8c92255a1e2c4a30aa50e8e365909104190e6e6608235045e0e8c36683330046094c1b587c1114a243c8874371929a401449e430f88ce1a2c81642d1a00a2c02153c6671ea9024e7ad8092853f0ccc0ec81d507160dba0b1d01f06dd029e0ef8f308127058c365814101260dc40b785c9078a0e84794839b1f75024e14f8aaf028200a451b83711376024c3768ab904fa458473c4093853e0b444c58371137628dc557802902c61fb453a830f014e2ae4049827d054d0b461688140853f050401481630d960a7c1d083c506e206447948fbb159a0e6e86c8f3286e3176c0a0429f922e0504014829f079233f41fa8f2d12310b460148fbb0792058c36583ad0d46356a14fc14100520b447948371053d0b4616881630d9600a40a091db122e0a7c77e882d10ee3bac442430f85ae0502168c8530052050414fcf291f760dd41874141923e0504481419190da05ba0a0c141053e06440148163122a0e6c0b782d0873721b4168c2d1118506460c8829f922e00a40a089110da21fa443a8d51123105060148141053e294c4e98a21064e3e4452a8cfd076e44ec3348a571db226a215dc521229d05ce2e18172853f05040148163122e23dc15d88d510da230c1cd886d053e230a15dc8e31ab235320a0c141057600a4481891707372454168cced1f220edc67e891882830aec01481630282230a15dc2d105750de63508e0085a3058c48b8029053f244436888f70dba1b6c2b28645053e24642b989128577058c15288c282831b2c0a083b1040e1bbc0b78667057500a6014837705a10dc62e0887c86b3105c09490d0805300a437082d1923a245c168891e86af149c175d15310990b4632782c98db61b44488429f8a5e39fc90785c10bc50a060b08ee480530b24678856505d60a7c0148565050210841688aa705ff077c4ce42d1853e0a0485e864f05a10a7e2b28371053e0bfc95d8aba85ff193c48f42f395860db2164c3790aca0b22175ca5314b2405452d42c9853e0b2448b40a381aa0bcc82140298052058c365886305d500a601483770145084610882ff099a132c5c942ff98a613445ca4211972e317c2678c5483df0b3c61440a38052058c17582ff03de028c2a58f290822138a051c1630d9600a417582ff027e05042fa820d03de0d6491a83ad1dd204e405186ef030a163c1fa90b1086a136401982111dae0d5c0ea8d010b8e11a41cd86f507ee0ba418d80e687370f3437880e90736243c320439b80d2320c61f8c8b1742309c6b08c4886af0d5c37b435982c61b2c01482eb05fe04fc0a085f5041a38dc0f7813901460eb437783dd030a163c1fa90b1086a13642d58f29196e039406f850904221bd41f583ed173107be0b1802905d60bfc09c80a3027e0eb436585f5011234a40f785310a4a0d6437a83f721920ba4880912c86b30f2401441ef875a1b2c37784df2161028e1d686cb0dde07bc051923521c2465c68085c50ded028e77980a31f82170c2e280e7079a0c2c6aa42ff875a1b2c3778359207a0eb436586ef06b214bc299836109be0bfa1b0c889035d0d661d681ef234606ac26f85530b423f02175c16300520d6417542bb8b1e39fc2a885550a6614c422882bb00aa22221acc5db00510d5e18c919686430eb42d942eb875a1b2c85442df93be2a1c5338a8f1fb63282014c02905be0baa17fc58f0aa90bae0b186cb10c6058c36583a721510b7e01483a702c61b2c377833307a643146748f45213500a67ad802885a32a948028a90857734d4228402980520aec14082c9923e193c48e42bb80520fd414fc6df123d036674790630fe1029e15d89ea81430ecc164407f84e601fc137409f84e60e6c137407f820e01f2014c1630d96245c43c807f0b8600a4094829f013e01a45b388d304a618f47358752813f058c014829f01b204fc48b86f5013e035417482f300fa09c410d8ef51e4e2ae204fc91710f2058c03f8029053e03642e085c5027234040ad85c30142027c1b68c5117ee327416882eb1441027e2e2816302520a7c2e180e70b82028409c8d01027e029c1ac824b0a4a027a053c5c502c604a414f813902b60dbc19280a705050b462e681850c0a039c60883df189a2ebc0818b3f1bc62e6a14fc023111642ec43d40d980fe1bc4014816301b201a412988d30c75036648b807f0b860f643028163005204e409f812910f203642a485e881b317142e183d901ce03a430285c101421bc4680816302b61b2c9108c05013e0d841ab8bff10e2304461d8bf718d2379c1fd81b705be47d468b8c5a813f058c36586c50bd640ac78d809f0aca449c2a7409f813e18341108d5f1349029e2b28343013f1b7c4f5402980fe058c43c89170052027c05380230f9d029e014807f0b8a17042e1816301b201a48e282530c0a039c17f85510aa63f1c168863d1f6e17f41b78f45014d0366014807f10f2245c0b1809f01b2335c129829f05ff1afc223429f8aa2154c1908fc71f6d036637a85c502c61b2c06a824f05d2036435f86c3053d03660b185510aa6) (ReplayFast.packedGroup 6 0x742b98d6f06c923fe36886cf14051ae635c91768637008c1e4831b236a335a18dc32106ea035407081f5063523f65b8888891df1b5412c82dd11cf1b7436886cf127d229645280e691c70c5c36886cf0caa2a3246ac2b10046233e41088868b670ba413a439ba39e0c8c06b8e2885e3325432642dd805217dc16e8373046e0bc216ec02921a61a2c346867304a63d448e480230bee1b2436a82dd0562039c1cd85e315862354625807b06de0edc37885b31ca2179c7d681dd04e2086c46786ae8b67008c16e80292392434c345868d0562235412980e700f6178c33990bf095a086c2d948d580520b7412990d30d1a178c33991c90daa222c2b490bf11a7086c35745b38aca1aba16ec02921a619cc12991c9004617dc36486d50b66086c114825911a6186444582dd07962f846a983d30d5d234e01485f721a61b5430d86ed0d1a47242d98e672186096410d802921a619cc8e486ae8b6700a4869868d04a63d448e48023238617dc36486d51eea42fc376888b093e16cc625827105ee0c8c12c80d315860dbc1db83d311570f8445548cf87c62412466c6cf1581232e8bb814691571b7445586b314c2288c76c89aa8d5f325447886dd0d5e1b4432f89cf04fa267a452c5c30bc1228666b835d01c22b0a445c5f71ea2100c865487791e221dc32489f109622822331c8f10cc63fc44d0488984ee0d6c13843658c3e1b041aec36f049e335a04fc35d06ca027a443c96908ad22161ec91508d1310dc344487b887e160443d454786e608dc73983530a8e15345c6464d8c9a1924879464d93d2193450d4353846e0d4a43dc02310a621ec2a745998cd634c492481390b3121f62c08efb10a621ee298853310e921e64bf85a490ef27cc47884b11415151e2a386ed248921d611c8229006521a608d919c90a7187c35f854e86a7008c30f8353103f17e42fd83cc8d731b0444f811506dd1aae2fb8023217e112c21b90cd0f9d1a262fb844b0f9d177600e844b068616668d786c90046186c35f85988a8f427c0118373065608dc652861d06a217e41e691bc8a47151c3624385a20e40421a1c0230c461874225889e8193111474490e48053008c0148523019220841a182b112d21aac446807b10aa15942c085dd1fe20e122eec3430192148c01488210562008c4b486ab111a01ec42a85650c8a22ac49f457599ce45da223d0890cce1a2460c43438126194c291864d12ad0b46223893c85773c5c8d884ac851324cc2b5893e8193148c014828901920b44152886d032215d458a8b17141a29142f983270d9e3fc435c83430aca0aea2bac645141e27247818a4685a303245708523019219145718fff15f5032614480290a46032415281910aea0b448198ff08aeb191443688ef200a28fc78189c2819315d406488768aeb0324291838595d23ffc58040c98a4619142ba85dd01922c1c576904b1595032629186450bba0a242ba80c9103e0ec41c2481f93e2280c89a89f88bbb00a429182890c8a15d4844866724fa19cc7aa816f0bba22ac58345dda25e268484188ab13850e162918645019224cc49388ef070a3ae2064c645192a24cc30480c885130a242ee894c8fff3d0485046898ce634e22eec28920660a247f8852311562c02144c6450a46253c32288530a460a240fb887510f221ec0ef86cb0052194c04986450a46008c2ee88ef065608bc3ff85d90b5e1bcc37b8e190d120f6c89180e712d221a403d80b502151ffe36580232112199c6de84391faa13a434391291cf6340c4b445dd8d22077c40f87ff0bb921ee32288530a46242243cd00513210a2632288530a461b5414481f71212162c43c88ef06e623340ef8c0e90f319148028ad71de226422bac56f0aea2b5a43bd02f1fe121d62b7893e90a70f244294869888201e4253485380520dd418e885290c73e8c280883e90a748441f9483f8a5e4962416c77906d51f9e365852f0d891f6e0b08c988f9f1b2c29288b2879f0f3c1e880e68f830d9c1b583cf1c210bb619982ec8ef30cac1ae815b022a0d3a2fec6bf0bfa0f342a847738cce30621e6c14307990e2e20190c885db0bb41c5464fa49615422ccc97d0aa515ce02d8afe8a47148c014453f91ce15ac474452384a6008c3418f2f19fa0f6c1ec863f0a0a41a407344219e8a3e021d1c079088212b2175c52f074500a601486450c9e0bac4ae43a98b32039a175c0290c9e0bac4a1439b86ea094c1e48f290b66212494785c50dd62b0a175c0290c9e194c48e82eb0ee6094c2b980290c9e23cc366832b06e608bc1cd836706d6237c47f81d702b62b0c08a81210bd60d446798961043609f482c8929113232a449a85230a7e0ea433142eb8052193c4a180290ca6024c014864f0ae61dcc19e818504a61de42b28ca90842252417587c111fd0bae293877305d615ca3bcc0290c9e4aec2b947738ae600a432780230ef2264c3b9864f25751de6014864f0ef2233a3e0cb910bc51de62b9802311561dce2b286e197220a0a350cf290a123eea18dc3c91e523eec1fc831b0c83142417480e68ae700a432785730c73254c2b789428ae700a4327857311562bf22b9c0290c9e15ca2eed0830bb217741f383e3038e13c47ec4573a00a250a014c02912b10f3609d8032805300a41e6435783e20c6e1ba831b07f100a649e8371005215cc5c882530bc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc46346d9924215c448646b988723dc2357ccbd20211aae09f8139113d15d62ba81468d2b08dc21d43eb9df6394c2088fc287a339c43f2881f1a7506c636181b086a72eac1a94177804e05da172c2e507d50a7e1e8829e82e717040b9468b81fa33da344c0eb1565104e35f84128b3303ec2cc457381f615ca331c54b10d119360e9880487db0b9c1f64647805e2d121c7c38f16c5187e298914c8c2f15243b6461589da202a309c05d1d3d00ee01d86468c1b07043de45fd81f22eb205ec1bb0179104e2098cf885130a244af45dd820228622ccc4ef1bf115ce0dd924e8ac34a3445a4547a1de2242291c0a122be38fa243cc5718b611d463144318daa10c2235c0591bf508a63618229241d1166203805908a90e1e36a8029070d019e117881900cd064e2b4858d18c9019e0c9832b06e6094c1b3836b03ae1a0c79788850c7e1414834806687831b0c299853110c20d421c8c3911df50d962c78c64861f10e42c7419386560dcc129836706d6075c0c986cd00520c3c482815b230a04542f58e7304361b64368860d16090c3e195837304a60d9c1b581d7032600a492e85ff02b6009c00e81150bfa261c7398565082e086c36c86110da22c1214ac5510ad1064e0c9832b06e6094c1b383d3076e0dac01486d51c5a04540908e7304360c3c2b48294861f15442b28029227e1b6435986d1147a270476c8b02852b1b6489f86d1127906c619783cd07820cc20c9c32b06e6094c1b383d3052a0c3c1ec83c906d6075c1b284730d9a0cf401486d5230a3d143bc8e2d00ce1afc3768027022a01ec0d8819304363eac084844108b2162c9078e4d0bca1bc47d786d9227e1b44581445998122fc460a873516a911062b285e904b10a5666f8295052617fc18d44318b163192216c2590dbd0e6e2b283888723110421883cd0a4a22621b2c02906ca1b7a1c4c0290dbd0d962b2832b04a60dcc1b3836b03ae49742ff815b004e17f219fc0290db50496362917702490936126833e86a717046c94343856e3a4a19fc28d04310c6e346863a819319ac064401980321e4421643138b5e369a17fc93d0ade2532178c145006610c44c3428b83ae1bda0bcc179051616a43618b8a851705e42d54177874a00bc00e88910ec20a2c0bb80e685df191449e42df8cce10e43ff8dbc85bb05847f1424580ae00ca11cc4450b3108ce33484451fdd08a62e083910ded06067bd8c771f062d020accb3b167a121c62c40a38046221a032c6c91b5500a616e802900ca10fc8e7802300520b7403280a3045208e40c0843f06a6027c0ac83d3076e21ec18d8525043621cc2b2855302523de445586af0dba1a543688a0482b3008c01482dd00ca028c1148239030221ec04f843f04661b0444f8d53022a056473d8cd721b61bda119c02900ca0b7401180a3045208e429286c90d8a21cc19985650dea19cc01482dd00ca028c21f835311a506062fb84650f9d028e01482dd00ca10fc1a9887b013e008c21d90bf0c3e214c18d86bf0bd615942a9812901460f641ed83d3030201ec03c80e708d6235408b88631ef2198a0c0c61f0bf242fc1cd8888814742fc1b28d710ded027e21f866523861a9487d91af17664492032c2dd00521b2401180650cda472411992530c460d0c35f86c1088a2dcc12282b101460e243fb88b703020f6404f9001024e23f42a68313114909160148065046619b417f406580520b7401188770ae608e4114852505be09141e483d305de15442a784370c2e0192177c2dd0052151c3268229004608e429286c9067e185430c86c52126261a122c2f105620b7c16e80290ae608a401182390a4a21dc2a386c90dee335c37a85c101aa093c17782e9048a2c94846837508b2154435c897088b300a416e85470452008c11c85250bbe0cfc33586130162493219fc229004608e429286c9235e1bbc43a8871076a04e4291855285e30b7c16e80290ae6086c43b854721ba0bc216fc2dd005215cc1148023047214942a386d50bee434c8d9868919b61a3434589870b1e0a6c30282df0de2179216fc0290bee0b7436a85730452008c11c85250d12336c2c782530dee17042d7898702523d4422c8565216e21dc2a3833f0bba195416f856113c117765028a0b0ac3149c2b0433f804600a416e8573045208e42928689130e04a45088325067d15ce43b802905ba1aac45080a307a6342c2ee85730bf646aa2b9c02910ba0b7435580a30a8e1b2401185250c2615cc46a91870aa621c491c48d58046153409c846a8c2700a447182dd0d921b742b285510a9e0514309917690bb00a416e86ab11c6112c42e88528bbb00a416e86ab10ee151c45080a307920f4c47186c9004646bc84f86ef0bba0ed442e887e914300a416e88770d561b2436a80230b1e214c225843710e20bfc30986c5114214941e98d0b234d0bfe01482dd0d561b542c78853086e112c18d90dd0046427c43f86dd0da21b3c52f899105fe2bea43bc02905ba151c36a80230cca470c8d688d5235e427c01985250b1e0c6c43f8665110a427c1488551022e3c1494a83b48a471b2430b85228c931704653897f1cb61692122cf45048a0dba16ec2dd005223bc46a864911cd0e2635f85c10712329a331c8770cc519261448649120b32a44a149038766211a2b9c3d900460a0a051c6f70dea335c174824f0146) (ReplayFast.packedGroup 6 0x7c05642dd95de2bac7e78af2830345cc42a40a7814e0ec41b986cd0656201c60982a5248a116409e8137044e14e442e825f094e060404940a7814e08f619683731d1620d2103d25920a61b120a1c43f10a5029e1bd8207028608bc09482d702ca00ac053420785ae050c0b281f706560dcc01586cd1ce6089c11b82350fce14e412d8cf10f7a162c4858813189e26041ed920519ce05f20a1c37319e208f4094822f06e60cac45b820700561b3416e81430e0a1fcc65c86c50c0208dc40386ed06aa43ec83a91cd0796440c08a88a501cd0d5612c836512c9050e015822f05ba08f41b9832b0d9a04ec0a18e2d049621741e685251482101c20a85f910510d261b48d6f0ded0b7645f882510ca20e44498803116108f61b9822f005639cc11b8cf11051081e1b98cf1040e08f41b986cd065614e412582dd0fe620fa16ec6cd06560dcc11e8539005639cc679821b04b648442164207847a0dcc015843105ba081c41442dd86e6496c11e8373086200ac366867105ba1bbc09d81430692204c29c824b10ba00cc1c88407012601a424342dd847a0dcc015832b1ce6089c11a8813078108f61b98237086a08f416e887b0cca43ec83a80590d4a051c0138408847b0ebc11e42dd80560dec21a823706e60b5c1aa8129100e0cac45b86ed08e232944398277195e11041b28ad114922bcc5938b1305ba266a238c8070dda1b345a38ca486ab08dc1a8920906a910d611b837b06e600ac403832b1ce61bb409d8e2d049610d44098862886b153465244318b061b92216c9651032257a1b2c81f15be2bc455f910d15dd029e48588e112562344053895485bf1cb468586f483273ad447040dfa32e168437d402b845e00aa06ec5150fd100ae01580dd00521b541b9823707a21a540c940dd8056201c3768ca5065600ac40386cd080e08dc1b98e7300b222dc71186ed00520b5c06e844f028e009c08a836907b61b5406f88730859037e13b80df220625a206fc6d5195a110436f40dd8d9a016409d854b087e1b1444f85710dbd019e5dd8bb88057019c1b9883501ba00ac1b980df240e0b7c1b2843121b90d9606e802b06ca10c677e82b1104225a47ea436581ba00ac1b980df240e0b7c01486d506c90de63668143027610d206fc0dd00561b5406f856504b21b341538d4106f1037e06e802b0cce037c77e86ad0d4a0c7c204c2b11119037e0148373086100ae1b9832b198a0b5c23d920700521b3429c824b071200ac10d823508121b1429885330a4a037c23880cf0ae2139c44884170c220bfa015c56504960dcc903802906561b34739925510c600ac2b886010d8a152c256826301821f7a23dc47b046a089c19583730daa1b3442b8c13026e14e422c885d04be129c443809290af11ec06e8373046a0cac36685750a7233cc12d92108a7338b4673918488f71b3419583731ce6116471180dd0daa1c142ba87f3003a012c30086c50a72059442b858b08e212a423d8092907f180480647fd89461542207c08f019e2fb206ec06706e60cac43b838900521b3406e8227046a102492e86c50a66149442e84e7082e41443fe440999ce1804204840f09ce38b206ec38905ae0dcc43b9207065622dc2b28e73198204ec41f8e2d19ae092c1ed8863019e037434786f310d2172a431c13b02861b34019840710c521de0338876916f0f64127836690ef0e2436a82d1120a0a243678e6c8f7b15946a0825889cf159412f87bd0952024a21ac6ed086a180401986c50a96139a1e0c3c1130e490c67388768fcf14bc3f388b720a6496245bcee70fce39ec67388bc916b39cc09d924506561b3421a83cd1157092c7164435886a2904729483f8fce20fc716824b20a522961ed836891431b443678b00913738b41278c650b162eac32447dd979a0ac42e08ca707b2396c3ee48918b0221a2444c90512c9221e2c6847a90fb259475a890a83bf077c468487b846e306c360835090ef1b3445e835090e701ec251886999de07cc2f448638286226a430d0ad09d1217671280df22450d861b080b101a63402417c6e504b1166e321859a905b0ba41914655907209f443246538c8625921c8c5250721077e4aa81df121515b62b686550ca62562414c963129624044ad892b1dd6238240fcaf70a8118b6185862c90333f3c4ad480b8bda1aa2402c829105e2f7a3f4c91d121a144448a45158a2a254c28789228ca3201459c456d92ca19444ad43f58ada0fd2316c7e907f10d3e198834e8a2b143428a89288adb43742b6462b988236340758b968c5318a4315862d18b918a661886291879201661887ff890230d23fac059119507c60f8888c8fe700bc01081468fd3035407081f485570aac87f47cf865620b20d1c039006e00120c0c18103451ef66368f7c82b305643de456d92aa15b44a247bd967e318c2408c5a869f0f341a7446b85d21a3a11ece81047a11ac1aa4779887e21f22b8c7f30ae21fa21f5c5e907d633bc5b644b98ae224f20b2c2b10702170465387dd0a0613040b2802f02f90fae25c85e0861f14bc1f584050b5508fe73f830f1cf508b669d8445045a08fc4c347758cd2023404487f5058d1db67328d0f1cba0b6c3ba4761a0162d947f543eb8a5e46347d142b584023a1c109843907d638cc29885e119de17a415a91668e6b1b4419f456b918a15ac46346dd9192)) (q (ReplayFast.packedGroup 6 0x1b743ed8938848700a4793927f0846181c36d86df0da22b64121823d8d62059416284b1178d049601488f1024a00a479586db0dbe105c35886d10aca3a144e789fd047a3262092c1251e55097e418901284ab49fc092c6db08461b444fa401b803601a41b88125046f0f241268f28824b176c014823700563eec339825504be0494493882711ad049622d812484bf23cc22d88e484ab006c12a92571f22272211bc31d003608da12ac389003600ac475423786ea0f24794826507f2073c83a81f4824b257441388de803722541ba802923f208dc36583c91e520ac47dd86a10ce609340928581049e0ea400d8027028a0d243618898849f0f24794824d06ea093c15382f2824b01a4092424d86ea094c42488a71add04960498de718b61b7c23e8124846f00a48fc80690bb61b7c8b682d124ae14fa06dc60301b507c62ff81f0846b140c209422b8a62203a106c02b041908660288814840f03ec668420587fe18520f8c339049906b602888088077124c01d413f9282254206dc41f012502ce16a916280d301a48e4806901661fac1a540b380d243f42fb8625016600a436a80db08e642fc12990d3063618f424e849f04e232b4416844101d2309c61f820516a9036e1a580688183220443c406981b6030403480e58daa09641c440db87124374034c0db046e039436a80690711049636d869b062d0396014822b01bf0ac446740db824a0ac41c3823504be0e242b285710bc2170c07280db0c0a037a072c9030d920ac40f882df089610dc43f88710bf6086412a828281b7240c36481f105be036c06a80e5044e081c261846f0d860cd419b81ad027d037e48186c9056207c416f813f044e18843768cd704be17946f3911b0de2037c3618335066e06b630b855281bf1b24362832f0a66037c0d68524827f15542a7813f0d860cbc292425f9dce14bc6538bcd0b8243842d283d90a06181211ac125110a0e242b28571050507ae5d58676828703c468e4125871207ac2b281250052050c36d86d10d9e2bec2bc8a8c83d700a436482b102ca07ac0f8823483d70494059802b0cca07ac7194235846a1b6c36888cc846b1b6c35886d10d9e0b144c88a3f0fb62c1a115c6db0da21b3c45141f186660f4c37a835d08422b0a0f5c1eb110a0f4c2f1826105d907ae5b983b4824b00ac01486db0da21b3c501899104be2b5a059c02b03d602cc1d681f10bee42fc1af843f24a205bc1158d0b068645bc21986c910e20494393422b886610fc2fb83ad0d9245bc45988710cc6049488a83610e4e08ac12b836e83e307ac06081f0844f1afc355855283e302cc0f5837503e219b418891cf07563be484e832b052e0cc20f8c3c906ea02cc1d681eb005641c40f8830b19ad07c61ba816f075a09dc13280790c3a45bc1e591a90c8e04540c1906c81830e242b2814281670f241c4856503d6050c06083110056030401480b3044e466c1ba8149184a07c2060d1fb005605241c4856503d60f740148375057609bc1f9826519be0e8430e80c1235220c47208005179e2f2c5f78bb1177a2f74078837e844f3ccc8718cdf005a0dd481c8f01039643da0f8c83117b507ae1c4856503d633ac86e41eb871243743648f63071207c40b28fbb0ce60f240158029069a159436a88db0ad21b6411a81eb0d36143c47b891b044e244a0f8cfbb0aca15c40f885e883d70e841e18acd07ee07ac57285510c9e40da1a6c2e9063a44b41a5c253111642fa1a1c335109d0cc67f49251213a4644947432f8496439a195c3c70786400216ec8a71ade0db216bc3c91f7618b489642a786ea1b041e488b719ad0a961e4879a852f110c219817084bf04b4809423d93fa05844b641f183d607c211bc43f0b02214a11acb191239058e0b18f46845f07145a1422b95863d146b780e3098216a2113c27d1935081e56180e707b20d7209bc13711c1064e4a584b11255057e0298342827b057c3b6413b827623ea068c0d1075e0d34115834e827715bc47c4137a2962372034c88919aa0a22015c37b05ae01a4195837304a60d9c1b581d7045e00ac3e786ed04a60d9c1db913b014f25940c9890a80d30dec11e80a702760a9c10383b10056304c40392450252086c11a86cd0276304c09b832b027a0ec49228227100e0dcc29c825f116e029c15382070f7a226c42e802300d222f4324858b095108d616e895b12ca207c7e78288840f0a9409dc373040e04ec7458833065e0a5a09dc23506e6029c10386cd027608dc333857500b2426211bc373040e08d409d80a70cce41d48db832b028e009c08a86a506d20f6c446413b8656029c3f6813b069638b41e8824b06f108d61b9832b014e081c3668e7310f6089c11a82370cce12f4300840f130108de103832b014e1b3484491290ee5081e117802b040e086c11b842c840f0dcc19588b7014e00ac3668e73248a04a4376833107221c143f9828f06a21ef410387dd0c0215d4290858b0fea01442a08861170626f21a8c7f319721b142f5896512b604a41a8860b082e13a4694844106c90e460158373014e204c45a433186e639cc09480a700561a541e88ef707222594015833111c10e462b48365903e24da1a8c95b0c86257a15ac58105690cc605384bd046e0f4401586950ad20cc41a88129126e1b8c5858a4325422c3a198c66b0d820cc4224862086ab) (ReplayFast.packedGroup 6 0xeaa1b0cc0b010230d41b980bd0e1e0d82122c08100c630d4278837301d20b5434587a70f9631f40e2836e81eb1a6461d40c7820603fc13a4003986a30e4278800301ea30cc20580c7170e03fc0818b3918560b541c88c3d0f562ed438984db070d031e61c8c3509e20dcc063871f0e4a1c4c3d883911856041c1b040c79872000c07a8c330816033c0638b39020e04146158c0b05aa0b3c61e8c29176a13245638f571f0a305c5df9247041209121d7c7ab07571c4c5a840c781ea30cc0638c3509e20dcc07483ab0e1e1c643dd87b10a2e132456485930b750eb60c48c0287570dcc5a840f5986a13c41b9807b0f561ea438987a10e3a03d46158103020e0d845c340f586e630d416982cf185a30a407a8b87075630bc5a8874516710eae7ce8ddd0b2616540c2864d180503d61b980ff01ea2ce21c3d275185d01ee1b98c3501d2145c2668b8702060e1c6154003986a30e4278837300f62e1c07f8103020230ac1c38b39181630d41b980e900050ea67a28c02800701743d587a70e2602f4001807087230dcc1c38c3480f730d461c84f106e603a406b808100f62fd402f81c50f961cc43d387c50a2e132426884cd185e30cc56485930b7215647288c3680f730d461c84f106e603a406b80d5019e01ec6058105115a2ce4615803700e21c643d88387915e30ea1bdcb39006e30d4278837324e501ee0408c35187213c41b980d506f602f402e80011672041c615807b1866050c1bfc29905420a7460b8e67185101ee02e8b3900f632fa1bdc373186a03a438787a70a2e13442668c2f186632fc24f922b16710dce61a80d708e60dcc61b848908fa30bc6eb8c3086f3017c5fa4377977e0dd61b48c3286e730d406b83731876122c7288c2e86e730d4618847f18750dc639481b5036e0dbe601836d9e8a2fd21b5c49b18750da60c281891806045c76a4365902e3d5c14c829d182e1214614436196a22ce20d7c69f035d0d7e4bf917f00650d763f8885b1e390d664b49210824f2fac37f8577193e049a107cadd041e281a1abc3b70a8d0d461f183e103ba0bdc7478ff70fe10b4660d85eb05a10d3e2d885d903ba44da1a6c0f31a250d2e612883882c7170433786bb0dd6169c65386f703a60bd40b180a51fce438408482c68693168c9014343831600fc088808300c613f416a80cd0e521d4438e8169012e164c26484be852f15348ce424f849e285a033c29700cd02160428e06867f1a4c28c433998c213345cd4337805601e219acc930db50cc619a8331151a1b3c19f43318662024a19acf5b15250cc601589df0bee1b2412991b30c7a222c71290bf0666086c6a68a28865f180c049432b8902334a190c10f1f110c763608d5723510c6e6a689008623018c04384f51a8504ee014825302761a0c31d413b8d7e04ec85e854e85e30824015824085d73cac77a84170436148a15dc6750b35097e12f865c844f089c85a427d91c209f448042a589a232ac1df427789da132c6ba426588ea1e1a131c0fd1a0e364414c84c92361093639f87930abe13ec2a18dd2847b00f4038927501e6303211bc5df1a8a169a0acccf10b1d05061e482dd1e5101e61ba8079047a0dd48da823680f30dd411e826500f20c840a4407982b20ddc132858b04b2093403c837517ae176c1e48f290576050416e870d1062098c120919884cb0564126807906ea0f2415d814105e2099419b811506d10996365807904ee092c12a826484ef14943fe8986849b0ddc1ba82a507923ca415d824d04ee09642c583e517ae195c7f88b6884ef0f24794824d0d423eec13b831d08d509de1ba83c91e52176c35083f9196e0bac13b430ba4da23820acc37507923ca4350809305ba0934237830b04c60562185c37507923ca412686a108de024c15d823d07f2073c900815885e730c427d8c3885db195445f42df942a259216bc43f044e186a168c32704fa3b64787865e84af095c4bf42c5937a271c420896685770eb415242a78da2280211bc321046e0b5a14dc15d074a431214bc00517760a845e242718536187a132c3c50aa10986110925e84bf12bc3c242558d7e1b0c8c2424f943e190c50e42439e96153a11ec2a50dd63eec1e486a105620d5c204824f01cd02a6054843d00e5058e8dc85bf01cd05060168335115501de6c38076827f09ac83e413da0fe23aa09dc41724fd03963cf8dba81b71c4403a401b80d2006c01490bb1279006e015801b01b600a407281258dbe49fc1ac901281cb00a485d89ee81b700ac00d802924fe036c0729013025a1b6c3688abc81cb27b47ff89ee81b725ac4c690130a7a1b7a00dc02b01b604941e983330052006c03486d524fe105c20f814101ca404c0948e7b1a3604ec09e8f4702ba4014014927f082e404c0948d1b1cf61b6c36f86b1027e326449c413d8052495c36a81370dbd04ee014925707a60ccc09d86db0dbe3d1c35882c5219e04fa09dd0bb137d0396014927f083a109c20b8f270c0e036c09283d306fa23c436d86df0d621b442b2823d1d0a25b447f89fd108a27fc67e84b119322814860813c81b704ec0149257024a49fc20b80db0486039419983d31e8e0ac41c0817f0dea0e240b1802f183e4182121c02904bd04ee0148254824b090c0928029003601a436a901324fe04a420b841f1cf6050468d86db0dbe1ac4368813f0276))) (q (q (ReplayFast.packedGroup 6 0x30cc2668598823330d40a68c0b000603946ec87590e3a17540368b3901fe2e1c0838c2b01d237bc04b820b099a101461940e5837206dc067cc2d00f70d8c5fa404d81fe2e1c00186c3019e2cac020803f182e2efc08c804c80db05346058c3501a601b414b8bf5036e039461b85d503c21c5438c875d0f623ee403d8c33019a0c0c5c340cd831a033203dcc3509da01ea085cb5f180503960a68c0b052e2fd40db806d00ba000c61a80e91f8e30c4277810b020630ac0728713183a30a410a82a1010e020c6198c0302460092150c00300da05346058fc71862042c0818c2b00ba0a5c5fa81b7186a13bc07480e50e26307461482a1071e30b2150c06d029a302c7e38c310216040c6158c3509de01742fe870f03c10a5e001811f1add0836678858a829b0a5c61780cf01ae03543638c2b01a619fc5c38105167230d40a684c9099a484c619420b80060354067829905420a7460b8c290416016c42f828e829b0dcc5a887110e3a00dc00186c301d203540678b2b102e3d5c04b8299053a07f460b81851852300c105805b041a0a3c0c5885f086e0cb40a68bbe852f033c06b80d50d8e30ac069867f170e041459c80030d860dcc61a80e91656134414b8c031c1e205c0c5829905422efc60b811900ae25f410683fb0c063daa14bc0d301aa035c33f8b87186a134406786c71856041459c837303fa205a103c593040d07f600186c10d8603545958299053a07f2103cf9d186507f663a8c2883c32ce4072c3731af900260158119052d000e06380f5019e035c00180d501ca302c3638c2b00122ce41b9837f102d05ae2768c3281eb000c61a84c902d503960048b39006e081c61b800306e630d42ea87b70e221c5438c871d0eba1ec40768c0301ca30bc07a84c9099a078207ac373186a03a40698f85012e145c5df84ed06e903960048b39040e30dc01b83730f6e1c643d887110e3a30d42ea800301a613446ee82771f0a0dda066c369177d00261038c3700060dcc61a80e901a603fc0828b87181617540048c2f09a203340c2818d03122efc60183690a8a30cc2c984ed01ca3e72066c0ff170e30d40048c2f09a2081c61b8105181617540838c2b06e603a46ee87250f6203d428f400980121d14618400981fe2e1c04081051816041c6158207186e000c61a80e903fa30bc00484c9099a30cc202922f0692164c6018189036a03340b4810d022635bc5fa40cd89de018c2ea87550ea21d2c3d880cd0eae208c17d81e4801330d42778105181603fc5c38207186e000c1b980d30b321eac3d487970f421c747c28bbf054a002422e855b1b062fd2152c0ff170e04146058f85177e03a40698097072206140c48593048b151460141fd820a302c07f8b8706e630d407484d1008616643d587a90f2e1e3438e91eb0ff6477c04b8bf50a762efc0c281fc840f000c61a80e9048a30c403184ef06ce2e1c103810718560a9461784d105ee30b461d869904ca1eac3cb83bf0de218a217bc1051816041c615808106e630d407482d3037203d46c842a5840e0414605810718560d9c5c38c35048a30c400180e901ae013c25182f70992133461984050692113c601854d036a2efc1a182a518790bde103810718560d9c5c38c35048a30c4277837301d20bdc60b8f570e4a1ec407a851885ef081c251810718560dcc61a80930c3230ec34c86ad1239081e1b38b87186a091461884ef0006035c06a80cf1672042c60586c71856081c264800306ce2e1c61a816b899a30cc2689213185d042e5c38b39006e30d4277856506e603a40ee838702161c7c3a7875b0f461eac17b8b510e1e0dec617816b0a2e03b426484cd075b300c0f0d231186505ae0408c3509de018c07485cd199e164c1c884cd1866168c6018189036a07840b583b90f950e4607480d31f0a025c5ad837686f72d4438887630e1e1e4c01b84d116ae3e1437187fa86cf0dcc07f81011672302c6be8c35000609140808c0b020630ac38787170f921df41b38c3b1ada30b43788c3d0c521a021b3c10318560d8607a8c3484db0edc1ef85fd07f2219a122c245018f031c5c34245800630ec7e38c2f06e630d407484d1048a30ac0838b3906c20cfc1368c3c867f13cc19f426d80061bc41b3424580063f1c6178c3509a2024459580d718760bdc34c875309422ce408582070bbe32dc13684f3186630f47a0859f0c65081e1b98c3501d230ec5a886991d51000e0018c351872174c6058105021209d2001cc39000630c40638b87040e302c082824506f630ca122c105167200dc61a84f106e63cf461a80d70992134486a8c2e840f02040318c3509e20dcc07481bb048a081c6a183871672041c07a8c2a848b091461a84f106e60ebc59c810718560b4c1678c2d18520e443d587a90f2e1e8438e83ad1866100426691e70c6212cc2af8c030b262fd41c98182875b30d407480d5054a3d5c60b82091cce48f414c8393075a026a152c4c909a20a921d7c245186a13c41b980e9070e1eac28b84c9099a134461982a5985e10145da4245986a13c41b980e9187a0914615810716720a9461984cd0a2e0d861c387aa854b30f41228c2b020e2ce40848c0b00c60dcc61a8361054a0ebc6b942a5848a30ac0848c0b0376041c59c8c3509e20dcc07480d70cf60a9461783870f561efc28b85bb0992164c672438786e6) (ReplayFast.packedGroup 6 0x7be61a854d185e075c29d8001238e2ce401e92750e221d8c3fd842918620ffc0f2ccbf1865075e0008475091a30c40618b38808f011c2a68c2f186a0004490893b09a214445c3894300a212dc43680b0808f30d406e80470b0a24ac09cc0291875011e2a68c2f03ae30c427780630b0a11cc00084d109962e1c04484c700a212dc0588c0b030a067409c8c03010606d40f28b39008e30ec4ba8269182e1824014895a83cb06d407d92750e1e1c543a5875d03c6174c61c8d7117ea15742cb923683af16142a68c2f1876075c26581e1a09230ca0ebc029125503762a68c2f186a14ec00080dd1862030c65f8b391866123401e927509960ffc0eb40dd8a9a30bc61a847501b9075e7af871081bb0004486858f01ba13445c38051096e214405841c7890630ea0d4c93f034b0bbc4a2417d8292051408d854e829b057c139414b8a0630ca091c1a50dde177426f8c4282330b6469241078d3a09d206bc4cd01ad04061748503193d03fe56d86e5162103d607887e1012d035e01b88c10e221c7407880971e7a06142e681f481ab122c61d40d39fa22fd2067c4f309e230f44418c38819b216461c40199876000426480b10532011c1348ecd0032305c6148423084a080c1114047987630ac137869904c60acc0f7401984d23b3460b8c29008e18241018018818f020c61d8c2b04de1a64131851905a60b3c3d48c2d18521d3410482b3057e338204dc4d10f050266618806309de00040ec8029013217b44c28c2d1a4230a204ccc31187a18a474c86930cb101fe000807f003a01f42508c3100c630d427780fb187600ac2398121005e009c016807b185e300c5df8111030e06d404181dd165630e42e98095170e026461681d71bd601e404d8c2b04de1a6413182cf05aa30a461e82b319c5026e000801d00fa30ec015802700f630bc5df826905ce2ebc60b86090136390c2a9843b11d9026e1808e191c4d026604183b71f3234846158c2905c60ab48b58171051d01fe6b7828b02b501ee251804f00fe09a4592404184aa153a004c4d11869001e0158148800700ac0a54001818e001c61c8003181630d42e984f106e603a404080f50a2e1ea43d387ad0e3a1d740048573012e00040208037017a305c59c826918560be404d400980f62efc0018c0b0012034c0c28189048901ee61a80071872000c60585d309e20dcc074803f031a0254617807b2286025a03dc009186a035c26484cd19ca30ca001c0071872000c06b80d301aa19fc0848b87185601ec5df80cd0e9e026414c829d03fa30a460181c1042a0a3c0c58111057d0266066871f01a6035406b867f170e041459c8037001230d40748e350fa602646178c3309923392066c0d301aa035c33f8b87020a0e1c59c407b8012001c61c84f91806070400180d301aa035c33f8b870102041459c8037021230ac61a8007187213c41b9862b05a60b3c616838f1851002600380030d86164c2d38009030a000c0698123066605f2004c00306e600245c3807b1816041459c80cd019e2fd4080923701fe300a080c3ab0e9d03fe0848c2b020a2ce41b981fd0fb1033e08f8fd0819b001c61c8003038a071c067409589a2450c6ee407b800e30e40dd8c350ba603a40f18007187206ec61a85d309e21d5c026c7bb0b75002661a8007187213c400180e901fe040c0808b391856302c02e800906c630b41ef82d30ae61d5c63e83a8801330d40038c390202302c2e980ff01d22fd43b5875b0e260782003c00306e630d4074814d181603940038c2f009a2ce411e803d0e1e1c4438a874b0e3a1d740048c03012a37748ec81e3170e17340818ccf1856164c1ef8169185a044c03d4095812a031a004c007185e0dcc0a6804d167208f4387879f0012000c61a80d3024605fc7e98206812b001c6178373029a013459c823d0e1e1e7c0048c0b000630d40698189019a300c619812302fe01b62c98f9c809b00240a68c0b0006034c07f8b87009a06240c68c03177e0fbc0258d4a809b001c6178c3501fe2e1c268810718560dcc6ee87250f622d7461e86f105b900260038c2f0006053460580e506e630d407481850012300c026810701fe30ac5c3924d008613446ee8cfb0e421c943ae87b116ba30f43788c2d07f20f7c169886b03ca292c29685d509de30dc2508c30809b00246018185000e30bc001814d181603941b98c3501d22ce411e803d1c1e1c3c38a91d9170e1d2c3ae810303c630ac2e683df199e30b42c9836302d2044c5fa4009830a001c6178c3500122ce470780c6801306140038c2f0006053460580e50d820dcc61a80e901a62cac08380ff18562e1c02184d11bba07f439087230e4a1d743be87b116ba30f43788c2d07be0b4c0f283050a162b0c1bc8d2a800f000c0a68c0b01ca0dcc61a80e900da2ce408380ff009e30ac5c38081000e30dc7e384a31862018c277804d023200245df81a9007e07f404a871b04da1f2c61682d50de230f208cc14d181601b459c804f01fe2e1c0038c37009a128c1b988c2809b000c0698185031206346018bbf1c7615347f2400780da2ce407f8b87020e30ac001814d181603941b98c3501d2034c2ea804d030a06240668c03186607f41f784ed02860df41ca8001000e1ddc614404d80da2ce407f8b870006053460580e5186a37643af87b10232013420184051862)) (q (ReplayFast.packedGroup 6 0x512003c0571806002461b8003008e17342ac8c730e921ee42bd853b000d015e01b8009000601dc27c8e371d0a015a03bc0770012179c0234077806e00240018e3d029e153c02bc149028e015c660403d807a1eda01bcc35006e030c29d8c31001230dc23e84ef008e17340f783310af61b9c21f87b318761e4c0d2846080b314049018e9109922e1c0788516806f0164000816b186a01dc5c38037022a132426681e0822b002461b849716a21c643d887150eba1c4438e80eb0006011c2e6851709e213cc2768c39187a30cc7e9808f06ca300c61580ed019e302a03bc009186e30d408a8b3901ee125c03b8188822b01640008042806f100c02c8009186e000c02385cd0002043408a811717ea300c0de8037170e12dc61a81130352054c3a487b1031201f459c4189800630d400084b7001230dc02385cd01ee125c0a5411388e6127c59c80f7047900de08a8bf5022e300c0de808300be009c2018009186e011c2e680011656044c239849f167230ec61a80eb16a200dc38781890e7e302c6398c39039e141471580e7187a0b347024113822a2fd408b8c03037a04340048c37008e17340d481530e86330c3ad871501da302c6a48b3906d62d42004c19d0342044c0048c2f00b215342018da9237a19ac5964009986a044c0ce8001008e000c0048b39008213b40f241a1808e000400184b7217206740d085810a9a212a0d0c001000612dc85c877b0291067600080470006002459c85cd1862044c61a865109de03dc0208c2f0a9a06742648517041a1eaa0cec041185e03dc00180470b9a000472791bd170e10145a88c330e32133445c4113808e1604061c003000d010600180470b9a05f493a8d871ae900268e38581000d000e02385cd000206140048b8700a206840ce8c0b1806020c0da8041185e30d407d81e30eb61c4c93a8b39035a30dc06181d7000630c45fa806307fa13bc0898208835b011c0048b87034220aa020c009170e0684605819d180606d40c280470b9a30d407d81e30eb61c4c02081ad167219446be41ad986a010461884ef00122e1c0d08c0b008e17340c280fb000201ec61b85e708fa02540d6404180122e1c0288001008205ae0218b38808300245c381a11816067460181b5008e17340c28c3501f6078c3ad8713008235f20a5c4c909b605ac28b4041986a004624c8c3a8013011c0c285cd001230bc0088b390082302c61a814b047303ac5a882390e2a30e43ae8d3c842730a43448c2a829717a42f28fc70ca101060088009185e061402381971806084c59c85cd186a30ec01bc1bd006e03ac24c826d16a21324266870f0e3230cc3a587b1246e164c6728bd109d630f4349851c802300246178185008e000403d8c37008230d41228c0b032e35246018473093e30ec618802309de3ddc5fa855b037a044c0088cc71a1a0b347b2862902961812122c047001230bc000807b22d102560db876b0ab609143ab4043893e01f2004c009008303c461a4009830a011c2e68001001230dc02080c3238e30d4618847309de0252020c1851672383c61a4003a38e16040014009882e2cac2b2800917ea010c1378b390082000a137cc03008e17342488b510e2a1d740768f771815010e1b680098086061402385cd04de156c2ac8c31187200240cb8c0b0ed61d6438e80970992133c4e28c328013300c02181850012025c705871e84df061413787211bba30d2137c185008e1734661875d15ea1dac6018197181509b65a880eb1c19098e16680e680eb01d459c42458f261cfc22e801502a508f626484db186613b46f2423981f600dc5a887110e2a1c743ae80971d5e03b426483ac84273ddc5fa40c981f601da001c1150096000a023c0c9186e011c417406d8a0a09240ea8c3300da172a030c00100c20b4c61e85ed185908366d88b38841303ec3b580950ebe2e1c3d880190a2d05f600084c909a212dc5c340c9841a011e61a8047186e03240c0817d122906a62ac820882fb05f461881a9080630d40238c370192173c104cddf187106a60d48b39186a011c61b80c902fa30c46178e8501ba081e93a87190f6209dc0f241a9819200048e34181892a30ea0bec047186e30d423e80c903de0cc2064cc3b0046011c61b8c35000203240be843f040e127c372818108ce06a42ea85cf181630e40e781fb1eba260a0d4c02912a9060661d8c3710aa06040d480e31872360c2ac8bf4840f30ec0238c37186207bc3728029128907be2ab855b187206b66b88bf4834f24944958645124d05f661b8c35185e3a142528ac91866132c49180dd8baa173c6058acf1871032661d8023008e30dc61a8b2b042610e406483a30a4a30bc25686e5005605f47b8813701ba305c1348209185630a434c829d170e06b40d38c0b1c02373a06ec60905fe0c2a023cc350a760004595854d0a9230bc06e8585008e13240f78b39018630c461d820704460efc314820b15f208e41378e1b0d4508e6000853b186a15242a68c2f01ba011c26481ef1672030c61d8c3104460efc2c282070416199c892422387fa1e543cb87630f563e6c60b8269185603f434c8264841707f4937895a840f19ac11c91cf214507f6322865283df075c59580f7007a49d438887190ec61ec43fd8429085e30c41fd83ff186630ec047833f0c1230f460b8e2b12f903760f784c901b9) (ReplayFast.packedGroup 6 0x13243888d15026614ec07a827300b612ac22740f580062efc01f8c3500b230dc027809100222ce4421826c80230054027817d002103b62028f8b1591004661a801500b230dc027809100062efc01f8c3101da132400881330e7a1ee49098c390aae173c2bd401181da1324618801500b230dc02784050022155c8838c38802330d40088059009e005420280ed099203d461d80ff0d262ed461e40ff986a30c42778059186e013c04880f10a3a1eac3da80290af903d629d8c370b9a144407f40ed986a30c42778059186e013c04880f100062efc01f8001012e03d438f87250f2e1cdc3d881330a2e16642e78567181630e4230826b18761a6431482e91855024623e82511861013e02c8c37186a03c40018bbf007e30cc26680970e3e1cdc0998181002a000c5df803f186a30dc61984cd01da2ce4027853b01e2025c39287b109da024428b85671eca30c4201849f08a6376c22740ed892e09b202ccc3501e2000c5df803f01da2ce402c8c331b5e3aba02cc0ed1672159400a8c3501e2000c5df803f0122053c6188651065609b438787110e32132439f874b1a2a1ec4099814d1816046c02c8c391ba62fd47e88f450242169c2624059800603c4048814f18620cac38c87b109de101404785df00b2092408a411b829e30c42b28511023617620a6cc3500062efc00a8417029a08e461c85cd04923e345a48c0281db054c00acc35185e035461a8c2f1bba1c7c39b8e0f1672000c5df803f01da30dc00a853b02d604c40ab8c310942011c2c441579bba1c7c3c687970e361344040806302ae0ff41df842b0dfa05ee10f8fce82d7000c5df809b821e04441b740159bba1c7c39b80f1007e026c00a813281db377438f873701e214f46e880150135004661a80f100062efc01f8011186e03b461784890a7a377404d871f002a05ea076c011186e1a4461a8003177e00fc0768c33099a13b40c080f481db03b42018011186e1a4461a8003177e00fc128816b1872173c27880f50fc6132459c8ac9009e127c7c5416b81da09440088c37186a05ac60585d504722ce40bec49f197d05ae07682510806000413581391672127c3428e828273023c0018bbf007e2d4413684c915920d2408ac5930272300a076c011186e1a4461a80f100062efc01f8c3108fa13bc07a84c9099a30cc047840501da302c8838c35186213bc61b847d0d2230e42e787e30a3a2ce43d3824d17ea178408a40ed89de000c5df803f08fa03d42668c33099203c42ea88230f5a1d740f180ed0376300c1a48c3882af13bc0b5401180221a4461a80f100062efc01f809102ae30c42508cbf1866133427680970e361c943cf87b10a3605f46588fc71816174c61c417d8b9a128465f8c33186a30bc2718f9d0b2605f461c85b1124105f66f3850508da172a0abc691186a000c5df803f09de055c617816b89a211d407a41578022054e000807a80231a4461a80f100062efc01f8b391c1e30bc0088b5104da1c3c38c84c9099a1d2c3d88c33011e053c61884ef0a3a173408d8c39049248bc6018593169204e4605411b81e213bc28e8d73049a302c5fa8fd1023a046a0a7c49d197d004661a8011167105360018bbf031a174c11c41478102000c5df8001021e07140ab9193059a1d042bb871d1f0a302a09cc003177e062c088870f0e221d2c38e816900062efc0c58001038206fc61c8c2d0a021be434e821282371334619808f0992000c5df8c0303161734286811516721f6414c81cb000600040ad8f5d03ea00748364115866e486a07cc0f91b410346087855f0b7a374a03bcb4b22323742018c55f06d9007e0468393052648f441b83b3003e00c442389d0808f000402380770087013c0214077808e100c2e68c3500062efc59c803901ee01dc23480e309d630ec24c8dc7018501de61a8b3901ee000c5df80390b9a0004239849d00e230ec38787150e32008c39f875d0f6201dc06184eb09e6039c2d98c3c8187008c000851d115e1a4c6158247187901de61b85cd00062efc0288c390bce47b40e58bf480a3000c5df81d9039e07545fa8c0b1806061c3b540478b9a30d40018bbf185e011c02881b300ee2ce493a80f70e2a1d7406184f11872177c0ea8c0b1806061c0f140c3987630d459c92750e321ec42e6848d1aea22bc26484d1185605345c3407781c600046654051808e30bc2e68c3500a2177c61c84f100ee2ce42508cf10b1901de93a804b0e3230cc3d888431ae901460238c2f0b9a30d40008c0b00a22ce40258c33011e13fc7a080e700af0b9413a40518006128465f805717ea01447a2850500fd015e6178c351866132c276808701f617340018bbf0002017c0db8df1170e022458f81850ed6344c3ac875f059a1e843d880e70f8e146c2838679187901462508df2809749d46c38276808f00246174037895a081a004cc3700062efc29e86e5027224da001c0470012000c5fa8f770bd1000e0018009006e046c2a780c28083001c61b4003806e30bc0048c370006001e2478c3a8007000c02b8c03000e01040258b388083302c01b8c2f0012000c02385cd000200f438a875d01da2e1c0448051217212dc0a38145045606c40684007806e30bc004800300022cac0038c39039e30d40be804b167204540208b8709e642e425b8c3d0ef60af44c2881d04860862025c04b0056)))) (q (q (q (ReplayFast.packedGroup 6 0x15c64f4017801a30bc00c8b3924ea1c643d8870f0f261c4c07b805d002e2e1c00083bf009e2fd47e8801503960074601808300ea07040df8c39185a0f64135407589de0034617808f0002350c16680e70a0630f4042867b05aa30a41328c2b00a71324766404f89de002401b800d185e006459c92750e1e1cfc38980f700ba00046e98c390bbe09241358c03059a020c0de8d42806f000c5df810d021e034a00cc017170e00346178009011e0004024807d08e612846188c3b00c60ff42778019044605ac22f86290a06031401b8c2d0e7e013c61580fd0d320b4c3bf829914c61c346018185037e031a027c08f000204044418bf51ba630e201bc3fd00062efc02287890f4e3e6c2158c170c8609a413280fd185500660048001002e2e1c024807d094230c4277800d185e0ff40318c3b08e6023c0018bbf099202bc59181851806020c0888019017607040de8c3901322fd200bc003177e005c066402588f230ea00bc009002a2fd40b68c39038a000c5df810f00be02040068c2f008a000461a80f1002e13c461884ff197e15dc23984a1059a341403a401788ea13bc6e9855f0e921e746fb400d8012000c5df800d170e053c6188c35002203c40c6818b1816300c6588b390ca2334c387801517ea09340b68c38802b04747e8400d880a000c5df800109b601540578185001a2ce401c801508e630d407b80710e22345400b84550a76026c09940178002136c76d909d004a005c02a800109b602bc28089070989005e26d90d4802b015400084db015e3b6c202844f0fee24ba006c00100f600260018037170e0054024800d001230bc26d849f01d9002600184170aaa0022006c037170e00540248017187230dc0018bbf000230c42ab800d015e132426d8c35185e2d5c93d91de801b005c61c8c371862155c1798003177e00346018111006e2e1c0c28077185e136c61a85cf0c1a164c61d8bd10c5218fc49f4015802e30e425780151869005e0488037170e136c26e801700062efc60b8c37185e14f42aa8c3b0c461b94304802915d5005e0488037170e005c0558003177e13740068c0300022cac395804f030e302c0e78f92809f30ac01b8b87012230d461d8699002e02ac0018bbf186e136c617853d0aaa4a244c7401780062efc61b8037170e024426d8c2f0a7a011461a84890aaa13240068c030222000402980ad030a374402787330e761cf439c8c0b0ee21d2c3be87910e2a09ac217842924ea0b343018017167202dc13482f1185630a461d80fd050a1a641f18306816f000c01b8b870122136c2aa8c2f00022efc0068c030222132461a8053015a061461b8dd1008a122429e873d0f2210bc60b86091875014e0018bbf186e14f402284890092014c59c8c1724ea1c443b18d15085e04d411088d88123024401091068123484c6178d330a02000c5df800d1806044401b8b87186e000459580af030a3744399874b098648142c98169037a06fc5fa8deb1859013e0018bbf186e00346018111036a18dc61a400d801a30e4027818501e9013e61a8c37006e2e1c0068c390a02168c7488c2f00062efc0278bf5021e3744399879323d62164618404f801a30e40ea85a30a02023c000811d03060f3c87b400d986a00dc5c38c37095e000c5df85cf016e02e40cc8c0b037602fc07d81e30eb61d5c3af87430f6a1ec48f68bf503a2003461784db012235cc02784c0801b03ec2e781bb03c61d7c3d8875b0f6a1cdc3ab808f095e000c5df8001091237446b9800b001a013c13180bc817302dc01b8b87095e30d400a8c3700062efc72184db185e155429e88c4816f00dc5c384af186a00540248c370b9e13c40478003177e00040c28e430992136c61780450a7a122405b85170f561e5c3a1878d169647b42148c3117ea0fec27f8e4110e21f0205bcc35186e00dc5c38185095e005472184db185e12240018bbf008a132438685cf09e2057405c80b701f603f46058c2b01860ab43958bf51852305c2ac8203045e14ac2ce4015967203dc00a40bf8ba2000c5df83fb080a102c6178c310a7a11dc2ab80be806f000c5df803700b2302a01bc003177e00dc066cc030316004201bc4af019a00dc61c85a301a230c42808c35002206148f18cb701fe2fd2068c4af019a00dc61c8b3901a2216460140d18816000c5df818b04a204e2066c0d102fa30bc27f8c3700062efc61a801109a206140c58c0301862fd406680f109e215640a340d1986230dc0018bbf186a00440c2818b1806030c5fa80ff107630e42e780d081ff000c5df85cd01a230e407ac5a31fa600bc65e40d189de071406840c3a3c61784659405b80062efc02cc18d002100de59c80eb002b30dc6198003177e2ce401c8c35092e173c27880710fc61c3c38a87930f16013c00a8c2f169600dc618404f8f26173c61984ff0a0630c461e85570d2634b431786db0af9005661b8c350b9e2ce424b84f100062efc01c80710e321ec428b84c90e1e1cfc8f68bf50e2a1e2c047805d000233942c98e7f002a039c1668c7d18060474027844d1fae32fc45d8c3100d2155c2be404f967230dc61a849700062efc01c80710e1e1cfc8f68bf5002a1c643d885cf09e212ac0618c3a802b000c5df81cb03a2042c605401180062efc04d8015186a000c5df803f00b230dc02784050122004459c826d16a2) (ReplayFast.packedGroup 6 0x3cc029cd050f6d004e0098c2f002e30b4170800d186e30e40208c3100c630d40dc80091866021c00080fb0baa48fc68987b1009b06140a58e4e8083127c6f04013801a30dc0048c3300062efc29e801300be002c5fa8041008e132c61a4047801230cc1ff8003177e011421487890f1e1e7c39c84b30266164c0c28187203e300a020c00d0081004e0068c37000e003461b8017185a004c01ec0fb1869004e0048c33010e06e4170803d16720ffc0018bbf0a7a01146a187291cae1cdc3c68d470eae10a426484cf170e012472191b1030a0a6407c8dd11856004c7668287185100f602e849101e6341401e40258222300a00bc00d186e30e40048c3300062efc0008c3500b603ec2ea8b87011217b461e8017167200e402584970f6e1f8c617870f0e321a5c02a87710f6230ac0a580b11d9a057c14c8c29182e080c1434017801a30dc61a80011872016c5c380890bda30f401080fb0baa005c61880091866100461d86931d321e5c3d58822802f000404485ed187a076c0048c330a0a005c07386b5059a0b9c6148c2b0d161a5c3d782050f8630bc33e8403093e37d2010cc3708e6122423e8c2f1bc230c200bc009000232ec0ed86b51e25003600b8c39001a30c40108025185d008661c8001002e0034618807b0ffe2ce200bc003177e30e40238b39007203cc038870f0e7e005c3eb8bf4802f30e4010805b170e01540448c35002e0cc40068c31001230cc27a840100062efc0238b39007203cc038870f0f26117c36987190f621c4c0318565010e2cac0ec804d036a0394601811d080e00cc0ff85290df901360448009186613d4200879308be018c04380010f960b3403080e71856142461e80850cf630a40298518808f000403d8021801230cc0068c3109ea100400b8c2f00421ea4023845f00c6021c61a80fb0ff20dc43488625059a19ec61e85090d1d011e00b80091866003461884010f2a00860018bbf008a00246198c350ec6132c197842a802f008400b8003177e0084617804508e60024619800d1862100427a85cd0b0e30d407d84cb0a2e1eac3cb878d18760efc21586250c0607f48a281a6804311cc0048c33001a30c420084f500c6000c5df8001094630d459c8c3b01f600e40388023041a1c3c3c9873f08be18a42f68c2d03722e24614898503aa07646018bf50222054200bc00d185e00246198c35099603ec2398c311876129c00b8c0303aa006413287ab0f521e5c3d083bf1f3a18a42c9911e8033008c00086990d2630ac3208c3c802f008c0048c33186a132c07d8003177e011420084f500c6021c0008111030e00445c380190e160cfc00b8c2b187a305c17485ed180230b43c48d210dfa30a40ff82ad052100660c381b50222132c022840100c6021c3d587a90f2e1cdc3c687030e9a479c1df813108560ca42f88d6b02d1005e0048c330e1609a4615400d801230cc0438003177e3f1c617804507fe30d407d84ed0996003423984a1167230ec02592751ed6173438787190c121d2c3cf87b1182e01b43858c0318560aac08881b51a6e35e4309827f185100360018fc70a0a11a420681590aa6011a004c003177e005c605800900b22e1a004c021186a005c605804d1872174c278800d186203ec2648009003232fc28b84a101922ce2026c00d1862005c605800900062efc65f885908e612846018b3916be164c563400d802e302c0108c350992000c5df800d185e01d46018083022206d40c3807700fe015c026808f00020b3407381db185a0b641698c2b055a0d54148407f80062efc00b8c0b00ea300c0c381b50222020c02b804d004230d4264800d185e023c0008f7103560e9c03b82cd01ce076c61682e105b21cb461e407788ea13bc1fe806301f601143e58d431b22347c39987890f2e04c4215817b077d01d601084dd1656067c0268001011e015c0ea80e70b463f4c5bd801d015a0f540bb4057804230d40068c2f08ea13bc00b8c0b01f613240018bbf1872015c0dd85d303c6145c0c387ab18061e5c0188b56809b008461a800d185e11d42778017181603ec2648003177e140425d8c3900ae06ec2e981e30a2e06140c387a71806093480f8bf48043005c605800d185e000c5df8001186a03ec01080e309d6140461c80570376174c0f18185030e390c0578c031672007493a817f0e1e164c0264021804230d400b8c0b0012000c5df801900ea30c45648cbf138a164c2508c0316be2ce203ac021002e000c03a8b391c8646c418085a3223501d661a800d185e00842d780171816000c5df84af24ea1c3c3c9874b16ae01d42e68249180604440da8187191e05a203acc35001a30bc93a87150eba13bc0318021002e302c07d808f00062efc000805101ce0b3403a8c030b46130a03ac083036a061c1a64021802e302c61a80fb000230e40dd85d300ae078c0c280af0042130202bc00d185e00243ad871324ea2ce402b825d1861015e3ab8019001a30bc3ad871324ea2ce43cb8c39002e302c004800316ae00c4126804f80fe2fd200cc00d185e11cc23a8cbf1861005e0068c2f011e000461a8019167203dc01b8017186213fc7a08c3b009e2fd402b80e7036635da02bc001011e30d400c8017186213fc7a0804f17ea00346178b3924ea1c4c0708c35167203dc02e8001020e30b40e18275019e1b5c5c48c28809f)) (q (ReplayFast.packedGroup 6 0x30cc0018bbf030a003459c8039002200dc00a8c030026177c61c8c350ca207042ca80f723e1004e0038c0b000205040fd4011986e000c595801104aa1b9414a4011895600360c280071816002c0e58009000600045958f4502b6095474b8c03004e0074017807d00f2486c37388990b560034252801102462e1a006c0071816002461985df187230ec2ca80291295002e6188007181600045fa800b0abe156c61c8c37039e177c3c081fb030a00340448336801b00445c3400b8026002c0018bbf17ea043c0048c331862100427a8063000e302c043801723ce00843a087a10e3a2d6c25a8593001a30e42ca8c03006206140cc8b87007e025c077809d0e0230ac14c81ff04f6438c6144031800e302c0e4847302fe0074664400d986200246198bf50016005c01087410f422d6c2c987470ed21c743a691e7000e302c00081cf001a2614614803300621bc461683bd180605fc5bd801d005e0e842a34033830a00f40198c02807b06140038c0b00062efc045819911062e1c615803f01de025a019c0071816073c00089851852000c5df810f02ce1bc4616400d98620024619840109ea2fd400b800d08c500c60038c0b039e00040fc85df186a11f461b4021801230cc6188bf5002e100427a846300062efc08780011ba62bd493b8c39180630b404585ed0019005e0018bbf0f32330c0aa401397ea30c40048c3300062efc59c8039002e194400991e6802f2ce40058bf51862157c2ad8c39186e1ffc0038c0b0bbe073c0018bbf007200246198c31080213d461a80f700e21c3c38c87930f3e1ec49168b5b096a146433a8593223e30f2005cbf5001630d2009c7990f3a330c38c806b2325002e2648003177e043c0048c331862100403180071816021c00084cd09962e1c617805516523b6c5918185180606f400580f701fa2ce46158cb1055a0adc61b8c29182e156c66382030e0d002e0de8003177e043c618800718160024619800b0e821d0c3a6831102d20b342ca8c39039e19fc2848c3d05aa0b6c61582ad1851002e0de8003177e30c40038c0b2326156c61b8cb11672194401c8d9500e1001e0008007037630d402d80fb0ba62e1c0108c2f002e1324727818503c61d6c009805b170e00846178001002e132402a80b10016100c22891c922b5005e02d8b87001600c402e80168063001c61a85d301f6002461984f70376021c0018bbf007a02f46a187291a261c243ab87431a8e06140c381e71806004c02d8b87004230bc0008055015a30d400480070b5e000c5df840300662fd48f68031186e30f4728869701c630ac1f08e1f1f2e0ae41ab40338002016c5c38021185e015405682990112047480f8e41006615841be839303fe359c614403d80b62e1c0108c2f0016001c61a85d301f6002461984f7037600f45fa804100260e2c61e82d505b630ac61480471f2e1a440c2851b2292078a009c00b00b62e1c61880131e761942009c009186610043898797186a03ec0018bbf0fa2004c8768b388083016c5c38021185e01540448007186a174c07d81bb0b5e00246198003177e00043ad87ab03c6079c65a8185030e0bec0568c0318560ab415b811d203e03047a585a4807b016c5c38021185e001c61a85d301f606ec01e8c2b00821a440238c3d00621d0c3ad81e303ce06147cb82d907c100c60018bbf021e0084617800b0062001a023c2cd00b62e1c0108c2f00aa000459582e105b630b46148ecd055a137c1f483228083000c5df810f000e30d42e980fb001230cc27b81bb0a3636cc3d5403d80062efc0878021185e002c0038c350ba603ec0048c3309ee06ec04380b3187a0d8428d87ab0e8600c66e9838b1861008602d8b87000e30d42e98009186613dc0dd84cb00962ce406a841701f6145c3d6875d03c6061458f400b800e30d42e980fb001230cc27b8003177e11cc0188c31001630bc02283ff0996012c28b8b390f5612843c691dd186d002e0188c3108e6016c5c38007186a174c0dd8003177e000424f8b390016044c010403188e6016c5c38007186a174c07d81bb001230cc0008401007a30bc0188c370aae1f443cc87970eba1eac0268dd8807b00246198401000e30d42e980fb09ee132c025851716721eac00987970fa100c6239805b170e001c61a85d301f606ec00084a3041a1d6c3d5804d03c500860c28e4e802f3cec59c4013800e16bc00185570062157c0278c36801b18a461d400b80721edc6978fb8800f0024619800709da30d2003c00d186e002c2398c39000e30bc6f08020800f003461b80070017004c61e8017185a06e40068c3718720024619808700062efc000800b167200e407987b700a61c5416c875d130a01442ea8c348017000c5df8c39002630f40008017185a00f4005804905b226140ea8c03030e04440ec8bf50372003461b8c350baa18dc04a8c2f008230c2005c00d186e30e40048c3300062efc02f800b00c62fd46188c35008230bc29e84cb008d012661c8013187a142400b8c2d0372003461b80091866021c0018bbf00021cbc3be805b170e02240248057030a061c0568c030532075407382e91a1230aa02bc1b9001230cc04387cb0eae376461a40138026016c5c3405380ba014a010c1c71861004e0068c390026008461a4013802e30b417081b9001230cc0438003177e004c59c805d0072) (ReplayFast.packedGroup 6 0x19c414c8033006f00a4105895e806700cc01b8be918f631fc5ce8045028500de01b800517522fcc4008bee806f011401c803717f62ff40a18b78806f043c01b4039990a2e8c0a18c88806f157c6e98c870b6d00ce6388c7917c62fe44bd8c6e803f00a4934400b8b8216a46a0858d0b4a07ac0158bcd076e001c2b28ca720221adc5d5800b0e5a0d7400f400b8a6a002c1ae881b0581002e20b85350ce210f41af824b1e96086c01988f1001600dc4ec89d718d6275201bc6df134e46ec50f40339a9a0e24480403185621adc0f981090b8240443ee8fd502c9009e86b8e7a8033171c28183188027004c945839b0b0a258c2c2839b0056009c185895b0b0225144aa85ef0032183c01840198b0a0e6c015802712b600640098dbd04e212bc012827d1cb900c6008802f1f8a39ea017c94b00423242013c09f00250066009886d0b0a0e6c009802b1026009c008830b1a9a0644480401387361614009892b0b0225544b2856500323c22009c013073616144098439005e089c4ad402f8b0a160400984390056004400c839b12aa25142b28603005e252c29386b90616165c2578e53068e04a41a7402f92c63dc40b7801112020c9c2f7852f0c060c2c84a4019873616144b2858112aa004c2d789450b62252c01580111f7e24044b18319095e3e8c0ae8d5d04fa3c7c770895f076e158c4ad85130df5004e1cd85850026256c00c802f0b5e0c64257909712c500be00c839b0b0a004c2c08565005e25542eb82df047e04a4015801106160d1a017c39b0b0a16044aa89650aca00bc784892a805f0e6c2c286cb0aca16044688955201617d44854019873616144a5839b0b0a23442c08955128a149c2d8884d1202159480c890b0b2e175c25782df1ad210e40ae87850b91004e1cd85850b0225544b289450aca00644a585270b623c2449580130b2d006621f8e7b0a5e0e6c2c2858112aa25942b2802f212200ac00c81450b5e045c78485ab125612bc810895f1e3e258a017c43f1cf614bc1cd85850b0225942b290bf12be258c0179259095e3c7a017c9631cf604a429788d112aa259419985f30cea197c13c8761188a242a013c66505ad009600a86ae803314bc2d38e7b212240da008c011005242ec47440018032000487040239666157c59740218326258a00cc0190002179200ccf5b0cca1ab418f86a50b5e1714378802104ce096c16e400181be199400086ad0bbe006477e8f0d04ce008c04780890116319c6318c61180e0ce42ca888e8003006433285e10f4a1ab404680890046099c12d826918c62cfc6328b9b188e000424b800280333d6c00c4021911a3bf403488bf112622a445840198032115c1f88c1b02121994847802103d200942f087a50de2009c0ad831c804b199400c845707e2423c80d8109061a00840cd86c9161a43ec18a8383183617ac2ef823509ca01a434386730c0a22fc176865e80430ac40f94019a11e46d422b81090cca187487d901b0d7e006437881cd062a07cc67183830336169c06f868716fa008c034834a8033115c332861d062a338c36082e902121bdc3438979039e028c2bb8efd188e0e7c03482ec802f24ac91488d0802b005c33380152022168c00c86ef0976023c14f835880331bac35e839c802b005c00a85a3202100563338015002e1a9c10b82152022104433386a50de20e6437586c4802f199c27280150cce005c5868bed0cce005c37781032421005e33384e50d76459400a86671b1e2fb200ac667074a404400a8179062a005c16582c3014a26143544017802a199c1d286ef1e0a1dec80880170566139200bc3150d7a0e943ba8667058e349c052880a802b40441d286670b4612ec00b86ef074a1af418a8b8b1e8e0e7435a80a50029005e80884bb011e0e9419d8b8b06123f5200ac3a50cce0b1c1658af9051a22ea009c4af19b900467ad88f4801b0ecc05581af0141002e509824e80131814003c5c1194e0bd437b40039b922d42000c0071816004c2648001185e002c0088c35001230cc2668b871652100c02a800d167211cc0018bbf007203dc03887111a2a06145918c03022204cc29d85dd08a9004e0068b39002211cc0018bbf007230d407b80710e321ec40048c3309da30ec0098c37000e302c28b85190b9e30e40e78018800300442398003177e003459c803901b6000c5df8013186e14f40068b39001230cc1ff8011007211cc61d803b182e001c60580010ec6345421484c9099e2e1c82b8185033200946e84013802211cc0018bbf001a2ce401c800b000e302c0048c33010e000424e8c35187630bc07b92750096132c01183ff1ed61c3c38c86090f3e1ec460b8f9d0e160cfc2c98c2b187a0aac6d68507018a30e461685b50231004661a80091866004461783ff001a2ce407b848d09960cbc7b540118016100c2348505187230d40068b39001230cc59580111e8a095460185ad0b2a30ec24c8912802330d4005850518722fd40018bbf00221c3c39f83208023003459c80f700062efc01c806e801b002c0008043001a30dc61a800b001230cc0018bbf185e01141ff8489099614f42148f390f1e164c3c58c3b005215fc2e680dc801b30d40058007181600242508cb11e7630bc10884e301aa2432005c00d000e302c005800300023f440138121023e0cdc093400d800e302c00581cb0012))) (q (q (ReplayFast.packedGroup 6 0x24ac0108d0f0ce6251418986f28017258c002895b0bde1a44001894b005600440058129001a00cc6a6821b01b223445b481610026357401489451e56149c20b859d0cb6097a006c00b005619bc1d2800d1c662da2006c00512b600ac00889630cde0e9415d895f003a002c09485ef0d22204c175835101b200a41db823108ca05c2005c00512b600ac4b1866f004a0e9415d895f04a64992002c02b000a002c0068025000a19b480e400d920604a400f8b68801700144b1800300423c7c01e400592c6000c47082fd000a00cc13e8a5d001a008487a866110de257a002c8e105fa1a44015801107ba0014495800d10fa0d1c15183b704f23e1c1548341031a002a006c66b12c6086c7ba843b12be003c33a864b2215001647089630d22000c4a58813099212c478f8f8712be0774006821b217e105c2698d8b05be247c3bc84410009003601580110d220f7443e83b705fa0d0464687d504f2002e46883250015000e00a802f001a256c001852f005a4392017c015000600ac0174015926e000c4aa83dd0056004412c858b007e00548828030802b00ac0088015206a00d200ac02b002200546af4035800600b473f4015806a0df4006895b0b2600ac008880d126e2da4095812d025e005448188e10f7a00ec1dd896304fa35746a68169043608743a7843b128a1c0c007841919b100ee01d88e0802b00344ad892b12c6005448188e0802b00d401580110006353449b83270b2620348ca8ed9043a0eec0b4894504b21d3c66c841b0e0500360068003005600443018036801b000c0158011001a00540198327206208fa00ac003005a00543018e871d0a00a420b8f2b12c500fe46881f702922eda006c6030056004401f910500660c6c012821b061604a4006403f80560044001893707ba23440ef8b6920ce063c012829b11c100f68e4895e807700ac00883271db2258a01cc90b03be0f8a009c013040100de4aa892b12b600e401b893680730cf4017c955128a00b4017852f1cfe3a14187864f0252045c0a28175004900de89a89448047405c011403580363d6c40840298ada003a012c0111abe00ca00dc389005600dc01a85650052006c17f802504360cd4475401b805600dc01a85650052006c00780390971006e01d8035056a00dc2b28029007a006c36d86d111422274370403d8056086c19a82a70db500ee01a802b0aca00a401cc02504360cd40084037806e00ac01c88f0806f00d42b28029006e00ac44b84170aaa04a48098010807300d40148124806f00d401b8639007221b401b86d5005204dc015813c807300dc31c86d5005200ac475803920fe04da01ccef5043649f400d4037806a15940148f2b0db6105c36886cf062e15540949013005604ec501403580521b543f782590aca1b6c35986d10d9e00ac49682890a7e3fd45c882830ad500ce7ad803192021cd447c402d8026163a013c271088a008c270400f9eb6003c48f4025971a01a2011c0250709007e3f2822c803b08940f840198cce0faa007c0290591002e1d38396801304b47f9904f0436105c9244007844241ca002c9371f1a252a001c5c117561adc0018f2f194e1d9c6a086f70d1a19cc2b28f5b0056001c005822900320024365852f0b023e8c18c8e7b004e42bc04981d3095e136c26c8ec701ce0e341da80050f9a086c2b6802b0dbe0c6c4788d0f142d00266a085650712006400580071eb600ac0018ca70d1a170437b8d410ece3cbc35b8bab0012483c0ae81d301ce001487081dd0cfe2da40078381046e0ed4685802d003a0194120803100ce268c41e89bc801f0e0400c85c10012000c653868d17561bdc90781d30ece438433f866f09d2105c0058f5b00562da40738105000a03a42648229000e35042b286250b9a08dc7208fe702c6007450882c70c6618d46f68b8508e6083c007801f17ce2e945e48bc109e2071411d401f89de008c0d18f3c801f2f940078ba680133d6c6a0801f0066163400c853700062eac05490e11fa20022019c01f0032132400580071eb600ac0018ca70d1a17046a087671756173401983d701ce438433f810516d216345ec8b3117aa11cc0d19278806714840058f5b00561adc00c85c1000635042b28f2f076a01940188b69006a00cc7fe89bc806b15044fd403380660d141108ffd15d500ce7fe8a3a806325cc4bb899b12de26644cb826112cd007e0018d410aca3d6c015800b0b821adc00c82b10ece329c34690e10cfe163437b835b0d7e18f424e8073003e3cbc1db887c803f0b144d1401982ca002e1a98002800f170480880068013095c7d940078056170400190e106a638dc7d18148800b04248704003a1c22eac2e08003006207b40cb85a9000e04fc00440039eb635045e68ca70b820ac40ee8bab0b9a164c0188185120e00240f681eb09d6140c00c85070b5216947a2858d0336066429086bb0a6a11cc377800b07da25d414c8ca3055e000c01b80330ede274401a8039003e00145ce8b9f12f62de200fcb4d166e25ec5a7400581d63a9c66940038b9a000c4028ac50065000e00285650ede00ec1ad801f17962f0c0018b34803f150400f403b800a2f545e980d71661002e2e085a50d761bbc29a81eb120e2f341db8bab0016240c032803b10ea01a201dc6b7014d002e6a0858d08e617042d48f4503d617342c9800b09c6) (ReplayFast.packedGroup 4 0x19a4001894b09624152004c9630002256c003800512ca000c4a5802b00222344004892b20f224dc36590b3128a0a040194009800a25940048003129600ac00383dd0032159400580251dbe0e943f6893680172344015801116d21b2c859803302c23b840b99028801300ac00880010006252c468800507ba255401b81df007213241f382d300160024094801307ea40644a2400980120d1a005c3dd0056004400088d10072077c1f382d3006e13244aa8005126e2da47f980098eca0652000c007000a2594015801107ba00044aa80091256240c46881f7046624dc0a48b590b222b4c5db40098006252c0028965000225544b184b119222512003c00512ca258c001802b07ba2384004892b0042001c00588d1002e135c26a8417001a0004011895503be07dc5c08195016a46b45b4400d91c200ac4ad830b20bd002e0b78007800600240108963000a25940158011006609f40038d4d1f92256c10d90fd12bd00264b188e1000a259401580110cce002c4ad86c900122c340198d4d04360b42004c02b002200144b2800b12b6199c4688009126e009c69881290049002e4b1800512ca17bc003816f088d001e470802b00223c0c019400592c600ac008800512b6003400588e106160bf40038a5d11a205bc018400d800a256c4b180031296)) (q (ReplayFast.packedGroup 1 0x1e2000c02b00220004001800b000e00dc00480050c4e2592005c007001200144b28003001624ac05580cb10421ba2005c9630002256c0028965000e) (ReplayFast.packedGroup 0 0xf5b00360004485802b1026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28624 : (runProg 6 (evenMask 217) (s28624,get4 s28624 0) p28624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4030 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z5384 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z7301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2556 u117 117)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4491,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5668 u117 117),Z1038,Z1038⟩,⟨Z1825,(R Z7828 u116 116),Z1825,Z1825⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z362 71),(R (R Z4824 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R Z5802 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2018 71),Z3319⟩,⟨⟨Z649,Z4995,Z649,Z649⟩,⟨Z1464,Z6940,Z1464,Z1464⟩,Z2279,Z3609⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5509,Z882,Z882⟩,⟨Z1726,(R Z7520 u116 116),Z1726,Z1726⟩,Z2611⟩,⟨⟨Z287,(R Z4603 u107 107),Z287,Z287⟩,⟨Z1088,Z5687,Z1088,Z1088⟩,Z1853,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R Z5858 u117 117),Z1228,Z1228⟩,Z2083,Z3376⟩,⟨⟨Z689,Z5203,Z689,Z689⟩,⟨(R u126 Z1530 126),(R Z7032 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2334,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R Z5556 u107 107),Z915,Z915⟩,⟨Z1753,Z7637,Z1753,Z1753⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z308 7),(R (R Z4734 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,(R Z5720 u107 107),Z1123,Z1123⟩,(R Z1920 u117 117),(R u121 Z2962 121)⟩,⟨⟨Z485,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z485,Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6856,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3424⟩,⟨⟨(R u7 Z720 7),(R Z5279 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1579 u27 27) u63 63),Z7100,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R u127 Z2430 127),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5621 u107 107) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R (R Z7757 u28 28) u116 116),Z1790,Z1790⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z330 71),(R (R Z4782 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5768,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z1971 u104 104) u110 110),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,⟨⟨Z609,(R (R (R Z4898 u12 12) u76 76) u117 117),Z609,Z609⟩,⟨(R u91 Z1378 91),Z6889,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2210 u171 171),Z3488⟩,⟨⟨(R Z779 u12 12),Z5355,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7147 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4038 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5392,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z7393 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2576⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z5673 u107 107),Z1049,Z1049⟩,⟨Z1829,(R (R Z7846 u104 104) u116 116),Z1829,Z1829⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z368 71),(R (R Z4833 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R Z5808 u107 107),Z1212,Z1212⟩,(R u71 Z2023 71),Z3326⟩,⟨⟨Z654,Z4999,Z654,Z654⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6976,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R Z2290 u76 76) u107 107),Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R Z5523 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,(R Z7568 u28 28),Z1734,Z1734⟩,Z2619⟩,⟨⟨Z292,(R Z4616 u107 107),Z292,Z292⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5693,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R Z1868 u116 116),(R (R Z2928 u104 104) u128 128)⟩,⟨⟨Z440,(R (R Z4856 u12 12) u76 76),Z440,Z440⟩,⟨(R u57 Z1244 57),Z6030,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2099 57),Z3384⟩,⟨⟨(R Z700 u110 110),Z5235,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1539 126),(R Z7051 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2345 u110 110) u125 125),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4292,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5584,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1757,(R Z7683 u116 116),Z1757,Z1757⟩,Z2671⟩,⟨⟨(R u7 Z315 7),(R (R Z4744 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,Z5741,Z1127,Z1127⟩,Z1924,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z489 u76 76),(R (R Z4880 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1320,(R Z6864 u104 104),Z1320,Z1320⟩,Z2166,Z3430⟩,⟨⟨(R u71 Z733 71),Z5293,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z7111,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,(R u127 Z2443 127),Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),Z5655,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1813 u107 107),(R (R Z7768 u28 28) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z2813 126)⟩,⟨⟨Z334,(R (R (R Z4790 u12 12) u76 76) u107 107),Z334,Z334⟩,⟨(R u71 Z1165 71),Z5774,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z1976 u104 104) u110 110),(R u126 Z3204 126)⟩,⟨⟨Z621,Z4940,Z621,Z621⟩,⟨(R (R u91 Z1390 91) u123 123),Z6893,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2244,Z3501⟩,⟨⟨Z788,Z5360,Z788,Z788⟩,⟨Z1634,(R Z7156 u116 116),Z1634,Z1634⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4043 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z5401,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R Z7451 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R Z1072 u117 117),(R Z5677 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z1833,Z2878⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z5814 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2044,Z3352⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5024 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1485,(R Z6990 u116 116),Z1485,Z1485⟩,(R Z2294 u76 76),Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z5527,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1740,(R Z7590 u28 28),Z1740,Z1740⟩,Z2632⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨Z1107,(R Z5698 u117 117),Z1107,Z1107⟩,Z1879,(R u57 Z2940 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4862 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R Z6738 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2117 121),Z3390⟩,⟨⟨(R Z704 u110 110),Z5250,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1545 126),(R Z7066 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2402,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z5590,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1761,(R (R Z7739 u28 28) u116 116),Z1761,Z1761⟩,Z2678⟩,⟨⟨(R u71 Z319 71),(R (R Z4749 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1937,(R u57 Z3021 57)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1338,(R Z6874 u104 104),Z1338,Z1338⟩,(R Z2185 u110 110),Z3446⟩,⟨⟨(R u71 Z742 71),Z5335,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1591 91),(R Z7128 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2461,Z3824⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4448,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5659 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1817 u107 107),(R Z7806 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5784 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1986 7),(R u127 Z3257 127)⟩,⟨⟨Z631,Z4967,Z631,Z631⟩,⟨(R u91 Z1421 91),Z6897,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2250,Z3517⟩,⟨⟨Z804,Z5368,Z804,Z804⟩,⟨Z1649,(R Z7168 u116 116),Z1649,Z1649⟩,(R u57 Z2516 57),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5408 u117 117),Z859,Z859⟩,⟨Z1714,Z7506,Z1714,Z1714⟩,Z2605⟩,⟨⟨Z270,(R Z4576 u117 117),Z270,Z270⟩,⟨Z1076,Z5682,Z1076,Z1076⟩,Z1837,Z2897⟩,⟨⟨(R u65 Z421 65),(R (R Z4844 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5850,Z1224,Z1224⟩,Z2053,Z3359⟩,⟨⟨Z680,(R Z5052 u117 117),Z680,Z680⟩,⟨(R Z1496 u125 125),(R Z6997 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z5544,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1749,(R Z7594 u28 28),Z1749,Z1749⟩,Z2658⟩,⟨⟨(R u7 Z303 7),(R Z4696 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1116,(R Z5703 u117 117),Z1116,Z1116⟩,Z1898,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z473,(R (R (R Z4868 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R u121 Z1279 121),(R Z6808 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2131 u107 107),Z3417⟩,⟨⟨(R u7 Z713 7),Z5255,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,Z7083,Z1555,Z1555⟩,Z2423,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4392,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z961 91),Z5595,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,(R (R Z7749 u28 28) u104 104),Z1765,Z1765⟩,(R Z2691 u20 20)⟩,⟨⟨(R u71 Z324 71),(R (R Z4774 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1956,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u91 Z531 91),(R (R Z4891 u12 12) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1369 91),Z6885,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2196,Z3470⟩,⟨⟨(R u71 Z749 71),Z5350,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z7134 u28 28),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4476,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,Z5664,Z1023,Z1023⟩,⟨Z1821,(R Z7815 u116 116),Z1821,Z1821⟩,Z2829⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R Z5796 u107 107),Z1184,Z1184⟩,(R u7 Z1993 7),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z641,Z4991,Z641,Z641⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6915 u116 116),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2259,Z3545⟩,⟨⟨Z808,Z5377,Z808,Z808⟩,⟨(R Z1657 u128 128),(R Z7270 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2541 121),(R (R Z4024 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4032 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5385 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z7322 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,Z5669,Z1041,Z1041⟩,⟨Z1826,(R Z7838 u116 116),Z1826,Z1826⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4826 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R (R Z5803 u107 107) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u71 Z2019 71),Z3321⟩,⟨⟨Z651,Z4996,Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6955,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2280,Z3610⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R Z5512 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,(R Z7527 u28 28),Z1729,Z1729⟩,(R Z2612 u116 116)⟩,⟨⟨Z288,(R Z4604 u107 107),Z288,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5688,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z1859,Z2908⟩,⟨⟨(R u65 Z430 65),(R (R Z4852 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z5860,Z1232,Z1232⟩,(R u57 Z2086 57),Z3378⟩,⟨⟨Z690,Z5206,Z690,Z690⟩,⟨(R u126 Z1533 126),(R Z7034 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2336,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4276,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5557 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1754,Z7639,Z1754,Z1754⟩,Z2667⟩,⟨⟨(R u7 Z309 7),(R (R Z4739 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,(R Z5722 u107 107),Z1124,Z1124⟩,(R Z1921 u117 117),(R u121 Z2963 121)⟩,⟨⟨Z486,(R (R (R Z4873 u12 12) u76 76) u107 107),Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6858 u104 104),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3425⟩,⟨⟨(R u7 Z722 7),(R Z5280 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1580 91),(R Z7105 u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u127 Z2435 127),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5622 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1791,Z1791⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z331 71),(R (R Z4787 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5769,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z1972 u104 104) u110 110),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨Z615,(R (R (R Z4899 u12 12) u76 76) u117 117),Z615,Z615⟩,⟨(R u91 Z1379 91),Z6890,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2212 u171 171),Z3489⟩,⟨⟨(R Z780 u12 12),Z5356,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7150 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2503 u110 110) u128 128),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4040 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z5394,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z7413 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5674 u107 107),Z1051,Z1051⟩,⟨Z1830,(R Z7851 u116 116),Z1830,Z1830⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z386 u104 104),(R (R Z4836 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1213 84),(R Z5809 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2038,Z3327⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨Z1475,Z6978,Z1475,Z1475⟩,(R (R Z2291 u76 76) u107 107),Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4204,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,Z5524,Z895,Z895⟩,⟨Z1735,(R Z7578 u28 28),Z1735,Z1735⟩,Z2620⟩,⟨⟨Z293,Z4631,Z293,Z293⟩,⟨Z1103,(R Z5694 u117 117),Z1103,Z1103⟩,(R (R Z1869 u104 104) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨Z450,(R (R Z4857 u12 12) u76 76),Z450,Z450⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6410 u28 28),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u57 Z2100 57),Z3385⟩,⟨⟨(R Z701 u110 110),(R Z5238 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1541 126),Z7056,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2346 u110 110) u125 125),Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4296,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5587,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1758,(R Z7693 u28 28),Z1758,Z1758⟩,Z2672⟩,⟨⟨(R u7 Z316 7),(R (R Z4745 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R Z5743 u117 117),Z1128,Z1128⟩,Z1925,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z490 u76 76),(R (R Z4881 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1331,Z6865,Z1331,Z1331⟩,Z2171,Z3441⟩,⟨⟨(R u71 Z736 71),Z5296,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1588 127),(R Z7116 u116 116),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2449 u107 107),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),Z5656,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1814,(R Z7798 u104 104),Z1814,Z1814⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z4792 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5777,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1977,(R u126 Z3206 126)⟩,⟨⟨Z623,Z4941,Z623,Z623⟩,⟨(R (R u91 Z1391 91) u123 123),Z6894,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2245,Z3503⟩,⟨⟨Z794,Z5361,Z794,Z794⟩,⟨Z1638,(R Z7158 u104 104),Z1638,Z1638⟩,Z2507,(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4044 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5403,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z7462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2592⟩,⟨⟨Z267,Z4548,Z267,Z267⟩,⟨(R Z1073 u117 117),(R Z5678 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z1834,Z2884⟩,⟨⟨(R u1 Z398 1),(R (R Z4841 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5835,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2046,Z3353⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5026 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1487,(R Z6993 u28 28),Z1487,Z1487⟩,Z2295,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z5528 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1741,(R Z7591 u28 28),Z1741,Z1741⟩,Z2651⟩,⟨⟨Z297,Z4655,Z297,Z297⟩,⟨Z1108,Z5699,Z1108,Z1108⟩,Z1893,(R u57 Z2941 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z4863 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6745,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u121 Z2119 121),Z3412⟩,⟨⟨Z705,Z5251,Z705,Z705⟩,⟨(R u126 Z1546 126),Z7070,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2403,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5592,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1762,(R Z7742 u28 28),Z1762,Z1762⟩,Z2680⟩,⟨⟨(R u71 Z320 71),(R (R Z4768 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5754 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u57 Z3032 57)⟩,⟨⟨(R Z515 u12 12),(R (R Z4886 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,(R (R Z6876 u104 104) u116 116),Z1339,Z1339⟩,(R Z2187 u110 110),Z3447⟩,⟨⟨(R u71 Z745 71),Z5340,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z7131 u28 28),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,Z2463,Z3825⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4451,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5660,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,(R Z7808 u104 104),Z1818,Z1818⟩,Z2825⟩,⟨⟨(R u7 Z339 7),(R (R Z4796 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5786,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u7 Z1987 7),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z632,Z4977,Z632,Z632⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6898,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2253,Z3519⟩,⟨⟨(R Z805 u76 76),Z5370,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1654 u128 128),(R Z7170 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2518 57),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5409,Z864,Z864⟩,⟨Z1717,Z7508,Z1717,Z1717⟩,(R Z2607 u116 116)⟩,⟨⟨Z271,(R Z4598 u107 107),Z271,Z271⟩,⟨Z1077,(R Z5683 u117 117),Z1077,Z1077⟩,Z1838,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5854,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2054,Z3372⟩,⟨⟨Z681,Z5054,Z681,Z681⟩,⟨(R Z1497 u125 125),(R (R Z6999 u28 28) u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4260,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,Z5549,Z907,Z907⟩,⟨Z1750,(R (R Z7595 u28 28) u116 116),Z1750,Z1750⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨(R u7 Z304 7),Z4699,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5705,Z1118,Z1118⟩,Z1899,(R u121 Z2952 121)⟩,⟨⟨Z476,(R (R (R Z4869 u12 12) u76 76) u107 107),Z476,Z476⟩,⟨(R u121 Z1280 121),(R Z6841 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2136,Z3418⟩,⟨⟨(R u7 Z714 7),Z5256,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,Z7084,Z1556,Z1556⟩,(R Z2425 u63 63),Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z5596,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,(R (R Z7752 u28 28) u116 116),Z1773,Z1773⟩,Z2735⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5758 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1957,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4892 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1372 91),Z6886,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2198,Z3471⟩,⟨⟨(R u71 Z751 71),Z5352,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R Z7135 u28 28) u116 116),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3926⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4480 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1030,Z5665,Z1030,Z1030⟩,⟨Z1822,(R Z7821 u116 116),Z1822,Z1822⟩,Z2832⟩,⟨⟨(R u7 Z343 7),(R (R Z4819 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,(R Z5797 u107 107),Z1191,Z1191⟩,(R u7 Z1995 7),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z644,Z4992,Z644,Z644⟩,⟨(R u84 Z1435 84),Z6920,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2264 u12 12),Z3546⟩,⟨⟨(R Z809 u76 76),Z5380,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1659,(R Z7281 u116 116),Z1659,Z1659⟩,(R u121 Z2542 121),(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5387 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z7341 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2563⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5670,Z1044,Z1044⟩,⟨Z1827,(R Z7840 u116 116),Z1827,Z1827⟩,Z2858⟩,⟨⟨(R u71 Z365 71),(R (R Z4828 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1206,(R Z5804 u107 107),Z1206,Z1206⟩,(R u71 Z2021 71),Z3322⟩,⟨⟨Z652,Z4997,Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6957 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2282,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z5521,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1730,(R (R Z7529 u28 28) u116 116),Z1730,Z1730⟩,Z2613⟩,⟨⟨Z289,(R Z4610 u107 107),Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5690,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R Z1865 u104 104) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4853 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5866,Z1235,Z1235⟩,(R u57 Z2089 57),Z3380⟩,⟨⟨Z692,Z5223,Z692,Z692⟩,⟨(R u126 Z1535 126),Z7046,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2342 u110 110) u125 125),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4277 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5566,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,(R Z7641 u116 116),Z1755,Z1755⟩,Z2668⟩,⟨⟨(R u7 Z310 7),(R (R Z4741 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,Z5738,Z1125,Z1125⟩,(R Z1922 u117 117),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6859,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3427⟩,⟨⟨(R u7 Z723 7),(R Z5282 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1583 127),Z7107,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2437 127),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4416,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5653,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1794,(R (R Z7764 u28 28) u116 116),Z1794,Z1794⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4788 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5771,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z1974 u104 104) u110 110),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z618,(R (R Z4901 u12 12) u76 76),Z618,Z618⟩,⟨(R u91 Z1384 91),(R Z6891 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2242,Z3498⟩,⟨⟨Z782,Z5357,Z782,Z782⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7153 u104 104),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z4000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4041 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z5397,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z7418 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4516,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z5675 u107 107),Z1054,Z1054⟩,Z1831,(R u127 Z2869 127)⟩,⟨⟨Z387,(R (R Z4838 u12 12) u76 76),Z387,Z387⟩,⟨(R u84 Z1215 84),(R (R Z5811 u107 107) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2041,Z3328⟩,⟨⟨Z663,Z5002,Z663,Z663⟩,⟨Z1476,(R Z6980 u116 116),Z1476,Z1476⟩,(R (R Z2292 u76 76) u107 107),Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z5525,Z897,Z897⟩,⟨Z1736,(R Z7588 u28 28),Z1736,Z1736⟩,Z2623⟩,⟨⟨Z294,Z4632,Z294,Z294⟩,⟨Z1105,Z5695,Z1105,Z1105⟩,(R (R Z1870 u104 104) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨Z459,(R (R (R Z4859 u12 12) u76 76) u107 107),Z459,Z459⟩,⟨(R u121 Z1268 121),Z6713,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2102 57),Z3386⟩,⟨⟨(R Z702 u110 110),Z5248,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1542 126),(R Z7058 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2347 u125 125),Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4300 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),Z5588,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1759,(R (R Z7695 u28 28) u116 116),Z1759,Z1759⟩,Z2674⟩,⟨⟨(R u7 Z317 7),(R (R Z4746 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5744,Z1129,Z1129⟩,Z1928,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z491,(R (R Z4883 u12 12) u76 76),Z491,Z491⟩,⟨Z1336,(R Z6867 u116 116),Z1336,Z1336⟩,Z2177,Z3443⟩,⟨⟨(R u71 Z739 71),Z5328,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1589 127),(R Z7118 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2454,Z3821⟩⟩,⟨⟨⟨Z141,Z4428,Z141,Z141⟩,⟨(R u84 Z1013 84),Z5657,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1815 u107 107),Z7799,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4793 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5779 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1981 7),(R u126 Z3208 126)⟩,⟨⟨Z625,(R Z4943 u107 107),Z625,Z625⟩,⟨(R (R u91 Z1392 91) u123 123),Z6895,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2247,Z3505⟩,⟨⟨Z799,Z5363,Z799,Z799⟩,⟨Z1640,(R Z7164 u104 104),Z1640,Z1640⟩,(R u57 Z2509 57),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z5405,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z7484 u116 116),Z1706,Z1706⟩,Z2593⟩,⟨⟨Z268,Z4560,Z268,Z268⟩,⟨(R Z1074 u117 117),Z5680,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z1835,Z2885⟩,⟨⟨(R u65 Z415 65),(R (R Z4842 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5838,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2047,Z3355⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5044,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z6995 u28 28),Z1490,Z1490⟩,Z2310,Z3644⟩⟩,⟨⟨⟨Z35,(R Z4240 u117 117),Z35,Z35⟩,⟨(R u84 Z904 84),Z5529,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,(R (R Z7592 u28 28) u104 104),Z1743,Z1743⟩,Z2652⟩,⟨⟨Z298,Z4675,Z298,Z298⟩,⟨Z1112,Z5700,Z1112,Z1112⟩,Z1894,(R u57 Z2946 57)⟩,⟨⟨(R Z464 u12 12),(R (R Z4865 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6746 u116 116),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u121 Z2126 121),Z3413⟩,⟨⟨(R u7 Z707 7),Z5253,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1547,Z7076,Z1547,Z1547⟩,Z2405,Z3727⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z954 91),Z5593,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1763,(R (R Z7743 u28 28) u104 104),Z1763,Z1763⟩,Z2683⟩,⟨⟨(R u71 Z321 71),(R (R Z4772 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5755 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3071⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4887 u12 12) u76 76),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1340,(R Z6879 u116 116),Z1340,Z1340⟩,(R Z2188 u110 110),Z3449⟩,⟨⟨(R u71 Z746 71),Z5346,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1594 127),(R (R Z7132 u28 28) u104 104),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2472,Z3854⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4456 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5661,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1819,(R (R Z7810 u104 104) u116 116),Z1819,Z1819⟩,Z2826⟩,⟨⟨(R u7 Z340 7),(R (R Z4797 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5793 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u7 Z1990 7),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z635,Z4979,Z635,Z635⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z6899 u116 116),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2254,Z3521⟩,⟨⟨(R Z806 u76 76),(R Z5373 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1655 u128 128),(R Z7217 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u57 Z2524 57),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z869,Z5410,Z869,Z869⟩,⟨Z1718,(R Z7510 u116 116),Z1718,Z1718⟩,(R Z2608 u116 116)⟩,⟨⟨Z272,(R Z4600 u107 107),Z272,Z272⟩,⟨Z1079,Z5684,Z1079,Z1079⟩,Z1846,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),(R (R Z4846 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5855,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2055,Z3373⟩,⟨⟨Z683,Z5196,Z683,Z683⟩,⟨(R Z1498 u125 125),(R Z7020 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4264,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R Z5553 u107 107),Z908,Z908⟩,⟨Z1751,(R Z7596 u28 28),Z1751,Z1751⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R u7 Z305 7),(R Z4712 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R Z5708 u107 107),Z1119,Z1119⟩,Z1902,(R u121 Z2953 121)⟩,⟨⟨Z483,(R (R (R Z4870 u12 12) u76 76) u107 107),Z483,Z483⟩,⟨Z1288,(R (R Z6843 u28 28) u104 104),Z1288,Z1288⟩,Z2151,Z3420⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1574 u27 27),(R Z7093 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2426 u63 63),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4403,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R Z5608 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,(R Z7753 u28 28),Z1787,Z1787⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z326 71),(R (R Z4777 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5759 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1960,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z599,(R (R Z4895 u12 12) u76 76),Z599,Z599⟩,⟨(R u91 Z1373 91),Z6887,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2204,Z3472⟩,⟨⟨Z758,Z5353,Z758,Z758⟩,⟨Z1606,(R Z7143 u116 116),Z1606,Z1606⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4484,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1032,Z5666,Z1032,Z1032⟩,⟨Z1823,(R Z7823 u104 104),Z1823,Z1823⟩,Z2848⟩,⟨⟨(R u7 Z344 7),(R (R Z4820 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5799 u107 107),Z1197,Z1197⟩,(R u7 Z1996 7),Z3317⟩,⟨⟨Z646,(R Z4993 u107 107),Z646,Z646⟩,⟨Z1447,Z6926,Z1447,Z1447⟩,(R Z2267 u12 12),Z3550⟩,⟨⟨(R Z810 u76 76),(R Z5382 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z7285 u104 104) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2547 121),(R (R Z4028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5388 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z7360 u28 28) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2570⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4504,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5672 u107 107),Z1046,Z1046⟩,⟨Z1828,(R (R Z7844 u104 104) u116 116),Z1828,Z1828⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R (R Z5807 u107 107) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u71 Z2022 71),Z3323⟩,⟨⟨Z653,(R Z4998 u117 117),Z653,Z653⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6961 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2285,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4192,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z5522,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1731,(R Z7562 u116 116),Z1731,Z1731⟩,Z2618⟩,⟨⟨Z290,(R Z4612 u107 107),Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5691,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R Z1867 u104 104) u116 116),(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z436,(R (R Z4854 u12 12) u76 76),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5869 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2095 57),Z3382⟩,⟨⟨Z695,Z5233,Z695,Z695⟩,⟨(R u126 Z1536 126),(R Z7048 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2344 u110 110) u125 125),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4284,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5567,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1756,(R (R Z7650 u28 28) u116 116),Z1756,Z1756⟩,Z2669⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,Z5740,Z1126,Z1126⟩,(R Z1923 u117 117),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4877 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6861 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2164,Z3428⟩,⟨⟨(R u7 Z725 7),(R Z5283 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1584 91),(R Z7108 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u127 Z2441 127),Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4423,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5654 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1797,(R (R Z7766 u28 28) u116 116),Z1797,Z1797⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z4789 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z5772,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z1975 u110 110),(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z620,Z4935,Z620,Z620⟩,⟨(R (R u91 Z1389 91) u123 123),Z6892,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2243,Z3500⟩,⟨⟨(R Z783 u12 12),Z5358,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7155,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2505 u104 104) u128 128),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4042 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5398,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R Z7449 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z5676 u107 107) u117 117),Z1070,Z1070⟩,Z1832,(R Z2874 u117 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4839 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R Z5812 u107 107) u117 117),Z1217,Z1217⟩,Z2042,Z3351⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5018,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z6988,Z1484,Z1484⟩,(R (R Z2293 u76 76) u107 107),Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z5526,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1738,(R Z7589 u28 28),Z1738,Z1738⟩,Z2630⟩,⟨⟨Z295,Z4640,Z295,Z295⟩,⟨Z1106,Z5696,Z1106,Z1106⟩,Z1871,(R u57 Z2939 57)⟩,⟨⟨Z460,(R (R Z4861 u12 12) u76 76),Z460,Z460⟩,⟨(R u121 Z1270 121),Z6731,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2115 121),Z3388⟩,⟨⟨(R Z703 u110 110),(R Z5249 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1544 126),Z7062,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2401,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4304,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5589 u107 107),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1760,(R Z7737 u28 28),Z1760,Z1760⟩,Z2677⟩,⟨⟨(R u71 Z318 71),(R (R Z4748 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5745,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1931,(R u57 Z3020 57)⟩,⟨⟨(R Z492 u76 76),(R (R Z4884 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1337,(R Z6872 u116 116),Z1337,Z1337⟩,(R Z2183 u110 110),Z3445⟩,⟨⟨(R u71 Z740 71),(R Z5331 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1590 91),(R Z7126 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2459,Z3823⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4440,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5658,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1816 u107 107),(R Z7801 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4794 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5781,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1984 7),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z628,Z4950,Z628,Z628⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6896 u104 104),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2248,Z3506⟩,⟨⟨Z800,(R Z5364 u107 107),Z800,Z800⟩,⟨Z1646,(R (R Z7165 u104 104) u116 116),Z1646,Z1646⟩,(R u57 Z2512 57),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5406,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z7491 u28 28),Z1712,Z1712⟩,Z2596⟩,⟨⟨Z269,Z4568,Z269,Z269⟩,⟨(R Z1075 u117 117),Z5681,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z1836,Z2888⟩,⟨⟨(R u65 Z418 65),(R (R Z4843 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R Z5839 u117 117),Z1222,Z1222⟩,Z2052,Z3357⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨(R Z1495 u125 125),(R (R Z6996 u28 28) u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4244,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z5530,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R Z7593 u28 28),Z1746,Z1746⟩,Z2655⟩,⟨⟨(R u7 Z302 7),(R Z4695 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,(R Z5702 u117 117),Z1114,Z1114⟩,Z1897,(R u57 Z2947 57)⟩,⟨⟨Z472,(R (R Z4866 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6762 u116 116),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 Z2128 121),Z3415⟩,⟨⟨(R u7 Z710 7),(R Z5254 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,Z7078,Z1553,Z1553⟩,(R Z2422 u63 63),Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z958 91),(R Z5594 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1764,(R (R Z7746 u28 28) u116 116),Z1764,Z1764⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z322 71),(R (R Z4773 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5756 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3079⟩,⟨⟨(R Z519 u27 27),(R (R Z4889 u12 12) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1368 91),Z6884,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2194,Z3469⟩,⟨⟨(R u71 Z748 71),Z5347,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1595 127),(R Z7133 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4472,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5663 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,(R Z7813 u116 116),Z1820,Z1820⟩,Z2828⟩,⟨⟨(R u7 Z341 7),(R (R Z4814 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5794 u107 107),Z1182,Z1182⟩,(R u7 Z1992 7),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z637,Z4989,Z637,Z637⟩,⟨(R u91 Z1427 91),Z6900,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2256,Z3524⟩,⟨⟨(R Z807 u76 76),Z5375,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1656 u128 128),(R (R Z7255 u28 28) u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2535 121),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5415,Z873,Z873⟩,⟨Z1724,Z7518,Z1724,Z1724⟩,(R Z2610 u116 116)⟩,⟨⟨Z284,(R Z4602 u107 107),Z284,Z284⟩,⟨Z1082,Z5685,Z1082,Z1082⟩,Z1848,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),(R (R Z4847 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),(R Z5857 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2056,Z3375⟩,⟨⟨Z686,(R Z5199 u107 107),Z686,Z686⟩,⟨(R Z1499 u125 125),(R Z7025 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2332,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z5554 u107 107),Z909,Z909⟩,⟨Z1752,(R Z7628 u116 116),Z1752,Z1752⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R u7 Z306 7),(R Z4716 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5715,Z1121,Z1121⟩,Z1919,(R u121 Z2961 121)⟩,⟨⟨Z484,(R (R (R Z4871 u12 12) u76 76) u107 107),Z484,Z484⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z6846 u28 28) u116 116),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3422⟩,⟨⟨(R u7 Z719 7),(R Z5278 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z7097 u28 28),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,Z2429,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4404,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R Z5620 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,(R (R Z7754 u28 28) u104 104),Z1788,Z1788⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z329 71),(R (R Z4781 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1969,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z606,(R (R Z4896 u12 12) u76 76),Z606,Z606⟩,⟨(R u91 Z1375 91),Z6888,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2207,Z3475⟩,⟨⟨Z774,(R Z5354 u107 107),Z774,Z774⟩,⟨Z1614,Z7146,Z1614,Z1614⟩,Z2487,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4489,Z194,Z194⟩,⟨Z1034,Z5667,Z1034,Z1034⟩,⟨Z1824,(R (R Z7825 u104 104) u116 116),Z1824,Z1824⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z361 71),(R (R Z4823 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1202,(R Z5800 u107 107),Z1202,Z1202⟩,(R u71 Z2016 71),Z3318⟩,⟨⟨Z647,Z4994,Z647,Z647⟩,⟨Z1461,Z6934,Z1461,Z1461⟩,(R Z2268 u12 12),Z3551⟩,⟨⟨Z811,(R Z5383 u107 107),Z811,Z811⟩,⟨(R u1 Z1666 1),Z7295,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),(R (R Z4029 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28624 ok28624)
