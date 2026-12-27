import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 7453376409769309945894) (lf 57349)) (node (lf 88521223348365) (lf 1026937269984591883) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844155546) (lf 125351037157430) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120960977617050) (lf 891787499318853640) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 1188989884648439812) (lf 3211615) (lf 972891881070067792) (lf 1188989884648439812)) (node (lf 8338730055520019054755) (lf 954848888547098652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8855473088855513284672) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 828755799320117260) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288604689) (lf 98959670804491) (lf 3288604689) (lf 3288604689)) (node (lf 129205167022243) (lf 8412580083304722071596) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 8855464092651374805076) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7674755343157132083220) (lf 1957999) (lf 1957999))) (node (node (lf 10805764245) (lf 954868679756480523) (lf 10805764245) (lf 10805764245)) (node (lf 16174686383) (lf 1080962874132234292) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898670224) (lf 666607517949919240) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 909811794104107034) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204357) (lf 3227943) (lf 101166479114282) (lf 1204357)) (node (lf 2080595991) (lf 131950724382806) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 1080990361923141686) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 5682263784414951669772) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 42333143932933) (lf 9060319243) (lf 7969885260326791331908) (lf 42333143932933)) (node (lf 15369347237) (lf 954848888547246108) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 119852807929928) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 7453340366678639755276) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 8265096202707324796972) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 8486529217773582450784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058063) (lf 7453232285785140805654) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416458889) (lf 9328754760) (lf 12416458889) (lf 12416458889)) (node (lf 3959873587) (lf 8855419039062914973748) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 7453178234893030866952) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941693) (lf 101165808025632) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 7453340386469849055280) (lf 1409359877)) (node (lf 10625612834976808796176) (lf 1080987063388209163) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 8855392020763685584954) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 5682272791614206427148) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647185) (lf 85770967367708) (lf 972886378143219782) (lf 647185)) (node (lf 11879637157) (lf 1080949679992782876) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 1053967664244621384) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243913) (lf 1071933684510949388) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46731190509587) (lf 9060401206) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 8486529189186280128556) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 134700912672800) (lf 6375989323) (lf 6375989323)) (node (lf 62129789796432) (lf 909809594409762838) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 85232590831888008332066826) (lf 126452897726536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424759972) (lf 105558888153142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 7674593206973476683784) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 7453232293481722200100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 104465953521726) (lf 11074183301)) (node (lf 12953329809) (lf 774704902646890524) (lf 12953329809) (lf 12953329809)) (node (lf 869299194305118368) (lf 1026926274868248640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 6272613637970259607564) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695883) (lf 94567060275244) (lf 1695883) (lf 1695883)) (node (lf 1400875) (lf 8486313016404165951532) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1035953265466703948) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900137643) (lf 7453250299084138692628) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14295474325) (lf 102263910137914) (lf 14295474325) (lf 14295474325)) (node (lf 12819226791) (lf 7822284277342989189172) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434569) (lf 5534653800828964536328) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 125353386082380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 5771984950) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 101164197330952) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 936838889426518052) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548869) (lf 3293467) (lf 7674755353052736733222) (lf 548869)) (node (lf 121506572181645) (lf 1053958870366240852) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107381) (lf 1008926169741606966) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 909801897828368392) (lf 15101305051) (lf 15101305051))) (node (node (lf 1138699) (lf 3342687) (lf 12348883038) (lf 1138699)) (node (lf 29140078338053) (lf 1035913683047727132) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 123151745384520) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 864790093830291508) (lf 10805715085) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 94563771940908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 1035947767908483158) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897071) (lf 8781559987581718446100) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805764233) (lf 981890277923356683) (lf 10805764233) (lf 10805764233)) (node (lf 16174686381) (lf 8486457135990288580660) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7453223284083444187168) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204359) (lf 3162411) (lf 7453376411968333201450) (lf 1204359)) (node (lf 6375596055) (lf 1035947770391609434) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 102260353335354) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913148743045081579550) (lf 6272559594774731063308) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000834017446539126980612) (lf 126452897726475) (lf 936856481612562500) (lf 81000834017446539126980612)) (node (lf 99517413499013) (lf 1035913683047874588) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 128649974693960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 882782499758440460) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 1080962874132037643) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511117) (lf 8855392013067104190508) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 7453277321781414592534) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 828750302433935496) (lf 116557561364552) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547348) (lf 7231844327605877866504) (lf 48384216547348) (lf 48384216547348)) (node (lf 2015470) (lf 7453367399271520305184) (lf 2015470) (lf 2015470)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 7969885249331675054128) (lf 2483134469)) (node (lf 10625756967207516225552) (lf 1035953267949748324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738289045536) (lf 8486529196882861523002) (lf 35738289045536) (lf 35738289045536)) (node (lf 123709555343520) (lf 7453160222693544607756) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 385031) (lf 1026906486276390940) (lf 936859780147445834) (lf 385031)) (node (lf 11879637129) (lf 8486529180390187106332) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768226848774) (lf 1080992560946430024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047258185) (lf 828747003763834900) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801187861) (lf 123151745204235) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 98961147215924) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1103492970789290026) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 972859989864153110) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407194837147) (lf 128649974579211) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424645268) (lf 1053947873035026486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470535) (lf 7453250292487068925960) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 765702102915039268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 3342667) (lf 107764488405060) (lf 73735)) (node (lf 8265006124671624773776) (lf 8486276978811053899804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 8265096213702441074752) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7969714092754625363980) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433759) (lf 954857684640038923) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 954857684640120876) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 1008922871206690900) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458690250) (lf 972878684514615316) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 99516339626117) (lf 1008908580441292858) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416622125) (lf 98961818452020) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 7231754255613330292744) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 7453277323980437848090) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 126453166161996) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 126450682921014) (lf 34088820228122) (lf 34088820228122)) (node (lf 12691792317210438565960) (lf 7453340364479616499720) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326223) (lf 7453277330577507614758) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 8781559997477323096102) (lf 286731)) (node (lf 8117414157133615939724) (lf 123154362794070) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559213) (lf 1026943867054456886) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 936823495592640520) (lf 15101304989) (lf 15101304989))) (node (node (lf 614411) (lf 3260783) (lf 882809987549134910) (lf 614411)) (node (lf 10773348923200854310916) (lf 8412553052910864777244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 131948912148552) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 7453277316283856453644) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879456905) (lf 98961147199499) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 1035922479140896812) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 1080987063388209238) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143666798638) (lf 81370840547348) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14563860617) (lf 1026926274868150283) (lf 14563860617) (lf 14563860617)) (node (lf 12953460881) (lf 1026919677798563892) (lf 12953460881) (lf 12953460881)) (node (lf 6107586627) (lf 7453160220494521352200) (lf 6107586627) (lf 6107586627)) (node (lf 7919698008) (lf 828755800662294560) (lf 7919698008) (lf 7919698008)))) (node (node (node (lf 1335435) (lf 3309867) (lf 909820589526040618) (lf 1335435)) (node (lf 12819112095) (lf 1026943867054456843) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405487) (lf 1035930175722291258) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 6346382602072256233604) (lf 837755301926486044) (lf 1071964470836527172) (lf 6346382602072256233604)) (node (lf 1368103) (lf 1053928081825824796) (lf 1368103) (lf 1368103)) (node (lf 43435608825923) (lf 1035947767908483144) (lf 43435608825923) (lf 43435608825923)) (node (lf 1108016365720846502) (lf 8781541968785162420236) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403111059) (lf 105557411676171) (lf 10403111059) (lf 10403111059)) (node (lf 6936768500368374268044) (lf 1035922479141011500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336164282380) (lf 1103489669972656136) (lf 42336164282380) (lf 42336164282380)) (node (lf 16040911055) (lf 7453340372176197894166) (lf 16040911055) (lf 16040911055))) (node (node (lf 972878685320429704) (lf 119856096297032) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 720650714149552136) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730430) (lf 7969885240535582031904) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 909823888060923952) (lf 4630814725)) (node (lf 12953329823) (lf 1080989264223535204) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 954868679756546112) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 1080949681804935196) (lf 8781623070961850581072) (lf 81605370723245044590002182)) (node (lf 12416491657) (lf 8855473069064303984668) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 1035944469373550668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 6272613642368306118676) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537312403) (lf 128652189450294) (lf 10537312403) (lf 10537312403)) (node (lf 7449600047) (lf 1008905279020384308) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1103492972131467326) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919390896) (lf 7305631313796454940698) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102815008776339) (lf 131948912115723) (lf 102815008776339) (lf 102815008776339)) (node (lf 531458844581576742) (lf 5771952182) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 65427317907479) (lf 7453277314084833198088) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326217) (lf 7453340379872779288612) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3260753) (lf 108863999950918) (lf 1122439)) (node (lf 2886000675) (lf 810733699665920028) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1026926274868330560) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 7969732107153134878732) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 1008900880973791239) (lf 1187857) (lf 1187857)) (node (lf 90068884532267570048622602) (lf 1035922479140749356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 1080980466318360660) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 7453367392674450538516) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230220957683957892) (lf 1035930178205564986) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446929) (lf 1035926877187407924) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 7969624018563054534664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 7453340374375221149722) (lf 2023603) (lf 2023603))) (node (node (lf 17594132414476) (lf 131950724382796) (lf 17594132414476) (lf 17594132414476)) (node (lf 105016045559963) (lf 981901273039798326) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 909828290939273254) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 7305703380186586021930) (lf 548899)) (node (lf 2214846491) (lf 126452897726550) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 1035953265466703926) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034719) (lf 8781623031379431981064) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1663115) (lf 3252619) (lf 7674755366246876266558) (lf 1663115)) (node (lf 125905692565667) (lf 8043645193033766928412) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128261) (lf 1026937269984591944) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780423) (lf 909828289194442764) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14027202705) (lf 981883684142137396) (lf 14027202705) (lf 14027202705)) (node (lf 26391299309580) (lf 1026915279751970860) (lf 26391299309580) (lf 26391299309580)) (node (lf 981897982089117834) (lf 1080990361923141718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 7453205264187376533526) (lf 16175194347) (lf 16175194347))) (node (node (lf 14563942549) (lf 1053947875249963072) (lf 14563942549) (lf 14563942549)) (node (lf 8855301943827497320592) (lf 8265123228703135580212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 675614717875765256) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 7453277327278972731424) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597603) (lf 3244337) (lf 93465468452906) (lf 1597603)) (node (lf 1318945) (lf 1035951068926492768) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1008908577555447866) (lf 12953575583) (lf 12953575583)) (node (lf 53332622835744) (lf 7969660049559096819724) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 774704907278172292) (lf 85770967285788) (lf 8781560015069509140550) (lf 774704907278172292)) (node (lf 88859811120685952352403462) (lf 8486457122796149047324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 1035951066443415624) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 8781559983183671934988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 4832280587) (lf 14161240211) (lf 14161240211)) (node (lf 8707709974640019669132) (lf 8412724198492798189612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 7969885235038023893014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738724379) (lf 123154631229512) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140413874196) (lf 1080966172666970166) (lf 29140413874196) (lf 29140413874196)) (node (lf 9003002018649834406036) (lf 828753600028393480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 909815091967901728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 936845486496284720) (lf 13221568645)) (node (lf 12953329821) (lf 1080990361923141643) (lf 12953329821) (lf 12953329821)) (node (lf 106115557171377) (lf 1035933474257174592) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181459523) (lf 7305604284502109274124) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433745) (lf 837764092583575563) (lf 1433745) (lf 1433745)) (node (lf 96768164659336) (lf 810742496698466348) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 131948912230476) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320782378) (lf 8781370836397368541204) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 117108525670547) (lf 864793392365174842) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1080962874132054068) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 134703462809670) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 828752501724708890) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 9060401228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 126450682888246) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 891813890416492552) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 7674755351953225105444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3227993) (lf 972888582535184458) (lf 1122313)) (node (lf 15235063971) (lf 8486313007608072929308) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8634085138372831739968) (lf 14161584323) (lf 14161584323)) (node (lf 57181383196708) (lf 7453232280287582666764) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 5435957261) (lf 5435957261)) (node (lf 129204227498147) (lf 8264979109117012951084) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333810761) (lf 8634085149367948017748) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177957) (lf 7674737328758622568468) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777044239291965446) (lf 105562176553024) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879702701) (lf 1008905279020564532) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 7305577260705321746440) (lf 132506252353681) (lf 132506252353681)) (node (lf 1108019663920054450) (lf 891797395594592282) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88521223397517) (lf 1008922871206674439) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 1053958868151468086) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033282596890) (lf 8781532959386884407304) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227927) (lf 101166210678822) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 7674737338654227218470) (lf 90117)) (node (lf 103914654638221) (lf 1026937272601968724) (lf 103914654638221) (lf 103914654638221)) (node (lf 846779546229620890) (lf 126450683002934) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960977551514) (lf 891787499989942280) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1188989885118226438) (lf 3244383) (lf 114361558171728) (lf 1188989885118226438)) (node (lf 1351717) (lf 85767678771228) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 116553870311496) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 7231889365801174908940) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5436088337) (lf 837768490630152203) (lf 5436088337) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 8633941012189639344172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829174317131) (lf 8634112170965712289876) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929895) (lf 7969903248337021779988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659209) (lf 954868683447631936) (lf 10134659209) (lf 10134659209)) (node (lf 132504104607919) (lf 954862082821095476) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 666607518621007880) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974951) (lf 8781559990880253329434) (lf 974951) (lf 974951)))) (node (node (node (lf 1335429) (lf 3260711) (lf 7453340383171314171946) (lf 1335429)) (node (lf 4228112411) (lf 1008926172627337306) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 1080992560946430006) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756520478) (lf 5903624713299868942348) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 42334217805837) (lf 116557292929035) (lf 891820485338775620) (lf 42334217805837)) (node (lf 12148056197) (lf 85767678918684) (lf 12148056197) (lf 12148056197)) (node (lf 125358554259650) (lf 123151745466440) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407143526567) (lf 7305793435686459179020) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570207763) (lf 1035926879670681652) (lf 5570207763) (lf 5570207763)) (node (lf 103915460059301) (lf 8412670155297269645356) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 8634103170363527299168) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 6494019608349008805910) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563942537) (lf 116553870278663) (lf 14563942537) (lf 14563942537)) (node (lf 3691405347) (lf 8412724202890844700724) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 7674539163777948139528) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 7305766425083811184672) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483101701) (lf 3211583) (lf 7453367408067613327408) (lf 2483101701)) (node (lf 10625756950164884652048) (lf 1080987065200279648) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 1026922976333447226) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709823844560) (lf 6272568601973985820684) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 253963) (lf 85771235803164) (lf 108858631241798) (lf 253963)) (node (lf 12416508069) (lf 8412724189696705167388) (lf 12416508069) (lf 12416508069)) (node (lf 56630687948871) (lf 1080989262411497544) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274569) (lf 7453160227091591118868) (lf 7047274569) (lf 7047274569))) (node (node (lf 46732801122323) (lf 5771804683) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 8855464070661142249516) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (node (lf 62129789796400) (lf 909809595080851478) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 85232590957989897477251082) (lf 126450682888203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759956) (lf 981890277923356726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 7969741112153366380552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 891820490707484740) (lf 13221666949)) (node (lf 15100813457) (lf 774704902915325980) (lf 15100813457) (lf 15100813457)) (node (lf 869299194305052832) (lf 1053947873035124800) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789603) (lf 828750301761896460) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302663) (lf 94562832187403) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 8633886968994110799916) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729796874311) (lf 1080989262411497548) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 7453277320681902964756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12147925125) (lf 954865384912748602) (lf 12147925125) (lf 12147925125)) (node (lf 16040452263) (lf 8412580087702768582708) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 5682227753418909384712) (lf 62128917192783) (lf 62128917192783)) (node (lf 64877763379250) (lf 828755800259641370) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1286173) (lf 125351037075467) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 119852807847990) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288981) (lf 101164197412872) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 828755801064947750) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155655) (lf 3326235) (lf 7969903258232626429990) (lf 155655)) (node (lf 6936696433977169445004) (lf 1080980468130512980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 1035947767908483126) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 909801898499457032) (lf 14832853205) (lf 14832853205))) (node (node (lf 106507) (lf 3309929) (lf 130854232637544) (lf 106507)) (node (lf 55528894341157) (lf 1053928081825644572) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 125351037075528) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273482311) (lf 7969759128750899150860) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11879456909) (lf 98965106786356) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 981879282807144492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99739700883462732043010058) (lf 1026943867054456918) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 7969930269934786052116) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416458903) (lf 981890281211904064) (lf 12416458903) (lf 12416458903)) (node (lf 106114751766673) (lf 8634031088580233429044) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 828753601639006240) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335431) (lf 3195179) (lf 7674737340853250474026) (lf 1335431)) (node (lf 6375858207) (lf 1053962168901124186) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 981886979388538938) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136398098442) (lf 774704907143184412) (lf 972885277960503364) (lf 81000834017453136398098442)) (node (lf 125906229502117) (lf 1080949679992668188) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 131948912230472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 7453376395475658784780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 1080962875944468532) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 981879282807259180) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633099844) (lf 8855473108646722584676) (lf 43985633099844) (lf 43985633099844)) (node (lf 131407411994799) (lf 792716004769005590) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 972865490509791368) (lf 9060401224) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824099) (lf 8634103146174271488052) (lf 12550824099) (lf 12550824099)) (node (lf 46734747664404) (lf 7305631303900850290696) (lf 46734747664404) (lf 46734747664404)) (node (lf 16510730430) (lf 882793494874718240) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 891809490222497840) (lf 4630618117)) (node (lf 10625756967207516209168) (lf 1053967664244621323) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4362469408) (lf 8855464078357723643962) (lf 4362469408) (lf 4362469408)) (node (lf 1013430876934635680) (lf 675616916899020812) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 385055) (lf 1035913683047514123) (lf 972888577166475338) (lf 385055)) (node (lf 12416508041) (lf 8634103132980131954716) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 116554004594764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161865) (lf 7453178241490100633620) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801122309) (lf 123154631229494) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449468971) (lf 954862082686631988) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 134701986414640) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 82470352175126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102814874558611) (lf 128652189450312) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 1080969471201902646) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 765686710423339016) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 7453277329477995986980) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3178833) (lf 909835988728627270) (lf 188423)) (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 8412670166292385923136) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 6272631652368769122316) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695903) (lf 954857688331354156) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 94563771793452) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1026937269984608340) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458690218) (lf 101165002719252) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117108525670533) (lf 1026922976333217803) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446959) (lf 981883680853655604) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 7305541231908302716936) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 882806692369694746) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 128649974611979) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 128649974612022) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101272277) (lf 855758702970912776) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 936839988938145830) (lf 548875)) (node (lf 8117414155484147122316) (lf 123154631229526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 1035951066443415606) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 936823496263729160) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155211) (lf 3285391) (lf 7453376422963449479230) (lf 1155211)) (node (lf 11611185315) (lf 8855274910680699322396) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 116554004594760) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427989127239) (lf 7969786150348663422988) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14026940553) (lf 98965375254580) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 1080958476085690412) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509461699) (lf 1035953265466703958) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 828747003898052630) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14564139159) (lf 1026926277485690944) (lf 14564139159) (lf 14564139159)) (node (lf 16174817457) (lf 1035926877187522612) (lf 16174817457) (lf 16174817457)) (node (lf 102157552558725185994768402) (lf 7674521149379438624776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 966760) (lf 7305676353091263610912) (lf 966760) (lf 966760)))) (node (node (node (lf 1597579) (lf 3326251) (lf 909820590197129258) (lf 1597579)) (node (lf 10671579287) (lf 1026943869671735392) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 1053944574500208698) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 7305577262904345001996) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 702640716170477700) (lf 864776894657298443) (lf 7674755370644922777670) (lf 702640716170477700)) (node (lf 10846928735012479320070) (lf 954848888681562140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 1053962166686400584) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071983720075411622) (lf 7674755338759085572108) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013723795) (lf 105562444922934) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 1053936877918928940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43985633050636) (lf 1103490769484300296) (lf 43985633050636) (lf 43985633050636)) (node (lf 16040911023) (lf 882787997316579350) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878685320413320) (lf 123151745351687) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 29140480991253) (lf 8855491096656953032756) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 7305649318299359805448) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 891800694129475616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 909823888732012592) (lf 9463472261)) (node (lf 15100813471) (lf 1053968763756265483) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389105) (lf 105558888218688) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 828747003226963980) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 810742500255236140) (lf 1071975465952804952) (lf 1187979)) (node (lf 12416589961) (lf 810742494550982700) (lf 12416589961) (lf 12416589961)) (node (lf 126457193447558) (lf 1080980466318344268) (lf 126457193447558) (lf 126457193447558)) (node (lf 58830516477995) (lf 828750302298767380) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12147925139) (lf 131948911968267) (lf 12147925139) (lf 12147925139)) (node (lf 11879702699) (lf 1026919677798301748) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1103496271069052996) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 7453205266386399789082) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120407194820755) (lf 131950724382792) (lf 120407194820755) (lf 120407194820755)) (node (lf 531458844581576726) (lf 119852807815222) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 65426780905495) (lf 7674638242969750470664) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 7453367401470543560740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3342673) (lf 108864000032838) (lf 1237127)) (node (lf 11208532131) (lf 810733699934355484) (lf 11208532131) (lf 11208532131)) (node (lf 3615931174303144902723) (lf 1080969471202082880) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 57181383442500) (lf 6272640659568023879692) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 1053936877918666796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 8265123246295321624660) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177963) (lf 7969876226739257507860) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 1053944576715079738) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 1053941275965325364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298487312) (lf 630578721601978376) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 882790196339834906) (lf 1859795) (lf 1859795))) (node (node (lf 15944663597068) (lf 116557292945492) (lf 15944663597068) (lf 15944663597068)) (node (lf 103916399583387) (lf 1008922871206674486) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 7969876220142187741192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 936849888703545382) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7453277332776530870314) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 126450683002891) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1053967664244621366) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 74773770780680) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1155085) (lf 3187075) (lf 909831585313407038) (lf 1155085)) (node (lf 125906229436579) (lf 8265006121918684200988) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 1035944469373550664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 972878683977744396) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 1008905281906409524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 24741830492172) (lf 1035922479140929580) (lf 24741830492172) (lf 24741830492172)) (node (lf 1053955576127045770) (lf 8412724223781565628506) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090831) (lf 720658410730946582) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416360585) (lf 1080969471201902603) (lf 12416360585) (lf 12416360585)) (node (lf 1466419) (lf 8412697181293080428596) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8781325793804024987656) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 891813892027105312) (lf 2007261) (lf 2007261)))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 909828291610361904) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 1053965465221333003) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 1026922976333365306) (lf 12819325103) (lf 12819325103)) (node (lf 53332220182560) (lf 666609716973174796) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 139275) (lf 85771235721244) (lf 7969930297422576746566) (lf 139275)) (node (lf 15503515811) (lf 8855392004271011168284) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1053965465221333064) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 936825694615896076) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 9328721974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488437388) (lf 8486511174787770613804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 134700241584150) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913457) (lf 891795195900248086) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 32437673615379) (lf 125353386082376) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557064724) (lf 105557948629046) (lf 3557064724) (lf 3557064724)) (node (lf 9002984002601856041108) (lf 7231871349203642138632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 909815092638990368) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 972874283515314224) (lf 10000375941)) (node (lf 15100813469) (lf 1080990363735162982) (lf 15100813469) (lf 15100813469)) (node (lf 106115557105825) (lf 1080969471201968192) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181459491) (lf 7453178237092054122508) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695889) (lf 837764098019508268) (lf 1695889) (lf 1695889)) (node (lf 101166211170440) (lf 8043591158634331406380) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964805) (lf 1026943867054456908) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830449360938) (lf 7453223277486374420500) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 117110136283283) (lf 102263641669690) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 837768491569725492) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 134703731245130) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7453223280784909303834) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 9328836684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515701) (lf 128649974579254) (lf 1515701) (lf 1515701)) (node (lf 5973401685) (lf 909828288926007304) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 7969903257133114802212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 111063023206474) (lf 1188959098322862084)) (node (lf 11476983971) (lf 8633886960198017777692) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 8855446067257749012544) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 747674510937079820) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731785) (lf 1053936880133685292) (lf 2214731785) (lf 2214731785)) (node (lf 129205167038635) (lf 8412553061706957799468) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852041) (lf 8855446078252865290324) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 7969885233938512265236) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546408279781031942) (lf 105562444988480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 1026919677798481972) (lf 106114751783085) (lf 106114751783085)) (node (lf 131956429430990) (lf 7453151213295266594824) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007269) (lf 7674755346455666966554) (lf 2007269) (lf 2007269))) (node (node (lf 86322065875085) (lf 1008922871206674443) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1080980466318344246) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 7453376393276635529224) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 1071957877524906022) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 7969885243834116915238) (lf 155653)) (node (lf 121506840682637) (lf 1035944469373550603) (lf 121506840682637) (lf 121506840682637)) (node (lf 855786745484361882) (lf 128649974693942) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 7674755336560062316552) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1122437) (lf 3277151) (lf 118759604600920) (lf 1122437)) (node (lf 29140078338083) (lf 1008892084880850972) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 5771984968) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 7305676342096147333132) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 837768496066019380) (lf 5436219409) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 94563100852268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50032947060803) (lf 8855473099850629562452) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 909808494898135060) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416376981) (lf 105562176667712) (lf 12416376981) (lf 12416376981)) (node (lf 12953460909) (lf 8265096207105371308084) (lf 12953460909) (lf 12953460909)) (node (lf 131956429430928) (lf 5903633718300100444168) (lf 131956429430928) (lf 131956429430928)) (node (lf 974935) (lf 6272631663363885400096) (lf 974935) (lf 974935)))) (node (node (node (lf 1597573) (lf 3309863) (lf 7453367404769078444074) (lf 1597573)) (node (lf 6375596059) (lf 1026940571136852058) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 102259682246714) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 6051198665889813790732) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 80999653353768227677749252) (lf 9060401163) (lf 909834883848290372) (lf 80999653353768227677749252)) (node (lf 15369412773) (lf 1008892084880998428) (lf 15369412773) (lf 15369412773)) (node (lf 116561454579844) (lf 125351037157448) (lf 116561454579844) (lf 116561454579844)) (node (lf 127008828350631) (lf 7453367388276404027404) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 1053941275965161483) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 8486457131592242069548) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 8855464099248444571744) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 828755799991205910) (lf 16175194287) (lf 16175194287))) (node (node (lf 14564139169) (lf 116557292929096) (lf 14564139169) (lf 14564139169)) (node (lf 12550840499) (lf 8634085131775761973300) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 7969687068957837836296) (lf 48933972254741) (lf 48933972254741)) (node (lf 134156258083004) (lf 7453340377673756033056) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 7453376415266868084784) (lf 4630585349)) (node (lf 10625756967207516225564) (lf 1035953267681312868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362584112) (lf 8412697184591615311930) (lf 4362584112) (lf 4362584112)) (node (lf 123709823844512) (lf 7231799293808627335180) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 385035) (lf 981870490002604060) (lf 1071965570348154950) (lf 385035)) (node (lf 11208532105) (lf 8486511165991677591580) (lf 11208532105) (lf 11208532105)) (node (lf 98530627489893313900199942) (lf 1053968763756265544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161893) (lf 675621314945531924) (lf 7584161893) (lf 7584161893))) (node (node (lf 29139004465157) (lf 9328836662) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449485359) (lf 8855473077860397006892) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 62129386946608) (lf 8781559988681230073878) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 85232590957989897410068490) (lf 126453166161992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002839869819446395028) (lf 1008911876090232886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 747672311913824264) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 7674611236765148987428) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 936856486981271620) (lf 13221798021)) (node (lf 15101075617) (lf 7822194192156302082076) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 954868679890862144) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 7305631306099873546252) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433735) (lf 94567328710700) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 94562832269356) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 1080990361923141708) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 891813891221798932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14295408773) (lf 102263910219834) (lf 14295408773) (lf 14295408773)) (node (lf 16040583343) (lf 98961147363380) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 5903588682303826657288) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 7453250302382673575962) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 125353654517836) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293674) (lf 123151745384502) (lf 34088820293674) (lf 34088820293674)) (node (lf 5973385289) (lf 7231979435594699227144) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 7453250308979743342630) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 909818390502785062) (lf 548871)) (node (lf 8117288054694580748428) (lf 119855827861590) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 1053962166686400566) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 8781559980984648679432) (lf 14832853149) (lf 14832853149))) (node (node (lf 221195) (lf 3162479) (lf 7305793463174249873470) (lf 221195)) (node (lf 55528894275589) (lf 1080949679992520732) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412128323) (lf 126450682921032) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273482279) (lf 765688908775505932) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14026940557) (lf 98960878764043) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 1008900880974020652) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 1035951066443415638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666995246) (lf 936830093333495828) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14563942551) (lf 1008911876090232843) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607917) (lf 981883680853770292) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933443) (lf 7231799291609604079624) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 7305658338692754096160) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 3244331) (lf 7674755355251759988778) (lf 1597575)) (node (lf 10805829787) (lf 1080983766665396314) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 1008908577555415098) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018385) (lf 828743704692031500) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293082253) (lf 810733704162213916) (lf 972885278631592004) (lf 95118293082253)) (node (lf 125906229436549) (lf 1026906483658948636) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358554259588) (lf 1008926169741606984) (lf 125358554259588) (lf 125358554259588)) (node (lf 135805189808295) (lf 7674737324360576057356) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 102258474139659) (lf 12013707411) (lf 12013707411)) (node (lf 103915460010125) (lf 1008900880974135340) (lf 103915460010125) (lf 103915460010125)) (node (lf 360330306353922060) (lf 8855491123045232099428) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 16040943823) (lf 909828289865531414) (lf 16040943823) (lf 16040943823))) (node (node (lf 972878685320429716) (lf 5771952139) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 48384216432660) (lf 7453205256490795139080) (lf 48384216432660) (lf 48384216432660)) (node (lf 2015422) (lf 7453376406470775062560) (lf 2015422) (lf 2015422)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 7674755358550294872112) (lf 2483200005)) (node (lf 10805829789) (lf 1080989263955099748) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421881) (lf 8855473085556978401338) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 5903651734897633214476) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 1035913685531148316) (lf 111057654497354) (lf 647199)) (node (lf 12416589989) (lf 8855464061865049227292) (lf 12416589989) (lf 12416589989)) (node (lf 127007486173379) (lf 1008922871206674508) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960349040712) (lf 7969687075554907602964) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182836931262867980292) (lf 125351036895243) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228243495) (lf 98961818304564) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 134703731900490) (lf 14027448519) (lf 14027448519)) (node (lf 132507124990160) (lf 6272613645666841002010) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120407060603027) (lf 131948912115719) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 5100863542) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 7231916385199915925512) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260681) (lf 7969786163542802956324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3211601) (lf 936857586492899398) (lf 319495)) (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8486457142587358347328) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7453223273088327909388) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 94567328825388) (lf 1695919) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 1008900880973873196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1035944469373567060) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458493610) (lf 7453340371076686266388) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136348821) (lf 1026922978950807610) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605713) (lf 1008905279020531764) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 7453115184498247565320) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 909828290133966874) (lf 2023651) (lf 2023651))) (node (node (lf 144131132739452940) (lf 128652189450316) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 105016045559987) (lf 131948912148534) (lf 105016045559987) (lf 105016045559987)) (node (lf 15034163412) (lf 7305793433487435923464) (lf 15034163412) (lf 15034163412)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 972868785957175334) (lf 286739)) (node (lf 8117414157133615890572) (lf 125351037157387) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 1053965465221333046) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 972852292611670024) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1269899) (lf 3309935) (lf 7674737351848366751806) (lf 1269899)) (node (lf 12148056227) (lf 864776895194464284) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 981901273039798344) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 855785093665898508) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 954862086377865268) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 94563771973676) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314800843) (lf 1053967664244621398) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503516619794991923246) (lf 7453178242589612261398) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805747849) (lf 1035933474257109003) (lf 10805747849) (lf 10805747849)) (node (lf 16174686353) (lf 1053941275965440052) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 7969669054559328321544) (lf 14698586323) (lf 14698586323)) (node (lf 966744) (lf 7453250305681208459296) (lf 966744) (lf 966744)))) (node (node (node (lf 1335443) (lf 3178801) (lf 8781559999676346351658) (lf 1335443)) (node (lf 12819095707) (lf 1035951068658057312) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1080966172667084858) (lf 12953575611) (lf 12953575611)) (node (lf 53332622901328) (lf 7453151215494289850380) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 774698310208405636) (lf 864776899690758172) (lf 7969903275824812474438) (lf 774698310208405636)) (node (lf 10847144907794593103878) (lf 8265096193911231774748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 1080983764853276744) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108012517094375590) (lf 7969903243938975268876) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161207443) (lf 4832280583) (lf 14161207443) (lf 14161207443)) (node (lf 8707655931444491223180) (lf 1080958476085805100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 134699302060040) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 7453376400973216923670) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 123154362794056) (lf 1269787) (lf 1269787)) (node (lf 3557179428) (lf 102259413696566) (lf 3557179428) (lf 3557179428)) (node (lf 121510330671253) (lf 7453223270889304653832) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 7674755349754201849888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 8781560002974881234992) (lf 10000343173)) (node (lf 123708011454623) (lf 1053968765970890854) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 1008911876090298432) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 7010456379322219577356) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187975) (lf 94561624227851) (lf 130849266532446) (lf 1187975)) (node (lf 828759099600830600) (lf 7084360466799689891884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126457663250566) (lf 123151745466444) (lf 126457663250566) (lf 126457663250566)) (node (lf 60480320979018) (lf 7453205263087864905748) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14295408787) (lf 131950724382774) (lf 14295408787) (lf 14295408787)) (node (lf 11879702695) (lf 1035926877187260468) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1103500669115629636) (lf 16040714439) (lf 16040714439)) (node (lf 132506990543024) (lf 7969714100451206758426) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 120409073901723) (lf 116557292929100) (lf 120409073901723) (lf 120409073901723)) (node (lf 531454995955236886) (lf 123151745351734) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1777753) (lf 792708308187611144) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 7453376408669798318116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3342675) (lf 1071965575314260038) (lf 1368199)) (node (lf 11476967587) (lf 7822230220953321111580) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8265123235300205346880) (lf 13356277955) (lf 13356277955)) (node (lf 57181383442468) (lf 828753600296828940) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 2214731789) (lf 1008900883859898412) (lf 2214731789) (lf 2214731789)) (node (lf 129204361732267) (lf 1080958476085542956) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166948361) (lf 8412724220483030745172) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 882786897804951572) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632915856606773254) (lf 1080966172666970123) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124826914795126800) (lf 1080962874132201524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298454544) (lf 828743704423596040) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 7453376403172240179226) (lf 1859763) (lf 1859763))) (node (node (lf 17594132365324) (lf 116557561380948) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 1026937269984591926) (lf 105015911276715) (lf 105015911276715)) (node (lf 51683154083914) (lf 882780300064096264) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162391) (lf 972878685722574886) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 7969786166841337839658) (lf 1106053)) (node (lf 4228128799) (lf 128652189450326) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1080989262411497526) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 1071931485487693832) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 24740957921293) (lf 3219847) (lf 8781560010671462629438) (lf 24740957921293)) (node (lf 12148121765) (lf 8486367050803601473564) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1053958868151468104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427854647335) (lf 101164465848332) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 26391299260428) (lf 1080958476085723180) (lf 26391299260428) (lf 26391299260428)) (node (lf 1053962173398212746) (lf 8855464095949909688410) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192090799) (lf 7453223278585886048278) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563844233) (lf 1080969473014235200) (lf 14563844233) (lf 14563844233)) (node (lf 3691421747) (lf 8486484157588052852788) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 5903651732698609958920) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 909828290536620064) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1089541) (lf 3309873) (lf 101166881767472) (lf 1089541)) (node (lf 53328528777233) (lf 1053965467436007520) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 123709890961617) (lf 666609717644263436) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 253969) (lf 954848891969896476) (lf 936857581124190278) (lf 253969)) (node (lf 15503581351) (lf 1008892084881113116) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990211) (lf 1080987063388209224) (lf 47834057990211) (lf 47834057990211)) (node (lf 7047274597) (lf 936825695286984716) (lf 7047274597) (lf 7047274597))) (node (node (lf 1220629) (lf 9328754742) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 8634085127377715462188) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1103490771094913056) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 891795196571336726) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738740763) (lf 125351037042699) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740197) (lf 105558217064502) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 7305658325498614562824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 936836690403262496) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 8781623053369664536624) (lf 11074117765)) (node (lf 123705863938193) (lf 1080992560946429963) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 954868679756578880) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 7969687071156861091852) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 101166882275464) (lf 8264952087519248678956) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 1035951066443415628) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407546245323) (lf 828753600833699860) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10537312389) (lf 102263910105146) (lf 10537312389) (lf 10537312389)) (node (lf 12819226795) (lf 864790089333997620) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 134704133898320) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 828753601236353050) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 119856096297036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581241) (lf 131948912115766) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 936849886690279432) (lf 6510288983) (lf 6510288983)) (node (lf 3326221) (lf 909817290991157284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3342681) (lf 111063023288394) (lf 9740205138888510980100)) (node (lf 12013887651) (lf 85766739247132) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 8781397853597086302220) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288473609) (lf 1080958476085461003) (lf 3288473609) (lf 3288473609)) (node (lf 102816082649251) (lf 864785691287486508) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874249) (lf 8486529211176512684116) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 891794096388620308) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 105558217064459) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 1035926877187440692) (lf 132503030849709) (lf 132503030849709)) (node (lf 123159329751184) (lf 7674512142180183867400) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 7969903251635556663322) (lf 2007253) (lf 2007253))) (node (node (lf 103914386186389) (lf 1008922874092453972) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221098) (lf 119852807929910) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 7674737322161552801800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7453340380972290916390) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 891803992664358950) (lf 286725)) (node (lf 103914386137229) (lf 1035944471856726100) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559227) (lf 131948912230454) (lf 12953559227) (lf 12953559227)) (node (lf 120410617757850) (lf 7969903241739952013320) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1187977) (lf 3318163) (lf 118759604682840) (lf 1187977)) (node (lf 55528894275619) (lf 1026906483658768412) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 119852807848008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820014244) (lf 7453250294686092181516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 954857684640268332) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829040083011) (lf 1026940568519524438) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929839) (lf 909808495569223700) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14563860629) (lf 105558888153099) (lf 14563860629) (lf 14563860629)) (node (lf 11879686289) (lf 8412670159695316156468) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 6051207670890045292552) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 7305649331493499338784) (lf 974903) (lf 974903)))) (node (node (node (lf 1138823) (lf 3326247) (lf 882798992432857130) (lf 1138823)) (node (lf 4228112407) (lf 1035947767908483083) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 954865381221662778) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 6124985642184786214924) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 81000833945388945089052676) (lf 123154362793995) (lf 7969930296323065118788) (lf 81000833945388945089052676)) (node (lf 15369281669) (lf 1026906483658915868) (lf 15369281669) (lf 15369281669)) (node (lf 125357547602052) (lf 126450683002952) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805726941383) (lf 7674728317161321299980) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5570256915) (lf 1053941278180196404) (lf 5570256915) (lf 5570256915)) (node (lf 97318390243469) (lf 8634031084182186917932) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 8634112177562782056544) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 7453250300183650320406) (lf 16040943847) (lf 16040943847))) (node (node (lf 14564139145) (lf 116553870278667) (lf 14564139145) (lf 14564139145)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547396) (lf 693629116385280008) (lf 48384216547396) (lf 48384216547396)) (node (lf 16577847487) (lf 7305793446681575456800) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 7674737344151785357360) (lf 1409392645)) (node (lf 87046201075363972919820304) (lf 1035953265466703883) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584096) (lf 8412724206189379584058) (lf 4362584096) (lf 4362584096)) (node (lf 123709823778976) (lf 7305586270103599759372) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 647179) (lf 1008892087766876188) (lf 7969930299621600002122) (lf 647179)) (node (lf 12416589991) (lf 8855446047466539712540) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 1080990361923141704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 6272586620770541846548) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46731190509573) (lf 119856096297014) (lf 46731190509573) (lf 46731190509573)) (node (lf 3154468903) (lf 98960878780468) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 134701315325990) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 936831192845123606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 128651921014856) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857884217955877012) (lf 1026926274868150326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 7305676339897124077576) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7969759141945038684196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3260747) (lf 972885284000301124) (lf 1105927)) (node (lf 123708011454609) (lf 8412490002516081475612) (lf 123708011454609) (lf 123708011454609)) (node (lf 869298094524989600) (lf 8043735284817523802176) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 7453205258689818394636) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695879) (lf 94563100622859) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 94563100704812) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333745223) (lf 981901273039814740) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207851638955) (lf 909828289731313684) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14295670933) (lf 981886982677020730) (lf 14295670933) (lf 14295670933)) (node (lf 1450033) (lf 954862082686779444) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 6272523563778688778248) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 828759098794573850) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 126450682920971) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293658) (lf 125351037075510) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510288969) (lf 7305766411889671651336) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 909818391173873702) (lf 155659)) (node (lf 8117414157133615939732) (lf 119856096297046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559221) (lf 1080983764853276726) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 7969930263337716285448) (lf 15101305045) (lf 15101305045))) (node (node (lf 352267) (lf 3244399) (lf 7453367415764194721854) (lf 352267)) (node (lf 10773132750418740527108) (lf 8264979100320919928860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021443) (lf 128649974612040) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 765688909446594572) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10805715081) (lf 98965375221812) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 1026915279751938092) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1053965465221333078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 972858890352525332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416376969) (lf 1008911878976176192) (lf 12416376969) (lf 12416376969)) (node (lf 132503030833297) (lf 1008905279020646452) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 7305586267904576503816) (lf 6107619411) (lf 6107619411)) (node (lf 7986815065) (lf 7453232291282698944544) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1204363) (lf 3260715) (lf 7969903260431649685546) (lf 1204363)) (node (lf 10805829783) (lf 1026943867054456839) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 1026922976333332538) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293049477) (lf 85771235541020) (lf 107759119614020) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 1035913683047907356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1026940568519524424) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 891789699013197836) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14161191059) (lf 102263909990454) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 1026915279752052780) (lf 130303739076749) (lf 130303739076749)) (node (lf 43985633099788) (lf 1103464381204840456) (lf 43985633099788) (lf 43985633099788)) (node (lf 16040943791) (lf 101165136936982) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684649324680) (lf 119855827861576) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 837768498751226002) (lf 8634112153373526245428) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 7674566185375712411656) (lf 119311307530437) (lf 119311307530437)) (node (lf 1949886) (lf 7674737335355692335136) (lf 1949886) (lf 1949886)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 7969903263730184568880) (lf 4630683653)) (node (lf 123705863954589) (lf 1080989262411497483) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 105558217130048) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 1053928084040663068) (lf 972891875701358672) (lf 647215)) (node (lf 11879620745) (lf 8634112140179386712092) (lf 11879620745) (lf 11879620745)) (node (lf 113263053914246) (lf 1026937269984591948) (lf 113263053914246) (lf 113263053914246)) (node (lf 1925227) (lf 8781343814799604269076) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 126453166161974) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449468967) (lf 981883680853508148) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 16443179112) (lf 16040730831) (lf 16040730831)) (node (lf 132507124990128) (lf 828750302701420570) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120409073885339) (lf 131950455947336) (lf 120409073885339) (lf 120409073885339)) (node (lf 65424633159703) (lf 116553870278710) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 7305703361494888349704) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 909828290805055524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3244369) (lf 972886383511928902) (lf 581639)) (node (lf 2885984291) (lf 810733698457960476) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 1008911876090413120) (lf 5570601027) (lf 5570601027)) (node (lf 57731139264549) (lf 7674584201973245181964) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 1026915279751790636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1053958868151484500) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062978719843958954) (lf 7305793440084505690132) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117110136283269) (lf 1035930175722176523) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446957) (lf 1026919677798449204) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 7674476113383164837896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 972878684917268506) (lf 2023635) (lf 2023635))) (node (node (lf 17594132414484) (lf 131948912148491) (lf 17594132414484) (lf 17594132414484)) (node (lf 105016045559979) (lf 116554004594742) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 7010555475006696325162) (lf 548883)) (node (lf 1302559) (lf 125353654517846) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 1080987063388209206) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034767) (lf 972852293282758664) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1400971) (lf 3342703) (lf 891817186803892286) (lf 1400971)) (node (lf 15369281699) (lf 864776896133988380) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 1008922871206674504) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 882806691430170636) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14027071633) (lf 98965375336500) (lf 14027071633) (lf 14027071633)) (node (lf 26391299309604) (lf 1008900880974053420) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314768067) (lf 1080989262411497558) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 7305631311597431685142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12416458901) (lf 1035933476740448320) (lf 12416458901) (lf 12416458901)) (node (lf 132504104607889) (lf 1080962874132316212) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 675614717204676616) (lf 14295916739) (lf 14295916739)) (node (lf 852056) (lf 7305703374689027883040) (lf 852056) (lf 852056)))) (node (node (node (lf 1597587) (lf 3211569) (lf 936842187961401386) (lf 1597587)) (node (lf 12819095703) (lf 1035951066443415563) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 102260353368122) (lf 12953575599) (lf 12953575599)) (node (lf 53332622901280) (lf 7674512144379207122956) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 774704907479523466) (lf 85771235688476) (lf 909835983359918150) (lf 774704907479523466)) (node (lf 10847144912193109417990) (lf 8412670146501176623132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834058006599) (lf 1026943867054456904) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 909804097522712588) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013756563) (lf 9060286518) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486540) (lf 8265123224305089069100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7674737329858134196246) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 123151745351691) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557179412) (lf 102260353220662) (lf 3557179412) (lf 3557179412)) (node (lf 9003002018649834406084) (lf 738665112659066888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 7969903254934091546656) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 7969930285327948841008) (lf 11074084997)) (node (lf 10805813393) (lf 1080990363466727526) (lf 10805813393) (lf 10805813393)) (node (lf 106115691323553) (lf 1026926274868215872) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 7231817308207136849932) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302673) (lf 94567328563244) (lf 1302673) (lf 1302673)) (node (lf 101166882275492) (lf 810742495758942252) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177349128326) (lf 125351037157452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320978986) (lf 7969714097152671875092) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 99516339626131) (lf 864793387331960843) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 1053941275965177908) (lf 12819243183) (lf 12819243183)) (node (lf 1071971074416656582) (lf 134703328591940) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974947) (lf 6272631660065350516762) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 116557561364556) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 125351037042742) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 882806691161735176) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3178841) (lf 936859785516154954) (lf 1630343)) (node (lf 12013838499) (lf 8412526031313100505116) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 55531914428452) (lf 7305658327697637818380) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 3288473613) (lf 1026915282369413164) (lf 3288473613) (lf 3288473613)) (node (lf 102815948431523) (lf 837764093523214380) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 8486511196778003169364) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 7453376399873705295892) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777031044682629126) (lf 1080966174479351866) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11216124835161333678096) (lf 98961818484788) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353743) (lf 7231790284410349322248) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 7674737332057157451802) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397525) (lf 981901276328181844) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 1035944469373550646) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154083866) (lf 882780300735184904) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211543) (lf 101166210596902) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 909828291207708714) (lf 1138821)) (node (lf 6375612447) (lf 131948912230411) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244527) (lf 1053968763756265526) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938767) (lf 5534689831825006821388) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42334217707533) (lf 9328574471) (lf 7674737355146901635140) (lf 42334217707533)) (node (lf 11611185285) (lf 85767007830044) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182403) (lf 1080980466318344264) (lf 125908377182403) (lf 125908377182403)) (node (lf 4353927054535982596134) (lf 7305766414088694906892) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1543675923) (lf 1026919680415924276) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 954857684774584364) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173196812426) (lf 8855473103149164445786) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 828753600967917590) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139157) (lf 9060319304) (lf 14564139157) (lf 14564139157)) (node (lf 3959857203) (lf 8634058110177997701172) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 972878685319921696) (lf 1941725) (lf 1941725)))) (node (node (node (lf 872488965) (lf 3326257) (lf 7305766433879904206896) (lf 872488965)) (node (lf 53330676293661) (lf 1080987064931844192) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 8486457139288823463994) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890896033) (lf 8781316788803793485836) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 385041) (lf 954848892238331932) (lf 972886377472131142) (lf 385041)) (node (lf 1035923583015338118) (lf 1026906483659030556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151012419) (lf 1035953265466703944) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584161895) (lf 972854492306014220) (lf 7584161895) (lf 7584161895))) (node (node (lf 29139004465171) (lf 116557561364534) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 8855446056262632734764) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1103492970118201376) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 7674755344256643710998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85231410240267290920763402) (lf 125353654517832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 954868679756480566) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 7453232278088559411208) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 909831590682116158) (lf 13221601413)) (node (lf 123708011454621) (lf 1080992562758418538) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118384) (lf 1008911876090331200) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772459235) (lf 693631315408535564) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433739) (lf 864785695783780396) (lf 1433739) (lf 1433739)) (node (lf 101166882259080) (lf 8412526040109193527340) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 1080987063388209228) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245291) (lf 7453232284685629177876) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12147990677) (lf 102259682131979) (lf 12147990677) (lf 12147990677)) (node (lf 16040452267) (lf 864790089602433076) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 5460866824533992112136) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 7453232287984164061210) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 123154631229516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 116553870311478) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 972878683709308936) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 909817291662245924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3162463) (lf 1071967774337515594) (lf 9740205138888510980100)) (node (lf 15235113123) (lf 85767007682588) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8855464081656258527296) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 6494019602851450667020) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5435957257) (lf 1080958477897957420) (lf 5435957257) (lf 5435957257)) (node (lf 129204361715875) (lf 7822284272944942678060) (lf 129204361715875) (lf 129204361715875)) (node (lf 57730333745161) (lf 8634103163766457532500) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994218402152620) (lf 891794097059708948) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86871553228934) (lf 105562445021248) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953460911) (lf 1053941275965358132) (lf 12953460911) (lf 12953460911)) (node (lf 131955422773392) (lf 7969660047360073564168) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007221) (lf 909811793433018394) (lf 2007221) (lf 2007221))) (node (node (lf 103914386186381) (lf 1026937272333533268) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 123151745466422) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960977617098) (lf 7969885227341442498568) (lf 120960977617098) (lf 120960977617098)) (node (lf 3326231) (lf 7674728331454972461094) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p39754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc255528b825600ea944c22f01dd4a1e01c84aaa3a7474c17950ff812e43fa942c5f30ec54a0e03682b48fcb1f94068521580da4852940c06d079a467a93fc1190a9a03ba93ec26d056549ee1bf80eea4f30e0407752778886090293ac3cd22e149ce42a87c6a4e3462442b526f800a49b6034807aa4d71b4c3b1523f88e248fa8cfd19f01a149a61a39170a4cf0464931526590ae218e44e8862a4c7025c1a980ee8a3b026428e526180d203443ef889b0f8e01fc0039172871f0e3c077524380d2490a8d0c0d1234205da921d2430989148604c8520a4bf01d41aa80eea4bb13c42b7525b8106472c12452558446023492a4a9588862a5292cc00700f5495e1e6917ea4ab04941e691c6a4a70bcc00a81bea4a34724416524f81fa14fc91b524b8a6e01a4238924aa49b01a4925c4e5098d492607e85450d2a48da923c86b0ae14916086833aa3e701a4021826f23e60bca921c00900f91fa63f480d0a48301a40bb523f8da2143a91ec0d701ba02ca91dc41d0481445e3189116a4734724437523789d61ef603487bca46b0c3c1b9523387c61d8a918c7df01a117262e48762a2e745cc15a5219879a4862917c0fd22fd48b62d984a4a44701a4911522ba39220e2267c475099d48a607d922780d2020a912c5d70485488e021807aa44303ec1a0917ea43f01a48c951e380d2478a90ec44306ed486e3188574a4330d348bfc069235a221c41282b3002a001c8bf51ad80d21f3c3fe91aca33f467c15b521783c6090a423c893108d48560928221011e0f841e681bf240a484e8d18804a30f006c06891870f6d484644388309093088c046884890a32264428485f9096217a424c42b037e2124907c887101148363f080d0a22f03442ba91170fbd482e8e58240a41301a407980a500fa481e8e487d6a40b04940ba52038b1e18542fb42ed811e0bb2900d1a3102147fe449882ea3fb21cc42587dca3f702948fcc831110e1f6a8fbc09302160c9c8df51f584ca192a8f9c831003647c644387c0a2db03448b6807ca3df468c41651ed8fce03428f5c39f076d44c6414913106e547a613891bba37645c28f3c8990f9601ea8f2c3dd08bd478e27b804500fd478635e8792a33304248cc51df873e0f9a8eec54f01dd476e1b382dca3b3041c42c516b81ae03748b551d7873e0ed28eac2ef23a703448c3882aa3a3226c41451cf88820dda8e6c8991041472e40891c991321f2a8e1c06d2385471e03580d1234205ea8e2c82b23520dd28e1c04100f51f5644e87d4a2df45bc1ba41bd8fbe20a406881bd05e5470608691bf80ba02c28dec08f00da09c48d891bb85de207c8dcc89d1055467e8cf8820a36f097c233519b80da46c242cc09300a602c23e1ca6914f20a2c56447b5903a20943da87c30f8e21748cd47e38fc603423dec0d10fbe1f8c3da87bd0f8e21648cdd19b00fd46d644c8858a36720748d8c271056946be23885cf099546b603d800502e946ae3ea91a9913a20da8d3c099234b152c077519da33a03428d1c8990ff146863fc919f91321f8a8cec7e5224a05d241ec7c31079466e00484c6a333024c100916aa32f226c3fa47b980d61ee28cac06b008603ec8c9c07b232303448b6d16d0f8d463e4498806a26744cc1b9517ba2f620728c6c22102e9462e44d881ca31322744014855913621528c3c89d0fc146164068242a3070904068916d1019077604a81dc8f73049406887df0fc21f8c3da87b90f7a203440187f90486070430a8176a3031fec4498822a2ff05d403d917d8fea45ee44d87c6a2f3203c3f6c89d0fd945de3e18824a2eb194436a5173904a03443e187e683c302540f0517184e20aca0f0c13103c145be068883522db226c3ef516b80b602c28b4c2a52275459e04a81e0a2cb1c7c3d551638d961e428b0c7830d861e428afc367088945762ee8794a2b7045c1345159a23e00ea8abc25702c2083a8a8c40922a1455611f8446a2a715643a6515187b6453e3be83a502ce0f0a8a6c25f0c950e5e1ff840107560c121c1c397070603ba8a5c4130f4945261ae83028b0b0d6c182457b8af6036c2c251478b12169a8a2c021006e129213bc27704ea100a8a1c3ff0806450604b827506ba0c12191c27506460c0a89fc43507fd445623e9114a27b02642a8847d0a4144ee3bf83d7081e0f0289cd1390d8a1af4672513999c61afc6705137a26e383c2718dfea26f44ac70984e71bf944d61ba9133903a44c644d8834a25f102c201484191362102896c4110f4944ae27c84e11c0544a603b84cea24f216c892c8930ff5448e20483a50781448607080e70075447e13b82790ef1447603b8551099d21fe44d887ea237116c08a8398a23315bc42a9117913621aa88ac0990aa21462889c63f0f4944463bf82a50d0d441e04c8477220d443e2a6910d80ee11d4268510b8a9a160a884c0710a9a1342883c54b0a3144162a684cea20714242fa51018dbe43fe1af8306a1fb09ec18150fb8a121b6287cc7310d5d43de28485f8a1eb1aac87050f38272076a877d0ef19f643c62ed8d10a1df17742f18cf0a1db1e1c3ca50eb8b2e166401d50e98f2a439e3ad83b4a1cb0dbc3a250e3874210741f250e184f60d6c15f50df8c2a43762c785f4a1b7436c2ee85df18a9436e62985e718dd436686c8bd10bce2ffa86cc5dd0bbe2f5286bc36f062d) (ReplayFast.packedGroup 6 0x399c0f48ed4a3f70b4473651e9811e0f841798831110e1f6c4248005014943761a190dc90b321640c78f6c90b309c4047834307c20bcc42c88490242063c8ddc1831dcd46a630b907a90b3041c0f18859061a063c8d451b39f3a079477351a99056227441b83431f3a4376080844306e52126047822307c24a7c0df47f99fca3d7c0c48f8f088604041f083430ff23fc2412c6312019200e0478813101e224c44e882f1006494a3fcc08f05a23f04137830f22620bca3f3d1a9105512c68fd82f08107020c2588ffd2082408c798905f1ee21f9c7d281250442023441281010ff1209618782d11fa11fe6138834100da01c417791bd105a20ac3448899113a1fe43f0817701a2130c29a84d521251fee7e882d120bd1f9e0d0905e896312c47b48fe920363ca404683e1069a09c4179882d0abb22643fc880689630d0c25887fb10923d947938e87011a088c09283cd0aba3f0c168901e8abb03dc036807104da0c5402482b3104a2074443889b0fce1f043ed87fd106a034400d80a902f60dd423484bd0aba40a4882902c90930d0c047827110923c5472483e105e620b44158899113a206441088371e5a0c4407b827100da0b4478e804923620dd414886bb1e8521261e68271011e01b41a188491cb60c448dd4849879a09c4047806d06860f8495547fb86863f947af8f211cf2023c11183e1024a0c441788831110e20240df81e703d23e3c0ca8ede896312c44248f651e4e0f3440387fb1126208c1a1901f00da0b4493e8fc290930d0c4248f15079a09c4047806d22e2208444c882d05de0c3c7ad82d11ed92126138808f00da0d0c1f082f3105a20ac44c889d104220dc424810124ea3cb40d08f18909301b41a1917125320f340d082d11e323c742219234900f088c03683cd240912c67f28f5f1e42088c25881011f1e068c80588071e4204941f0808f020e0d0c17982f1237e09bc1b681e31f8221241689298900f0494035882d11321fe40bb84d78b8a4032267c2d11fe112c6790812500d6088c7f283e1011e041c1a184b103c646fc416882b1062226444e88870ff21f84404817701a207142c7861f0be912c6790812500d6088c1f0808f068606fc40288071132224c3fc882f240a0bcc94c826f037b0b447e04083896243747fe90411ee2408c6f48f3120be46cc11080fd04e202341a0806d09ae06f4776805b044203f4138808d068201b40f182011f4a1fd404184cf021a426427e909a8feb049411080fd0f8e1f2c44d88990fea204492090df0485133e07e8083056a0bbc415889d0fc2203c41b80d104860dd429a862b0abe1cdc2c19098856b024c18680b4837b049407e8271011a0d04036804123861f1c44d87b3103a06f400d82b50a6a11a425f909300ee133a8d9c22101fa09c4046834100da47a47d292a103c6135e26b91bd05de1a24416882b113222743e587e1106e01ec04180d106ea011425c92a489af024c186830f1fa2017405c44cf80da133c26b87c70d12226c8d944cf80f60114267908ea5430494110808d00da07044028803113222743e587f910421f84407807b0106490415a80d10486011425b86890abe4a8a8f4c125044203f4138808d068247a4177882d11321f2c8e181971dd947a608480fd011a024c186830f23323f44776805d238602c43e381e3113620040e051e7811a4a8286ec4b123ce3fa47f28dbf1ebe3c841a1808f07c2088c09291e9038a06fc0f190dd1f1e110c953882b113a210c21652a781fa01a4047834305e646fc003810d201201ec80787cb0e7e226441c921ca1bb078c034808f068604248df882d11321fe495390dd02ed4a9e07e8069068649628dfc08f01260bcc178826f061a46fc7e05259905a20ac44c889d0ff21f849538176a3d303f403483e1011e0d0c40288071132224c3e5882f24b20bca8f3c34d23ce4a641e68f151e523644793808d04460f8413882f3105a20ac44c889d0f96210c8f48f19245f110c21651e981fa065c8e18ec2a3cf0d348f38da11ed23c5407e822722fd479e1a6806d011a4ab4111834d245e406a258c4b123d24a648f38fe91fca36fc7af8e790686023c1f080fd007e0c441788831110e1f6c05281e703d23e3c954c1971dbd479e1e691e71e2947a625891e90962023411192a91fd23f946df8f211cf20d0c1f0806906220bc441688990ff24812954c223011a01b41a692a91ba2406c7948e9107c209c409280f3007e0bcc416882b113222743dd88210fc2006c15c80d1256711a425f86890a6a4ac682292af80ee135a954c34d00da023495492ad87c209c4955c2f3105a22644109170a5530d34111922fa45e3c9a422d1a310894a9e30f80d089633ff48208f71204637a47988ea100da0d04046827101fa0884092803f06220bbc8de882d105620c43448899113a221c3dd87cb0fc220dc3ed801b00fe03441ba80a9091612c4952c5612547423c849910f213147a67af8f691cb63d94036834d01160c448f452a1838a4a7e8ff82f2a45f48bc6e4529d8e321eba8ffd1ff100d479e046806d069a0f347948d911e4e392407e83e104e200fc17991e71059483e9078824a5371e8c22f52999fe24a5e1e68f2c90d3212c434529591362002899d17105d244ca949c899113a2064410883705220ad4948c6bb06e947c600d91f110494a3e08f8174a51b)) (q (ReplayFast.packedGroup 6 0x484020926d0f8e1f243e6929511161fb440981c1029e090c2c592598c2e17d20dec4cf0379495637b8336a44b012413791f9814a47e417741bd9f1e3fc410c818f0336069c7908edf201604940f281bd02020cfc187826f009a0bbc416882f0fde468c409814f244a05da926c08f061e09bc3fc46c78c3e05da267c07f0d8e39e407b8311083649347e091bd1dbe07a402380a50fae4724267926d1b7d493e8be926ca49b03dc1888239011e09bc924c4470ff1490623d84790ef148fe02e832f016948d6112888aa35b46b487e9211224a0bbc3e6800724d948be936917d21f91b1e7f8922f1b7e03f436392a91f820174084818b1e4248d491ec1e3016548d60208121044249b43e387c9232e1fb40ba814d24630e741da46c781fa0cfc021830f04de0bbc41691b92392206441b807d05220dd4363900ea45f06847f85221851e487640c882ca43707a48e0520b822e15f28c8d19124a548262b3852aa3e7162c24885a6a387065c77051c1824221228dec1971fe146c61149258a26701b489947b9844a1ee23f0c0690fc11fe619f87f8a2e701b48b9519f80da467a8d7c08f23e54656048924ea31b0d0492447b580de1ed28b8c21b232921261a48848a2af03fc92e514f8a76486a8a4c343243944c6048923ea25715243145123869a495288ec541235d442e0459208a20b086c947489d80ee49fa44dc21b2481226610d9220912f14e49264895868e46f2449c4fb22550206034808080fb01a403e41bf811a06fa159c06d056502a604580a885df023c17741c1811a07020e2c08d0389131e03784c6814b022c052450d81221432262c06f0989132e03784ca899301bc26441c3811a070a15cc06d05710ade03682b682f701ac0bd417780d605da0bcc06b02f105d603581748a17024428540a78116029a055c08b015522362b4852a85e7023c179450f8122143a178c08f05e11eee44c87ba90f3226443c4819913220623f7c8990fdd222e44d92308f67226c3d9486191362232425c89b10c1164e42585929113212c44b48879096222243ec84b10f921ce425887290a7212c4294885910e225243dc8871115206e443881a90eb224c442484f912621ea409c89310251ede44e87b6902f227442747c5913a205a2c9c8750b25006e3e2801a8f831f0400d47bf8f7e006a3ddc7bb00351ede3db801a8f671ecc00d407b81f601a403d442b87c2088c1a4842aa20301b493450fd824a01ac8c650f58c26455a2b1c2190ac543ce02f923ca1c310248a74585812e1612820c09722910c8e04b8322908701dc88248318226442a28cc0990a3102e604980b8816b024c05a46818ef61a021e2c77f07890f1e3bf83c6905701d487a451b8132146a28fc0990a3d0afe03a82be8617025c1854303812e0c0a182c09706090c1e04b83069053025c87e4309812e0c222dcc77d0b71207604b910082ff01cc0bf40b3812602ca058c093016102de04980b68cff1dec33f46878ef61a1a341c77b0d051a163bd86848b7f1df42df45bb8efa16ea2dbc77d0b6d16f63be85bc87871dfc1e143c98efe0f221e0c77f0781202604a90f283b702540ed41d9812a07620efc09503bd134e03b84d289ab01dc26a48018efe448a258c47d2239083603a90e081070d948ee407f810601fc7fe9041041a3e947b89023096237a40688eed030a417a3fcd13105dd0346080821904e202341a0806d0242079402091c30f8e226c3d98801103a006c06885628963063c82f420d8316417a068c1c1236245c432a859107c61e243b1407f8106083406887f90686202403f8f5f1cb63d947a9808b062209c491a407f844612c4036807f1b923a1c7ca80fd007e110c0f3807ba41601ea258c08d06863f946df8f8f1cf20f8407e81e7007e0c44258480989a206041a1808f10123b2c7af8da11cb609c418882ef0f9720b444c87cb24a5202604781810686088c1f0880904e20bcc4168899031649d2410cd7b03d235b2404c08f1cf23b7c188812103d20bc48ff81be81a3020c06887f99ed23fa480d808d04460f841a6827105e620c444388092076062c7cc8563030a3b8a2b1c08d024207940df40d1841a020c0688f651fca372411184d11f2a110c2b18ee1030a407a3f0c63309f6496a3efc6690075158e07e81e52416470a268c18b203d034610680830ff2134403f8da11ea6034476581851ed901fe138808f068601cc11183e100fe0bcc415889d1086158c0c2922f1f39158e1f08223068648bc76a44d1868636fc7af8f8f01fa088c1f0844324fa3b7c0c28ff081a3110c10e80fd04e201b404783430126470c3e387cb113622643ef8829102220e406882ef0492090490e830d061e158c0f18f5b23823dea03fc343011e09c41f082f3105622743f0882d113220843e587bb044601b4090884903ca36b407e804101a246c400d807f0a6a1a2423484b509a23eb293ec1e5100609023fcc08f0686083404187f904e2062c0c09275113220b417983e11ed949d63e58ddb1dce494e07e91c290b3104419947f98106062c7f8420d810608340c7903a841b020c3fc885924a5082e10687a30415494e0c7901ea3d301b44169293105521661a1808f04e2062442c91e91cb63d4c188923585de20ac44e883721b947a61388343031e3a647ce80f70622079c8f45205a40a079c0f28e34a40b) (q (ReplayFast.packedGroup 6 0x1cfc30d51a980f2123a7dbc101238a4afc83b44cf80a60cd40de82b5099d381e2d2814e899f040410c827100da0cfc04782ef105e46e48c78813241a3b9c0f28121048646a40e0448f866a040410c81bd04e201b419f808f00fe123c7db80d901ae041c0868e05033e381c31992a923da222c908880d05e6133c1244fb780fe06f419a848f0432066c0cf8fb71c0d473e8f6921125953ede0c28d91024a016c15a8271067e0bbc41691a32549186e18791c4891f0864138833f091e041c0868d7b1c0a079409092d71f6d123e080827100da0cfc04791cf1af60794090848f1b6a017496f92ca8c2f186c30b92e182ee484c0e052df843220bc8dc918f102648340e08243257b185c70451cf84e20cfc029818f034e4b2c080821900da0cfc047882d105e46e48d191cd231e204c906919b0a6a1a248e781e50242090c0e08617091e0b447ee51cf9e063b0c09281770b8e135477b4f059e0214ec7824fb781ae0364080821900da0cfc047843f0882090440692a911151fe641e91cf25a51f2e95e843e866b06f4138808f00fe106c19a80fd0f963edc3fc52db832e3a6296cd26d007e3a62969c27123a249f6179926987be10fa7dbc7cb066a03f40de8271067e3edc0cb8e99062200fc93446c181fa09c419f889505de471441686c124f93ede3e58335037a3edc07e827100da0cfc047818b034a3bc41888e351c923ad4090804124a608843e3888b232e462c3d9853502ee466c23485c725a31a249578eaa9de309c419f889505de1a2441691c91de13ede138833f1d323b9c188925324a20bba3e5c7cb066a06f49698f9d258e3e2402e80fd04e201b419f808f030a3c64110819f1f6e4b6c18680b5021a3ed427d92d9244e1f1c8e892d105e54b767d68689255d4b66092822109f6489c3e39197252a222c0bb92d903814b6e138806d011e22541778689105a46e48e4920d244e14d427484d51f594b6630f8fb8a5af0f7c8ffc1bf23fe0bca96ac3df037d4b4e3e58335258e3e2402e80fd037a09c4036833f011e3b54090925300821f1c3e491d10fda0bbc179830d25824b460f181b70162222c0868fb50a763ee23e5c335037a1f2c03f52cfa39201f2964c55522191f2e3e5805d25924b36100810901654b2696487cb00ba4b1c0848271067e3b9c090925300821f1c3e491d10fda0bbc179830d0162078c96052c98f9601740848271067e11540cb818b034a4b2440f91b925970ad417752c9a58e042411880fd04e201b419f808f23361a2477887c70f9247443f682ef05e60c341ef80b1087e078c1b292c90242010496052c99d863c24110888b0a923c12778c0fd24a6489c7788f0309f613a4780910f1ded1f2e9638fcf258e042407e827100da0cfc047819703164b143e58edb1e3a078c186812124a6010411080b10f8e1ecc445802500be462c29a8fd3233611ac34492af1fa93bc607e925324da011477852c781fa0cfc1879274a58b09c419f87cb061e3b6c090925300821f1c3e491d10fda4b0e17992c1a3ae05323e5c0fd04e20cfc93a82ef0f963b6a95fc73f20f94af61b287a8a54f432c34a90b4a49341f434a906a866b0cd407b92491cce4a9c6b652b988d6131a953c0f703423a62924c335020a02f40de92491b5a3ed49538271067e023c18782ef105a3e748d1806d0336063c0d38ed51e323edc090804d02ee1eec2e3846910863eb2924c0f124920b6402e82b5037a492405e8271067e0bbc41691a32572376a95dc7111c194ae60cb8d7b0242062c0d28d91254a381a95bc54d255d49260ca805301e20ad492481bc9a9b35343d252b580a602ca924c271067e0bbc41691a3017a06240d181a11dce3cb483c81211bdf05dc3fac5c520f50cd60de8271011e01fc20d87f5066a1fe6733831124910cd6138806d067e023c3fc8d6d062222541778689105a48448d187db066a06046c88221024a05dc8f684c30a6a37ec957846908ea1f040258dee866b35b441083351af51fe620d87f905a23a641888271011e4922956c3652557155407747f9883609c4223808f249a1fe41888e6c866b011c0524331866a1e8419847f58fea4aac6d6819b1f394aae0ca81971bb51fd60de87f5255636b28e2c33f238a0bba955ced502424aaa953d2a71f114aae0298107254e3e2491e848ea54f0b447ce448f84e20cfc1878895091e0bba3fac1bd0fea376c6bd8109254e0c341878db500ba02d2954c53b1c114a9e0908271067e0bbc41691a3031606946c88e0704424a960bb85c51c11123e138833f105a20643f7921100da023c02691e9091d1fd63fa830d00a64a8e08480b4906f44048c090fc8feb01fc0de8271067e0bbc8dc883706ea068403881090462024c3fa907c891f01343e08291029e195424786728feb1cfc39d9077010641fa267c3df088210fa0dec4cf1f1e040403f81bd1b7e1fd473c831103ce00fc950c0a5253f496c3eb47f58fea3fc293ed1c9244d496e8e4926ca35b08640f2804100f51fd6080833f0836496c76f805b030a3c840cf900b235a49f418687f503c602e28d6c219235a4a7c3e3927da4fa489a94fc125232e474444d82f10f160f8c1e85293821a02d2947c4fd201d49fe23a84a88feb049410c87c7252a1fd40e0527d89fe403a93ac26f008649a6177925da4a249b292dc0690202086419f808f03ca) (ReplayFast.packedGroup 6 0x4b020cdc32d00fe06f41a0832f0202066c7b28e5b04e20c44177882d2392186c0808f6504e20d0472d831105de0b447ad804923d23e020cdc19b20863a1c01f81e70432040420d807b24da1f1c3e492950fda3bc477081851e4e049444c90e3037d3bc60908ef0a0870d041389051007e410a828c0d11c6a06140cf8eb506820404724812511320f2c1e792c31d6d41162a692ea898709c4036926d0f8e465c8c5888b0f66226c8cd853508d2130c968419b8202066c7438dc903ce0b4482280491f85413629480a6a08b0d0416890331f8609b418a80a50fae1f6c40c91cd107a0a4494892828337040411c904d208a066c6b68d91008e06146bd504d84e2040411c834100da4114828819b8336413282aceab20a71a5475b504d8682481482691fb008e0b4476d5051824a02340808d6d0622079c96f82eea09b0c3c912804d1c69411613881010682410c6b691fb04e20d0418782ef23d23ada821c10103ce0c448fc432f837a0d04196832f1eca396c7a98271062203dc177882d2392068430dcda1091f00fc936432f837a0cb419a8e871f2a06846e480f706820cbc0c58f26865f00fc93687c90fda1f1c8cb808d00da0884092922f02ee222c1e592a9205a414413691c303d20ed40a641bd9ebe06f47f2432d80fe186c1968fe91ed2406c6e8848f1f320cbc82680fb043202341a382710836410c93687c723164744880919b05e60e843c483d3011a3df60928f7ca08704341a3827100da00f40229043016a0c341778895105a46e434491c9241a443c91384b920893df61a3827100da49b43e3918b11161ecc959919a865f03ec10c8f7d1e5206147718041043202341974f7d824a02347be8045208641543e3922709fa414a82ac34700da462c445919b0a6a14e4344910d20893df61a3827100da49b43e3918b11161ecc8cd85350a7211a47be448f9ed2406c0c581971e523b8c020848ea09f05dc7a1d1250f7d123e0468221091e11547a190529efb1a249584f43821208c41a380931e8602043e3918b25a6466c07290549e87042427f84eb209e41143208d498a9a15f2247d04d065f03fc1a3806d24da1f1c971888a865b186c03f848f1fca3d946e4806d0682023407e832f1dc206147938221024a065c7ca8f43205a3df47e1805b0fc24a4c6a4832ca0a314d48c5806d25061a242619029255e443c2349025008a1eca7bec06d04da488c02191710f8e1f243db8535232e462c23481772506130434492af20513d0e0c28f271eca088404692a911161f1c91384fd20650cbe7b2841b024201041978f9503ca494c3e387c9252a1fb4778c563029a0e7c1f2432f865e40b40868f6501fa02341a0806d012608c40c58f270442494c3e3888b1de240d42a490309de314d41b280ef00ee40a42a29030865f03f47b2808d068201b41978f950432494c3e392a911150cbe07e8f65011a0d0403692a903163c9c1109190865b0cbc19687a48fc3043410480b2891f1f8408692bf0c3601fc20d8ef1091e36849628ecb00b6061478a821b0d830ad47a1448f8fc2043477892bf091e1b047be4f4382020434138806d067e023c17791c523721cdc90685350afd1b060c2805b021a0ad410c810104e201b419f808f05de1b0444a882d23723d0c34491a3241a049444d85350986135485b4f7da35201740869051056a1b023f0cf7d257e186c03f87e11b423dec3fc8f808fc33df4084920101e24afc19f807f091e086490b8185033e43243fc80f101ae036486592e525de1f82864c33f1e7e431c0928899079e0f2c86492c389fe489c3e391972316226c8cd85c10d1a1d8a90bd21725854bbe220922725db4b4c3e352eb88ea44a2974c47509494b9e01c84a6a42f41443fcc0f101ae036419f84fd0e7e489c3e387f90f9d480619a8f529efb4afc138806d0c3601fc20d8ef102024b9c6d08f7b258a3b2c02d8185033e3c547be821b09f618cc9009227061a1f340588813242d4b9e77892bf091e4b1c02d805d23514b1e15a92c6a5cb13f427d90caa58f0864080827100da0cfc04782ef112a480441691b90d12472490692270a6a12e426a90b2a58703447804ef1a57e09c419f861b066a36847a992c7032e062c0d28f5b1d963c54778805d0082494c08f830d0f8e1f2405891d10fda078c96152c584e20cfc92987c72316474415982f3254b0e841f35201867e023c17791c5105a46e48e4920d0ac2489a8d4d2c7258a079476d505181a23c1a30dc61b1fd2406c7b4819b1dc604840d08f99031e3ca40d3904f0432014c08382b5068e09c4177882d234605dc2e290508c37186c7b281a11f2a0864080819b034e063c770902f1e4e079409090310c5e1714121920102ed44d61a086910e7644d494147c182ee465c3f5461b8c36023c19f92bf00da09c48d481a11ea6066c0d3818f1d964a947be8f15023e0bbc10d882d2422468c0bb85c71eea210c16884691eb601343e052bf837a3d7a30dc61b1fd23da480d904d00da0d1c04692e30342066c0d38f991dc6413c10c8103257d4b8e29d9050a5af173c0bd50558d221a5482a92ad2089186e30d8fe51eca40b40368341011a041495481a10336069c7ca8ee1205e086495fc1e50c6646164459184a55314ec81852479116491a30dd1a91ebe3dec138861aa54b0c3c1688f5a8c3704141688f811eb6)))) (q (q (ReplayFast.packedGroup 6 0x4940bb8f9d20f617140f29079033a3b9a7ccc82f231e04948d881c09e5308641108f188ff706243fd4da1868e09c4047806d23da484493e47fb8ff6078c80488498462115c1ab834704e208840928803a4d247fa3fdc23106ae0684796834704e201b41108e9900e2023c04991d901de0c3429a91d48337049c1a38271011e01b403f819b0222042c08a81191b4237a46d68d6d05e238141f081e7100647fc1798f29048600148dc87d3241a156c053419b80fe066c0e1cda105a63db20cdc127068e09c4047806d00fe066c3fd82f11092070c1a38ef1059e0b4c7e74f21859e3c72424c09b068e09c40f392051b5a3e941f082f3105a468c40381831e311fee1388edf0ff637a490d92151e411fee1a38ef110921fea76fc09b068e09c476f8de910420f84179882d2346201c0c08d909dbf3e64424c34704e20f84179882d239a062416992992201066e093834704e2023c036819b1dbe0bc442481c39bd236b41f0880305e6090c41791b9231e483495e81c29093049c03f8f9904e2212490a812120120b4c8dd500985a63cb276fc19b024e09c476f8de9109248540908f219b2206046bd4edf8336049c76f8ea1242a3c8276fc19b024e01fc1698edf0402351682f827110920484773419b80fe049c1a38271033635147c78fe585a63a627ccc2d320bd3e3e0f192b48337066c0f18127068e09c4047806d1dbe37a46b683e10446024c179882d2372468c90688070a6a36447afc07325113b7e093834704e201fc76f8ea107c20bcc41691a3100e3c860c48e489dbf0d1c13891d9061a0bbc41691a303120b4c82f88071e5936fe11182211e6135166f48dad07c207941798d7b105a468c4038d91030a376a178c22304323e92104c1e323b202c46d6805b03ca35ea0cdc07f06b21eba093c07f1ebe3f940cd8dbf041239e401f80f305e20d5c6a28edf1f1e08647908f9920860464804928f00fa442c3e387cd05ca4a5440981bf0386090c093900ea0870d2c808821901e600fc93687c70f921f3494a87d510260294121830d05ca0e640df81c30e92049c804900f8c6217d2790c4531fe13b7e03f8f5f1fca066c6df82091cf23514079803f1dbe3e64065926d0f8e1f2494a87d5014a0b940df812503023c827ccc07f1fca066c1048f991cf13f063a587a49dbf3d7c6df8d4501e600fc76f81211f32032c7e0926c9f333d7c7cc8dbea01b193c33b4ffd81e6123a7e0c7c70f924a543ea81bf05ca02927cccd4501e63bc47e082cd1fe135160f381e91f1e46f476f482586961f8a178c19b1b7e082473c80f31fca3d7c7fe82f11f6d135e076857c85e33d7c7f2819b1b7e082473c80f3007e01fc178926c885717bc0e242f183ce3e3c08a81e91dbe3ff411183e1069203cc034808d0f8e4744420888b05e20c34412842b07323514804874909ad351629d900c8857110422e842b03024a62412c35909af40442a4900c841301fc0858093033636fc7af8fe51a8a135c7c780fb1f323edc7fe8357104a010c0208fc11dbe47dc91f82092017081c3d2482581f60864034808d24da1f1c3e691c9232e4a544098243104a3c84092889b03821854806482580e608dc07785350fc60d2c8088083104a40227f4c06924b2222a7dbcf290f8e49b4002800710913ca61f08349252a4744794801505e53e6608581e303ca3b7c7bec05b0165135e26b8ff09ed3042c02e8ee3864e02d226bcee30126066c6df8fe51ebe01fc26b82011dbe04840208f690f8e49b404080ff20123df44248ffd06ae08c444e900109d6403a7bec26f059a3f027b4cf5f024211747f292951e523ff41ab823103163c8421f822125a93ca61f08223037d3b8e0f18ff109af01fc7af8fe503363ca47fe823106ae36fc8fb8fc10086024c0c581a51e42402c110812509ae03fc8048ee3113a020480087c70b8e465c0bb44d7824a088493687c7232e135c0bb4f299b7e47dc7e0804302160d241f091bf105a47240408ff11dc7403c27f81a5201537be20c86fb0671066e0cd8ff0886710cc0774dd184de0bbc90e82908ff311ac262419b85a601fe0cd807f20751f6e094817e810708dc03980828d830d1c44a919b061a45dc05887cf007a020230dc0372251133e12180a7066b1f54407407f833601fc80f432f807e079c03d42b5803213120dec65f0ddd03463f787d680ff066c7b681bd04e20d0403f831105de48443ed882f102603dc047806d03360cd410c81e7048647b430d80ab0c5614d42ad8ddb20ee044c2be407f83363db40cd8e99066a06f40cd807f056a03446ed432da396090a068c0d1021a41dc3fc907c81a3034402d82190d824b1a068c0d11dcd0ad619684cf000a0cd40de819b033a0cbc0298107043241e415a827106820bbc41691a31bdd0cb60cd84cf065e066c0de8335065a0c3444cc053020e02d2267c1070336133a197c1831e590cb60368101011e08641a0827105de46e4906882d234604940bb87bb097a11a483588431f6d066e196819b1fd23da480d8e91011a22647cc821901ea410c6e8803f065e3b8c0c28f7d1e51414607a87cd1026111412050439d223fa41a38f691f32079c07a8ef105a23f2a778c3132449226680d8f691d2206846e8832f032e3b8a30dc03f01e647e2197c1e9024200fc0798271068e49b43e387c923a21fb417782f30626) (q (ReplayFast.packedGroup 6 0xbc403f8f652046123c743803f24da1f243f687d5044601b4046834d0f8e222c8c592571e4e0b347e1826d250612fc25c448fa046123c7b244bd83163e540f284b9830a3b82247c10b01260d3411192571e4e01cc046806d059a3f0c819826d0086488c3e387c92316222c3e292830a6a1a243488695206a40a41ac80ef045e3e54818853b205a1d2488790250ce20a441868399088201ec8d681e322d63b82178c17300fe37240cdc2d3203d05ce093807f033605cc178848f1cb600fc1a3827124da1f1c8e88ef0891f0bc47b6810b06ae0d1c22982cd1eb6488c24787c7042e4b4a247c357068e023c036927524460c343e3839911161fec7bf42f1891e089410c8fb909720bc4247821706ae0d1c22b84bc89730bc424784b91b41130e7b48fd88973086410b8357068e488c3e392d308ae3e72178c48f042e0d5c1a3845325a61f1c911926d244e00f4022804105e1123e24784c30971185e29d888a897312e420d83671d323e74222832e8987123c25c8357068e115c11884bda5a61f1c96c44b984e20d1c25c82f307be3e643dc82cd04e20d1c25c82ef0986023c0368dbf0f8e1f3444588131f1212f478e86171fb9130e1a3808f00860c4c7248e67024a130a6dfd22324da00fc73647b988a60d5c363c231087d123e24783471b7e1f1c13891d105de0c343638f9d0f723edc77347b982163c12363cdbf0f8e462c1a3919b04e24744177830d05e60f7c036808f11164a548cb810b06ae114c7cc83991e0a3b8c36381e30f711b1e09081c11f6e3c643638fb89e0b016c05a46178486049430b4ee39e0e3c1434887491e1136fe911926d244e00f4022804105e2042c7718fce85e30b341788fd31db63f7c23a84ff245a3f6a247c357068e115c11892ed2446123c6d0cf691f9d123e911823108ae042c04983571b42489c29a80ef00ee0bc61668fd509d63f7a0b9c19b024e01fc0b98f7105e23cc42478dbf0f8d123e2478e5a9e63066c0b9807f024e0bc472d834704e212e4778c2ef06263d6c1668f6c85e33dc4178821d1ea636fc3e3922324da3d6c02091f704023b2a6dfc34704e2462c8e8910108520bca178cf7105e23d4c7b6834704e236fc77887c70f9a462c8e88813220248ec1794ef1a4460b347ad4dbf82160d1c0f191f71eb649d43dcc30d016d116622c87a485e33db47b8834724ae062c78a41738336049c03f8173021604541788ea11f4a079c1a38ef11fa20b3482f458d807e13c4294807d0ab7481c05342f185e20d1c13883e109720bca25ece6d03ce3e22239cdbf1d3106ee724921b1d8505ce0cd8127068e09c4047806d00fe12f40b9855b04460bc43dc8ea1007e49b43e387c9231647443ea87ed23360bcc0db81bb0302029c3d98eed0caa053c2c6848d08e61a5484d47b984460bc41a382710f72466477680411fd249b22adc07f024e066c25e834704e2023c0368f3109720bcc1f08ea1007e49b43e387c90f9a462c44587d50fda204c8cd8535097e3bb40c08fa503ce029c121862b0ab642642c08749213a1a4484d44bfa52a12fa25cc347011e01b441691b923924734906926d244e466c29a8045007e12e43448ea5221a3aaa798c07f024e066c25e8f3120be3cc40b990c9068e09c49118fe98f8e462c8e8910123360bcc3c483e307a53ede1a38271011e01b4090804103ca49b43e387cd252a1ecc40981c1048616447f44f31868e09c4047806d07c23edc17981e3105a46e48fb91c9239a4834911926d244e466c29a804509721a247e9910d1fa912fe09081e90f660704053814f0caa12fc2c8848d08e536fe90d8ee6897b0d1c13884bd1e620f847db82f303c620b48e4922324da3c7401f907e897b0d1c6df917f079a417c09284bd21930b347e844bd868e45fc1e68271011e01b402192230f8e465c8c5888b0f6605dc8cd853508d212f434492af212541fe8fb8e488f730c3419392751fa1066e093807f03361ee40e14f838e5a1ea23fdc5490a763e0c3a48f7a8f730d1c13887b901ae044408581151ada36b40f382190ff636446ed81851f3235ec1ef812123fd1fee10c8357068e09c409291ff07be1fea821c3570ff73e3c6ed47b9868e09c43fd87b91fcb36446ed8f41830a3e646bd83df05e620bc8c78563031636b23dccddb068e1ee46b68e0d1b5a079c77882cd1b693836424819710411ee6229812506ae0d1c138808f00da3d046d68fe525be0bbc18683991c121ee42a4853b1c1a1d247024fe588a63d046d681e303ca3df46bd4f4184420d5c118884903c63684118809306ae14d40778f21803a02ca3fdc7fb1e420d1c1698fe51e81403e32f867e9fcb079c7ce4f2185a606247904f419de20b3c7e74f21868e3ca477888491e413ca60f481951dcd1fee3fd8f411e513e6611b83571f1f114c21f4f418ff63d047f24f458e321bb27a0cf41043208947dc4f4180e208dc1ab809301de14d4029834704e2023c03691ce9e533f9416980931e5201c41ab834704e2023c0368f8f1f323c648078f41208647b43f29211110a204c177824104860c342208631073241dc39b87490e223d12821cf4101d6152429d8f4520ee1d242bf4f9985a6024c794807106ae0d1c138808f00da3e74807907b0f723e642a4853b05de41fc83b830d0e9210e41cc500f868e023c03680ef0a6a36842209182a013) (ReplayFast.packedGroup 6 0x49c0b980f1017e06140cd8dc901f603fc0798f95205a3a1c1048f65040e3f0c166901e840f3b84020809304da081c1ab8231113a40a481984eb0d2a0204178d17b2505081e13690230386134479341c3879a201c8c082b2833701fc0cd818582e602f405f80f1024e01fc0e180fb01fe03cc0c28f531ef6396c1038ecb0413016c10080b2840f024c020820706ae115c118889d25a63dd43e3808109d63e02103cf7103763c540c58f6c83770f3408f9101230205d20c2c173038603cc07d80bf024e01fc0c28e6725b638d40dd8ea10462115c1ab804125a61f1c0408e991d6e13fc0d28eb4837709c41f082f3105a468c40381bb031611ca0c2c173038603fc07d80bb017a02fc078812700fe081c104845b1f6a3e7402d88210fc234fc0c282cd1e323e24092804320160bc222dc05b259908261038173038603ec0938271017e08247d283e105e620b48d188071e3206147ce420984e2466418682ef105a47348808181032e4a6482f420782e6070c093807f040e03fc07d80bb017a02fc07882091daa3ed47ce804102420d5c13884531f760bc40f191ff07be3e6478c843f01d6116c3e387eb0102053c27b84eb0b3e3ea47d6805f25d1116e138806d232e462c3d98177233611a426092dc85e30d5c2298fbb08b6020417887c71e3208dc969445b812613dc2758fa91f5a43cc44e42f184e201b404086c10f8e1a248cb87b325a605dc23480eb09824abc7d6420981fe02fc1048ee720ee0d5c11880bf08ae048413880bd05e2078c40142f18462115c07882690c7e12e405b420988ae0d5c11892d30f8e024c16682090242010404082f1113a116c0d28fdb09d23f5225fd2410949116e1ab8231113a0694118845706ae09c421f83df05e646bc41691cd23364a9c25a84ff216d0bc6118845706ae09c4261843f07be069417991af218e20b423484e9239a42cc8cd868909a5082611883571e023b6c44e80431dee020427481a51e05081e0b981c301fe03ec0938271017602fc03682071f4a3b547da83e102420104179882d239247343dd84690102466c25a8689256e3eb2103c173038603fc05d80bf024e01fc10382091dce048402082f120bd113e22d87a485e309c403683e105e620b48e491cd0f7602048cd8469096a1a2495b906a8413062c05f80ff040e02ec104812100820bc413880bb017e01b484d844f004a017c84784f701021f1c8c587b3233611ac34492b72125113e6a880f11042113c247c20504061e92227c0f101650bc6138806d07c20bcc41691c9234647343dd8081100e466c23484b50d124adc79a42099dda0bc4761420784e242641f082f3105a468c4038f3f031641da0e1c07f038605cc093807f091e12fc10382091ada03d46d68ddb030a38346c8420985a606543dc4207897e081c6ed805b030a36440cb8dad02063814092835708a609c405e80bf01e248f48ff83df087e03ac70487fb234647340bb919b0b9e1a2426a8dfa840f060c07880bf0aba0b4c05e8f9d0412040c83b82d300b61f84410844f06ae09c4796907b024a47fc1ef843f01d620dc41682ef061a47641038d4c906f468c8e681772336173c34484d520d5113e2278d4c90430cac05a420981e202fc2ae827104120c34177882d23460b4c05e90091e59157610092b4897f09c405f84bf0aba20846b680f51b5a21247f2455d85a615743dcce9901ea3e722aec2d303123a6479488491e5912fe05d80bd017e15746bd87b9097e376c05f80bd01761ee46d681031c0a048413891ff07be0d5c03684531e820b346c88db5009a10fc0758e090ff6468c3dd817708d2173c8948dfa8ff7030405f80f1105a223c177830d07321cdc3a492ba8f73376c7b48db5009a08c4090818b1b2209c4036883720860f3c1e583df05e6479c41691cd0f76466c32a85910ec5157607880bf0aba0b4c049835704e21ee411b8f9d020641dc041889d1a8a0c341778895105e463c1c2843f07be158c3fd4d4580a602d23fdcf090d363bda3dcc0bb017e03c47ce810320ee0b3c7e78f2d00a609c40928ee7009a1ee441692ca8f7309c403691cd0f76466c2348689221249222aed2b503c6212416981891e5912e619583291a99123e247812702e602fc03f855d0972376a2aec2d320be09c405f83e105e620b48e6910103064a5a25cc1850971123e093807f02e602fc2478d45024e09c403f8173017e123c1698de9238235ea25cc2711bd236441f0880723de0bca247c4b9236612e46ed81e31dbe0624138848f1d32476418682ef105a417c2ae8f2c897312e416984bf9af607946d644b983160b4c247cde91b220bc61e6883682e7049c03f817305e2123c25c901e897b1c8c3d444b988a60d5c20d8f6506ce12e477081851e4e088409284bd1d0e00fc93687c7252a12fc0df83df20a210fc1188f94897f079c0cb8f94897b3b840c28f27024a0884229835702160b3402d8fc304da010c911922f0f8e1f243e683cb232e4a543e2881302ee12f40df81c107be10fc11890311f2a185412144bd83c602c418683b7051d12e6020926d0f921fb43e392951eca04841668fc3097205341d984bd1e4e062c7cc8f9507be158a25ec04124da1f1c94a8121083608841f281be8973010493687c7232e048425e81e51e4e3e541108177034a40bc2e29030891f05cc80f8173024e))) (q (ReplayFast.packedGroup 6 0x132c932850ea3ff04642c051fb80da09b43d951f98a8611c434d84caa3df049484c51e98122150444551e7869a08ac3f151d58c5e18cc70851d382c60f228e7c62d0c4d470e08583210169470611a83f903b146fe08a91bd846203ba8ddc55509a946ce1a9831f236309d418151af84620d5c22b843ea35b3a740238eeaa3571b243628cc6a3531afc36186bd198546863288676a333083416c5191a19203bc04a840293c346444cf849513c1464624b84911375460e29285231c6145ee1b784448ff71fec262516b822e042471b510d8a7213943fd84c8a2131b442605101807e149405350f38be2142a419c8891065432e35582be9c0f013c70347118da21c42864c09706ba03ba863c60d0425427608f81251c41426e3db87c8a13301ac8d05093823e07a411081bf242605da847d25105d941fe188907b84e20bb283cc065007541de137831305d91f9e19f83730fce0bb2835c33f04de0c3c17750518a8e1a3c2635043a3560dd281ac73d06ed40ce119813102fd3ee62a88fb8a05f08d41fc835d087d40a61fc9040a04b028c299500b8656402608580b49fd315fc3234fe58a4618d27efc5890bae16a27eec64f0ce93f6e1c284669fb3057c1e14fd5853a0f027e9c16707b20f0a7e8c60f0f493f3e2ca85b69f771bcc3d24fb988fa4aba7dbc08b011e3ed6145831a9f5b1be43aa44ad8122022c29844a3894600942564fa988ee12927d2c7750d093e7630585950b713e661d284029f1316542de49958116023c4ca4f81839e084a7bfc3930e9d3dee2f187949eeb103c15283c89eb71dcc340867f00ca11e42524f4185f644ba79fc6c50f253cd62ed85a89e63197c3744f2d84be1182794c60d1e053c661cd83b69c1b1e843a64a478726119a51bc5a90eb21e52513c7570ce528163318661007525be2ca85fe91971dbc2ff46df87ba11921c7c37d071d14b620587a487d30234048852d0b0e0fa42fc8a2687d31b7c1f48a370a5a1dbc3d487190e4625bc45480890122022c047859b1196146c30148cb8b3a1dbc3d487230e4a1eb42fe823513ce03bc0ec857907f2191c6d08e868a5b1b7c1f48a3712de22a4044808d01223834502852d119636fc5138601148e07244f387ae948f106c29688cb07d228dc4b7808d011e18040e78f1893cf1c9439180ef049e270e2bc86468a5b383450280910116291c2ac89c313ce12442964f1d8e4a03ba523c3e9146e25bc046808b148d09763c28794849f097412780ee9c1b0fa451b896f1c1a3c262f586429dc317543ca4e0d8122022c2ac852f13cd37a60b683c694a7175450dc1610b7126561b783188dbf0fa451b896f0122023c4ca8a2713ce286c30185ff0ed21dbc3d687a90e02383411a836507d228dc45480890122022c047872d01de294c36f8e87021a29666d0864694a7106c1f48ee1146d286e52c89e71bd228141f48a3714a63c243d487010dc61b7450d4ee19dc21e9278ac14903e53b860468091011614bc78e85591196291e323823903e1286e52387410ab2190c2ea87910f0a286a523c09101161b14523867f091214c2761c40f1dc1294e048808f14a63b0c3d48f098f02286c778c5db0f293b8615283c09d871c0436c4e0d8db2294a6f4ca591bd21e043c986cb138537a62ca86010bfe1df4046808f0f5a1ea420d83650aa61cd4371877907ee3c624cac08d012217e42c78a1a92df023404886090c1e3c22490c2fb0dd50fa64908a531dc20234048808f12de1b6436d87010eba1eac2fc83e9144e26543068f2c92df24845298de91dc20234048808f0db21b6c77387010ebe291c3d583eb0ef60fa44b787a51c1a2652490cde91e2a3ca45138ef1132a24844b78e0d0f4a1da476188cb1e07073c30049219e0624843d24f2d9d86232a490c08d011e0fac761839f1196105c4904f03811a023c3bf8f029e533c546f48f29119602340488f2d0f4a1df46df8a049e5b02340488f2d0bf10fa6046808f08360fa421a896e9e5b0234047876107d63b0c4b7840713293ca678a8de91dc202340488dbf140a1df43d687a508363c72793c2fb07f93c76046808f081a3c661f4896e9e2b02340488f191e2a232a78ccef11d862652783c7190e993bc67708f0712de10d47784f158c261834784ca051b7e289a783cee1011a023c1f4841b1de31eac38c8ef114b13c0e4908f01873e0faa6f4cef11bd2296277bc27506093bc64f38eed8122022c76a4ee78122023c6ed4ee387ae0f22770ca1b0bba3b7e3c087949db70e1422f4ed58ad214ba761c08d01163822706c08d011610344658e09847e07c26f4c091011e1be43798a4714a6376e32886da9b7f162c2fc4db580da21748da91771b5b1f8c00892829b43024c08480ee9b23017c0594d7b8faa215a6a8c47109d6200a6a6c06b0b9e4474893817a9a7f07ac0524895808a03f427b807c9093199437448378c220852403c04509be200e26387fba4e601f23fac7f520f11f8675c869b1d551f7e1ac87490f73153c39a46c18e721a3c38746a1814a0cd4121407b8886087403d455d844e0f340ba44d1825608b40fb81d8837b1bd40de44c383b2077409c85fe89830c3c13791c4897347c494144818cd61f7a239c6a10d4e1de2104c68909a9081e30987a483370d5c1cc4185890211fc3bc4173882e0f02093c08f06920f848e9407f80fe) (q (ReplayFast.packedGroup 6 0x1c0c32986d49ecf00849464f638bd63e727acc05f01713d166dc8fed09be3fba761cfe31fe21b447fd496d80fe3d1476192c312ee0a84362896c9e8b01fc2088093012e3b0c141838505420cdc4b686f7257625ca761c07f0126025c94748cf919e01fa74dc093012e1bf41558338919f024c04b838511630a7419847f5853a0f222e0c093012a0964105407f80fe233c4bb83dd125e1e1c46d8f450f261e54362896d0fea026404b81bd12e6106c3c380931d3625a495988b107a60f442e08e81014625823fac39b073a3b0c48245c18baa02641e589650b8249ac3fa4f4580fe233c4bb892f0f0e3a944b88f138d7e1e4a752c78d0f593a6e2ee896485e30bc403e48cf8062037c4678e45057d395e2f38794919f0e4c1ee807f125e0b5c14188cf054a48c448248cf87ba01fc46d88cf12e2391638f8e418f1a1ea2467c96d0726024c04b86bd113f408474e8311207914163c486530ec510a620d832f8f1a4592173c78103e3106c3d54147881e0f020a0c099012a1834301409d84320cba03fc3dd243a4b1c04e8f6300fe22bc4a5842902823db44a34141927e227c0498089012e02540dc8dbf127a028c2828e511c8207cc0f882e7028e05047a1910488534a444a381b90126025472980a3127901fe963809d243a0f747b1807f08520e840498095119e06e41f58e531e260c4418983e71ece3d641e682c11eb9233e963809d00fe3d8c21492911446099494883dd0bd63a6c45dca0f0be7177c4d84429a52223143c383dd0132025c45d8793085223240de923b119d10a636292970d7a3d1446741b784ca119a03fd2c7013a0f747b184290be601fc72282e9074206dc1f54e4585d20e84049809707d6391474081e704ca3e42722c7871de2284a03fd2c7013a0f747b184290be6024c04a807f13ae028c72981b783723b444fb407fa58e02741ee8f63085217cc049809500fe27b40518e531da249f203fd2c7013a0f747b184290be61e1c04c8097037a01fc37981b713e23cfc4f241b78066007c04c8097037a12ac1ee8093012a028c72981b91da206da31cc26508c106de0518099012e06f490e8093011202545168a25092e43b47418e450a663a9472b85db05ca049429b856b036e426203fc099012e025437686ef0ee6181438c807e8be722fc3c38ef1118510a61ee92c7013a3d8c04c8097247a182421482e90be6231480f88ba8be70e84174921307d6106c31c92bc88534b1c04e83dd1ec648f4304879f07421e1c214807f1da627b493e8f6a8853026404b88bf118a233c2c5921a80ff0e84049809500fe27b493e842880ff1e1c06f80990126025c0188095037a1bbc3268665057e01fc95480a30ec6394c2f989f7145a289436292cb892e19ca954c9d70ec6162c4ee521ba4361bba91ec3dd118e277c05189fd0132024c019801f012e02547408e5305d248f40de8a330956125c74b4f63a566252c72a8f62a4770ba480fc509203d3c9624b85a6943b1be43d2409d8126025404e923b1e4a104c50e4f25813a3c9487685e7116d4a6628490dea4773c9491d862b1ec548ee7928f9f117d3d8e1d08093012a104c12c82110416183409e815f076e4aa2792c62b0126025445784131caa48ec49f82590422082c306813d253139562098093012a2876309825904210276965809d127e4a444a381b92406251204ed2cb013a43b42ee89f4813b0e84948809d07ce06e487685dd141d0276948921d07ba4b1c9658a1d013a1e1c20d8e5503723c9272ac41b252248741ee92c72596287404e87871caa3c9650785dd253a1e443628a2c9cab106c90e92c701be024c018809524061eb43c682bf1caa028c4ed4a1d813a0e843c381e31e4a4a447b18a2b24fa480c50e4f6387420ba432892130dae106c38087ae9e4b026404a8a0905d2194490983eb0ec6106c0dc858713ee18144eb8639a536028c1b38318813b1e1c04c80930112025c04a87950bba027450e81bd142d10a60518e52813b0e8417492131ec63c94740901f0852109c04e81e723de14dc2a08638a597178c87685e30f2a1e144a24f459da6026404b8a5b0cca1c9c3784ed38de63d12764ced31d92079c7164f6d8c123b427b5c099012600cc00f80951ca63db429384a51ed54b1e46b87870f2a23b42ef88e4a58b1e1c3c952c38822024c04b838d1e994b061ce83b6a567104c049809525654afe14591d69cab390472783cd1ca948f64a8927d0f0e182c304923d0f294af645d81b913b94aee32886749da3026404a86029d8f025c76392bb03ce07a476852bb9d8e024c04b8e2903ca398293ed27d119d4ace308825f04214ac62f18a36a553246c48a8f6f12314a9e28486d4a53316a42c58946a523026404a860b25214a5e32882e90a121b6a948c5950c094a3e1c28330a4eb105493a4f4d8df60cda763c093012e02547288f4d03d63b1a944c41d1279354629f8d50a4fb06e45154f458132025c7a25275853a0ce2932c2cf08cd49662f185a8a4a30e841db524993ee178c511523d9412178c51e523b927e178c4a5522d81260254308825b0421489620e8446a43b00bc06e817e9f3f178c8764f6f8bc6162c2d44e9b812602547b78e9b03ce3e7a734c1e91cd1486e3268762a42f478c8be8174a42b017c05a521385d20f9213ec27d04fe1de2903d293083202ca900c53f08e2) (ReplayFast.packedGroup 6 0x7445286110c1e12944ff86b70c6927fe2ef85e513e5229698a85b48c6b01dc0388d7f1df6137c77945d9847e18ea2dac3cf0c6a01dc016801d23aa370c4528197215636042da90bb09e227fc85045b580ee01cc2ec84f509f6427c79b85b50b8a27ca452c1970c910f3e4f080731c320f3c27584e91e9218d450c8e19079e13ac2749015114a416a80ac07520290f3e70c807700ea0f3c80284ff200d0f3e70c807700e60f3c79ccf3909fe3cf21e7ca191c3201dc1e78f0ba09213fc82543cf8682386407e863504524cf498a917f079e3c2c27f87929e1701dc7858efaa6ab4d8c84248a58a8a019c11485cf114a49be07e8341111642643e3926ea6931f1c936533da67a386603b807126aa4c547858e189e1f139c2798dec9e17065c3224e1980ee01c47854a1980ee01c450c8e191e1735e46bf84e71b05386650c8e1909d613a47874e1980ee3bec27f8efe9b8701dc6e18e191df613ec77c4e1989d213947854dc380ee01c49a48d78943318d44f0807714324cec07380d5032e19142be4a1981ce035403b807300e24d6c0cb86450b061d2450c8dff1b1e36ac2e2862f1421286603a80770d6601cc038935d1b2a370c70c85cf14314d7603885c309ce28443178db0a6b701dc03893559bb2377c2738de2a3ab01dc9ad91d509d2139484051d5a0de13ec83650ab80ee01c49b3935ca10b421485084ff2145421627a9354a0e3137c27584e92159360603b807300e236ac6ff91d51b1e171450849e180ee01c44f088931b024d7c6fe4d8189ce13a470949e193c24d949af49e180ee01c489b8e168c6b36044f0907126c2137c27486351bc242aa31acd810c6a2784838936109d24214322536b84e245ca842c19721094da614583baa6cf13a49b2c4eb09ca433a9b0c9e126c241c28cdc34723354d8e07380d5266215fa9b0c077217e13fc861535f80ee4d3a9aed1371c2e01dc038913709c2384a9adc07700e237646ef84e11bb941c64f09070a68701d49a153599c06136c6fb535781aa0074903929326a31bec3d2534d9bfe37cc26e8e16a68300b400e877d0ef612a2838c07700e2385470084e71c353786016801d13ff16d425249e19b0201c4838819f1bc127564f089d5092627fa838d07109be13dc03b90c2a0e341c46c0531189fa428a838c0772622067c838531189d64c442d990aea62342bc7a8c02d003a129231acd8126a218d498880711ea2067c99ccde309ba375a988c077033e4ce231ad3510c6a4c4427284eb26ae4d0451a53118c6a01c49888a350d864d3470b531181ce035403b80711422177c70b93110b0644da9abc4bb14214d5627b90c0a6a34d5c6c0935526a201dc0cf9336a6af36049aa807700e2067c6ec535580ee01c49aa934d1bfd4d569a880e701aa01dc9a690a109e215f485d5351a6a236029a9c75b076d4d3631a934ca6a3039c06a807700e200b400e857d094a16cc9a99351269e37f29a9c0e701aa15f4016801d094a16cc03b8071269e37fa9a8c07700e2224a9a7d34f09f613f4860534fa17613fc85e4efd89fa3bfa6c0cd811df94d362ef8a109dfb01dc77e534b8d864c4451a4d819b0213ac78853499afe13846be4d8180e2360231ac5e70c694d1e26e8df09bf3387426e8df88c6b4c6c31a53458cba1a02522c6c30d9229129a1c07105b14d0607380d509d2433c98885828d6f0f6c0b846b38d6e1db4359533f807e464a772cee509d63baa99ec07726774cec27f84e920e54cee83784eb210d4ce62f685b3266f4cdc27b84df20e54cde83184eb20d14cd600984ca9ea316cc2f640d183d6034272cce591ea207a47324e5983d6079472c533384da4c1a998c02d003a1be425353118f1a4c42997c0e7005a4cb28f7c22123dd36762c585a69acb4cbc6b281e91b394cbe0f581e51ac5034605380d1029d4cb6379851aa657229484c532980ee01c46ec84e31bc54c9e03b80711b06138c6bc48038032001c401532580ee01cc0388d9909c6363a991c07700e236c42718daaa627103498953218df219fa98fc04500fa127440b87c89af735ec053531d8dfa44b298dc07700e24c6c86184fd1c014c6e27284e31c354c6637e87a4900f11ac40345d98bb2175c2f089aa8bb326d42ec8a109c3301dc0388e190d3637fa98bc817093505ee15c918102f54c5607380d50af94c4e30681cf041d4c4603b80750e3e1ada987c435080e118a986c60d0f493e9637e82ab1f4a0f02985c07700ea4c2632e86b4a4871f3442d84e524851b9e37286e70d5d4c1e1a091728f6b1ed4941530588160ffa981c46b09b61312980cabf0bba2b0a97fc26d25fb0d3c94152fb8ade4b3e967886ea5f300940168033007243ac2dd52f7a2424aba97ac555255d4bce39486650d5d4bc623b8518a5df17c40e252ed845610be1a8842ea5cb0884092817aa5c701ac11491eca5bf12143bc52dd868e0ae296dc5ef03c60f7c0dc81dd1b454b6620c8211106e04ac8b352d58aa61b8c242851aa5a71e143c38c06a5a3093c94652cd80e601c413281aa8bef06e42fb52c7880e1e9295ec7830f214aa624a928f8ca219ca946c6110c8d49f624986c90ce549ae362923d8cea48ee3ab8792a43708c486445a38eba168c33b4f058f421e7c1088f05041d459632e867ea03f193c3394fa98d0219fc0328fa89f230ea40ad83c69ed7))))) (q (q (q (ReplayFast.packedGroup 6 0x4f407380d5005a00740d2934f210a15f425284a70c7e16e43b981bb859a1a02058c48f079e01dc0dd8f9b01623e5c2458fb300ee34f407380d509fe13f47d88faf0f8215f2245c07700e63c5c08f80751f1a0104033802d003a399404580f313c217443eb80a7059a3e1c911826d0f921edc3f6848b029e3e9c69cc59f0949174603b8e6501e617424f0c0771cca03cc0398f1700ea3e3402081e31cb227847d182272431278601480e303b20f7c03b91c11f26278418982cd1f0d278603a80771f1a09c41a380f324ba0bb2058c3cf00ee01cc0dd8f17023e01d47c6848f01c600a492983410f8e47448cb855d1f4627840f180b11cca39648e081d91f260f7c83f40b1879e123c0dd807713c2078c0398f17023e01d47c692530f8e465c2ae87cf107a0d0407e80d5003a02c4186844706e5278603b80731e2e047c03a8f8d24a61f243f68041029e167c7a88fa709ee3eca2afc59f029d06ee0dd8561091e13f42af83cf01f6010469c807700e63cf20ddc55f0376123c1e7807300ee3cdc10d811f01f601044f0926d065a1f2431587ed029e167c2f6455f8376123c1e780fb01c6035403b807500e600a400e81e303d607942af90031e6e3ab47bb821b0162076418683df1ad647dc1908fd72056488c1368347211d35ae01480e303b20f7c03980771e6e01d480190471ad6494c92b87c7212a47448e0907b2055157e1e781e3091e13f40f580770abe3aba6b5c07700520d041a68347207e470480c4d3984360cb2699c0e501c60fc421f48a7879e04f40398071035106ee0dd821b00e601dc10f8f3a8377039c06a81bb0af91746020925a8377123c1e780fb008217440dd47c18c7a3bca2e8d25b102106ee315848f079e03ec071807700ea01cc014824303c607ac2e88e771cb2391c0ec87c107e20fcc74f81bb1d091f0607181e3005201dc1e7848f0ba239640ed860903d61f049b18ea309ee3aba3e0c0771a721e922e8c1e30abf0354790448f80ee01c41e780731a6637646c7811f0ba2123c6ff87c11b56086c0bb91a31022157c4538dfd0c7a367c07a8d6a9b3f18f4315807100ee01cc6c7821b1a66090c0f58d6b9de635aa453c62b00e201dc0398d8f0436047c0bb91a31022035400e81030486078c0f580b31ad5157e038807700e6363c1e78dd90ba21f046d5821b023e05dc8d18811262a37f408185610486078c0f5855f1ad51586318931a8abf040c038807700e6363c10d811f02ee1ff441e912500ea36f406a8067003a02c4186855f1b8e3804190856d0ac2373c45383410fc9157e081807100ee01cc6c7821b023e05dc8d188110fee46e403a8dbd01c600a4047834704e24264176855f07be090c0ec81e51b3d380606a801d01620c3403a807700e236f41908dcf068204041ba4db383d603d405347c180ee01c424781a51bfd123e0388077005a0074247859f0b4a12946f6448f80e201dc03985d5027a038c0148a4d0f8235ac2478d9f03b607e40d5448f80e201dc09e8a4d0f8235ac06a801d016601c403b80731b1e047c11081770fee1fb43e08d6b0baa04f40f1814f009a36cc0d580d5247e01c403b8d33091d1f06038807700e6363c08f8e011b3e08843e08dfa9c03011c038807700e6363c08f80751b7a038c01481db22ce078c0a787eb0fde465c3eb855d02ee379c05e83f9014a3bd46e34a4d8baa3e744f945d180e201dc5268dfd0ba2224c6ff4dfb808e07a40a74d798fde201252bc02d003a183c25245d18ba217ac5268a56899f07ac2674a57805a00742528634949b1744315807100ee01cc6c78d33079e04f4073802d003a35e46d5821b1c0218f42f58a4d094a4d5c6f68d6b009e38644ea81eb01ea19fc121865f101e146c3ea8dfb0a4e029a526c07700e2380c36486c30d96293452b878d261538066bc8d7d80e201cc0d540d1808e03d40684d7980e201dc0398d8f0c8238042e28dfe8ba34c5403880771bfa37640398d8f0bbe37fc0d28dab263618c42e89163147e4d2c3c84d778d2a0d040808db50996004c00c93068c6b01dc0388d770c6a37b26bbcddf1bee136470946359bfa13bc70143cf9afa18d403b8071079e4ce46ec43cf9afa0f3c03b80711aee067c6bc4ef586220c4c6e782cd1b653bce07380d526ae15fa70cc0e701aa15fc37c89d49bbf138c9a34d778c6a35f46bb83ce9b1b01cc0388d8d09ba36626bbcddf00e213740cf8d769bbf01c40cf8d829b0336f46dd84dd1b890cb6196926c9afb386427b8d7d1bbe360403b8efe9bbf18d46ef4eef862a02a2774c64126293b96988909e9c3301dc31a8d7d20c60f3c0cf8eee9bc31be48b24ddf80ee4cda6bec63500ee4cdc1e7863509be13ac0cf8ef48c6b0f3c07380d5005a007431a84a50b6635f427284eb1bbe3c326bec071005a007425285b301ce03549938d7d1bbf17ac2be4dc380e601c410f82291b09189e42d88750c4d35d60d282148c6b01dc0388d750c6a3be477e8d788c6b18d46c0c19f079d35fe17490e29aeb0f3c50cd315005a0074452c5eb09491ade36487968c6b00b400e84a500e20f3c03b85b31dca35d22dac7ff110e189a1e7c0e701aa00b400e83cf0b6a18d435b88a5094a183c2be48a580ee01c44528dd909ea418a452c4e909b6375a35bc635079e01dc0388ee91bbe41bc6f084df20cd18d61e7802d0052) (q (ReplayFast.packedGroup 6 0x18fe2ca86008c6b11b4291850a8b0b09ec2c245d381e64a822e8c05109de19c424e4561882a3e9225ac61108324d4222cc5dd0bb631a21e7c273057d0f2e17d833287471e0c3c9432d873a1d8a058c69b25f9019e03980b10796019c19684e909d63d22196c07300e236542738d9880cf019c0398071079602c407380d5065a0e8c2be8d9287470f2c992432d80e6139427593151e8d03960f589e080cf0f2c05883cf0ac2019c275864100e60394196821f1e950cb60398f1a81cb13ac32080731e3613ac26f807301ca3ccc03984b51c95039607d80410c5607ac19640678ac201cc03883cb016234bc2e988bd130a27cc6b0807300e20f2c2b080b10ba619046cb8dc31b0a18f431583cf008e03d40f58d9900ce0c34350406780e20f2c03980751b1202c434a85451a5e174407280d500ce361c136933322e6362c1a7845907321d246cd406780e20f2c03980751b1202c434a85450ba2019c1668d8b1aee0d0498385cd0fca467c1d18813048e110c1e945d3a6c636322b0c07300e20f2c2b093251b25158605883cb00e613942758f46899f161c2d3444d808e133a1e5c44d005a007431f88a501620f3c2e8863f0796113431a87c1034a4c8c1e780b10ba218fc1e5844d0c6a1f042b08a110ba602c41e785d10c7e0f2c22686350f82138c3f8c5d50f211f0650c81a5023e01d40388e051b8236bc29f847104361f040bb87ff10be132c34a8e128f8301c42e78e108c6b11341e5863f0ba206941e7811f0162039c03a8071005a007450c84a50a3617ac31a8dc11b5e086c3e08dd30682040470885450b9e4caa3e0c01d089a00b425380e70a36197c37a81bb0ba118d6058863513b2173c98d463580ee01d42b28567142228fc25d8a350e2e1aca226c3cb0c7e17441e780b101ce035445486350afa06943e087f11146047c2f588c113aa11343bd8e191179113606a801d240e1132460c21b00ea01c46dd8dcd1bea0d0408085cf0a8a426245ec63d0f49228e08f807100ce283426e88a3019e033406088c1148a293445e8db0949b01c46ea4a4580e237aa45ec0e701aa110c45e4a0d823e039c06a807500e2019c6dd8da91b9a37941a0821b0202110c46088bd849222e6315857c914701c426e8db109ba01c46ea84dd00ea01c46e281010436047c0388067068246741e68dea86470fbc19148a18436040484c444d889a34cc09e80711aca082c45e849111711f0650680e701aa01c42be88a10bd61f0445184911a61283604580711ad213746b949f3811a022c04780e501c601c4014802b130a358c6b383f3060610640ec498581aa00749034635879618d2460c811101a468c44584b702ed22a61e585d101620f3c31a807111821d246fc807500ee1acc3a58071023e01d403382cd0d0e29146e28df71b6e1a6c235804f04da22a48f892fe9183039c06a857e9037039406a83dd07311fc60388da909ba36c21e5c3cb0c7e28643f880b109d6137c31f85d1034a3eaa3f8c3cb016213ac26f83cf0c7e039c06a857d01f6010408f802d003a18ac2f5881b094a086c08f87f12346204412181eb1d51206e07d84b5249e1fc624790ae896b4d0440d44b38116024473c43cb81620f3c020863f0ba2069425a80fb079612cc93684e509be01d47ff8041023e1f243f68d9e896712cc27584e509be010408f90a91fc209b43f844b380ce12cc27284eb059a4162259c21b01f6047c92983410f8e47248cb918b113612ec25b8dac8797139427584b31d7a13ac272807520260a0c07d8041079512ce07d84eb09ca010408f807500ce230480984b31fc1230607d84e51cde488c3e39197091e3aea1e5d26d03d6010408f80670f8e1f248cb87ed220a05341e583b48967022c25944b589ca13ac7de44b384da12d491184b3213512d6136808b01e6488c3e39197231647ec0bb84b501964a0a453c1eb03ca397231fc0b10c7e13a427587968c7f02c445385c71ad602c445384e10c7e0f3c2e3813d0bca293409e80e301aa01cc0388029003a28340d5825b1182076c96d8da3212602cc6b7463f879e229c05885c7027a295c11c8d6b0c7e4b344c285e513e616e43b784471ae3106c3d64d6b8bce284252bc13d1af9229e1e7813d00e601c40d580b1215602c41e780e701aa15f408f80e301aa01c4014801d0c56385411485450b9e123c3ff825b110e230431085ef03b636940f480b31ae1174603885d1114e4ca46ee48a7879e04f407380d500e601c42be88a70c8206ba40dd36301ce035400e857d240e295c3d247f181aa00b400e84a7016a367c336830d0fe2206c14845d1816213ac27280e701aa01dc99d90831ad6229a247c22908bb173c0bb40b18ba2123c03b845d0162039c06a907309fa41b46b5c6410af91746247807726761176058848f079e01dc22e8d6b1e1635ac2e883cf1b1e123a6cfc0d5005a007405984a503c6157a6c7cd8f01fa04f403b807500ce4d3c6e38dcf09fe401c85b834124a61f1c6cf90c29b9f03f403b807500ce401485a834124a61f1c6cf90be9b8f00b400e8dbda20e36ae7ce84a49b3f08a48f44d8f80ee01cc79c4d6b834a02c24f0c31501491746058848f00ee0694842448b86de112a22ec48b08ba01dc2e88ee913c234f677284f109ee42f24f0c0e501aa00b400e933107321bf425345d180ee4d549a7448b80ee) (ReplayFast.packedGroup 6 0x1b0c6904dc982920eea6e3c2a10d09242e033890a9b8b1b145554dc385421a023aec75d0db537061ee82dc9b7708fc2b6863a83df08fc0f74db786be1d3a6d9c27b06b60c2a6d7c385082247926d6c22d04d136a63b083b69b4b1e946d1c7650f59367e07f92fa9b37184496c46a181ea1a82093c223024d365e35e83a281cb0404072444d81ea11326cac0ff2485364e08290349b1f01b48f34d8d81f6090a6c5c53b239d362607f910c9a9b08a46a646c18a8e1b020e1c34d038527562ac89d487971bdc1e54d87824237ea024c0491ddd36162758dde9afb41c48424d73844a4bba6b6c6bd235535a607c904c9ac70d5c8df4d3f808e34fa2c6c0f90b192976081914e947704048a449ef8a7e44c24f5c22b22552726037911c937b00fc88549118c1a2972486c60b122118d629b863491f3105c7ec48f3808e36ca473c40f1fa5211e35d8fdc90530d8c8654821821a481a40ec3d71ee91f8608688208e8f101c89f46d98dea3cc2191c35d064512ce20a8e9a895b0d6c414442f9ae6022c047831b11e502de37d86f3018610bc06d80b7016a35ac012851e885f1bec37980c30a3a146c6b580250171030e5258d6f016902ee05d86f30db21bd4527890d0dee23f414580c2818f017415740c38116023c18d88fc81771b6448688e711f228ec256808d011602444de8e5b011e3a1c37d8585096602ec076830707f21ebc048808b0e42155475b83e90d2a3aaa05dc4ad137a022c048890d11ce030c4f580ba8187022c256808f012226f474386fb0b0a1be40468e5b121a1e8406c8305060e09d41fc8e6d072a358a05dc08b01223acc05d8eab0df6023c743890d018639b413a830506be0d4c3a940c380ee022c04780911d0e1bec2c284b3011a396c06187471d723adc3a9869106a6498c97f8307046608d441183df1c923a8442383cd085d02ee045808f01223a1c37d858509661be448680bb0026031c06180c5095e20747368275060a0abc1af80570fc235b46da8896903b12bc2598091011627bc6b680710e8e1f8435983e88e8f1be437d808d0116024472d808f1d0e1e840448747103a0d7c1fc80ef045a27224f7c0bb018e0314048808b09ca414c3da49bd921a1b6447c88e71ad226f44f74d778a3a146c2ca84770b7935ce479828b1461359e6b2896a9ac3147428d803909063c0c18449bd921a239c048808b1ac227ac25686d90116023c7468e89137a00946b3851a937b12b4045808f1d12243436c8d691d1a26f46b3c5530aa23a146b98d671d020b4c3a94d738176000c2728d7300f926f6045808f1d121be4486851b007211dc23e82af1d063a1473584d9137a0a2c4714d738176004c063808b011e1f1c3e8885510e613148a785cf0b863984721818d1d1535be0118025060a03b428d4d61921a1b646b4858511f235bc076835f0a3611f46b04d6f8b0a0c1401c851b0aa615446b0c091011e1acc69783e89a631e7c3d487af0ede0fe4300495f8d361ed2256c90d0db223e447384ad12be27bc698810d0f3e0424323810b11f2257c048808f0df23584818902d1f2a18c47738a309ac303642c28305060e09d46b04d3191f2257c47380b500a602dc0f180bb0006030c04680910116023c69890311eca37240fc8f9524da1f3440982430c6214ba52ec1cf0c0512b648686d911f2239c3cf8a5d01b6043428e851b0072009423b84830c02257c52580b903f616f44f7890d01721be415784ac94bb23e4473879f1ad2485405b80b50046009402e8a5d0a3603b42a58305095a27ba6b5c7a10f3e28060e788e98c021ddc20144ad91ce1e7c046808f0df212b44748f571f923f140fc86471f0a18c4518849713f523a647489bd09222802474c28b11d135a64af88f98116023c47c4d65811a023c7804a5d804a016c7c4851e9497036406d83050072146a47cca5d11f21be47da8a4a9ac31be43d0808d0122022c6b08e5b1cda0fe46b1c9c9021e0b626b0c10705b134ce1af80ee939302440458ea11d22399c231844313922372698c585016a008c029805d060a0d4c16c4d2f8ca61b6a51dc95f13df23f437f80910116023c18d85310db60a0c244864d0d05257e37e86fb1dce293a492c1610b7923e652e86fb11f123a624b88e88db3243436c88e70f3e02440458eed0a5e257c2ac89250c8527ae2ac852e93930a2c4c849ad8ee20ff24bec2650c8924962ea86d911ce0244045897d0dea272449286c5135a278e3c28790939302440458925137925f6048808b124a27224afc08b011e28ec37b86f511e63ed4518491d84be4a32488c1cf0c7d1b66048808f0db23dac3808e4107d1239e048808b011e247437a86fd0df227ac4f788e70db23dac36d870107d21d7c3c687ab0632106c1b7897d2426244248ec9e31f6e239c37b8ee713d5244621a895e921b2444048808b121a247449489258ace14ba48ec6f30df22494773891c989310d43d54a578cbe1bd43404a4da2fa01f2522c04100f528fe3ed81b2946b043405b4a19861e4372401c55306be1b9439a47b590061ed2508c27125b92836030817093e71b1435f8c4893c3125c8d048a7914e39a47aa49d98c1e16e24eac4e51a79261632e86ae914b229489b48c188060c7c8a14893914a384c4498e1691532dbc64c8149154d22969b3934e914746a465f45d3807e174a3e0c1072569))) (q (ReplayFast.packedGroup 6 0x2647248e450df614046ed8d9705c228045344e498df21bec3d0879f14ce2ebe0e78213175e04f47508a369497391437c86fb0a02292c7db4baf8f3e3a6c6b589e71a61292e78a8a771ad60b845d741f5a65e1bec3d080990f5e26b42a98725149603ba050c1e302ba1be405b80bb0df61e843cf85010142052472481f526d23f22050ce450df21bec0504f159f463ef2050c3df014107d605181491e76140478a81b50a5e07d430088e90432040c24182e10b0a35bc28d8d2f06320c6c0b885352666389a7aac76107713d462ef87949d37075421e86011cbb1dbc3d64e4982924b040a48ae50bca28da6d2c41b22bd333e74d8cf498d70e4c22f4c5d8bc62a925f5c5db0bca328a5aac11f11412c8e20681cf1cb92ac61458dc8953b0eec1db87610eb616ac338879294eb43b45aa4a65872a49e2531c6c9255105760ae8beb1e92298c54e8a6515022adc7d38a74953b05747a48a63153a2ac45938aff97f23e9c67f4ab19b4a14045588c6b15fe31740518b22956314045584b238ca23d942974ab19c8a2ab48ba87010f5e106c7a88444955b333c5918cfd17ea028c3c48fb50a612a767a48a631c8a29ce5c38b89169629ae3c491e094c705745f58e45153a29cc5318ab114d62b3c565849705164032531c50117d6391460d8f55155a298a60dcac9150e194c3c4839d065a1e542d083b694e72fac2808a7314f63d5453b4beb8c1a10345008e491ac12a760ae8fc51f0a05242808c1b17d64b0454e8af29fa705247418a369f0b05747e285011f093d967b286d49f934b045f34f8582924b047c29369146e176c6004fc58a023f145714da5880e36927e2ce4507be14040504efd9dfa1ea2050cfb71f7a0284051853109222dba7decb7d1b2e2dea7dbcadf1b2e2b827a4ce011e913ec67d880a30a6214bc2ac8fb5051645d418e87011f5d3ed63ca879309e632627d8cccf05160ed41ce8bde9f5f0d9c3a94aad955a29fc7d3c28b24613e962d291a09f47125c6ed853106262782500c60d081a28027c9c48325bd3e1e1c987509f0b2bbc5738f55892e45d438091530a5502866ed849722ea0d2c29889e101460284137922120ed397630087690f4936de2a980ee97571dbc3004b7f9b6e0c125b0c0a306352b8e5718bab16fe2a7624b8a85814614c252cc05d01650576542840b02ba39747c98e45135a369420d843d14b22d847aa8a9d15722ad43c18795156717745594f5598da1e0c7aa4a9d8816111454e836717e60ccc7bbc39d1db12d865b08a7522aa2e127aac79508b311646324f5186ce1d3a54ec40b047e3e14225839b06ce3d541da4a858816057472e8f93135a10f452c8a851ea22a740a48a8b1d0243b27abc36706652a767408a36950b102c72e815d1f2626b421e8a591b4a39147ab8a8515362a742f18f4b8f061e52542c40b1cba05747c989ad087a29647ab841b1c8a3e1c7a5844506ce0ccc14183b521d20e742f18a8494b302643048e490a3600b4077838f0af2296419b4f579cba102c72285011f0e102c7ab814925623dda7abcf570bc643b45a98b551f371af495e4f978a96190a7c9c0d901da0df428d83371f1b00940594f8787123c327c2c23f081644bc1fe81b508363824224809b06ce0cda7bbc40b1eae05241dd83b705060e6c19c912f013606d478a4f5797462de424b85311eae46827bac333066e1d5414f810d01653d9638091529eaf0a0c04d83389eab0a0c1994f4b94ee365c53c4e5d9e9639727a8cba51f3e2d5a7a5c3890ea2146c2428fa89e93146c7a3c54b0aa61d3279ec41b08893b6614183b49d9f3b3c76c81e71c7d1d462a585530ea13cee2ce81d70c012fae9608bea98374b0460d4da5886a36943d685fb0e8f1dc43a34f378a96146a72ec2e102ba14047228baf1e6e376c72e8f399b2e340a72ecddb1c8a3a0c6ed8a371b2e397279bce45175e3ce479b8cfe9e733ce46978cfc9e7334bc5648df518312ebe79c8ddb1b2e2eba79ccbab1a5e2ea26d4cda90b553cde68a8df915953cd60a48a369e6715942954f31847e3c862b2863a9e2f162479242f788fa154428d415d881618340e7860111d2167424182f70a364484057815d04253c3615083329b8f11dc6e349ad935a1eb2785c58f0ec53c0e2ed8abc9dfb1c048ba4b4fa1da2d3a77dc06713693be62ef87909deb0f7416b4e1188223842779c09921d616dc2dc847702b200ea606d0ed18193bbe8768c149ddb1b143648aaa9dd302642db85b908ee4a2a773cd971a4d3b962f5864489a313443224ebb8bce177c6874eb98bba43b2756c5e721d925e603389789d57019c4e34ea38efa14b2750c5db0bc6342a073c02d01cd3a7e11c84469d3717746754e8d85c2376a734c24d01dd039e07385209c0312147344db786a636da13fc27f1c013a262ef8cf09d07176c2f28ca89d03178c2ed8d0e9cdf178c8784e6b846604c40ed4e6988ee19fa733c6c50f2d39969a98792973f14045cf4e5d82922b3a72cc64f0d7619ca725c5dd0bce324a452c3890ea5224e45288929c93390c25e4b9f973e2e9486f8b949c8f04149234df98b1237e2721c7650f4938662c48f34947f28fc0d84e158f0a4572708c385067538160a492b09c0309d43404dfb8bb609726fcc1491e6937d60a492c09bbf05242d44dd5845a03ba6e9c2830775373e0a483b69b9b) (q (ReplayFast.packedGroup 6 0xeae1d583ad00753d4604a809304253d2677387949d3f29cc206861302c2106c21e8ee70f2a17542dc859902fe3d1c90a8e9f04293d1e12b8215020e06aa79cc75f0dad29ce4868a729e171e545e0c7870f0a2f02779c40107fe025c3b88ef2978b43b47854a738c262f1453947478e8e3a3278ac43508c12f0e8768bc2978b10343098a1d0ede3a345e281610b7e175478a4f3382c2184c2068213114a43d401180b49e2b1dbc87687ad08363c2c5e1cbc3177a2f0494c8bc89e171e542228785180e0dbc5754f0986a60c12777c7711ddd2f164868bc49de710d41cb84011ddf0d7c3d54ee78f0a1e1c5ff4bc58c2629cc30981ef0ede3a342068613143a175477790ed17893a8e0a7917904853a3621a87ac9a5b302487b8be4978b302460b8be515da34b45e24d0f997634c46874a1d8ef6287272bc4770a3539263bd83ab0cc61de2706c509241138262848f329aef1b2c3cb47518c261d426b5c161159d34c63c28f509a5b0dbc53984450b0e1ddc20d90f7036a0ffa693c6b50d6234862aa912899ff13e42954c63876e112c09e8239041d09fe13f83048e8b1b2c3a24c618e021d0a60dc6bf07452ebe2b480a30a5d2e7e32e8682964f15a42ec4a9b95361b143658cc0953734b43648cc88ea317540f741f5851649aa0eac5d50f2d039e3c28792814302840ea8a9b03ea039c0ea8b9e83eb07d40ea875096072cf469188339f4e30520fac1d50a3e00e428e80ed060a00dc2a9854b01d6028463081db183507be0b085be83ab028430581d50b2a349c30041d5814207bc30585950c0207540fa41ef81422434073860b0efa20cc0f78a4b8df614b20f7ce45164e292c30585950c0206d40f7813d1f3a35dc2ea8edf097907be0f781f318c6028c5814b279dce348a55bc5dd0bce32a254dc60f156e3c2254cc2c90d650ee614583b8952f1af43c849258c262492452c40307fe0d7418247c3a1da2d1a073c7c30142039c28e851f08ee120c452879f1f0d229620385bd0b6e067c0cc8a4681cf1f0c07380a1114a147428f8039004a2c9c25e85530f5e106c3c08a970c263b847794a978a022ebc54d8a9921be2a5a630c51f08ee120c3098a72914b1f0c28081e3114a147428f80eb006e076c63084bd0ee23a348974c618f86147c01b81e30a3a03ac0ed80390aa6152c0768305183712f43b88e0d080529ce2db85bd0baa04f456a48a58f8614742a58553114a29ca593c60f19fd29ce28f803703c6147407581db007203b40508501060a12f4539877108061e8c67f8b26971713e427984e7213d2c9e7228b2717161c0436a87570ca6395c65f4b8b8f5e1ea420d878122aa436c3ca4b279a4232dc3c186c30f252c062ef8d0a87730ee45c586768f8702842ca860b0c0207543e181f58efa07d49634aff827a4b020fac43503e91f0e41987c295bb198c14b868095ab4d4c3ca48338df23d2214cc66305321a023e1c0a1121a2bfc41985950c1618046938ad515ba1f0c2ea8b5e8f87365c3e190e895bb4c043ca90e90f061f0e72287c295ab2bfc4198501014216543058601036a349c56a8add22ea1c0459385d51dbe1ea256ecc6118362c0256ac0a10b2a182c30081b50a022b548ba870115ba2d7c2ea90e921da0a2c5764b5f8c161654593c5b71f3a11dc03184a695bb08fc0f7844b027a0d9c6bb854b0ea52b562ca860b0c0206d42808ad519b6306c59c4ad58b2a182c30081b522aa07bc20d813d1aee29be2a987ae90670284486883314ee29bc7228a7894df29ac537483395fe02842ca860b0c020f7c0da87370a02349c56e8ad51c1207bc593813d22ea376c2dc85bd1aee0d2c2ea84890a6a3e6c8d08713106641da56acb5f18362b52693ccff0a3600e401680250bd63ba267fc54b1e112b7656e8b791837028c29881f31717122409e85bc964f2dec0518ade95ff1bec050860b1d452ab696090ed027a17542dc40a18142147c5568ae38df23802556caad15c6306c5938aff1715319e37c874c95c733fc5718d27155a2efc1ce8e4518da194c050878718ce3c2c6324d27814214742a987af08362ebe2a9854b1f5e1112571caad014239145c48d9714e62e1a556c0a114e6028428e851f01da03ac2a584bd007200dc3b88751060a2b8c6b086470a3e00e428e80ed060a03ac01b8aad0f42100c12d81da95c7391457180a10a3a12f43c08baf0f261af47bd8d2699ff028421a8cff0f5d2b8e0508ae3156e34c428e4d618f4618440ed84029a63154c25e87810e9a1e7c7708642983702843a8c7510a392b8e60d8ae299ff154c28e4c1b814229ce37c8a7295c70284280851d097a1e0457186fb175e1e542f185db165a3e8c66a4baf9d421e52571c0a115591d4637d8750959f096410a4acb84b64a3255bc54b0a392ab67a3851c94ff0194254475187121d4253dc28b21d129ce7008f470a4129a62f18c1082bb1dc43ba86ae814314040ae86fb0df202847228aaf14e629a455b8ab914d62a02539cf3919fd29a67228a731c8a2ab48ba87010f521e047d88b2514d62ba205bc5cf1c7502860ae86f90df614047228aaf014202dc7e98a4b9596365c56740b795c629ea050c15d0df62abc0508a4b14d2391405b932f013214045d78fa314fd2abe3cf8d6b1ac2154c6984a7f955e29ac53f4baf9c8a1be43d0879f175e306a534c0b7265e) (ReplayFast.packedGroup 6 0x2c2262fc1b50b0e43da5bbc5d505160eec8d0813d20552bce8768af295b719dc53d875184ba43b4575467791f240b42ee8ad9172a40b456d88f918be17d632885dd0ea212245bb85f50ced317e81688f918bd40b647c8ae715b623e430c4ad3a1da2b4a30cd0ed169a18542c791030c312cae12e8b2a97fb17742f18b1e95b72b6c4d788f9121a40645fe915d16552ff65a785dd1f4e2ff256dc9af11f2243456d8ba197422d3a7e4c28b07760ed409e875f1f9216f2815c4890b7d40663c2878717f9405614a82a300753bbe1ee8a469d730e942068eee935f26bc0618eb919ea37ec685500d8f0a1e1c6004eb9818626bc75c85e31fbb43b412e8c009d7333ac75c8bf49f4b0a2c9b48fa521d12d3e53d8b4e9fb3212c3e94cf38eae19d25ffc49713c23f642d64b51a5761d0c1878fbc93671c043d849af99e626bc7ee89b31bf62cb47d38bfe936733cc4d789b31fb92d2e8768b50935f2d2c2f189af21d20a2c8768dfb15d526be67989af1695401e14591a10b4a0eea5a5ccf31696401c1458b1f1d722ba2803d0e90bba48c45f75005892e12546484fe19fc22cfa3c5c497092a322232dc39d076e163c3c5865aa0070b8418b4fff8fca21d43104bc5881a00d45e24fe1982e3e9c5d34fdd970a2c847d38bf29fb304f414183c69faf15a431d4fd3883645ea7e4c4890ced3f1632887629f7b194436b4f4980ee4aaa79ec4971b393c2e24b928e9de703ac2be40c399e6030a777c15f078d392e1af87ae9bc30f6c4004d6f80ce273a679c3a511f30f6c47c4cd58912332e152868298df1fb442b4c658ad2159464f4bf99f6e26de02f8212891b14247b5439786de1d0a1b6c3130a610da62c3860485fb0db41b487e481870bf42468bf9072e26dc5a585e317e2030c30c4b4b96963ae45c149b785fa26dc1cbc48d039e10346318396818715a40614c63886a3bca061c1cf0c1a103431d8239042223a4061860297f318342068a1c872f123430682fd081a28741cb8c630bc62fe42f18f0a98c7073c306840d199617748778bef18ca318c58f4397881a12343068a1d039e0bf477383970f2a176c8778c6f17fe2cb4631c39d06de318a1cbc40d091a073c30682fd143a27f45908c6919f60dbc79e840107fe3bbc1cb4ccb97f243b45df4bf9839e18342068ad5027a3edc1078023047222942238777083618146b7840097e343b45ac4bbd8e021ea2573d0ed16ad26de5c289b39bf62e3a49cc2751e1124d637c93448ebb176c66a465ba46201341ce832d0cb615b23a2c6f90d0d19662ee8cca8adb440c3b190f7044a19640908fc4891b123417e8beb0ada2d3c30c91f30f8518668768b488bf33d242fc456d891a0bf45f590ed169512361ef81e305fa1d143ae85e30ada123487685e317a612662488f84891b15b42c585e307be367487684990922123449c893517b62b942d490f72206050c30c81bf100a43a414287ba8adb178c2b690ed17c515b62f190ed1b3a2b9c5e6848922c22fa43c68de117da15b436590e51d1a2ef23aecfbd0bca3a045c08c89195a2c344d989b70a120e743c3858b1b7e0edc1da91030ec604840a58285044a19647e2474585fa33cc67f874517e23ab464a47458e8a179c5e78b07193a0e7428483b5050617d424486870d061be432e8c9f1ed6392a2fac5090a5614c431683130eba17d23a2d0ed17f22f3c57485090aca45842958bf709121e346f08e8d17f62efc1b7874499ff2f7c7568c8299e733345f98c9719e633e43c385090f2a33fc3c94fc5837e463c3df4fbda1da2f945ea91f3181133fe2798cfe9f6f083c95182129f6b008c01c84a49f0b1e543ac85a69ecb0a9c3434e4b993639262f38cf69c1b1e1c3c18bf69a1f0ac4674c39d0f0e0f425f5cbeb18bf178c2f38b6697d72db42f28b8497032fcc2f28bd496f32de42f18e4a96f32fac67485df192d271e07689b5a2521aca4d7c5e31ec9267e12e90ed12810bf67c2890d0942127c309840d05fa0e940b68f51078e0a6c6878067133e271c4da89af0a12437c4d542fd9f0a1034309890d143a0bf42448b791f0e2e0474f8c5f0f212de65cc8b79174a2e9c7068b6c98bf317c3658e489f6315a42b68b649f5f184c0b090f5242a084a7c3c5e7176717745b44ba18bba2e325c0cb9717022e8494c8bb29f0b10347c283a502da0a941e34f858ea20bf47b2ce9f0f293d260da87469d57194c38186d69d3f1e1c3c28b4c9c932d945b4929916d534b623082cd08c531e65cc8b7921ee2e9263ac6cb16e1317e5d986cb16e52f0e5b686cb174d0bf648682fc94e70ffc200809707550bf617e840d0c262874539848902c231d486d8c5f178631d6206843504b20854231810b2429317e63c8c7518be31ec7068c549a1f10341d5803b178b072c45242fd881a184c0b08f51143a29cc24f84a10912343c72483ab1e66071c0e59033007634b42dc8f470b0e1dbc90a821504722f14223841b07fa1ec417082fd0e0203bc3988ab721b217742f38f390a0a329a5e2c40d143a35c45e24e499d56019c4d7899f139e14244464d2d94e616bc2ea8edf1c91343e206861302c23d4453984a1093e3bec6878e9f07560ffc1fe81b5038e072c81982e100760bf47a485b91e8e161c3b780ef1a5a1ec41ce87010e623d942828d0d0bbe32e27b2c6d70eae1e527a4c5d51e91)))) (q (q (ReplayFast.packedGroup 6 0x1b9428d512ba2563b7a898c1b9240544ae77d85dd223b019c4d5510d89be42a2885c60b155944161ee81b0a2073fbc2e78ff6a1eb0e8420e83d0a1e33ef414182e10665432e38c86d8a17f1bec1c6874e9e4f102c79349218dee2482072c04701c9364e1a28d929d271bcc7494b2b882e2caa30cc40f0c310ee630683b89ecb1be47b243cb88160f2a024c0f7009134fe07a8d3e839b18340e642998dfa0a62691c4091a453f3e3058fcea16f01ac8ce42eb85d644ca6cac21b19b5226e278804500f91fee6ca84e5224a226c00b80050ff542ae04691eea1371c5c28d509580ae4562849cf2b01853a5622283111d290dee1c5837b01dd423e3048646a10b0a849a24fd5882a3f52399c78d0e661eaa83dcbdb180a41ec12e507f8fbe1eba83dc5df180941de20a87a4a0e3018c2525063822e477282cc2672099414e2f589d89e3b1c8c78e504d887210dc077497d8bd625f278ac4071e293a067408c9d0bce33e235cc6eb095a1ae2824cd7d2699411e20e8444a07f16b448a50358ede1dc409d50318cc2127c33f502d8d0e1a0433084a4a0571be42508f64a03b46243e44fe18d521de27eec41304be20da7e6c19f033a0b725a4c4a116913f2e2ca859922cd3f1e30981611ea13f0e11691669f4b08c41054f9ba3660c2c06c80ed06be3e462be87529e8f198c7414f3d8076072c5394f3384b63b92795c40d04993bce24f85970b793a4e38b86ea9d17025404b84029cdb39b47e583111f853a0e37c86809a0f02646834e719ce2407474983131f9939c6738830f062a3a2a738ce7106223f1a0e6c1cd11d139a61a983069bb346cc3754dc786a60c0a6e1c0d71de535d6032867e9ad3012c6b44d4584ea0c22691c3a50785346e11a91669a2b0ba47804d0788ee00ea62fcc5f185a179461e4c5f8bc6317a66dc11f02ed120e241851897032e042f38cda99e7173c8f7431b85d20c6a677c59d0c1a2bcc300851b039a4482673c1c90c01336e5e785e317a92dde3aa8b770e9d335e020807c98f311d45d04c5f8bce309a606c1350ef12ffe27184fd1bb12f8e340877507812f16377871d0605055e0ab803a974b2c342f18b0697430e9c1d4803a9693105c24f8b489733017c9494b778a9e15f25abcd990b9e380a5a7cf2b0b9e412a5a5c06d24dd2d260b68b3d9f220f1c1d3803a9667184c875803b02b216e2126c6110f49084e10a8213049a459a595c15f0791116622c85e50bc6315258bc25b0c9104b6096812f0ef12c0e3098d750b71095e12b8e6895e718342ff4aed8cbe1bdc6e1412784e2049a474c59d0c0110ce20c82fb0866073c30688e895cf4744406443385f6197c37b86ef0dd6154c6e38518886310c42194adb8b36146a56ccb970bbe2dd2569cad30bca176c5844ad3963e177c5834a539d0632742ef8cee8e071c0c2f285db19411c0e67385df192916c635e86c517610ee60e7860483df0ee45298703018618440f787ad0ede286a0f7c0c30c2210340f7877707ee3ebc2db41ef818618440f785b90b6207dc32245b1887a10ec0618611081a229401587510c8507be0f780c30c2210f45e2817f081a16c412d81ab1e8e351410a4aaf84b6192a0f7c0c30c2207ba529c0c30bd60ee2518c47509a51d462bb857923211c0e1dc840d01861df430887028c330f5c52343b987720e943a8839b0c322b9a3a8ca5307720e945818750877328c45578a5307722bcc8768a7b16ad0ee655783b90ea32b4c79e875121da3e945a44ad3969e2caa529ca5314612abe1dc8a53155e2b4c6064aaf955e2b4e79e90ed0f2a1e145f04aaf881a43b45ff8be294a743b47cd8e4517ed28c67338832945f33cc3c849afa02a0f02478c0fb00f920ce96987948e071bfc3d243ff881a10f40e383fe892b125c24a467788761c943d54495892a321a2fac61113ce1ea22b6c651065910be35d870316a10ee6061861112222abc59140c38bea17541dc80c3085e15b43bb839b074a2e8c1db813d1d4233d430985b88adb0ee421780c3135e243468d8d2316720f7c56d8ba31822184c5188a2f03c61e1c1ce8aad076e0ed42c38285051215b466d45f58772030c21790ed182110be1dc80c3085e17d42ee8d148beb10bc1dc80c304ba3452217c5f5135e030c1dc83a50eee184c2178e15155a300232dc13d0b7117d62fa80c3077223c44d786130cb638546008fdd073a17541db813d0b723ccc62f8cd68cb7341c2ee8fdc8beb0ee40618b33085f2d4c87685dd17210ee61dc8677074a10bc5d28833167910be33b8777135e184c52985f5162e26bc32883b90cee0e6c3bb80c307be10bc576865a8beb19dc1d28b4b077319dc3bb89af0c26294c33b83b90bea0e6c30cc3b505162bca2fac3b90cee0e9457343b9935e184c328867707361ddc2fa83b90ea217742f38b088beb19dc1d285f515b2177456945f5935e2c5c33b83a5174217d430c4b378baa43b258bc67716071ddc7944aed8c260ee2478c90d135d19de5bb867711e2030c58148f196ee19dc061842f135e24341ef8b990cb72cb459b8aed11e2078c32d8b1697332ddc1d886771dce1e4c7d386bd0d8a304c7228fe096ef19dc4d788f9121a2e3c5cc858f1e6606d463c4adb881a2b6a599c40d135e2b6e0b683db078519de5bb8adb0bba19dc5998fa718092dde56d85e70bba19dc4d7861316ee) (q (ReplayFast.packedGroup 6 0x237a731c093012e1bec93a499785d225ca4c9c9930d7a265a728c093012e49d24f6c96105d227b24b9c0990126025c04a80a31d0e394428481b912e5229e4538e62947b025c51e8d5d1ca628cc35e8a389cb702640498095240a3b2c7a981eb1cb51d8637c83b70ec20e741dd82830d0e12242d5893e9d9702640498095240a3b2a9bbca2d0d8a28924f2c9f10d8a27926f7c093012e37ba9b8c01f00624dc29bac9f7145627844ee53738d921af44e2537187120aba9b7c7730ddd4db60a48e349d17101c74553698df64d9e1c4874e9f2b038401991289cc3026404b80951f2a0f847a94e4d8126025c04a8e4d07c23982467cf99119d3d3604980971e9934f62758d3ca6cb22f43aa536192ce0ba45155357a6c24d5a78cc097012a25a47cc84051e32246a9b1c2d10d014d5e1ee9356a6c310d41c2807ea6bf037c06e807f087d4d7671286711c614d6e0f38242a6af4d3c76d807ea69f025c04a840708013e6604b809508123e62938c9c924e235ca994c8ff14be0ba44bb53038f1a199499451f18eda1dc48f8527f807200dc1d75273853a2caa6d1c65f006e0bec1d68921037a44bc2a981d70a31357604b80990379356e17d840b07960ce408580b28667105414e83329aa70c848ec4d4fa58601fa6a5c2650bd916c62d88ba90d7e2eb26a3c75f0769350642a88769a770204676d27322c92d5608688318a9615fa3cdc25f0c891e666768799010a1e6c93f877d0ef612a423b8d4f05a60684165818f1ab2356c6a58d411a8e34ec048853f06822d523cdc7991b4633b42ea879b1aa64d3c0d08d5709b613b46ac8d5d0c8a20c26a9cced1aae1df42d28c928f3333b43be935b26ba1e646a98d570b4a49169628bce9aa713d427d8d528f334d6c9ae8ced0f3213d46ab47998ab24c0c2a6935b26ba368c9ab8ced0ef61e743be87990efe02043e6884f1aae16945b38c990bd218ac91e932b0b060a0c583811924894c0e9ad935d1b464d5c9af80810f8e2154676877d1aae35642d29303193e151c3a0535f8baa35f29aec77d0ef6128a9adcced1a694d5e67680411a694d5693980808b0318ac2c04d7b81f245942928d7aa6a74b145f7489b81fe226a9a6c5251b3d368e3ce934d1b4644761328eee9b4744746d1534f99da353a88ec5d5269a4d4c9aa911d269d4d563b5879d01be3a2c21f53538f364d461298644a69f4d349a785d50f361e6432286430aee03bc6b183650e9d4d3e2ea934d0f364cee2bc933aa69b1df45bc527f8ef61df493f534b8d7e1b1467e53479a024d0635e8d04a67b0e04392874e99db175409e879b0f3a1df43bf8ced0b4a17945bc8b6902922a8c12d82150c96026c2ac8533190933b63bd877d19d61b1435e8cf11c8a33b299dc2630c953aee75d8cbaa0c33fe479783cd20c14ce611687469eaf1074871844505c23d5a99bc0ad0675081e3be8419040d4cc6096803aa65f1c9c332878d0d6107c638081f0a6570a2c91e53298e4e1aba973c02325cd4c9e15086fd0d014c963cf87a1042148ae9159222a6471b14564531b8efa182c3d24ea3823e086c75153158f3e1e8c19b52fd80ba4a4a842c5e31b393a4e37e90849ca71994749483ba5fa20ec729412f825604bc30053118c2616f2985c71710914c0604b835f20c54bf60f58e52a5f707ac0f28e4e856f0d3415b52ef8d2a497296fc6e50609257e2a3895ea5bb03cc03e50b986be0c2a808c54d09a9400682687ac9e9f190c08b86449daf1b149474ecd9d9a400434790109d9b1a5434890b89cc738e476681e71dad394e73181e51ca520ee0f48f4e866b03d40f588f3066a092a123c247102620ea96dc033094d4b660928176a5af04940e052cd88260842788c27d06053b167628f110b9e3bfa95ec47b094d48ae9158372a56b11c429f84c6a5631e1c3c28bd0a557035c075857e9dcb183c77252a38a96395a94cc60f253149e60109278a543019401d849f16394a662f5864aa517462440752878cf62c723f3c26f061e1f9a926ce2b1c4a49347145279806e129a937c039006e0ebc920526b8c1e08e4772485390a61f7292ecdb5098e496e009801922e5494e37c8f7ea29f1bd48a74f438a921c521eac06b00da0f5276dc4111db5216637d885887a30f541e8806b1e85493e30486009f2f3e5c2ff524782ce0f22921c363079d48fe0329287055d488612c84131ddd481e29b8570963b01941574b1b8de63dfa58ccb1916361b0c582488187b6220258ccb1d16321b2458251fb974200ec0a983c2a3e710241e34b1d854a24d458e86cb160947c61e087a10d0128be3628a2e91031be41528add22221a041e2847b00c6054c01d43d187a20f5411381768c4318840e09189110147be2ea8e669e07145c2ff4ab59e062ad28f3c4070802118c1169062a3cb0e4c8f250f18ca243c433a51e188220e3423151d580ca341a736c2e1062639b28e7c5f11eb946fe34d869120e546961168095022e46928d5c22d03b1468623680510f7d45b6034916ca33b010409081e501f6070480e807ca32308a42e28cdaa2ff15149815179812e0d6c07751658a7e11c42625163824208640e051618c5e087c6c6445188a21e928afc22925ad454e086854b0166009428c514f8cbe1baa8a4c7190e9d44fe38c86ea8c7f182c31f51378cca2482794c76f1e51286e3098a1aa267) (ReplayFast.packedGroup 6 0x23fc468850901463a44743830f0775101618c88e51aba0dbc2598097012a0edc8f5917b0736106c202895c896702640498927122622b428480a31d21107e04980950be6107c259820b0472140c24589d2896717cc25988d10d9622da2f9c5d913a61afc74989c48bb31b0c3658e9314b512ce18c8d5d083e12cc281c6cb1a622882259c9d306de26844e5844b0a1208e472d441f91fe1b2c472409f9aba0c642f780df01ba034c04c80951f3212cc0b388cf073210fc90e831b083e1124281809f1632235c4558509083a06e47b84503932e237a224c4170c263d4220fcf9912ee1b2c281431b9aba297c365841e813f026404b82e9013e27c44aa8509083a408a18cc0df01ba034c2f98f9906324a444b388cf13160c6c9bb8a2d1aba12cc51588ef073210fc90e809e86370c6494888a7063217cc15288c2863317cc4578e630be63e6406e80d30ec222ec18d8367063223ac58c88df11b622ac47b826911ea178c11f85d9089239342928e608633034c3b085f3115e22ec18d836701ba231448a897f116a231c05182690c320c6248aced312322664051891492333e644b089ed122f438c49e49159da60f6c7b683191f320374069826901be03740498095087e2454222844b1076107411f8f18922b2544174892e918b17cc7cc88af11760c6c1b389dd118a028c7699361063122ee20b815f245a26c44a3924921d90c6e3b0831b118e22ec47bcf6d11dd231e7b6898a91770c6c7b685f31f32259c4578ed326c2438c4a3431b918e22bc2f98f990ec222ec18d898f147a25a417490e312950c6e2f988af0ec23e6418d82831176037406982691da6024c04b88f7047e260c4ac85e31ce2067c0ce82de91ef245c2ac8fad0eaa1d4c3cf87011da228ac9b08fbd144922ee4758b1911be23d42f1823f1e42239218dc5f3115e1d84769831b11f623ac58c88df115623d42f189e1047e18ec47b85591f590c6e2f988af0ec2037406982691da63e6418d88c7122a245c2ac8fad0eaa1e7c76888ba922f26a431d48c79332231218dc9df147a25a446380a30635245611f897f0c322d8245dd375144922be2f988bb1f32037c06e80d3115e357425988cf073210fc90e89050d96107c281897b11ca027e17480990126022404b809506de027c94490168a073e644ae441f9aba272a04fc2e920363d847918e7f202e140c1108125013e107c20e90b6920b26744bb895514be35fc47f48c9883a484a457ce5313ca026404a8f6d1236178c30385870b4e1e5424b8785142d1d8646785f38132024c017801f012a1d8409e85f3119205c499288af0c1a0844302840d0ee6245c48c890523d6258c2ed8964920b241448a491995aa24ac81f86c5091219fc48f4917812a026400f802f02e2183430287730126084420692cd264a037c06e8919122e24fe21f832e923300cc83849178cfe4dcc4df86c3149122be3b0813d1232374c48c8761027a0eec00f802f0ec223240b880950be6024c99288af26ee28b49a286bf145122be4648919012a17cc049801f005e1d840b89325027a37bc477828b144a1dec6ae9093115d23263b0813d1191230e9488935118628a2464d29111922462457d1eb12cd1d863b085f38be64a447b68141135203740698269013202544578915122e244c2c485a7092e181c48f876f13e922be94888af1e6a43b449f48afa1da22ba4facecb0f5a1dec049809708ae01fc37e9315225926c60498095218d26a64d485db0bc6284a4d4c9f50bba27f24c9c6c90d962942491c9d30d8a26fa48dca430d8a28ca2f9ca0f0f0a17cc3ca48c9a582251a45fc28321d11d8645f8761117728b436589b08ec322fc3b088a7944a1b244d84761917e24643b088bb0126025410588c5114e17ac5118e15141d1d860498095041623143b089f691871b0c4d848bf8126025410592911192248c6ae88bf115a24544938ec71cb6230c482c5db122d230e94889151eda246c48b8589118624242ec85a70a46244a461d2c311a60ba47658904917f024c04a820b132626a44668f4b252222fc2ed88c293534a445018a070d8626a2501d2910ec305243b04993926a0a0c049809504164a444cc8761029248c449f492381260254105929113264a444648a091246052450186c91351248e48f86bd1c8a248a504ca092522245470c891694134a4450492c1127d282670c8a9d142d23269488093012a082c5048e531d9e1b1448f88c902923db45198fdf142d3b3e0498095041624ac76788d094134a4404980950416282449588d114163b3e0a48f6d14863f7c5104a099aba4a4404980950416038406f86bf14121cd44668a55140e248c7638e5b0da205247674a09a5221b2c0498095041628244cc8f53240a4de44c18149258224ca9bccecb12b949d60bf81a8a40b24144848ecb886a3b2a7a9c65d14124c9c9488f5311db23ac6fd88ec9ea71b2c8bd841b12ba3b2e04c8097012a100420287a30eee1812504c6cb0126025410588b70cba3b1c765839f1d8e357494893271ea60ba46e78a089ea74a446e788ea9d973574493932705d2234a4b9c8ff265225cc4f84e5394161b145014999a522264e45f8dfb1185256646788b51d8e18667cc89590c323574259899905d2237a30ccf9912b2025c73189930c32394c1748998932f22d44cc898b12fe265c4ac46198c32))) (q (ReplayFast.packedGroup 6 0x41e24acc21b0322387a4aac4e31c79254670f894f832238e24a5c6951c79251e48f8e2b020a010c03e87c710aa235c71f85531c7638d48b285cf0b86387c0c68e38927f043c8b58d5f123e010c499493d82fe387a49dc5451c7524ce07f807c83430684716492f9c5624ae1698e2c924f041439f8574924708ec71e491f89ca13846af81a31c7114761af85530dca200c28d851d007217ec1858a4b0609246e187837492331a3c23886d113de480443285cf0b8646d470f8e3920a213ac0c88d5e8e1b0fd406d832306ba0c7c46083990d9e1cb439b870d1c7d245e047936a922b38a48178e2092271a6c2a391b5239a131c484c0190161241671c88ff834e38b247dd2a31c6123de0138e3c91eb1a448cd8827111223dc36888f51c6923de39d869106821c32387c73b0d220d04452808f011a00447148e21226a4a0c1fc835d061a209c18388890d9e1c3a452c34100da45cc8f6933322de09ac13888851c4a0c34714870f064640a482086cf07ea229247ac217019a23ac2ac88f522d6388c10f8e3a91eb154403b873b0d220d048648e292336209c444870f0d9e0bda477c2d11c5923ae39d8691019a085c1a08e37047638cc03b855108fa23b471788eb219238a48cd882711121c3c367851a91db08ac71d48eb9c6e08ec719855100ee0d9c39d8341056223ac71082190442388c70f810f03160b72475c691019a38ec114821f1c3e388c09888eb238238a48cd882711121c4a475c0d9004e095a178c00300220bc246fc0910a6e4982468c537111f12c471a46c1a44e357a30ed2571c3d16164688e2c8477237c6c9868f09c60d1439e853904761614263423b8e7a0d1434784e30a7208ec264858590ba2214389423b8e7a0d1434785390476223c389423b80320024009873d068a041446f8375061a1a3c271853900de47248e6807d2506357c71382c51c4a0c3c71485850d9e1b0444488610fd221ac2ba823b0c3a177431b48df8d1e0d1439e8539106a218438948d79c560d1408284e512be389c46b88db858638b246bce2b1c7a1a3c272873d0a720414712804300fa36243e888731c2a15d2469ce2d031e064c6af84e91c712346466818b1c45233610c90331c41231e0588e32851f063c716424784de0c3c14791df05d90876221821d048d231620c80ad0429230e25e80ee917722ec6f984e5214d22ee26c84df1c1d22de37d8389066520ee41d8ec8916b0f3c16f48af81f60902337c40b0cdd22b63068ce6914f03fc96788a6915714e431984e10ae9229e29192068ec34dc419c475f81fe13ec967857482fb05f409d4571a3fa15c2388c34b0e211b5600b84c48cdf44bc11a83fc8c33094c32445f3892640922ecc4df1f55170609b81d88a0740541e244b389ca13646fb431989de42ea070cfa90945037614b8a56804f038418c802701ba35744e580df013200cc017801f0062268428484b325ee271432986d50e020afc76640e1804e037407084b38cba1c7c3c68f950d5d038607086c301ba357418c8099006600bc00f803125ee29544f485090a0614ac27c84e31b3a12ca281c3190d8603746ae8a550a12026427984dd092212ce85a85eb140d0386361802701ba357418c80e101a60264019802f003e00c42be8e4525ee295451c89e90a12159429584dd2165101687684f920490eee49a82bf05b103761dd86c9080a239406e83bb05161b24918893a81bb03741dd86c912f6233c487444987260b7a06ec40501ba0eec36488e5121e3e9c49d40dd9f32009c1dd86bd089225c422080df01ba24fa224c3db1f32110420283bb004e0c6406f80dd01323b4c21f84490ca212cc46b878707421074952928520bd12ce94b82e9122d112604988fb12a2107474a90e2880b0eec3648027080a398c487441f82da1122202c02707761af437d8093012e0e247a6833108160a0c3a7871f23ae25c21ddc9bf1a62285a013c0271326248a18dc1491539027e3378762804f0c6406f80d30132024c04b8d5d013e17cc1dd80271416297c47f858b0a120c6c4b9932911a23a1c20f892b080a0c5480d83990b824acc09e92591485107e0af85c1120910162f980271aba027c1dd831914be142418d91d712ed0c6e47f8a0b0132024c017801f1f32107c495817111a2028c9b64027877635742f9809f01be034c18d8503080a0e6418c8d5d1f32107c25985d90a121afc3af865d004e18623afca07129e37d446646198a1200cc00f878d0d621c0436a875f076a0a0c25286828967234c484836f0965107e206841e804f3e6404c8093004e234c484836f1d2240ec1618e6c804f0ac40138033003e025430c87a114e6106c674893322f6235a30cc099268a19fc161848920761cfc29545038be601fc04f85f307760c6c28180df01a60e642ec82e911d9176618c85090132025c87d873b2035140e4b18dfb12c9107e91680c2880b02542038c628777027c4eb8dfb13b5027e2f98405013e25ec20283dd1caa35744e583191342142447283bb116d101604f8d5d06321b2c2ec899d07ba101472a88d0880b297c4f8850911fe0eee04c809301463a6204fc09f1aba0c6407080d30132024c20f813d02c217cc1dd86cb0afe24ac4f88a5f11fe234428480a315aa13e475943bb883e058409e8441013e357418c80df01a6026404980970732101449589f114be) (q (ReplayFast.packedGroup 6 0x3e0bc8e370c3e038c71381c3011a000c0078e21046608d470f8e2f149a15720e1c7fb1c4605e471b861f0386038c713821724c238ec1a683410c62489c3e68813088a09223fdc1791c6e187c0e180e31c4e085c0d0822d0462357c7108e2f011a0d34930461f81fe040c30f44d58342388a0e1c68902f638cc07584d482f705e471b817b1c3e08bc71181030a7208cc710808d042e038c713806d046e38bc1a68e3b0c62070c6af84e50fca21d407586250bde17c471a916d25e2011471841c382f6387c0c881c288bb13643fc41c382f238dc0bd8e1f045e388c71d86311c72192427085c3194505ee05b81791c6e070c71181030a72038c713806d042e05ec71782351c420234495845d0fc646d44aa84c888bb038c71383411c5605e471b81c31c4614e408187fb08b924ae071894b1c4d05ee0bc8e370386388c29c810301c6389c1a6894b02f5070e0bc8e370a72038c71381a1045a08c46af8e211c7638bc07f85cf224505e60bc8e2b038611764958d5e82f34aac39b80e31c4e070c6af8e3d11de3894136836705ae06847118101068201b410b80eb01ae069c0c78e391c3e117441c8a3b1c5e08d47108e3b011a17143f18179127615049418e330ffb38d43448fb888bb038c713834101d6473494186890d2a0ade26a8e32838738f40718e2708ba03ec711822f045a08c470f8e211c5e0f344fb81c30ffa449400391770f9a282c34482b68b071d242c1445d9396038c713821713be38cc34a84eb24ba0d34717845d22fa489a4efc4b11c6a02440718e271c76272c10b80eb13be38fc4f891e313c927c604880e31c4e01b410b80eb01ae1f1c3e691c9232e4a548f488131b1e0d1c1a08e2f1c5608c411b823514121d247118e1f1c42160c84e85f10c560714871824893d309f418549cb81d6035c5018e3f1c7615142a08e331c6a11f47dc909b0afd10ae185852107be10aa071c9fd01c620a608080fd0c3f388c0d08d5e81c727a410b80e91c5a0b2c1618d5f1c7a38940348a130f9e38ec41e88291c5e0d0c8f48e3501c6387c1178e230886286486e89ed1c520c3471f827b25bd038e71682cb105238bc1a18d5f14261f3c41e8e3d1c76472403482c31c4a27a494a919701c627c471f8e23045a187c84e8373091e0c3c719882b1c5120a64f49197042e08dc11a845d1c3e427471980e302ee38fc4e588288c3f085c117822d046227dc70f8e21213a38bc211841d02ee02340e2861f0fc5117610b8237046a387c84e845d1c7527a63e38a1313d127b61a289ec942738f44fe80eb01fa22549138e3109d6283e9758e32941749b404080ff09ee13ac71b8e31221e38ca4fbc22f045a27da504c237046a27de4fb8e1e8c4f170c313917e940f21d442d4a038a8e150c4478e329363173c26440e3936208c40718e2293d325646af49b192b226c40468e21045a27a471149b19abe38bc1a889e91c4608b47108e3b0a92280c0218e25058226c407e8e2a940738ec2a4835100d6085c8c980fd13fb0b1c71549e993e238f2071c9591c76152411a8e21011a085c0758d5f01f6038c4f449f1858e27c24fbd0fd1c4127c64f88e3f01d227d67158d5f1c5e110c1a180fb11b63894021922b061a0c3c714827b105608341828e330d121b946a88e3493e3357c07d8e2f058e38ac39d8a3b1072236c8e492231c490b1e1638e2c93db1cec1bb49b1811a085c4d8921e93d333cc4f48e3281c703ac06b80e306960d441a28e291c5e38ac90d8237058e06a24f4c08d243e01144f2d2eb1c61277e034834f0d2227768b988f59116001c9a442b980ee009c07790c906c20d5c7148e271c56023c13882b901fa23d498349db869e14d438949cb93b61aac4e549db80724bd44e5c0b71c65268627580cf017e0cf423889cb0d120afc1e780351c4a010c03e87c710aa13144d089d7846e05fa4e5c0bf1aa226c60218976935315a412484230889266608a8f5e924714dc236850c85930b244918e2a92b30b2c71648cd89ee4abc23a8e308573009c34a86911c664ab471f417b844e01ac1e6817b0fc6471c8e68015057105ee007801102f520fe15c918125c91f1639e8e4686eb023c3558e3300de38f407880db01ae036406987c51abe044c08789711c6e388c71585390e7e0cfc187916f06ea20fc4398959115638e23e2c26f05061aac7198e3d0d1203c406d804309d601f46a887c70f9238d48e888cd0f8a38ac187906b05221b3c72b935c919b046471b88cd0a7214f471986ab1c7d233608a8e23023238dc07880d700861a240478d37133238cc6c488cd069638fc35186a9133a268605b8e1e933b05fc0998c0c919b01a48b8888b119a387a4ccc1191c6e036c0218e3d09fa24cc34482830f8e1f3c8c5887b1332389c3558e3f1c7a13f439c86cd25d64d724ccc26f068e4a0a4cbce351f7238ca4c9c5cf1279251e114821f1c3e388c0c489471abd263e42a882b041a38cc34484c9131713ac71e49838a76445a4bfcf8f1c5925de71682c31c49091e367830a82f301c440f882323721f14892817902ee0f340028125213a38b4717809505a208d48648e2501de38a41ab82471c5525ce4778e2490bb216c42e912522ee05dc00a928292e301c408880ee92d3023c1a487e28317062c716496786820d1c71592671c5125960c2884292c711f44214961a482) (ReplayFast.packedGroup 6 0x1f8c3f4918f22ee46d443482231c7e08f42a8854b1c6638dc34d89090a6a131c44b84e1129e357a11ec1311c42023406285350592389c03687e5231e1fa44348223023a00d471a823d06160f7c6b98e3a847b38d429a808d018a01b43f488690d9e1b6411e85f11c7508f629a80370042143c23684a71c61088e29a811d006a15542a98e331c7638d42f88d7308e2091a093c2c91c4e01b40988e21011a04cc062811d006a106c111823d09aa1a948c781270a6a15542a987e91c6638ec71a88690be235cc23883e11016143a093c6a5231e08f426a81311c42106c1648e27026a04cc01a8d37024e1a242398e3310ce0fbc71448678446031408e803704e20f8448b919b038a14fc40f85ef1c6a46e429086cf05e50fbe39383ee824f08f426a81311c42023406282230592389c03680370266219c3f488690d4a463c20d811d006a38ec0938e350be235cc1f08e2907de1b3c43ac50f08e220ba093ce210a3601b436786e5024e38a2433ce3b0a8a20be97a8e328d4b00dc0998135047a04c47108223011a03141648e2700da13543f28e3b1a6e1514719847325e91356014802f001e03c430f80ef0a9e38da11ec1311c42088c20d82c91c4e04cc062811d005200bc01a800f1c7e1354078861f01de38dc2a6854b1c6638ec71a869b0be21a942e18e39047a22444338f4313de202e36783ef1c5108f630f8e371c76152c71a85f10182463c43a81c10c4a08f40c68e228d4b47e450389ea89ab38fc35281311c42023406282230592389c03686ad23da221471d84d50f7b1a4471e44d5818a3d0c36784d48d5b151c2a189968d4b1e3435244d582623884111841b0592389c0368133018a00d426a46a58d1238fc0988e210446106c1648e2700da04d409980c5006a34dc3bc866509ab0fbc714827107c2135417986d11c6a245c351c0370a6a146a26ac08d018a047441791b9231e48340e285470a8617bc719913d1c690fbe185930506090b2609a8133006a34dc15f82c91c660e3e35286ad0ef10b2669b8135026600d415f83ef1c7e1a240988e21018a0b244ac8d5f09aa0dd41c744d58a8e047401a861f1c6e152c71a8e3b1c7a11c42f884eb098e246442b8e292312218c6b982478a1e0f7c123438f9a6e0fbc4ac8d5f1c7e151c344808d071d0b2669b8135026600d415f83ef1c7e00a4017800f01de13546af82c9022638da26ac02f0052003c07780f11a6e04d40998035057e0fbc71f85470d1204c4710808d018a0dd41c7c98b0f790dd61128e3a818b0cf41ba838f1c7e00d40628727057d0e5671b81131abe13ac913438f871e03121bac0c506ea38fc1c7c34513f90dd6062833d006a0afc39880c5067a00a40178035001e03bc1c7830b1c520cfc715839506ea25da1cac3950e690e3e017833d0052031401b8021006a34dc1d5838f057e0fbe3518fe0871f00dc1ef80c5067a047401a81350b3a04e470f85211c4238d415f86890d5638cc9388e3a818b02fc19e811d006e0084014802f006a003c713834f069a0d041a38e3f1c5e38ac71480c512e2357c26a83df07560fe41f78e2110160c14460838f1c4a1cd40218e3b0f4e272c2ce85211c6a488c80e8d7293971a2405f8d370ef211cc7198e3d1aa24b5471a480b9c76389c1a38e29069e38fc3728e350d9e0d3471784d507f238841ef80cf023a00dc2f88d73101621a428784711a4238ca26ace27068238ac007802f067a03141a68e2f005203bc1a38e29006a41041c5843e818b389c1a78e3f0aa638d42aa8e3308e238ec01489671c6e0d1c71483411c560d3471780cf01960324062833d023a00d4396830506160c7c1ef83f91c4a388413685f11ae6201440587bb110e010c3128d5f0c6213524b3c34f1c7e003c2a7896693071ea43b686e892a308a410f8e1f127b062c7114889843e260a413c691069e4a0c413888913b524ae01a800f127a1a2449582bb1c4d24ae482861f04d600c4007834f1256023c0488e291c6a0d4c13a85511c4a25c46af928323161f1c911492b869e14f430f826b22e524161148e3a907f0d3c2e7869b107d23fe34486ab112e38ca447c2c11c491fee29e83510fc517461a081a11c4604042aa821b00da1fec34492af1f7211a423a8e351c7638c48f49183109a174471e47fb86820404136928322ee38ec29d92e30abb0244447428f9c4e09b471980b11046209c892885f051e38ec2e185cf12a10a3e2a3869b0996132400b8e3b091e387c0c88e3909ce38f2104c35923b9063e38084af0d650026413918b10be1f1c2638009010105ee047830f22dd05e60c78e1e81c70a3c70f400f9c7605e471b800f1abe068471186310a76187c0718e2700da085c0bd8e1f046e08cc7178e21069a02343f28813125505ee0bc8e370a7605ec71980eb0ff608d471782090ab91fee0078d5f01c6389c3fd8341125d1fee71081791c6e14ec0078d5f0c3e42ac2e28904801f003c0bc8e3702f638cc07584f113c9003e0bc8e37001e14dc71a817b038712c4719400f82f238dc10b81c31c5e08dc11a8e1f213a38ec0078e390b8a05dc3ff88871b15003e00788ff1abd070e0bc8e370c3e003c6af81c30ff6388c0718e2700da085c1a687e5102638ec318892b8492110c497455d81c6389c0bc8e370c3e070c10b834d2501070e0bd8e3301d6024471a847d2251)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa442f82b90aa6153c71a8e3b1c6e0e0e23885cf12aa131215cce2b1052049c70f8221018a023403581390fd2221c71d81371c66049c70f85cf044200dc31485ef0be2146471a4139826e24ec71940b18272389c0938e1f044204dc71980c50d36151c05882b91c5620a41c183cd07c638ba15cc0b1026e38cc09c8e27024e387c1a983571c5238bc13883cd107e38ea058c1371c6604e4713869b024e387c08e8029005e003c05880f10c3e20a411e80ef1c6e38ac1e6854b1c5e38b471d8e3508a649a493840b1826e38cc2a381391c4e049c70f8221011a01ac06291ed22ee0e5471582b9016223d46af4395824e387c09c8e271c5a04dc719854704420314046806b23da45dc34d82cd25fe38921c1c1371c66151c0938e1f0442031404681391c4e1a6c8cf423d826e38cc0938e1f023a00a4017800f01e2187c0778e370a9638ec6a68e34827300d409c823d105238ac1bac355057d08f609c8375024e387c110808d026e38cc062823d1c7e38b41658e3d1abe1a3c91b423d827200d411e4375826e38cc01a85471c7e08f61b182be827306d4093813702720e0c71b81b5047a0d841ba81271c3e088404681371c6601ac0628029005e003c2a78e3d01de0e543e3893b11150e0e0da823d06c20dd434481271c3e088404681371c6601ac06285390fd2217c71e84e3136238ea1bac137024e135409c423d9c7a06d409b8e33024e00a4017800f02720d8c11e85350a7203bc71b916b0232044c4fa8e22847b049c09b81b502720d8c26a8689024e387c110808d026e38cc0628e2d059648dc6af4139a06a05743578773027504de0938e1f00d6031469b83750d120e0c11e8e270d5638fc71e81371c420234110813923da22141638e2b05931cec389413986ea08f471382bd005200bc00780f10c3e03bc2a68e36826f04dc09c838e847b049c70f8905006e00bc0938e1f05920f3471780c506ea1a241c183e3001e38b411e8e2b08a610fc44e8e370c3e01ac48b8e29205e3884046917323da09b44428e250e1a44a211ec0371a4220a41c181271c3e0b241e68e2f047a38fa1f1c35706ba38ac7148829122d0f864ac8e26870700dc29a912886ef03141068e29011e45b21bac03709a50b2630d8e3b024e387c29a82290a9a38dc30f811d018a154471a8091216d0ace8c08a10848f0b1c7134223879a0aca093c037048e38fc1ba882f024e091c71f83631c4e0d7c7148271018a088c4a592828447049c1238e3f06c6389c03681311c420d94717835f1c520f8413883591c5620a411180ed011a031408e8037103e47348dc91890fc60bcc0e2853f0d9e0b221bac127048e38fc1b18e2706be38a413883591c5620a41b28e2f01da04c471081350266031469b868908e638cc433920f2505091e09382471c560d4c1aa8e291c4e0dd440f83770d12466a1bbc375103e049c1238e2b06aa389c1a98e2904e2231c09380ed006e4aba1bac1311c42049c1238e2b06ae38bc1a98e2907c20d547138271044603b4062811d006e46e48c482f3038a1b3c36882c98bde148471a4247859238cc1238e27024e03b401b82bd255d0b261238e270592357c03481311c42049c1b08e2f1052088c04680c50a8e47b441e8375088624f21bac82913da38f2164c1311c42049c1238e2706c238bc1ad8e2907c238bc0d08e23088620a43f382c51c490ae6414869b266625ca123c037048e14f42a38e37108638ca123c829044601b40988e21011a03143f1812701da00dc8948e3311a6244a11ec70f1c79088e09883751c41063e00782b91c79049e014802f001e0b24713818f01de088c71f82471c6a0ddc7118117133238ac09388eb1c79049e0178029001e063c07783771c4645ac1118e3f133238ac39e853d01e2049c71782c91c4e04c4710808d047a22921bbc2471c6a088c71f82c906ee1ab499786a286ef04c47108219047a091c71a82231c7e00bc014800f031e03bc07882c91c4e01b404680c5023a00dc01a87e523da463c44289170e2a38a4367842a847b08f471982470ff908f61118e3f005e00a4007818f01de03c41648e2702623884062869b0a8e08f2123c2231c7e00bc014800f031e03bc07882c91c4e04c471080c50a86091c719869b047b0ddc711821904790dde07881a122d6247c4af8d5e848f063c30d423d91a64972111c02f0052003c0c780ef01e2049c71782c91c4e01b40988e21011a04d409980c5023a00dc01a8d370f4e1de471d8225044638d42a091e90be21f943f48835231e21a46b983df047a0c2c71489170d121cd421f873708820e0c1bb8e2a847b1b3c332887484471b8c28d418f8592389c0c782231c5209c429a81311c420234062823d1c66155471d8e3f044a1ef48b9423d848e38dc1648e27031e088c71482710a6a01b40988e21011a031408e823d1c7e154c71d8e35044a25543f287e322e6463c8da86970d3a35cc8b283e30b9108f629a81311c42031411e4247831e088c714853501b6049c71782c91c4e04c471080c5005e15340418e331c7e08f671d869b044a245a0c7c2c91c4e04c471081350c3e135471b8e3f0a9a152c7198e3b0c0e38d434d85f1047a357c07d8e23031a38e42e1818f1a1108f671f81a11c460404715861f1c6e1534167828f1c49088e2c285350592389c03681311c42023406287e523da) (ReplayFast.packedGroup 6 0x20a407186891c7a24ec0c540e38012037c713806d1abe38f434a83e9231a38ea06fc00906ce01b46af80e306c638fc0938e3701be235c71940df81c60d8c71f8009024e38dc1b08e2f06b638a419e882900da357c71e84fd02720af47128fb901bd04e6047806900860c3c137807d0f8e1f3c8e8883d20d60bb409c837308421c14445412781c60d6c71483631c7e0024414806d1abe38f439d88db1c4a130409c86cf0da220e471a91c92546225471840df84e600240368d5f01c60d6c71483631c7e03b406f8075005238d43688127112a38c4032803b08ea11ec71986f109d61a3c15e8cc481c701d400780e31c6e469c71a817902ea38ca0bcc0e31c6e01d4007854d02f105d60ba8e3a82f323dc077417581c638dc03a8e3d001201b46af800f004e03bc2a78e3f0d1e0d144a8919481c701d40048367001e38f401380ef01c60ae4719823b02f60afa071c06d1abe38f400488290052003c0ba8e330d56154471f8e3b1c6a0aec0bf80e3056505d6344806d1abe13f40048829047638fc2a9817882730cfc48d40e38452387a004ce2b1c7a091c0048027001e1a4434a8e3f1c660d647a44009801201dc0368d5f1c6613ac0398e1f1c7615140ba89b08013068471f802700da003c0718e270272498c0778e2900120d5c047919b1c5e47345018d8f1c75038e07181a11c7e009c0368d5f001e497c1388e3309d609b471b854b1c6a11c409b885f0fa20b047128043010109b630f826d111d09c629a8355004e00a4007889d0aa2133471b8e3b1c6a09c401e892b224109c6048806d1abe0d54013800f113a38dc27e87390c3e01a469b8933114e1f3c3e891c91c6221ec43986cd14ba15d43368e230c5a128c71c85af071e063470f822922da1fec1a58e2f1c52115c1fa843e81c7038c123426d80da357c27580430a6a00a4007807d0f8e215471d89930991038e0d08e3f004e01b46af800f069e04e493180ef1c5200248cd918b0f8e038c71985470315038e0368d5f119a038a09cc34f004e01b46af800f01da14d409c818b1c6622742a88e371c7638d439c84fd11be209c112822b04e238847178e2907f246cc1368e24831713ac3da413980da357c0c581388343009c0368d5f001e02c41ac8e3701de187c27e85550aa638cc0bcce352496217c3e880e38d8201b649788ef1c7a05e471f802700e201b471b8113001e038c2a680ef1c4a0f8471e873b067a20a40d08e230d2209b49419135239a0c3c41c8e2914760d7471741799c7a009c038806d1c6e044c00780e30a9a03bc41483670342388c1b1835f06ca389c7148e2f088623bc71282d7249a1f9c17583cd02f1038e0368e37022638f401381a11c4601c40078e3301c60a3c71f854f01de0d8c1af83651c4e38a4717919b239a20e450c8972851f23bc7128959051d038e0898e3d004e01c400786950d1e389c71f836323b901b61f080e3068220a471e81a11c46086c0368e330a72138c977406d8342388c10d834100da38f439f88290aba23448f6883d147638bc716870f05a238fc2e88e248597154c1ac8970856314e426c92b882f70d9c71f85531c6a38ec4aa8471012201bc30f8535056209cc13d8e251c520cfc4a3817b23da1f8c39f9211236a41ac26284c70da6173434f42b99c561cfc41485550aa238fc71a82bf04e609ec71291091c510ace27e806901220d1429a87c522da460c01e8475224108f670f82270c39082632f8684831703ec49e41399c76387c01388291c56187c71b800f00f2002444e8e3309d603040ba8139136201d434a8e2682eb13ac42d885f224a1f442478005010100266af88291c5603041ac835506a638fc7138e290d22466c0ba8e3309d600220bacd5f01f6388c0c58e1f105238ac1aa8e2706ae38bc1e683591c7e1a441a98e292336462c3e38823224a187c71b80bd02ea001404084f7208a38c209cc00f01e2187c71b8027105238ac1048e3f113a03bc719854b026e11c471a413789d64142093c00f00ea45e471487c710c2009c077925f06c638ac71f873b0a861c42062c21f23d102c608c8208805f48647134029826e38cc49d8e3b0052389c0938e1f045204dc71985cf018a0b1c7158e2d10520b2c161802f1abe3894021807d0fa20ddc8b6885f0d124cd2017c2cb1c7a13ac6af40298052388c1858e2b026e38cc09c8e3f0d36049c70f80c51c5a00bc07d82d2805f08a42e780b080530c2c71581371c6604e471f869b005e049c70f800f00520ae411e83cd12fe38ba017c1371c66049c70f811d06a60d5c7148e2f079a0acc8af4029827238fc1858e2b026e38cc0938e1f023a0f7c01483571c5e0f34976884522bd00a609b8e33027238fc34d81271c3e08a42e7802f1c42031401482b90c3e38dc8d28e3510ba272209cc30b1c56049c70f8229026e38cc2e780c5023a0d6426a9099005e388401b8035011e024471481391c690b4e1698d5e87071b9485c430b90520ae60938e1f045204dc71985cf018a252c05841398aa61b9418581d70a4102c66da925b099500be09c80b11c7e049c70f808d026e38cc0628029005e003c1ac84d5057203bc08c8e370a7233cc71d42b9816238fc0938e1f0442023409b8e3300d6031429a85530a9e1fa471a8e3b1c6e217c1c14139816238fc0938e1f0442023409b8e3300d6031471588290272)) (q (ReplayFast.packedGroup 6 0x1c563798bc48e27008467747118c223cca387c16116051c3621b8e4a8e0b18246b046e78c1a2c8a369c47508fe16f2366c6e90dde155469946c1916a0b72356c06122b11aa607a935a8d4b088496c46a384a2119234fc40d0832371a34ec05f08ee129a23cc0590f822e6415084a7094611e450d4697846a4322342c35f0dca3bda33ac0f7208602920bac175117613a427084db1be105d60ba867509ea13b46fe4675a13e13ec6f6417582ea428215bc76d0eea0ada314c5db228d187e23a84a68c3b1e443ab927c8c371af4662436b86d61c243a146178df6081a229d0bf08a608ea2e8c1b50c0917362f58a1a8b932e543c287950bbe2dca2d7c61122991616308879a8b073f3c951896e8abb1dec98c45438a9e00f2281c60f12f913563be8fd0843b040410e417582ea42ea265c6fd08220e1478644c79e9e15fc32144c1811601a4079933e8977153c2c144ad9f06400218ec0a30639121639388490de21bdc256447b86760cc420590b888a7153c2088c6b148e045c01e44518c82482a216c2d508570d8415f442185821d3a1fac64f25950fbe44c81a887c709841c742098dea08221f0c04b0936214c05343cd9a8e19d210ec21d14750e568028c9f0926334a1c7c39108cd0dde10d824286e71e3439887a886b701dc63c434f8bfe077a1a0c185225103365b78b65092e2d9a060c5e910ee21e442a8811098a03340608242861f151431785c3098a35042f4430b8f961eb2178c54b0a310bae27a9161239623c2169c54121e50846108805b041d0b261ed860f02ce16e43bb85970b32140a163c4110df64c6a15cc12b03b50ade0c284d28567154c978400980121b2c36486c31a550a3e1ed8b2a84f7281434142738dee0bec205833884e315a43a0426d890a147a123c2ad001d08f638c87aa84771bec1c6875484471a0c34387750f420f1a0e1c40f1dc5068620c820e831f17943cb418b813201d41b18db682f71e8422f417988263cb20bac8bb09e237fa09cc6fb0afd049e37986d9257a1ba208dc4bd267603ba071c77f20ed037e20b8de881ab0e7476c8a56819f049497040b78bb63c5a036c6c90cf1010e37b82fb0ddd00f61b291bc805f104c2314029846a3e92009c3590e920e62008c1030c2d00266b688a2800f001c0148e27001238bc1a189fc801300a471382c70052389c0368d5f0026001c067800901e238ac08d8345067e004471f8e291c6638f410689a10d121aa471a88070dce23ea014ce2d000e0d1c714834d1c5e002406a89671c6e0d0471581271c3e01b46af80131c46033c06580f108a600a4712804324461f343e8881310e638f427e902f1c7638843188a5d245e26a46cf4029800e0d041668e2a8027001c00481151c560cfc71483451c7e0d0471380cf024e387c0368d5f002238cc00987c7016e263a009c009022a38ac0088e33000e0d04713893f12ed0046003833f1c520d1471f83411056389a003c007002238d449d81c28023150471d400f874a47ca003c0df0022001c713800f002638ac00480f100da357c0349193007a011402181391c61003e00480d90052003c69b808f012202347148e351c4209ec1fc91c1205236cc8b386f70bf62314228843e800f00440938e1f001203c40368d5f00d200bc22080070f8e1f3407188131c46086c457888b011a07ca003c00901e201b46af926d01be000c00340e388aa38b2017c011024e387c0178905000f038c71581271c3e002407880db00da357c034888b0fc6464c5a587c7239a001c913928309761a2415b40e3802238b42298013005f023c04689148027049c70f8009022a388c10d81191c6e03c406d806d1abe01a444591930f8e01149138e3109ca283a008c1271c3e0024078806d1abe38bc113802f13fa0024078806d1abe049c70f8e2f044e00bc0938e1f1c5e089c0368d5f00d20024078801111161f1c0098e3101c600f402181399c4a09cc00480d901aa034c0368d5f00520afc344803b1a0e11d471a8e33232a38f2071c1271c3e38bc113806d1abe01a400480f10022464a009c06d1abe011407140119c5e049c70f80030022004c71280e30f8e462c11188db1c4d038e00480f100da49b46af401386ce01b414182d9001238bc0718e2322d6023c714820d0d1201b46af8013001203c491187c710aa218447f8e3f059238f2071c06d1abe02347108003024e387c113800901e200a4007844300f6488c0f187c703b221041ef842c8013002406fc127120a387a004c1751c6e04e40718e330012037c713834100da357c41481791c620114278916d05e202443fe417981c638cc23a80e31c6644a40718e330aa238d404884d30d1205e20bac13901c638cc03b800901be389c1a0806d1abe20a4034800f0a9a05d471e802701de0d7c714808f02f61f8c48b91c90d1222548878e3082f705d40718e3300ee15340078e3d004e03bc1b288ed1c5d05e609c800901be389c1a0806d1abe20a403489dc82eb037c00780091c7e05d47178e27068201b46af8829005205fc11e417581c638cc2a6813900da063c6af41399c76002406f8e27068220a40368d5f024e08f471780e31c6601dc007853b0a92150471b8e3f1c6a0d948d341278052003c0bf40e3824e0334071412780da357c004882901be389c1a0894b031638f2071c00901be389c1a0806d1abe) (q (ReplayFast.packedGroup 6 0x19c4e7807500e21afc16c89c11d26206a33ccf77268518ee05e807c8be714742ff442f843e090a0d7c1af00ce26ac217825c835f019c49b85f3166e06ba2f9c13d02ce4b04485442f93fe26ac2ed89a481c71bec071439b80c626da036c3dd0efa239c0e182ad119e1ddc3b887750752175403690150f8a20f403a839b0f221e143c3894087370b7435a835587260022036c2ad0bd6175403681c30506239c3b883dd0fea103c15188cf127e00b44a3839b06aa10bc2f986c50d962a9c6458cb7161e15a418e86790c7517ce1ee88530be62d0c6618d2519c60c74790867986ce08e423345f38d922c4c6488b6105d21eb421b843915360d6c7c180ee885f239c01682ad0bd61dd43b883dd081e233c1c98a4706b609440d18b7705ba1e7c15e86d321f203ba1f1c79f0c6d0e6e0e182a307ba1fd44a382ad0bd60e6c3c287871dce30045e88be115d62a0c2b285f287371fc4156435b87ba0f8a1aac00906aa0e4c77781a305b905760ae8e13221a42f2156c16707b206bc46782ac835f01c403981ae855b059c0e188e70eee16ec032835b0b721e7c1ec90e10752414c036840f127e1df48ea803b093e0ab421787f50af6122414187750ee21ddc31b839b08be0b3c16088930d6a32dc004867887371dd43b8839b083604cc0d782c50d6a00248438ebb2426155e59685df161910be1ec840f03861ddc3b883a90f3e01941ad82ad0af647543ba839b0fea18dc390855708361abc217455788be11841bf839104a2155c07747218ee21c8446382cf036623ec3d648c787364a6c463841b0e6210be00490870bce177455b88591612329c2178caa90b333049098b0e8e4303b41ac88c68c6f1ba4377835f1e2112ce1ae8858855b0e4c154ceef04c22dda036c50302ce070c15283d90fea239c3bb806d0b7a182c2dd85d526220aa4870840f05060ab42598721129630bc61486c50c2a30d431b82391ddd252e36485651522310c57d90df204a18547f24721984a1b2461d44b3a1c20a0c3bb81670b76175415284b30eee16ec2ea89e318510ab66158c450d920ab2259c2ad13c6310a156c9e3055a30da0aec9d50966380a036c3d902ce1fd40b381c300ca0aa41ec90e112da239c1d4893f00da057401d80670e4105760b381c300ca12241ec90e1093e30ec4a38afb185e15948128a9080db0aa40b381c300ca0f64870896d11ce0ea449f806d0e4205742ee8c288e43256c01d415d87b243840b3840f0386239c4b6806d00ca0d6c141802d176a1e1c5178791186a1af47778c6b186209840ae87210079251e207816707b2184c7db8259042a0fbe81983ee80db1224141806c85530f64870816712da239c0e18283075224fc77d82a900ca30b401d849f188e1b2424486788ac3059c1ec87f485530f648708167038630b461c82830552158462382ad892601b2154c3d921c23bec0b381c311ce1ddc4b68c2d0552245c1d49311151e1e7c01d8c3915f202e405182ad2062311a156c6c909263aa2154c2ad0552019402e8c39188e2be49888493151e028c74b493f874e239a49ec6130b7d0d5615f80d901da0d8c1aa8f9092772ff459685db164124ce39c873f20b924be04a8dd4925717b45bc908692473a740f58fa0923f11d406d91288633137418c491ba15a430426c90ce8a8f151c26440a98a6e14942b791fd01512466047808b01223a1a48bd0eb0b79245635485ba92271de4482c59d1209242612d8611034124162cd803a91ff0f64232453d8a7a1cf42ba48fb822a115c1cc48f78f5a191408b864291eb010c2a9892091df035c06c843f0f5d23b662d8aab047e32f2475c7fd203a228a46fcb571c350be637b866b05f21baa46dc07d103e010400348d788160bec92a47f5882a1fd2382c7050c8d234e2a9913283af075c2ce813a91a3023491a45c18b8a1a921fbc23507ee1702466c0d901da3fa2463c7a32536119c130803c918342c481386d1214922ee10f82291e3522d60388055266112ae02c84aa915f1bcc3a7486196f221821cac39519c522ae84591bf1ff1229e868873b20ad229610582150c1a346a451c04101f649b2448c4df1121225e047833f0fc522563cf8aae91231fe40229354911f023c0458e84910b10d401740df8eee165c2cc901501bd21ee3d093668bc306e42f048798e4e212230ec6c90c3921d600f92da90d3154c28c447b85420e243a2874f0532295c7d687cb08f5219e118830a82e300dc012817090c30024843429385260a7c01d45e1883a4a921a6c4910aca17842d6863b03d614ca1a4c34d06923f8a42ec20d057e0d8c8a748598ee21dac3bb89e890a73bb45664845a54a0f943529181233504ce09989d684fb1dd43b8877704fa36cc85c86b090830d3c302483f8f3e1ba241ec4d31073348472046a982aa059401d458384321aa2242c6650909150e3058582822f045c2a1483584324672175c04505d520be08188aa8967138c259482b81fa489a414c6091f2d1c4e01a871283df19b40f747678a46248a15bc767056d12ee08c84ba88bb14e422e42cb81320b2a009c1190025209e1ed927284f309e49434823871a216240fc03f25b9202e2e1917e8ffb07948b147fb8de644fa3f4c60b12dd1f9e37a900e8f9f1bcc98541e1846607823e5c10d1b211f1603890948f7b09d47cd47b58c22279a3cdc40d1e79) (ReplayFast.packedGroup 6 0x175444a45f5803a18447948e9b0be9256e1d283db1fa925562408920929f0f6c69148a9996e2a9c5938c8a8f17493c56d86028b472c2453d8b68816f3854654407792de01dc4b98c9880ef168c00e80b712de01dc7b68609134215e42bb904d20021ebc3b787250e92493c2ff91a50dbd02de05b85a38b462de43c58f848c031c6494e87a90ede1db4300902f0ff5168e4c9825c816f25bc4b380770c1226bc72280b701c625544ad40b78b4622a44b3894f073e373c47080b7153d22a665288a91c31255672289af12a9256e3048cc1197e2c3c32982e90dae1b6c38085011197232c3d445a39356168c4e08967134a256c58280b71611270603b896f1356269430686fb08321e942518b790bda1e2c6aa49ab8b4625bc4b380771c8a21144d584b512a926ae00e8f6d0ed21d9445685f492ab25544adc95b189e02dc629495b92b60ba487189aa92b7256c6474955962229ac57245a380ee1834251896f12ce26bc5bc85ed12aa26c43c58d551f7610644dd85a70b5a16242d1828b16d126ee5868e1516111e2e24b878b136f385464249b18efe105c7dd495592aa315a4d7c7190f521b8c94e876f0ff640bc92749ad8986180a4d0c265211d131e30484c692df26844d6896f193d131e48584c70ede20a24d6c9a1135a324405b8caa935b268436292c513572f3405b8bd0935300743c683732001269665b8e15194926864228c9892cf30bc6128967184d08f611e90410ff5267e7228cb8932f178c87449938bc632da4c7ce4519611ae633286b8931712c435c4983883a45ea4bfd23117b925f661786c5186925e620d863885cf19445a892130ec61c04173496f8d8a49124afc78518a525465138792908b123412ec25d194918a61d0841d0f0e43d46fd884507a514ae3628bdc892b1b1462d43a38e024da203bc0771906321c2c58c8b184a257c2428c8f0ca225bc3b183a1179901de1d180770a5639144a88979192a12543148ca092f325440ab8979193a326c3c18bcf07423f142c78c9292f325e435e8cc50a1225f438090bf1f462c424bccf0b12b7125c3148ca892a332bc0ab8cc112a232fc38f832f08362f5c1d090bf10b125462848653254e1c0436d82e9217e2c3a295c52b195e254464a452b80ee0e8c4ad852b12e639144bf89790c3525fe24b8f0b203e33124bec50922e914ae4ad83a30a5625ce6cb8e45193514ae4ad849707461bcc38c874d0ab225c4280852a92e31bcc38c898292b701dc1d18c9918ae162c4aa8cc10a1243dc7228cbf0f06194c9198d2e92ab07741b3904717ad12362ed8ca480ef30bc6158c27092e01dc6ce43a392e20e8c2468c95193a3264284895519361e3477e49559ed6327a246c3a3091a25544ad8973196a33244bcc6510a12162c24b85a7251e43dc6ed878f246525ce1d1848d12aa256c24b89731dae32ca4b9c3a3091a25544ad849712f22a6c28491750e7214aa4adccc1198632bc284858b21ee06d40dc8aa712b632dc2f18f6f1fae3b5409e82390136082a4adc01d137e1e3472083730f5a01cc1b292d105d2093c955857f021a366c5874955986630bc61a86c51e151236246849712da125c72c8ed7198912366578cc11986123465f43a380e20e8a4a8c0b719410e8e00483a3190632343c1895a874700244a88009074625cc4aa4979a4764b2a4aac49712a925ce24b8e591962162c4b985a692ef10745ec4485a6064cbc88a848489071dbc7c1848292e7176c65349719922320c64586c512b625be3c38bcc92b7256c3c8496d8c5232aa4b3c4970c5230a21d1c009074632fa4afcc8b191a1e0c54b895b8bb632124acc78d0e4e1eaa4aad01f198d25461d18c9a929f2d9c066862916d1251e6fd8aa2922300744828f0300751b8e30487730eda17fc37187a88dcf007438c86f303ba1d342bb8a648dc3244437386e1140125062068f80927f29c41458aa6926f331c4468c8c890300742404301803a182c2ca85eb1e9e493c48588290fd2190c774876d0a8615fc18087fa921700747b688f70f5123865e88b69154637d4649474782a612a22f9c727226d12a600e89ae87cb10ec156c72f0f5507763799148835f3a343b2876f086a3a943d78407135a1d1c30485f282af1c6458d40779852176c61340758dee1e92039c78d1d4a1ea420d87011e720f92038c7271c81019e7e18214805b0fe40ee402b803a05a40ab401d835e01dc038802d003a2504033802b07b20ab44708efb121612a482489468057019c49f81af00ea01c400e802b070a0f7415782da80cf250449f81af00ee01d4039807107260f7488288e108ae44ac98480671ade24dc4e086bf20c1252e15586fd17c5251e49f81af00ea01c41c982db139e0a0c1528a2f137518e61ec840f0c7125062ea899e927f06bc03a80711b81242e2f385e31349239e20991b684e32ef4138424b9f76030a122c24b017a0912470c1af00e601c413281b0918f1ddc4ec485382da4c4240dc6091f751fc63058f888f8b0a0c52b44c58a721312390c5ef0a311b4e37e82068cf3083c410820a835f06bc3908067126e19e40d78067126e1b4c3e2897906ce0b34741876d1ae211123e2c0671376019c03a807124620a0c14582d907122382369c067126e1e1c4e786d31e7e26ea390c3db12151b4e0d78067126e0f6c4858f77035e019c49b87870f26)))) (q (q (ReplayFast.packedGroup 6 0x2744109825d00ee22a400491a90a563e9c3c3839d162617cc66483b70ada04f409f81450b7248c47ce88ed197a0a1c65a84471c2a164421184b907a122a69628bdc8e834b4c3c945f78bee1b1e3628301a5621e4a0b2cf6302ca0c022fbc4d116de26fc12e807713ee00245eb89a50b730dcc307878d0efa2ab43b98777068223dc35744d184260ef68a880768427084c62d8c57077a436c73343bd842625ec12e80770c1e134462942138426097404283bd00ee158449b86c51cce1e4c3ab87590f021e143398c29194612248aa8fcf083632844d985f70c5a1d022b0caa51c2a2a8a109c25d010a0ef46618cb7042622a21dec0770c1e15844e992d30779158603b839b010a158436385b8910b23dc3d446c78d8a365c3c9875b0f0a40646148ca703720f9c20d8ea48b733714073c0e71545158603b860f137e3294268c785077b1e4c0048e410f1a23da1cdc60f0b2a3e74268924e84bb01dc2f5893723de175412e4379877a2582195c379070e03ba0b6c6c70f5d05ae2f58268810b02140b6841300ee184c3be87a506561bfc6b58435269e104c309877d0f4a0964442810b20163c1490a816b038e4c444f2876f0e5a1eaa195c16d010a0cac1c288848657096404241a1a6be27720b6c077010a068420986130efa1e9437f81610826184c3be87a504b208540b6876f0eda4c44973805f0d3a485480580d9005e0c0c3d386f082db184c2098259041e0cac2ca859902d90cae309841304b20854988835b2429019e3098f9d0b7216fc2cc8597094e0e6c02f8066834301dc0b08085082601dc309877d0f4a15843b7931104b2068410a80af06561a742538463006e1fa468d45618ac2021420980770c261df448685952622096410a80af11c92436042841300ee184c3be87a504b2068410a832b08c6119c21c8d1b1f9600dc5004561810a158403b4557a2ce4b321e3c4891279021603b8085081a24344878937121a01dc042840d121e184c0b08f510efa25f42ea8a1b1f3a24f43b787770b324b9c7d78961036a0f1c4b986c50aad25f6733825c921f0584309825b0bd608543258b9912792436486807719561e14388915d1979243603b8085081a1c4430981611ea21df4486890f0baa286c49e876f0eee16642cb848925ce129c1cd896100be06d413989731dae02dc75d490f80ee1c4473389a491cb49bc253408580ee021401389bf1f8e107c487841911c924de65e870f9c2a32aa1cdc39b094d155e190932b0aae1774584432197662db2109c5dd1949081e49b8cb8810b01dc3098161010a1dbc2ca80290b2e1dcc109800912fa349c15d85a300be02bc24285bf1536175410390ed0a55084e03b8161010a1dbc014859703aa27f449e416d9a361eb2042c16d010a01dc3be81610c2616f43c6926f094e1e3402f8028840f315c5eb8d7f161d02164ff80770eda0c84309800913ee05842de8983247a10641418085007200dc01284770fd2084c10382bf08560d8c3d7420785060b5c8058206810b021410692e7094e0afc02f837906610c8650d8613001227dc0b085bd091206940d3923d0506260c20c81a114021c3c973803708ee1fa48b380e9057e0b6419583210dde365c9478cc49307365c6188cc718b22f644c18b109403058430985bd083227f438749ff80ee184c0b681610b7a1df44ff408585b6021425349ffa4de00a44fec05f094d1ec61cc835706b21ec24fbd2c517ad00a618580290f5927d62d182bb1a4d05b603b80df00ee05b430985bd11f20e9c1d48827082e05b4309828f054627a44fa87e901ae02d410949f5882e26c47d787e922cd239699588e493db27b412780ef021a20da4f8c407086a47924b9ccb7194a480c657496f8722279248bc0d90afd05e621a83dd02f101de03b8c9912e625ba00ec01d122d24be00e892e922700744894905803a241247bc01d11ed245600e89148d5b007435640df803a037a149c01d05251aa600e86a88d9b00743664117803a045a34bc01d0d2d12b600e84ac88a7007422949ef803a2992164c01d059109ee00e827a93db0074968411b803a046a4f5c01d234d258600e896093d300748ea40b1803a02c201ec01d0079230e00e88c293cf007450249e5803a49ea4f1c01d2001278600e92a093bf0074980437b803a0dea4eec01d2099276e00e905893ab007483149cf803a4692440c01d1101272e00e91fa9393007478e49c1803a479a3cdc01d0f35095e00e8256936300746834431803a10c24d5c01d1665267e00e8ba0932700745a44751803a1d424b3c01d1679253e00e9014875700741d54947803a486a462c01d24c5211600e90c88f6b00746b1476b803a3682127c01d049d17d600e87b481df0074077403b803a00ea2d1c01d21d512f638c87a887ff29ac4cf431b8d7a07be7228aa881c71c6449080cd8eda1ea203bc07716f2038a03bc845019a01dc4a3831b1bf62da203bc84512de01dc0718dfb190a125c0f786091942162c2d5813d129d07be204877f190a3eec52989e105063782071cdfb21da2f42066c845003a01dc4b7840d245a038c2fa861104b603340f7876b0eca0ffc33b84bd023603bc2ea8a37027a23146fd85a283df184420684b51f7607bc6fd8a53200e2c22066cb6b019a2da42ed8d9c81c7096c308840d0efe057c4d880e3049a003c41b81ef25fa) (q (ReplayFast.packedGroup 6 0x25da267c4cf1c8a1b2c2f28bf0899f17940bcc93712c243a208dc93702f217942ed84cf023616bc5b444cf8bca0ebe2ed88e082f325cc3e1897d126e0ebc45f878d02f2133a1d7c0c3117e1e3432e877b173e12247da9145075d25f64b9893712ef1f0c4bb896185062582267c77b173e49bc252907100be3f721d7c3af099e1de22d7cf77173e4d143cf8489082617942ea8da9027a2fe40da85af12fa2e922d7c5af17323f724bece810186345462f497b9b9248c453e4977a1da29f40a48f551bbd25ce72286cb1f0a12448768bec92c32e7c4afc4891f0925765e7923116cd24de03386cb0d9239146808dfb1a2d22de2ef85e519d509f63bf829d12b60f6c45b827d078124562488ce2921f2f5c2f28bf4921b43b460e490b91ee3e9c5838df514c123de5a38a7d17ae2f3c5588ae491db06640cf846091cb31343618c3491531b0c35f8b1290f710642ae48758f0a1e0c5c94859960e1b0c59247a58f4a03ba411c08705bd1f3e8a781bd0e5a146202ec05d00c208523d2c9ef0af23eb23b5c76b0d7e31d23b5cb750d862ec238bc2a50e2d0b2601382c90b6e165c3aec5990e511d56308914a8e530a9c14b803a8e3f009c9a28add054e00ea341c5a30cb50b2634186870ee60b2238bc0270d06088c330866302b5196e3549052877b008425083bd0cb51b9e56b8b65204a29c21ded0310ef6009c33f87730eda0ef236fc5e30eb91b6e65c8aa9193638145b846c78bca3922356cdc322b50c16182835301b22dda33bd031004e19fc3b986631229196e01386870d0212844f3465187263eb22fbcd130bbe16242d3849119c1163e2c78cbe8ba3194c1cf87831e961d8c1db85d50b0e196a2dcc6c91b99163e6988d128adb0e241e545618c121e92295c0210169084610880b52599144601c8302892b05ec3a7448d908204ac30244538efa1de220fc77d0b2a1de21ffc7a10ea905be3d0874e82b705bc0ad43e78f3e1d3a1dec6ad0b790ed65d38e15172d0e6e63d8e1518e50e3e131803c82b7056c01d43698c12242a190c5ff123a144428a8f36863732dc3658d2485931e7c2db42c784ce0e3a154c3dd036d092e38b8f7e83df099436f416598ba2a820a2c48d1931037e20f80de805f097c017411b8baa16145c040e78946121a042c7290e5603ba03bc72925e615444244067810a039c4f88067028a0594073808500ee0aa408d82c705920e841258fa716d6165430581ef0b92194417486db07d614042e841ef9f4e1e1c0f78321152e0c02125cb0b0c16092a164cbd3168e2b942ca860b1f910b1e6158bb516b6165488542a9810a01dc1638d97131d092e56b8b0b0b2a2ab2033c24b02ca021408d82a900ce06e416492a508360cbc535830196e23e9c58842c9968e4afc57240678236092c154816501ce021403b82c900ce29847d38a7080cf01dc04280e70826059412582a905921e1c0b0806685931df453e8ae50c26104c7dd8bdb252e2f32154c08501ce051437d838d08220aa2125c95d02ca039c0428bb502362d6c7d38af707ba114a0f7c6f30e321e34332898b0f9d059661780e700ee046c5b78145196e059455381ef195e16543058aad17ad07be8988ca482cb0594587839f010a01dc3be861308263eec6608c8b05d23c0442c81b508360cbc65f87831a5e194c28085090ec60da46574165873e021403b82c70df610441c68617195e2a9c0dc8f0105c20f9c4118337083629640848462828b039c281807682370514073c11b01ce158462b808500ee1df43078a4b15fa0b245ae828b24622eea08dc0e70236092c180808500ee07bc0b28d97063616e45868fa717a9059603b808503de05945388a611f4e29f20f7c6171b2e07bc2dc83fe86372db418d8b7086030ef4073424b823626920b2c77d0c26092a08dc0e7010a01dc0b282c90736365c30785eb26a20ed43c686770236009c18043b58c1e17ac9a8877d14962c444e28fc90ede12521cdcb690f0a1e4c35e85f6859317ac7cc82c882cb021403b80e70c1e26fc0b285eb076a4d441cd8cbf0f1a125633b811a873732bc5b78ca50b1e1e144df80850dce3304329832d17ad039e04280e718ae365c7228c5881cf039c1cd8495010a365c29585f723ae0a2c7228b108a572d6c57b8fa71769039e1cd8077010a14ac2b680e68b232db470a8b68885332e470a8ca6863710a48aa40e78c2e0c6c073452b8736125403b877d010a1bec30787a51b2e14ac2c8813d23d617de7228b708b2301dc2f5860f20a61dbc3d6841b088e08e4322452b98621c7c43d439b892a2dbc1cd80770e2226921cdcaa7134a30bc1cf808500ee17ac652839b0f0a32bc0dc8e450b1e3c0465f876305c2193432987fb1981125624a852b0ac3315470a8c528a57158424a85910a5516e670a91550852329a2c8c0850adb365c1ff915508360cbc4bb8c3087ff0ffc5ea4561892a158403b8167082e4ac4033c7950baa019a295c495134913462f582c8892b01dc0b385eb0c1e16fc43a82c8876b01dc2f589bf0591092e206824a842706e45da40858426021403b806d092a2dd45ee839d1f4e0ed458983dd05063b6c1c282d70973106c68744958d8e084a198c76b066109763c68e8c8427021403b85031349051603b806d82ce01b2042c08518ae12544af8792810b13442fb8b75010a2aac66189d3139a) (ReplayFast.packedGroup 6 0x341437e82a10bca1a1c2448d050b4e162468c41b582ca003c0da8281083218441d98a1d03e50a0637d86c30d921014140847b19f9101637d86c30d9211ec5d442818df611ec2f286c30d923cd456441b582ca003c0da82810767106437d86c30d9233f41c482a1067602bc816428188321bec0f9824787120a8499b8b7683e7179436186c9001e0a020dac1650df6003c23d81f282cb091c0da800f02ca114c2ed8ca70d7e32aa0b2c1650766030c308840d143a06d4033430197b20c0465f43b3848e06d421181b5001e0ecc0dc84531bea07421d9c405036a091c3c785d5001e0ecc64d8b0715423274641895d0d7a0a0c64c87451d0612243b68a850a120da464a43b3876623dc4858df5154d10165bc8247836a003c1238f4b16e1091e0da800f048e43b40dc4247836a059412380c3081a0a6e308827d943a019a123c1b5001e3d2c5ec8c9b1bea2aa20dac165001e1b2436586c3036a17942798cfd10b22fdc682877b0df2424c6688405157106d6361800f14ea003c0da86cb0d8643b461041b58d861b240b2800f036a09f4308840d143a0a020dac6c302ca003c0da90ed17ed06d687680c3048d05960b2829b084a06d4211cb670bb62da20dac5d5001e06d40dc82bb073a114c6e781d10b0a15ac35f88a91992108c62d456b998a2c442118c5883a32aa435f8aaa836b1e3c2ea80670df206d4308933d0c8615dc9a881d0836b1be47ad83b3160e309c5508c9d036a34521d9c97b05061d1474184890c9a36a42d083b30ec5109614d84248577239435f8c3083732f6435f8bdc836b06d40dc924f19290a6e00786cb0d860a6c2f284f309f22e2442c8c3f17ee34146818cd1204a2ae4211922118d909f600790ed0d8609f20b2c00f0576019c2b58ba517d62e0462f8e8102ca108c22c922108a616be73785e30d7e32e2211c39d119105961748beb17020e740b286db2426373c35f8653083a327c36b842308b115ae15d8425a1da1092229cc9b0d7e327a212c00f1e962f62211c70124a50aee00786c30d8e0a6e361800f053629d436186cb001e43b45fb8c2121d23e1414184890e890a6e36186c9050343b460c427d97ee091e79a8a8883e71b0c3648ac919fa16e47028ba88237105413e400f801e3a4c212407397aa38545e8400f80e6046c033800f03e60a9431441f383e601cc08d800f0576019a0f9c0730236003c30980670cba4ac42c887950baa436455681610b2e24f42508422801f07cc039811b00ce197401381670f1a0a041d2800f048e114c14d85a2850301cc0338281023507ce0398027023607cc958860f0b5d07ce039811b1c8a15ac5ed8ae517ba29f45e681f317a918a60138993173d083e1ee820e8b9b32f487685dd195516be3c685ab8f2a1754442456b80e6046c722856b00ce19745cf93450912128424f879f0b562f0c5ba8fb10dcd15ae141856a8b57108c55641f3814615a476a90250a0214242448bd30fe216543058605027a06d40f9456ba4621642299c02709a1109603380738d921b2c7228073084a177c7498d1680e701cc72286cb0d92046c21285df1a2e0aec72286cb084a177c27c84f319b22cd48128ac085770fdc2e690310b321c7a140c65d004e0a9438b93450942127c3d08967133e056c15d828121fe271c18344258d9639144194423804e1dbc4fa43f78bd60584314893c842b0fdc3d6407388463a4c72286cb084a391436585331c8a08543658073018615aa147c2a5051d15ae8768bcb17da3cc4546425d9c2a301a10ac25d042914ce8768c16899f009c38b881d22d2127c1d3815a80e71b2c72290ed18462bd40398bb8842b39143658215084b177c2f38d10842b108c08d83dd042a103c1f7c2a5248d0856722811b0d960f74107842480e70ba4039420f8c26104c0b08259042a0fbc1074425a1da308c57a8b59151a2ee468a81b5037218fc60744239c8a1b2418d86cb1d5a30721d7cd3d1b0a37b42778dfc85132ffc6ee84eb20d9074601387a482fb40c40138add0d0504fe0e8817c823724dc7498e45126e197408d85ab179e3274583813f19960a94244828918a20ebc75c8d7f184d0ebe5838c83193e2a848128a8521da15a428485af192d0a2649b813f054a0a3c09f811b0b5639141eb89370cba332c6418489160e133c5508c9718ca409209fc11b0b562f3c5b38f77023616ac5838b67179e0e747228c9f0f0e327449b8b9f268a12243cf87a10a6631441d7813f21da17541db813d0c5104fe1b78c83073a269c4d18aa1204a0c748bd8a85076e14dc2b58285051210942118507027e461a1d7cc83160e2f3c3c38c9718ca1e5481283af02c914ce2448b67160e14cc3e18795112b17542c247c399062a8481287950ab217548fa45339906325c6328795076e40942998165027a026c56745ab9c8a046c3658bfb1d1243b208dc93702360a942d5828f023516ae08d8937054a046c1ed8937173e4d148a28fb50f421e7c244880107820f243bb813d00c616b42d589b10b16123438144cf881e009c0bcc1b7072226a208dc4cf02f2176c08d8b688b5f17543c683690e050ebe5c08e8108b22e940618d7f18bd046e0bc85db0baa24dc08d84cf075e1a242d78bd1073a48c41db8283027a2e7c9a286298f42096c44a8b99106d16be5c08459018618a462f4179899e05e43e143af875e))) (q (ReplayFast.packedGroup 6 0x46e17383db1faa1dc43fa895b082a046c1c287ad08ce12cc22d88b082370b9c08d8e9307b6105414e9247104e16242c9806716f215922c4c2e71d26003c033858f0bca177c9628588890f121c3b786b48b2342bc86184df1c3515a684b8deb09be424210ac777042a493a282c489001e1412173c2e70cba0a94665934509121e841ed924723e20f24838803308ea26142b4835b0e62278a2b4d309057a2614380813d268a1e7c49a800f0ad21c0409e800f0e6216a42ea819d05be0d9c3a185908b534d44077808704c628fa2b4c5990b5a1e442c887870e8615a45df42e79c8a0b9a2ccd2c51701165e96290d885cf0b9c2c9d2d3093116463c887590f0e16a45fd45338546018c1e442e78f1a1dfc1738f9908120e9429983db076623e44008039004a199c8a18779122620222c7c00f0f221e143c3907b1802298c2c4c94509a22fba2b4c36f15d1159600787910f0e15942b492a917e62efc6dd8a808ad7056c4a783c88ad330545458dbb179115966088a871b762f1a299c43d1d4914be43387ac88530f6c4cf84288a3f003c96244cf8baa133a283c4890a090b9e00787930eb21d6c3c2878715d6301460082e7176d14163c987570f0a1e1c3398c00899f003c3cb4499801e1e4a24ac933114d123612f86111fba04ac966447b989a1af46254429939600d425444259bf64d040f9425d84ba305a202cdfb079d0fde193900887ab31fc35e8c80879f345c35e8d18877b00dc28d41b3836206cc4eb43b387b610243a38d2286db0f6c1328639147e08dc882434d8546058c0e142bb85761afc99143059f3e2d4a180c7c123310b2669286bd1a510aee56886bd15990a6e54085db15050a3e60e86bd18410a0683f846284fb48c45fd424788220e141544223982e177460342078a9e1ea20f9cd010bb6345a0d9c1b3025206c20ebcbfb0d8a2fd20e8c7870f0630620dac12524e105a63ca87590f0e1e0c706816917d105f6039879482e73a8466741699e4a3062039c78300e505965618cf5182237d45d141599826178c5fb40b7875a075a015c39305be0b741e7836306c2125200ec02b05460a5400e402b882e05cc1e48169133d007620b802b133e0f0a00dc2550c8d003e007801b003a00240ac800f003a006c004828f003a059435f88a9003a02dc007801b199206e400482a502fa316c6bf8de1057505f605b801b001e00740049169099e1dd42298cd512d9059600780b7003a0744004801b198e33145888c8d02ca06e400482a507b6200415d83a11afe484c4bc8c5882cb0a9465c8569175e0f6c81285010a1220042448cb12222332c111879f0ee6123205bc00f003a002400d80b702b310541ed894a816f003c00e801b00120a3c365801d0d86003c5a280090036009c56880b71a5205642688d0482b31b2c00e86c3001e33942f28498816f1b2c3618ce50aca0d348128d0509121c5a00ec01b003a009c026401d803a019a039c7850f0e300a00ec073003a14cc00d4073803a006c0da80270df240c4815899f1101007600d8027003a01361528e830eea220200ec6c30d92003c2fb8cfc8037003c00d876b02ca0074033804d0dfa0a843438489264e1dcc0dc80730d7e1c3c1408cbc80e733146468aad0c1e182c1038509196101360b2801d003601cc007876b009a184c0dc8067004e2ab43b985970b321ca41fb868080e70594026860f001e007400d876b037201cc35f80b7199101ce0b2804d0c1e0074007801b03a21dac0dc878700ce33145888c8d0f2a2ab42ea8595059205f4658404d803a003c00d81b908521afc2e6401b803600740b2800f16e21af45b7902b004e1be456e85a32062196c00d801d0b21006e00e81650036184c026841904f9013600e801b02ca01cc309877d0df2424c007804d17b62f642e88bb480e7059400d8613003a003c03983010d7a2f5c05bc39d0a0a161c556401b803607cc1234073801e186c660401b848e059400d860f00e60136556877324620a0c741401b803a006c05b8cba80370074039839d02ca091c37c903102b21e0c2cf90ed076e14142ea813d0246161c1ea92311f3a16ec141804d0a3e12247ac8e830cc60c1448c829b13760a1400d836d1a5d006e2848507195a006c70a8592853726dc644407382ca091c37c9031004e40ac56e85a30cb600740394247803a019a0acc01d02ca003c5ec8cc516222aa41ce83010df232340ac85d5076e04f47ce8cb10cee05f628484891509056600e800f21da2f6200ec6c30d96003c00e8c210f0e1e542ef8d18803b05940be871102ca05f4309800f004e06d437c9031077a00742ea8add1355007630983bd20621b0c0138add00760564389801d091243b46098c1f17d2382460541b58d861b24007824682fb05f40f981b4848f306475685b882fb05940da817d048d0a063078aac82fb1be430783bd02f9091e361800f048e13cc27c85e7158a2cec8128cdc848f05940da800f21da1be481886c3004e2a246098c1f15e240ac56e803b02aa2fa42b280a3204a14bc24485090fe2302a0dac00f0d921b0c2c74165801e05940da82470ed6114c00780670dfa0a040e884190ef609340dc87870b5e1e52140c00f1bea06e2123c1b502ca0a0412384190535091e03384190df6091a140c1b502ca019c0f9c6fb08f506d60b2800f0d921b2c36181b51a56) (q (ReplayFast.packedGroup 6 0x27604e81b309fe13cc27c8df082eb41246be8f0f0a3d02760d9809d09ea13b4709409d9bee13ec854406d87ae05d404e806d11ce0b3c595406d813a01b40af83d702ea027420783c907860b3c1d4825908ca275c0d6417582ea0272036c06d0bd906ce16381b309de13c470b41b39c1e13dc867417b8c26128a0bac25902be0c4a0a3c9dd05010276036809c8237117c6dc409d881e1dfc08d83d7013a05d40a388010792233c3bb87710eea0e9c0ca88b51dde19640ce817b036606dc0da8636836f1e7c37a864510c106ce04e83d7081e05d41e4877f028e1dd408d8771032a196446783a7116a06cc0dac51313c506ce0bd83d702ea1dfc0a3877502361dc440083a90eee18dc3cf8841090905ee1eb840f02ea0f2404e81951fb505d604e829d23b20a9408d8067081e0b3c1eb81b716f217b41cb82a502ea002475f857b0946433c856852909b243048dd8495072905d620782cf07ae06dc5bc85ed072e021c14e8295054a0b1402b88cf085215ec2518175096214f20bac665090e13340ba86a302f61b320bac43120821bc401e846681cf039c348869520e9039e7f7868f1ff502761eb840f013a44ec1d380e70726391421640e7813a0f5c16f834d013a233c89d899f074e0ea43ba83d71002070c08d8391070a0dfc6e381b309460b6c15f806701ce0db42bd817509621aac37840e7833217b431c80e72556057432384b10d561e7c42441b3841226c40de409d8236055c14a82a5069a0f5c08d840f013a0b7426088cf04c20944214803701ce05ec0d986c1041a0d8c1ec41b3810a0af4424851301dd039e3348361085603bc04284cd0a261abc3b780e6813b0a941a6840f013a06cc132825116f2233c214857b00ce0e44449865b1462002428241b387ae06cc04ec2a506fe0b041c88295069a046c207877f0bda352c31c83130946054c1df8187119e10a4033848108820d04004809d02ba12c48dd883f0c8d027624091f70afe404431e92ab0a9e144c2c8891105721bc423091b307be02746c08e031b32382c70e8da70d3606d204ec4df1f663de404e8eae868312041a0876f0b5e05742588473099a1bc421891b28b5f15fc955889d0a9e1aca29ed08120de1364833445f9fde13947f9444986be0c0a0d9c40f03650f6637586ed013212021d7c15d00cd0b1e85690a709fa37ca133c2671391046e08d840f07b20ebc163839787b2103c167839708ce117c04383c304a2233c3b8844913921d4a224c1170f510ebe1ec811b075e1122230cfab1ee63aa404e8df6875f046c1ec840f07260a5472283ae86270f64207865308c10b1e1e48195148d05e67df8e7506263f8a08dc17907ae14f431c82c722760b6c1d3811b08550b1e1638a53054a2a6c3cb453d87ae14f489d82df05b60e9c1bf811b057d14f61638e810bda0a9454d853c836706cc230453d87ae421a282d0ad1c2e41242789011219d0b1e163817987b2103c28283c9033a003c843817916f114161ec800f081e0b3c0db892a89830f6420781b711fe17b40d942c7801e0b1c1328b790a790b1e16384c106da17542d744c187b2051c3b885ed03661eb2163c2a507b2003c163826512550b1e14183d9001e0b1c84392bb02890b1e14e83d9081e17b40db863923ee0b048a084a3081e0f642f686390ca6061c163811b001e1dfc03381a10a6a199c0ae84b12376188446085050c9213c445d84c1206e0d1c80946678dfe22f232cc40f0cb1196e1bf82c101de133435984bb11250d061a086b4863f0c7c49c46598222119a1a0c18522420d02329c3c3026606a2003c041007e001a1d7c2dd0856117a124c0fb049105761d7815c885b10b422f46498c9213c427e8ea88c933af427b8ea68c43382c6e586d11c39147e6be93588a0b435481c86d121990aae155850509fa13bc6eb45059bc613c483442898512141224ac49521a6416c39e90ce8a0b378c84184e520e5116e304878a82f3103c1ec81b704ca0db416781470ee2233c0bc86490fbe1ea21cbc19524c90aae8418ddd09ee419214dc03703b10136026851f20f5013614d85050a3e003c155804d0f261e043c28bc125a62bac8bd81f1072d01362828507009a0a6a155c2ab0dfa1e4c9a280728537141c28286210a3e003c14d85bf0f26116c5e045bf8ef61bf420c824c88b71e1403992b117c2391422d45078a3e18842f5860f001e1e4c3c08785128a221214dc79305361e5a282c00f0a3e1414283429b8f0a1d6c14d8e9f1b9e2fba283c7930f2e243c3c292b125522fba282c6210bd6183c28381670a0a16fa283c51f001e18842f5860f0f261e145a68e65027a141a326c283247918a603987928c4f3b9c3c94621801e147c30dd0d90f2d17de5348bf48a0f141c2df45d18c12191219bc6fb012e024c3b083368847108c2f285df1705173632c8ccc828b22dc0a2404d854a01343a2801f006612922ddc785093116e614190028a7b046c29e45af823605f206fc0df10a514f6039879087670e941d9413f875a04fa00dc6090035068621a81a0820b041429e406d881e01b210ac771042900b611a802c8b5b18344a045a986ae23ea2c9d34f1381163e11b899c8b1308943104011843e00422b3c5450c4d159637b8d5a896702448d0445b95d6301c2b390e487df41a483984d921050b9e55a85e3156501b61eb83ef00d9) (ReplayFast.packedGroup 6 0x276c4e143c987260f1e3a985790aee06843d742818b2a0a021e2c10311110a6e14d8f3687831cd43d68553077f1dbc57943af875e1e5a1decbab0f510eee8068792876717541e342ada5661844190840e82a70bec2b2827302a6008401287f107661dd41568f408767010c47a8518874f124c03343a5a4fe3e4a1cac51501410dd60ae81a707dd0db6209930c86771ea43dc928c815303e4054430189061ba212cc25908cd0afe29582be8423097c308841304210afe12f8611091a155a011c3750666186c0118a57009a0ccc44a879684cf184c50e42238e32453a051c25504cd008e01180a30dfa38442658e93070a0c02051c0230146088c3a286f91d063d1c1c9933d0cc20eec02c84a48447028c199833b0b320cec52b80a300460ccc109c5d5098e084c9628bdf0bca2f32109c223258a41ec5e98bcf14fa14242c590f70bf2084a111c5e50bbe4d4a051c02301461be449a8393267a2b7415f8ef481470cec051836d04460dd619992c481470cec52b833306da0dd405183950bce4b145e64395a58a2f921bac5d5003a3e7486c8aff0681028e199837506660e542848f6b074a2e7c244888d241214c458680a315490e969628c130bce2f621cad2c51812179c5e94375a58a30542f38bda86db140c01143419f0e0d02130c25104c20ba21a6c435080e1bd432f8f150376118a139c56500be09ca1a0cb8f0bbe2db219dc7970667295c0074309a29e1b6418180ed25e1037e06f830886271c9c8a742e99aba0a92160c06702ea4adc04e8066857b153c3d742ad8cde076a152c72f0e5a03ba0f8c2e9242607c436b4271983a30441388be682b305643cb42a3886e1cca0acc1590f250696304908f034a190a14ec5a320a50a5621c81d8847b1f9c00741f38e1a46c20e9c1d311d1066e0cd87ae83870a2403341b58aa61ea20c2c1a3036905a637786e90e5e46c20b3c7cf08ee06f20b1c3fd0ea21c120afc2f10e99056e1de91aa81bf0c0c82082ac806b1bac37686690a310076036804d00e2007414e83db1656007406f8389003a01b402686f7053a10541ed87f501be0e1c7be833905c2200401a815b02ce05a45c0845921c6317a0adc01d01be0e1c20a829d07b60f041d387750fea01b402686f71ca2058c214815b06560dd40ce857f0c31056e289872d0dd1054e2b2805b04e5037e00e806d009a1bdc20a829d06760c04199401d803a00d6152806d0047295c026401d80460074036804d0de61c641ed82a30e9a00d4691834d02a615dc2bc83d90f5e10f442240358e321bcc3a6829501be12f401a876d057a10c43fd40df852a037c28b82bc81bf01b415182951da6272c3d18600806b12f4178836c80470074036804d1da61bcc38c83db1002037c011803500720e9c33583d909521ba417f87a30c0214643d780eb087d037e40086f30e32037c1e2816302a60f646e381dc81bf1dc43ba823c803b037c1d288f907b6037c870806d009a1dfc06f83a51f320ecc1ed8801030a01cc0af8409052a007415183131a460fdc17082830f2644e415d815b16c2070c0f9415f81be0f6c870806d01be01347cc83a50efe0ecc0c2816881bf0074036804d07b601c406f841702be2cac12d8395077d037e036804d003a0f6c06f82c109a2059c3d0809701324dbc829415b8d8a10941e740df80da013403880df03a2056a06fc06d003a013403884030baa131c1e482bb01be0d0436286bd051e178468f43c9a58a1e4c3ab87831c1a19cc24b8be8803b0074036836380e2013200ec01d06c50ea660e86bf18310d8e039879502e63cfc87741598f061e1c0ac434187aa1b1435f8c7c803b01b4026834d003a1214039815b80121e4a06fc9f308f50076305929100da01341ed815b082e007406f8533007200dc488415b8b2a4a44036804d069a0f6c140815b02ce1fc49739279094e01644a7837482b71654140929100da1dfc3c68665083e0e9c1d4815b06820d8c4a783c888631bcc38c81dd0e9a371c01c82f0885b1b1423d44038f2a1e0c3c38c190f061e1c7338c20862718241898910869b100c1ed90e1253a10f440083a500da23e438c86f30e9a1ab42f6834d147d0b3616681dc88070e9447c8402830b19a43c68727030a1aba201c3db085a01b41d288010506102420d83fd05c24384230840308be05cc87690d715dd100e22c8a2f080510b61ed842d21c22004141843108be1186877883288bf28bc3628598886305cc4868447088a0dbc59c823f14cd10b61ed806d21c22f0422c84030f2210ae364806688072f0463f87910d96019a1fbc40307ee0ae2207c8ad01dd0fde1fe823508050f8e7dc92c90dd10cce37b833287af0f5c2b4434d859e0d321ebc3d71bca13ac84643d789ee13746f343c989621e8435c872b0f4616f44d8805905be446c1069274877f20dc1fb80b511320efa1e1c1cf0c1a166c28b8604877f036436043afa58a17da15ec66905790e5e1ac839886330c645c5839721521384851431992360c6485384e321410e5e27684db21790b062f5816705810e5615191d286eb0b7c1ba82da86db1db415e436387c621021a6c08716ed0d0694882810ad50c4e3048f3a858f341459290d718d90b0646383c2857b1bcc38a86e8850300dc30585171081083607480d70731070e35f8b40836f245468041b589460eba0d9c8bd0af5))))) (q (q (q (ReplayFast.packedGroup 6 0x22c037848b1fe6131c1a2873d020a0f144378f8b2392043c243402d8e7e3fe2001c10b020e0b72000cff70002000c7f8847d005a39d408584d2805b3fdc00080031fe211f40168db90222134e7f38345067e3fec4698fe289a321bc065d1c9103d00b60018ff10196122c7f9853b005a1f1c43f91150bde1892265c1e71eb900b6263881e8007122c7f9853b098e000c437886d2392218c3ea802d1fce042c08884871ce900b62458ff306860cfc7f58fe3099639d4016891f1fd900b631a8d690bde17c40f1802d1eb9132e2638107105636e2001c4c709163fcc078856f0a4a39d408584d11fcd00062458ff31fee14ec26380011cea041c08581091fce13446dc8f8b09163fcc26380f100d221bc43591c90022000c03e40d3898e122c2688ff28003122c7f98ff70a76131c07880db0116000478f806b0452222c435856f0a52132a000c48b1fe63fdc29d84c701e2036c06c80d300023e2c08789991b723f9c01f807d0fa221cc268c9271ff100366dc803f09163fcc29d84c726990006045848b1fe63fdc29d84c701b21344425801100d200040068db902223f9c2588ff10a4a02a4286830d062a0c443678fbf1dee3f8a268c4c709163fcc078886b0ade1494266c4b11fe1131e2458ff301b6131c7fc84ef09974bac7f644c789163fcc7f784c189c63fe2254c1911e3d125e6dc8fef092b13ac7fc449389ee3fe2246c4ff1ff1122e089811905b9121e40f8db889030a84011447b85060cca239c2e90e690c5e07d918485fb06b40a8c05f01261f2c5cc815102c2128c4f3932685c71c840e042858fb2150404880f51a7e1f94120828505c60bf418b446788da149c1698fd9014d118e075857d096a4aaa230c08f1049117e2f8858888b31b6488a898484e7019c011801d04e62dd2225c2830867439c3c94273850625fa104c43304e60822218c06717a200740118f7716d110b633680668857139446d4429a20e190a212c6a91f390ece8d9874e800f001c9364307a53a2b8c537851a860701bc048853f0fc5031e4a883b30f2d030e061830680c30964026405d80c21844212840d143a033412d805c80c309d421486f300c24cf4181406188521bcc2068061143a197c4b886131f510186214801d04ea033403080c7004a16b40afc15f12e110a60618d4482bf1bcc372815e884b09d418191b31a8a1c7445740cd84ea007415740358e321bcc4b881dd1e0e04642a58035084a03343fd442586a62314300929d0c1a10f48d8809e806b25c43798f070a96077408c871905e200d401c8353118a0c0c21e929c883f3d043ba8042882f14a488c82b0882b036406b843e881303dc44b43c98a6e148c8ab43b5909618d21d3d19710aa173c2a286d5091d05d68d5924e813b02744b281748737036426b43798efe0de21c2d1bb0f510d8e7f785451fed0d063c28ef88663183c2f586830b46127c2db43219f72134c23f85fe86031b7c2e6406180c20aba16fc6c92655096600e866d0856096215fc76f0641096615f825904250afe15f82130f2e4cac10785d50b0a24ea12cc38504b10afe10987970baa16141a0425988260f7412c421184220afc8b342c99cf61a6c75742138cda10ac109423fa5ce2c72109c64d013f007416482130046027c6988e15196d084e0118213013e0b7c02682c91a162afc600823f22aa112c20e836718860f2c0ee8b2f0916345a16fc2130046027c1648c711c2a31da164c2c905be008c1808d3100cd0c06011809f201a084c0268c010602345c19886bf00e2344a198c023013e103a180c39d135e1bcc38c82710f2a4b046e785d5027a276467542df8046027c8068b910f2a177c5b742c9813e008c5438213009a4b14164807105750b267228ac90d86019a138c7730601097628082e10ddd054e7938da50795027e16f8271013e054c3628cdf1c2a33620a9c09f05be4b141b1409f84260b7c138801d009a008c19886c5074e0e6c12e82c9076a3e9c1e4840902a61e1c8aa809f083a182c242842c8813385459a43c98f0e1b1453686f702a62a4c7ab87a3013d0ed6109804d00461b141d382c90f0e3e9c1da8df5047e4d1c59485f3244a31021dacf7b15750b263c386c500460b245638df519f63e9c59f8153090a182c04f425d8d8a09721cdc2130d8a0e6a1d3c6c507690d8e5f28e1517c10b7e13882df04260d8a198c023074e254216fc01d004618a4362828f0b620aec9698df5268e183c04fc39d155a161c04f923084e309c4011842a84e3391431442478bce1872109c3c90426008c1fe824707ba0a8c1388411070a36bc1ad846708720dcc1984271848e1e3474680230792084c722807f04e21e341ee800f05be12b2138c7910f0e09c2123c409048d103e9628c0088130f24109802307fb019c2f38b00848f008c1e481d1048e1e4487683a8848f008c1e48213048e0fde0e8879087df055c00743c98792084c01180670d92165a1edc5e700cd0f26011842b0f2d0dfe379824a848f0f741c9800f05be1bcc5bb4213803a140c1e480230426019c36486cb175a34045668df51839084e28182470792084c3cb42478c520f74123837312b210e40d0837f10450cc64a3833087ab3a7c3c9439190ea1e4a16fc08707220b7a1e7c1130afd0dfe1c8837f26ae03ba1e4c24707260f2488e81ef0f461c8c21a935f0342) (q (ReplayFast.packedGroup 6 0x18c7f9830d008a06746dc805b1cea00fc31580cf0151018e1868001008a000c0ce8db900b639d401f80510c56350c320863d0a9a3e2c7fb8139043e1a8429681e71eba12c4421812b08fe0d3a02dc00100063df2028cfef033a36e47fb818700c63c7a002c003008a18ac0f6889b2472455a001c3c502a23fb40028e7504023e2c0fd8f5d043201140f1862b000636e407d813c8007001473a805b008a00046a180030a9a02d425a857e80073fbc0a88fed08d606747fa806f000a39d41008f8b03f63d7410c808d00b6078c0228001016a131c19391c31f7e3f8c7fb805104de202c42b80030f6d131e3158fe70202090c40891b509ad05460028e7502a20f1220bc7e111790f160028e750402011430883c51b72067432543c5800a39d41008f8b03f63d7410c80450c56078c7f98103048620448e492291fe6033e27e8ff8800b0114067800525190496079881f0f9a012e7fb8813085d00160928f5d03fa033c7c580051b72012c7f680451a86105c7fa85b3117a128c37a83c4882f078c8228fef09d2207c3e6881322c23fda092c0cf1f1600146dc804b1fda01143158583102247248d1881f024a12347fa41258b6641c47fb818708ea3c7c7f78125091d033e002804b1fda078c02281f71eba131c11080cf0c823fdc7fa85c10fee462496b85ef0be2441c7f840cf9b7218ac7f98ff9044200fc07984fd09a6207c29287c70fa23fc494a887325ae17bc97882b30a6a3fec39c8574800b105c0028045033a184411c864a800b012c7f68161000a01547f7400580963fb40c18f1f03c6011431580cf032a3e2c1bb88112346203410d806b02c200040ce85851fea022c30885c702ee1a940028f5d0d4207f41869071094611dc50e8ff10afe14fc076854f11160e64268cffb068a3f9a025c0450096033e07a84e4809701140258ff509a23c7c0ce81e30c5636e42c68ff30c823e2c067837689a3012c268413d8486033e09e88108097012c78f84e3019e3d74022862b09ea207c3e688130b0606047c544e380963c7c11987da819f060c6dc404b819e171c7f780450096078c31584e3014e1f64409837709cb096c7c544e38a52149c7f989631fe1033e02581e309c6216c3ec84d71ad2029c7f78ff30a4e3fc488a85ef09ca3d7411080ce89cb0bdc88a854d008a00046a181fd103615fa271c1e3008a18ac89288130d4a0ddc7ae81f71f15135e4058ff689a7207c079855a89a3061c7fa44cb80023df2263c1811e3d105e0ca8f8a8813040c31883a7101a0dda0f6c0010a52049e7be8e74808b049c022413da392478c7fc4045808a2de47fa4127808a17b2031cff90b9e13ac218405580c64ba2022c13d0b3e049c7f980451fea105c78f848700aa36e4204816103622a9411c848b0bd221dc42791970f9a1a9440f81ec891717147fb4409824e3fcc02283e187c23fd213dc89b0fa221cc1e484cc80ab049c7f980451fea121c0ca805502aa05842048ff51fe63e2c3198ff904f60b3c7f3873f04e60ffc5238213009a1f9c65b427b9ff23fb44dc8fbf04f619c465b4409824e3fcc0228ff508123fbc24381951f1618cc0b084751ff2122c1678213066632da245cff91fe63f9c39f8273225215543a94417808a3fd40938ff3082e121e27c8ff8882f01147fa81271fe610247f78ff70c5a05842588ff11fee1fa46568e6b239d10260228ff5024e3fcc270839b08610fe61cd881f0f9a213c2f483e18c5a3fda022c5b31fda049c7f9859f07f23fbc0ce84b11b723fc427880451136148c23683e087f316cc7f681271fe6167c00084d908d605840ce8f7d1b7239d4022889b0a520f8698b87c8824f00040938fed1a923fbc7fb83e1033a3d1421885cf030e3c7a1f0cff71fde3fd426d85c308610e6e2e18ff6824f00040318dc3073615ec2be89eb0a9e049c1e2c00f1ff10e0e2748ced103d0b4e2738ff885973da416d41e18f6a0b72088c3590aa63d7a087c0f90ae2029a085c4ef1ff1041e0c68f1e820b14ec7fb40d38a520f82065cffb05963fc2055d0331e3d012643f8624805b3f9c7c58feb08ca2a52008c8351eb9000e0928002801b171c001c1831e3d0006000848b1fe63fdc3188f8b021e045416e40019fee00047f780031cea00b47c5810f002200347f84011821e36e401f801109163fcc29d84c71b3e04547f3810f1b72122c7f9853b098e036c294810b1fda3f8c23b851b0d9e0124065882c80930c4419f806f05de41ac1358fbf13d2032c204822504523d740988f1e805b022c037848b1fe614ec26380f1043e01241e287e3020e36e4088802d1fcd0126008848b1fe614ec26381051b7204447f38343067e3fac7f180d310de21b48da88630faa01247f884710a4a4594169850b0b9e3d742f78f1f07f20782024c48b1fe603c406c86e5021601247df82751dee0e0c18683f9099602aa085c52911a611dc7f64105843e122c7f9853b098e03c406d810710de220c2b785250a523fc40858fec8023122c7f9853b098e03c47fd81051fce04446dc80111fe214942b7810710dd00467fd81051fce04446dc81151f1601bc263848b1fe6004420b84d114b9105e0828fe7022a3e2c10f81111b72122c7f9853b098e03c406d8709082e3fb40838883021718942f792f0820f131c06540119f16022c2458ff3098e00443e38486820b) (ReplayFast.packedGroup 6 0x36542e585a681a7068c7c581911e3e086c7f980031dba3fdc25886311fe2149422640059fe63fb40858ff31fda35a43e9884b0fae1fbc2c68db90a52000c76e804703f63fd4069859f044205341008fef000a12c42188ff10c6a322430a8ff6840335a43eb8851236a1f4c294808b00de080423582b1093a1ecc14388468443000c76e811f0951034e6b487d70fde03e402380d3002e053a0fdcd690fae1fbc07c85a51c0e005c069410f83f63fd439b8ff300063b7402382211fe2149429b8487021d088625881fb1fea1cdc7f980f900063b740238fef00963e2c7f98fef0a723fd427087371fee18b43af85751b7221ac1d3820d83123c7a025c0f90c6620bc0258870840314e410641fb83f61cdc7f980f900063b7402382011fde12c47f885250a6e029c3ee8873044215ca124c6311fed08867f98ff70c6208660d18f8a841b14a426c810e840307ec0c88f1f03463e2c7f984c11fe610247fb41fb8e6e3fcc0018edd008e36e40fd881f09a61f1c3e8852510e63fc42588fef1fee29741d381071f1507ee7f980cf1b7107b605584511f1507a61598308824b000c76e81eb0c6204920f3cf1f00d6086c0018edd03be3fb4293844d0c5605420efcf1f208a440a0a8c0011a92440a035c21b00063b7408f806b03d6011c0488d950fee468c89287d50fda2044479814f029a149c2cf8fed00b212942348ff7050a1efa05ecd951e3d02ae7f7854b0002350c0a880ab1b7215fc2be8ff7017a39d402980b5096a1f02055c1511fde000c76e807901f606043e387cd1026077c0f181eb1cea1f2c7a28ff7074e02aa0efc54b000215f40e0cff70c5610ba0c0c00311463b720a8cfef0472000c76e8f5d0242079410c81511b72010407d81df1022203c8e4918900fa07040c08f4483bf08e47f781511b7203ec0018edd1eba08640f2854b000222e412141519eba152c00180010afa3fdc31e81511cea014c33c80b282e30d641b28fe702e23faa0c1c47700b236f20c0c5ef220d05de4b18fee82e3040493b4155823e173c2da848e817b15142a5862b0132000c76e80010136011c0aa8f8b0c8208b44978ff5067a170c0b880bd045608a47f58f1f06ba00f43da81311fc63f9c1888177014a078c0ec83df031236e427488db0f8e474442a82b505d905de7f18ff500061f5c3e991b523a2202c7f68477220e4a8c7ce86cf229e41ac53f8fbe82e33fd4045854b0132000c000817101e603dc6dc8fe7016223142b38fed08ee441c9518f9d229e12aa0b8c5c30a8a01bc3f18fff236a17bc40591071fd90556045854500de000c76e8001043e03d40f5918504860cf440889eb234608cc78f85cf19b505460018edd008e022c2a2806f0c56048411281e9027a3fd43208f8b01ea160c3509185101e0c3419e91890382158c2f783df05ca0bc42888fe2827b000c76e81210a8a170c2c485ef220e3fb4095c80b18de381a093d24f255e1dbc35840a98002025c7fb80031dba045c2a78f8b0d2e040410f8f5d03ca17c4121928b0ff9016e78f811f091d01567ae81210be20702028c5c30b9e12a47fa4005800a003623a8839146100167f98fed001a001402881051ff23fcc6dc889b0fa221cc31584f122ae249c2948fe7059639d2028c2171fda18ac7f980031dba12c47f8852303463e2c2268e75251a1f02002c00d1fda18ac7f980511fee14ec00281a31b71001600084f1113603fc02287d11fe221cc04c8fb90aea3fe400282f680a300347f6862b1fe63e2c02884b109523fb47f98ff10a4614dc04881030c56000c76e800100d6086c2268e7501261f040f18377230a203c40a833d10c621cc07787670ae615543838ffa80a309ec6dc4045913648e41e4400d9fda3fcc7fa84ed00063b742d284b11fe2148c64140058e7202147fd40038006014478f800d1fda00147fa81831b7213d402a40038002000c0228f7d1cea1f3440980511e3e18ac0c08f8b0b0640cc7ae4051801a3fb40028ff500a213cc7fc405580060152028cff7000a3fd42e2843080270e9c7fb400d800a3fd400180131fde01447f987cb1cea016c7f8800d1b720e6c1c1400d8152004c7f78005001a3fd2054c0131fde0014031c2d31fe9016e00280511fe611dc9519107013241c45af81550e52295a028c01300a241c4001801d02e1015640f84cb1ce901462cf8fef00a236e40028ff509c2016c1fc8e7480a33fbc0028ff509c200360068430802700147fa80131b72060c78f848b208a3fcc01fc4870861004e00990451fe5004e02d8e75007e01e400980051fea011431584fb103e1f4443980510a4a3fc404c8551222a04143af873700aa3fec39c8ff880ab156423a862b00023fe44938fe706b203bc00d839705260b6a028c0051fea13ec40f87d110e603cc022862b020a15ba009c0030002049c0948f1f02563d74110811d000a3fd4022862b091605dc8d1912510221f342c18f8b032a36e4246881e800b01440028fed0b660152002c063008a06746dc805b1cea00fc079862b000a3fcc320863d1f163fdc10f80a91fe215042368527027a3d740f38249002605444324013888204ac7f880031a86142c28685ef03be0ae411a8feb08863f9c009820d1d860fcc7e041e7902205468e48ffc827b079c233400580a206746dc80050a6e1332031c0631fe202a6258805080c7))) (q (ReplayFast.packedGroup 6 0xca48898dac818702942fe80851cea3fdc7fa80c3115a08b43e087cb1f1636e41758fec818700040428e7513d6030c52c809e818702940428e751fee152c7fa80990a0207e40e68f8b043e029c28d80c11b7203ec02340c18d9e0cf4029889900760c3417a826b05f23f8c1778ae702e1029e31780031dba11a423b847d1fda3fbc2d284db0b860302052c0851cea3fdc2a58ff500063b748a992f1222a14640fc8fed1fde11a47c585a509b60c3a042c0851f1602947fb4085814e14040428ff6814f12c400180c31fda060c05340c39fea062478f8fef00063b747fb9191224e202a053cfef1fea000c76e8ff303123c7c7fb862d0a7208a40aa40a58a0202140018edd1fea03d410f81eb0c5e0014121818310223fb48da880b02ed02166dc80f3008f3fd47f880031dba36e402080471fe613ec316853b00fa1d7c3e38855013602147f6880b04f63fba04dc8551fe215442a98fef1ff6170c39c85470d321e4a042cff5008e3fcc6dc84fb0a76000c76e804100fa1f1c8cb91911e3e0264034800125e217bc7ce801101de0cf44688f5d0262128c7da89e9004500460018edd045e08cc0088f8a808f00042a5857d0a963fd404c80031dba36e4020800124da1f1c42a919723223c7c0238fed10163fbc17b911508fa3ee42f7866520663d7409388eb010a094c7c540478a96000c23b910725463e74023932d01c2197c2514047800220c2013cff9004e36e402382da804f3fe4013830d000a026c001800100b2029c0bc82d706a602941cc82651f1649ac7da8f0914ae030a052c3530e960294061c4a325ce0a72053c005014e007402c8ff9061a0b3c13c8fe706223f8c066867d0e9e033433e800110621ba400740a79ff2009c315830d000a00042a780a7059e3f9c1888fe30d0a0d7c7f880ef0152094c7f58f8b043a1cdc1e740a78a9e026c000817905ae23143a492aa808f0014005802d89d600668228fee802f006400b8ff880333efc18a8fe7013605e4002800300020d4c00c874b014e0b6c3888059205a128a00cc353061a20c41cc801d1fba24fc36c82651e2a39a200bc0031dba011c0058fbf1ff6005c7f38005013600b40bc857b06a60c347df8d430e960064053c30d003a24fc052ca5704fd00b60018edd008e002c7df8ffb002e3f9c0028d43014a0e241c0802d14c20d2c00c8fe2814b15ec002402d800a3efc0018edd008e350c1c4838114c200647f180670cda295c6e892a31d8500660618a5702f63f04973869e802f0c541a2873b0ce9002e0018edd008e01940058db9059e3f9c00b8ffb068a1cec33a8273061a0c440b783e71fc628740664017801636e400282cf1fce03dc01380031dba011c000854f002e1f4c052830d06223f8c1e7857d0d0a01741af862b1fe203bc05482530059005e00b82a100cd005e42a8005001636e400e82790a9e01940138001079e08fc2be86f9052e0cc425280e108ea3fc47f79165002b01447fb400b804e00140018edd008e000403c80f3103e26f43e387c90f9a0c3442a92950fda204c8ed8fe700163d740908d87029a167c1d88279247e00542a780b10e920e5c8ff8217088209541208f8a802b19f40018edd0242000400a91b3063e0d4c1ef86e913d6085c0df400b9fce0c3403280031dba16e40058ffb002a187c7f7813708d2005c2af8a7e802b3fec8a792a31fe200547f784750a9a26d4887401588e204da005c0010a9e1d241ac839723fe24bc220862b048a3e2a002c0cb05ba032c6dc8ff3019e032c053830d1b72001400a806500063b7400c81211eba025408f8f1f001604740878ff301f2011c00084d3103e14948e48ff1136209d47fb8fe30a7604947c581110b523fec7f5822b08c1032e00a80031dba006408f8f1f021e3fcc7fc82cf1fce1cfc139819109f23fd200ac0031dba006408f8f1f02423d74119810f1fe6026c0008fbf05b600541868179062a3f9c1a9839908823fe40018edd032206247fa8f8b09f218cc13983350e72149406540159ff20b6c7df80031dba006408f8f1f002a043c7f980f9008e02943eb8819052206447fa84f90d8a09ca053c5d31b7100660028ff300063b7402380d31fea029c23b8201003236e440f87c90fda053c2cf82db00ca129200cc0a709620062025c4771b56445200ccff301a63fd4053820100063b740238fef0032053c3f9887d1fee170c31685e880333fbc0698ff507363fcc06980a7000a11dc2cf83e11ff212ac0018edd1fea168400c87390e7e3fec7f385530a360b3c52b40199fe63fbc29c80d31fea029c1008099021e03e40018edd008e00042ba804b10de21b47c591b50fde46e426484c5029a1a24073868b0d2600640078553100600f43b186cf1fc63fac1cf834905e5080627081fb89623fba053c0d31fea3fcc07c80031dba011c7f88525014e1f5c3f7814f090e00140018edd008e3fcc7fa8ff10a4a07ec6dc80590b3e03e405387dd10e614dc2b785d71af64ba47f741fb89f6134a069cff301f2000c76e804701a636e40fd8ff1253e44020fdc0d31b723fcc07c8003013612c47f7811b08561f1c8cb81fb1f163fdc247810683f73fcc0928ff681a7175400284891fe603e40018edd00b2068c7c581911e3e034c7f781fb1fe211dc10080471a723a8a100c2491fe507ee07c80470a4a029c06887d72346) (q (ReplayFast.packedGroup 6 0x226200cc0131fe2002c7f68ff700063b747fa80191eba40cc0614019824207942f88e07002f35e43fe401180163fdc0098ff10006000419e8017002236e400a8fef0a9a210c019847f01de00647fa80c325f208cc7ae86070be21c0a00cc0111b72005c00080151fde210c012833d0a9a00cc077803900263fc46a1819100323d740f382351cea3fac1a1834906a23f9c6a9869f1ff6105c25d4019802236e47fb801703223c7c05f80131fe2000c76e81e50be21ff494a880d03820542008c00b1fda124c0058079067a000c7f68ff70472000400c8fef0a9a210c01980ef002206a200cc0031dba013c05f807d0f8e0cf40098ff10a8200042578807074e1a2478f80191fce0044010854f0e9211cc033402181ce3fe2008c0131fe208cc8e78010802f002c7f680171b72124c2184017802e3c7c00c8fe7067a002c7f680031dba00840908f5d012a08cc44e8fef0862136c0164021802e3c7c00c8fe7059e3efc06480bf00163fb47fb821f00263fc40018edd000200847f18349069609bc7f58ffb0966020c25d8813012a024c31592fb0485008600b8f1f00323f9c19e800b1fda3fdc0018edd012e00847fd83511fd608dc44e8fef004e04ac016c1911fe9009e0018edd03c607ac6a98e748043004c7f88ff70a82000c76e80b1097608cc3158f5d03ca117a00cc00106860cfc1a28feb1fc63fec04b8082802f03240098ff100163fb423680031dba013c7fb821f0122047c6ca904f002e36e40358e7500423f9c19f80191fc60b5c192805d23b1008602982cf1f7e09bc042401980263fc40008343067e0d147f58fe31ff602a42a78580802f44943e6818080173fdc0018edd00163c7c00b8d95224a1f3400c88a31b7100660058f1f00063b747fb80171b2a468c40880cd003202fc1bb862b00263fc4000806b1cea2e642bd857d0712153c26840199fee002c78f801700063b7408f80131fe2150410f82390122350c84c88a101ea03ec7f38e751b72014c5cc882105fa1f841c481b2802f173c00c400b8016005c6dc802d1ff1005e00c81911fea0b4c005c0cd00163fd400b8f5d012a009c119802100263fc47fb8541043e000c76e800100d2010407d807d0f8e1f3442a884b018a204c19e824301de153c2a68ffb1fde11c48b292b50c2a1c2c287402783be10c200bc00b1fea3fdc0098ff100063b7409085f1106a1ff46dc88052346064478f848f0031002e0668ff7043e08e40018edd0002350c2ea862f019e36e402c81ad0016090c07a81011cea3f9c3e5847917320e2423180170af604c4484400b819a3fdc10f80131fe2000c76e880f2312015440787d500161f2c0008d4300063b747fb821f019a18bc0678db91732118c02c85d508f208e40d68131002f024c0098ff905ae02c419587e1238615341ec8ec31532039c662400b8472000c2ea8edd1fee033431781ad1cea34fc013820b012a08cc00580031dba34fc0668fbf002e03940588fe6804f009c55240cf808223c48e58d8c819b000c76e81e303d61f2c73a40c3800608e40d640ab8a4e0342005c00b1ff1026e000857c810b470c7f1400580063b740f58004808f10b424e40138962004c73a809b1f16000c76e81eb000a02ac023404980d23c7c010c1911b71004e04d8f8b00263fb40018edd000202147f98103019a03ac29a8ff70186087c318824303c607943e080b31eba36e4010889b0092076a066c09b1f1602147f9810300263fb40008ff70a76087c31880c30486078c3e080b31b72009444d851900931f1c2f78048818707ec0098fed1022472444d8db9236a3fdc028845c814f1f0425a88988137011c04d854b08a1026e0098fed008e02640008ff3013636e403480ff11361f1c94a80a701863fbc2a8847d1ff2063478f80cd01de24bc10b82311fee3d7490b8feb0a7623441a88349084e3fec37281c50bde1482066c099008e3fcc04d80c31fde15440c68f1f00263fb46dc889b239203a47f98db901fe01a400081e11fd6089c16e8105118a25a47f140c3808e041c02380a700263fb404d8db911361f1c8cb80c1891e3fda053c0031dba047c083409b8346011a025c48f0b9e1ffc42f87f88027011c0018edd009639d42588fef010a3fcc00280f903d63e2c0d18db90236236c3e3818d00263c7a042c0470962152c0f6404b80be0004059921508ee1294369869c808f000c0428e75008e014c053809b00963fb204dc0c103c6029c23e855101363d747fb822500063b740908ff51c0e1fac94a82e28183021473a804700a6000405940a7810a39d40238053000202cc7fb8ff51fde170c1b1804700063b7404d8f5d0242078c0958fed03063fcc31685890bde3fe415980e70d662c5c68640479fee026c7ae80851cea3fd428080011a8636e402380c301fa03ec7f98fe71f16152c2588f691fde027c0f18205040604f47e085808137026c7fb40a5854a255204dc0a51fe6021473a8ff50a02000c76e862d0186033406781f91f16087c0538103048620444068815234621cc8c88f1f046604c41008a5d0136026400080ef0182146a067c0851cea14040528ff30f82030a066c0851cea14040528ff30186032e0f187c0818736e407f8046814b021473a85010002350c2a58ff7014a17ec06181e30f8202cc51a8db9008e009407e80fb0a363f9c7c586f7089e) (ReplayFast.packedGroup 6 0x15dc1c989dd03dd000601680010c121be401985fe805b1be4700802c806716547ad402d8002182401f802d1e6e191a000c00107ba00e2000c02d008e17ac37c80330eda1a0433f9145009a000401f86f90ef601b43aa8a0d03520e4c4eb81ee80671be401d867f008e17ac02484a5006645147da868100960de402386f9007619fc02587ad0bd601242528f5b0df21dec3bc927f07da06ec9b2404b8ef6011c37c85eb1eb600ec000803f0cfe451400e8681009212940258a0d03521eb4099877880971be43bd8f2b24dd00ee0238001005a1be43bd865d009600ec3088f2b159621ec3aa92930f521c943ef86c10053067c014403b800200fc016804f007639ac0d483dd0099013e023819f030e1dec3ba85eb009612fc32e82b7005a09b4000800f1bc641f4844907320d23cbc2a085cf112100ee02385eb009600b4000804d0eea1be432e86630cc23d6c027803b1d16353a027c13b032600aa025cf6500ca008a024cd750d01011e01f86450f4600b488e804c800300fc37c877b00021a043a287750eda016477284be800300fc16782c505a20a8444c80470f4619147e6803f0df22b740168b7f0e6e0004024800f12463baa024c00f204240f474e889f235a0d1c33a4047859e0aa401c40458af2272201fc26500730134016c1dd2196197c37c8d5d14ae19fc18380e109aa0c8c8a7871b0e921ed494c40278de60ecc8a7402581ce22aa010c393148e11941ff816f08720d943d38113118500663d48211002f1dbc15640118546004200ac2a10411004e56c88328023197437a831323621a02006c039004a0aba005c01d170a2fcc0068b210022004c2f98cf7001633d47bb820880170964005401380221b3c5f9801d170a003461e801518d24b1420e91d70026111c2228cf50202438c36282872389005661e801d170a2fcc12c8cf500274b1423d91d6801b2fcc008800d18d2096467a8a57003a0a0c9188b848023003c9628bf2801b00745c28441009a2fcc7d380d519e9002e0058cfb0d7a0f34141828b164215b437d840b071233e41d190f0801731a45f986bb079a0a34143828b0506396432789f913f60e743c4832d258211bc09187bb105a002c61e841d254a111422383d306e20794751400b86d62c841ef82ed1d5633e40a983cb0eea0d9c6308920800b093c001c7a906ca1eb2000c001001a3fb400284931b7100060018edd000a36e4020808100263fc4000800d1fda11b40018edd000a36e402087c9102e011a000c0151fe6002c0089129004a00347f680131fe200046a18527004e39d200ac0131fe200347f6846d000a36e407f84f10a4610b498f4011801a3fb40028db90016004c7f8854d1fe63fdc278889b008a10c43e3861507690036006800a800b00147c580111fe600547fa81891e3e122c01f4015800a0862008c0051f16068c0059045000a3e2c106801100063b747fa8fed0b4a004c7f8846d009e3fe427987c11cea149c24d884d232e46447fb4011801600147c5800104b63522005c0051f16002c0c48fef1b7212540018edd008200440098ff11a763fba008cfef00220e6c7fa4011800a3e2c0c6800b9fde00147c58f1f001600442e381a31fe900460058f1f00263fc47f7801122ca00147c581a300c500460018edd023e216c89280c080173c7c7f780131fe2000c76e8db90082004424b800b22c900468818f1e8017216c42f91250fa218ec66d400580063b740008ff7043e002c7f98005020618c473a80111fda36440f182431022468c00b8fef002a016a00bc00b000a39d40088fed0002017c05a8475094e3a4c518401580163fcc7f7801502361384016401580263fc423891c9236a002c7f9810300063b74262801519ae36e2008c00b000a39d47fb8ff30c62004c7f88541043e148c0228db90216040c2b788711026032c121400b803200440058fed1fee087c0098ff100063b7400b80211cea03d429388f300d21f5c3e98615234603146ca804880430064008800b1fee087c0098ff100063b740298fef00960c0c01091a300a1008600880031dba002c7f6804f1fee087c0098ff100960c0c8da91c900b9005e00b801100263fc40058fed08da000c76e804f1fee150410f80551cea014c7f7804b060600848da91c910c6142c248805d80fa459400a8db880a700046a1805280ab11b429388f31fb2142a029c843004a009e2a680271a9202cc410824c804f04e494940218022004c7f88ff70a82087c048806f0096483200bc0031dba002c7f6804f1fee004c7f880211eba04840f285f1002e053a010c01900163fb47fb821f00263fc40018edd1a86008431580691cea015407d81011b723f9c02987e1117a0ca401340558042006402a8f1f03220172034c5270899017600c863d0c5600440018edd00163fb402780131fe23fdc2a0821f012236e403483170fc6078c8e48e6b00fa17fc7a2859b10850156010862b0022000c76e800b1fda013c0098ff11fee150410f80910002047c75180ab2132078c73a85cf1fde3e344214021804215ea028cf450322014405e404b8032002c7f680131fe23fdc2a080031dba03ec6dc81911e3e3fe408f84dd0095009e0ff91d88043008400880031dba002c7f6804f00263fc47fb8541043e02446dc80fb243d008600c80131fe2026c2a780211cea06440f34021a6d2)))) (q (q (ReplayFast.packedGroup 6 0x179c69890ed17c1016e364862680b3016c005866d00b2019a02dc66d00ce016c2f186b680b733fc123842c80b31b240c740438f26010c02ad2310b61014e37588690ddd01465a98149150d013e3c984331d3d01160078044808f16ec00e800f009e011c1ea404f80c2003c20740478896008a022c4330b91010e14786c5075101069a59346807b106403a403b917e008a01bc489210900be3658340805b0dd418c4027a4620a0c01340298506008a013c3330f25006614c80188037009c52b40198cbe010c6d189e880231c9c3c68c490021005e5b0825d1509001e3bd931c800b3ddc0114003800601c400b804c800700148478003255600148478017135e00b2001c02f000a423c7b680451eda00bc002908f016218242e8832100323d8c00d85ef0076000c3b787a70bfe493c5aa90330052019c0048037034e18ac7f484a301e20f5c2c8822b000e3bfc8258fb31d5e380c0f58a44800f151431288832392001c6c181551b3100a67f480d90e6a1b747d44003807600a410a8005211e00647b1801b000600f43bd86f51eb61de201ec0050ba21754201403b800a423c00d803a805300bc002908f00363db42fa802900771db43718002805300bc7b68019000a073484786090ba20c847b1801b0bde00a43d6817f0ede17fc2fa8b55106e1e840f180b10c5600dc0d38fe901e203847d4806700120f5c2c8822b007a188c76288df169e010403d803a807b220c44391c9102a001c1218db0806f06a40898fe8805300bc7b68019000a4c4c84785d10036005c3d3836501de27b4089810d0f3a00a4019c58f035100be00b8609000a423c00d801900664c4c477803d0f5e005c3d4876f249e0064002803326260734817876d005e22943d086eb009900be3d780170f521dbc9278235087e18242ff8765211e006c0ff8b551c86013c053802e806700143d780170f521dbc927902f046a18242ff876d211e00cc21f81d9006e011c027c6090ede17fc847801b1c864cb446640478f421bac79b403f85923b0201ec0011fd100ce00c8f63000a1ebc00b87a90ede493c8178235206618242ff8fb90ee2423c31585ef1e7610ec1f8816313d6390c5aa80f1022600cc37a804c8067019c00484a30b2222ec01988832392468c00388df1b6236646ca8d828067189431184b70a92431200dc6090a96153c4654019803a00640028609025e17442f58a0d013d000e00187350f51006600285d1211e067400b860900321dbc79485ff249e22b42a581fd1c86006c28d803311de00bc000857e8067001484786090ede17fc2a588ad1eda1e9c2fa8917078100be00e80170f5e23bc21f835706c204e400682d88037423c2a580170c12180436e88ef1fd100663d68017003208d40e7830a8033001484787a90a9e000c3d6801700320cec37084150c121ea4002908f0a9e3fa400cc017135e116a002cf6d0c12006400d81f7249e180c3b781b50009006e3048019025e005c00d852f0ede05d200dc019003a182409781951eda3a6c017876f0bfe493c01986431e9e065c4e7843b0f5e006c152818b0a86283416a403383320062017c01903320da200cc019005e00cc01780191eda1c8c1c740338462007400b89af0c121ea43b785ff249e028421f80ed0142096c0ad402f803a005c00c89af1eda18243d687af0ede1c8c39285ff249e093c050815a8033006413180170f5e1eb43b7924f045a3db4152804c8033098c00c8f6d0c1200bc01e81170aaa190c0d281a3038500be1188019005e03b421d87a90ede493c30485ff1f7200647b1825b235600cc0d183cf0c8500ce01b80330c823d9c160403380ce3d9c0ae402f8c121ea43b785ff1f72005c7b6816d01de27ac794882902d6061200dc1150c121eb43d7876f06b217fc2a9802e8033005c30480010032045401f855d081646bc3d78359022a000400b860904b6094c0198553003500fe1cb819a8067180c2ff89ad0ede1eb43d883f10ab9006600b86090032180c2ff876f0f5a40bc0de804c8033005c30480190f521ebc3b7924f205e453c019803f139e0694360403f84b603b421d815a8067096c11881a30c86273c21d8032803300042a980190037006c39a402f9eda24bc01e8e5d249d006e131825305d1006600b872f0099005e13280190036423c00b8e410f5e068421b81190226011a00bc017211e00640d78609007e035c01780710066116a025c6bf0d8609ca017c03f01b2423c089802f008f0f74360403f805e006400d81a103dd00be84780190c121d2408c8fe8802f423c01f802f0f5a1ebc1ac8119002d00fe209908f0ba2006400d8f6d0872068421b89ed0232013a01dc5d91f65006600d81af0c1203b406d80eb0076423c2a5854f003226b201dc37301d603b40d7860904be26b42a585530c861ebc22a845703461b0200dc1af0c1200ec01f80470bfe006c2a589a0803718240d7803b007e011c2ff8f6d0822006c03a87650f5a1ea425689db0dca0e2c847810d24a900fe01d84111eda161448e81c9007e10dc02589ed06f6013e0cf88e68097182415f8206803718240d7803b008e17fc208851b006e07648d580d7003626a40a340478ede167414a87ac807718249278603077a1da42cd85530076146a01fc02f057a0dea01dc41100e900e62248308805b3db4016804c80670a6c261402d8af2) (q (ReplayFast.packedGroup 6 0x1e0401d85db00c3008c141802700bf37245414045808a00cc01f8001000600743c68781000e013401182830f2608f40b382e1058e1afc13e801280bb114c02586cb1a09011601f876d264d010e308803c807f1e043ca8007009a00cc3b2801d028a084c308803d15a6019c16f842280672de476f40218fce0132007c76d0ee23c9c3d38920800f003c2408021001e1dec003801d004600fc01986f50cbe05a424183a5223e037c3e74033801e00fc01182830066126201fce8d004300fc00780470dea1db40038021004500fe0078065008d00860b481f31c021f3a007c00f1c2a00841ed90ec80430964600400f84b2003c60887870f260fbc18d401182e61e52007c00f04b216148068ee0801f0044021800f0822007437d823b066e0e3485f805d0a9e0774010803f23c227742bc809f0f7a3dd201fc00f0df6017400e8411066e094401f4021886a164c987806113bd003e00780450042101c21a934f013e0e4c69680a3078d008603f8045001e008405183c7235e1eba010c04500fe00441ee8020808b0044021c00904b200ae0e8879280430084015400f8022003c1aa825900220ff41fb400f84b200440e88793001e0774004401180221c9c023401184b21e3400387ab086a12140084007800e011c021841306b5010e021814113ba278c3d7876f115a0a92021c515077e3e0a003c04700e20074003809f02ae0a0c12c81d10085004600783ba800f0044199823d0cf6003c02280070902019402f40118006001c023848100220562032c43500ca0d3202fcfa902d1011637a8046806700743ab87810f0a1e1c74f8045176e017c57540078046001c305877b080e10d4963867d0fe223b47e74007808e008c03687e70502008c9488297084a1dec30580230cfa4b1c2d9867b093e001c94883dd052e1ca40e984cf002205a442e80330a2a25bc16e81a308c901b62ca877b06da19f4492406998ea0e42032c2610f5d016e02d80651a25016e02d8213003a2e4c03584190c22300c1ce806900d601cc3ca804d076e1e6403a406b80ca344c00e8b9316620a2c9188c0280d3019412c8d1280cb00745c980051805006e38c92530036432c571822302be088c8658307205e18fa00dcd5d0e3200748658ae30cbe01a40358a570e52006c0ee82cd00ca04a41ca89ef059e06c4118830680d7432c57187192196197c6ae8a5718ce019400d81dd0e52152c05b89ef046e0c1a034c0010bd90196990910718cd002e2f3800a807f08ec4ea90be8067197c14b877b208210e48a782a504c21e9c0438032802b00541e84029805200fa030d339261d017e1cf81f080bb1c941be874e807f09cc0338001195a38542184035a5e21f9a014c02900ce00145e9402f852e1bd432f87e703d205a2014c02f003a003c36286bf00522e6c5ce878d08b100be00e87930f0a2e32014c01d001e1afc3938b9c80330a5c1984015808e00fc00c80150f0e1e4c35f86cb07d200a42f988e2805300a44ca8018802b006401f8047005200bc4a68015132a2352017c0471b2e017a00cc01912a600d44a68d97005d00d600c89530002252470a894280331e1c3c9805d07d21b0c03080670f0e1e4c01f8047066608f400c80470052110401a406180ba0fa46cb801d149e0014009405d807e011c722801d0be6004c47e8fa7000a293a01fc029007e24b43c38793008e0174222841b00c225d438c832f00360fa46cb896a80c300fc49687870f26011c35f805f80e20fa202ec04700520d9c0ee897506de1b1446c8aed12d500fe047802921c600746b28900805f39141f440298052017412c894d0f0e00bc1f78792805f00fc02e802904b2293a014c029003a00fc01789292462254a017c02f00ba1944929848100460184007823d06fe441c8878b9907d2490c02f406180ba1944240802324a60244045808f25fa3a3c3428eb6807f00fc3c986cb00ce00fc3c986bf07d23a4c032403f8f0a1e1c4a1402f80ba096401f8061080e00bc52789530ef61e1c03585611482385450f402f805e306c1f4402f80ba09640348a15005e019a034c05d00c20074001806880d71bd424c406980d202ec203931a80d3008c14b8089054e241432e8e9301762de42f6809101163ea41dc80b91d69018600e808d011e0184480890307420faa030c05d04b2359c01f848100c21e1c0328d6512e9019602e8793001e1afc00883e880c302340478f01125900fe02e80610df21dec1b6808b011e12043288add007e01945bf8a351d1d01960ab805c807f494c32884810df21dec0078333047a197c1bf924307c62e641f4803f00bd018602e825900ce25343c38793001e1b0c379824b07d10176030893100ba00144c8405d92621e1c02e8f3f13350176046809100ca22cc034862b0002264400e890712623e9c46e8617130236fc02e406980d2011c3e2806a80d301a4035c05b132101a6030898d00ca22cc046808f1e02255c2068267132e2602032c1e300ca263400082131321019603285dd130d0196876893080c73d0417d83ad080210f40524061803a241a01fc3e9011a022c047803f00c2393c7398e770a3a1a3c73e403f87d2017c046808b011e397c747851d007d018604586910d2a3ac4372888e80bf024404590551cf101764c480031319016e336805d00ce091c336805b00cd0176336806700b6) (ReplayFast.packedGroup 5 0x42019c00f008e009c00e802d005e007c005840d04ee00443bd865f054e00c41f286f50f361ca41d5843d025a1de409a848304e221e439682a500e600cc44c81091dc206aa019c257041500c61e183ab122500be01180108017002c0238095004e072c0e7800f00221ca43f3877b24820fec0b3402980020054014827302b21afc11e805d006e32e2008c00100b20042005c027039e000400a80230016019c02c86cb1a3a349468081b7210900b602382fb081a1bdc017833911ae0e1c14f802d083e0264031402d85f6103437b802f06720a7c46b8387012a00b2017c40d012602b40578063005b072c0e380a4804f000402c8027002340340084027801e12040118297004e037c023831302f9009e14180138002007462f91d717d5002e0008059075d00268748012800717940054001801e011c3d4872d001e000400a800300121844023803d00e221ec03383851ab2128c6ab802d09be0f3c69a40098c22011c038887b0011000e0138033000600543a04003806200540238071080a011c001802f066500c600a801d002600c40028bfa806700cc01d8031008e35740008611001e16aa01dc0331de21e4c02386bf00e201aa019c047000e1e143c38bc100e62bac7e98958804f011c00a8001003a009c018803300763cfc3c287871d3e07d4575403b803a004c6fd8c071f4e2cd2019c001008e009c80681450f2900c60238015003a00c43c2803317ea2e1c3c9801500824cbc25c89588067005400e879303ae1b140098fa7165100c658f8cf1170607d467540278ef61bd47954015801e12f40234001813e0a0c00e8015004e011c018804f003a0004009865f0dea027c141823d0d7e01c42448ae116fa005c53c40318426011c04f8283003a001c56f8b6314ee2dec18e836706de07740094027813e0a0c01380310066176c02f878700c100c604f82832462084c6008df9150d009e109809f0506009c9188bf4804f001c023809f050600540018001006610cc11e878f00e2059c1708027058e1afc5fd401f8062007c6ae82ae806722fc04f4015801e011c25e8481003a011c03880150056010415d8df50b6100ae109802a802b1204109801d008e01c45a98bf500a20ea4732400f8066003c00e80450f1a1e0401f800100263c4c6fd805a801f011401980030f1a1e0401d8edf0bca176c014805b0b16003c00a86bd26560fd458a40158bb63004196839d258a4b0432a86570d1a052c0a18014801f011476f85db0076011c0198765001e010c1098abf1802310c0a49250807700ec01980650b7e1d9402386f51e56008c3b681690c220a0c00185d5085208f42194065808a))) (q (ReplayFast.packedGroup 4 0x26001800f0026128400a8d5d0c26058477989ab0baa0034141801d000a005c3658008802f357430981611de607544d5401580060374009c0030902083c026400f8046000a006c00f00070004001800d02c2084a006c0050006084c36480c68007001400a8013000e000c00640159a623002009c3fd21d9000e38880028023014c01c82ff2361003e00d8046801b013404f800d0dee003c38c80e30f5207743b68dd8801f003c3c3804b0f25003604f8283003a003c344800d00aa4b12006c09f003a00340078689009a1bcc38c82cd08421d3495b8024801f01340388213003a2ea47bb809e80171df40004005808e019c00d801d04e6002c3c38793009601c4002806880174ac43c980710371000602380030022002c000800f003a12f4009821302c9004e009802b05763814020401384260c145c3401180460a0c00a80110025005600580151c1a1e5200ac95f0fcd00460088003052e027a008c65f001e1bd46ae877b0022453c0de872d009238041d5891300690046005807300060bec00086f50cbe008c141867f09121e5449d8301002e0b9a005c00f0022011c39386d909622612001c00b00020054013802d081a011c007801d005e0a0c00f827700221dec32f82a7006200cc01b8475260600a4001803b9aee002201bc0470fce) (q (ReplayFast.packedGroup 3 0x2c00790310d520a8400e865f0fce278400491d9010e4d8c02b85a30026001400685d50bce177c7ce8011027e09a40d6813110762af200ac00f052e000a008c6f50cbe0042006c00d001e0a0c00e803b0009002e003800d002615ec001800f0016001400a85d51dbe175424f883d05120b0c984817c802b000c026800d002615ec007800b093e19ec33e800511260f8c00a807725d5005689486a70aa21b62009c003001e004c281804d1aba0062005c00b000a005430785eb0b6e1dbc3bb809c802b00540108002802b00342bd800507ba0aaa009c00f054e000a004c00f0006184c0098d5d02c23bcc004875d1249) (ReplayFast.packedGroup 0 0x8007002a000c2838d5d0dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39754 : (runProg 6 (evenMask 217) (s39754,get4 s39754 0) p39754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h91 h100 h102 h107 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,Z7612,(R u1 Z3 1)⟩,⟨Z689,Z4567,Z689,Z689⟩,⟨(R Z1497 u125 125),(R (R Z5475 u91 91) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6866 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3752,(R Z7759 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨Z859,(R Z4956 u91 91),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5644,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),(R Z6972 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4255 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1067,Z5241,Z1067,Z1067⟩,⟨Z1871,Z5776,Z1871,Z1871⟩,⟨Z2825,Z7158,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z573 76),Z4431,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1215 84),(R Z5370 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2080 u102 102),(R Z6745 u111 111),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3018,(R Z7386 u116 116),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3501,(R (R Z7650 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),(R Z4612 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,(R Z5500 u91 91),Z1556,Z1556⟩,⟨Z2423,Z6885,Z2423,Z2423⟩⟩,⟨⟨Z265,(R Z3931 u102 102),Z7799,Z265⟩,⟨(R u84 Z903 84),(R Z4992 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,(R (R Z5672 u100 100) u107 107),Z1758,Z1758⟩,⟨Z2651,Z7003,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z4295,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨Z1923,Z5838,Z1923,Z1923⟩,⟨Z2857,Z7221,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4472 u100 100) u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u57 Z1248 57),Z5394,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,Z6773,Z2140,Z2140⟩,⟨(R u126 Z3208 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,Z7699,(R u1 Z37 1)⟩,⟨(R Z779 u12 12),Z4663,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨Z2498,Z6901,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z306 7),(R Z4086 u107 107),(R Z7828 u116 116),(R u7 Z306 7)⟩,⟨(R u84 Z997 84),(R Z5026 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,(R Z5694 u100 100),Z1779,Z1779⟩,⟨Z2672,(R Z7036 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z447,(R (R Z4334 u91 91) u107 107),Z447,Z447⟩,⟨(R u7 Z1135 7),Z5298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6342 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7280 u111 111),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z621,(R Z4494 u100 100),Z621,Z621⟩,⟨Z1336,(R (R Z5434 u91 91) u107 107),Z1336,Z1336⟩,⟨Z2193,Z6813,Z2193,Z2193⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R (R Z7739 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R u76 Z801 76),(R Z4925 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1655 u128 128),(R Z5602 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2541 121),Z6934,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4206 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨Z1823,(R Z5738 u102 102),Z1823,Z1823⟩,⟨Z2755,Z7112,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z479 76),(R Z4380 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1172 71),Z5342,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2036,Z6714,Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,(R Z4530 u102 102),Z651,Z651⟩,⟨Z1461,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1461,Z1461⟩,⟨Z2253,(R (R Z6845 u28 28) u111 111),Z2253,Z2253⟩,⟨Z3384,(R Z7559 u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3447,Z7618,(R u1 Z7 1)⟩,⟨Z696,Z4576,Z696,Z696⟩,⟨(R u126 Z1533 126),(R Z5481 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),(R Z6871 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z194,Z3757,(R (R (R Z7766 u28 28) u111 111) u116 116),Z194⟩,⟨Z881,(R Z4961 u91 91),Z881,Z881⟩,⟨Z1712,(R (R Z5656 u100 100) u102 102),Z1712,Z1712⟩,⟨Z2613,Z6977,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z4264,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1074,(R (R Z5249 u100 100) u107 107),Z1074,Z1074⟩,⟨Z1879,(R Z5791 u107 107),Z1879,Z1879⟩,⟨Z2832,Z7162,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z577 76),Z4439,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1221 84),Z5377,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7405,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,Z7667,(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z4632,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,(R (R Z5523 u100 100) u107 107),Z1565,Z1565⟩,⟨(R Z2427 u63 63),Z6889,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z270,Z3955,(R Z7810 u116 116),Z270⟩,⟨Z907,(R Z4997 u100 100),Z907,Z907⟩,⟨(R Z1762 u100 100),(R (R Z5676 u100 100) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,(R Z7014 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),Z4303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1116,Z5274,Z1116,Z1116⟩,⟨Z1937,Z5844,Z1937,Z1937⟩,⟨Z2863,Z7242,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z593 76),(R Z4476 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6785,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7462,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,Z7714,(R u1 Z41 1)⟩,⟨(R Z783 u12 12),Z4676,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5572,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6911,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4100,(R Z7835 u116 116),(R u7 Z312 7)⟩,⟨(R u84 Z1002 84),Z5042,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1790,(R Z5702 u100 100),Z1790,Z1790⟩,⟨(R u60 Z2680 60),(R Z7058 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z459,(R Z4343 u91 91),Z459,Z459⟩,⟨(R u7 Z1143 7),(R (R Z5316 u91 91) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z6470,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,(R Z7288 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z629,(R Z4499 u100 100),Z629,Z629⟩,⟨Z1340,(R Z5439 u91 91),Z1340,Z1340⟩,⟨Z2200,Z6823,Z2200,Z2200⟩,⟨Z3352,(R Z7509 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z808,Z4932,Z808,Z808⟩,⟨Z1659,Z5610,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6942,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4215,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,(R Z5212 u91 91),Z1032,Z1032⟩,⟨Z1827,(R Z5754 u107 107),Z1827,Z1827⟩,⟨(R Z2766 u125 125),(R Z7133 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z483,Z4396,Z483,Z483⟩,⟨Z1184,(R (R Z5354 u100 100) u107 107),Z1184,Z1184⟩,⟨Z2044,Z6723,Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z7347,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z657,(R Z4536 u102 102),Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5459 u91 91) u102 102),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2264 u12 12),Z6850,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3390,Z7582,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,Z7622,(R u1 Z13 1)⟩,⟨Z702,(R Z4594 u107 107),Z702,Z702⟩,⟨(R u126 Z1541 126),(R Z5488 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z6875 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3822,(R Z7774 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z887 u20 20),Z4973,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,(R (R Z5660 u100 100) u102 102),Z1723,Z1723⟩,⟨Z2620,Z6986,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z366 71),(R Z4271 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R Z5253 u100 100),Z1079,Z1079⟩,⟨Z1908,(R Z5799 u107 107),Z1908,Z1908⟩,⟨(R Z2849 u63 63),(R (R Z7170 u111 111) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4447,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 Z1225 84),(R Z5384 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2100 57),Z6758,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188),(R Z7424 u28 28),(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188),(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7675 u111 111),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),Z4651,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1581,(R Z5527 u100 100),Z1581,Z1581⟩,⟨Z2463,Z6893,Z2463,Z2463⟩⟩,⟨⟨Z294,Z4068,(R Z7817 u116 116),Z294⟩,⟨Z917,(R Z5008 u102 102),Z917,Z917⟩,⟨Z1766,(R Z5682 u100 100),Z1766,Z1766⟩,⟨(R Z2661 u116 116),Z7021,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4319 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1123,(R Z5280 u107 107),Z1123,Z1123⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5998,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2868 127),Z7259,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4484 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2171,(R Z6791 u116 116),Z2171,Z2171⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7470,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7720 u111 111),(R u1 Z45 1)⟩,⟨(R u76 Z790 76),Z4684,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1635,(R Z5588 u100 100),Z1635,Z1635⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4112,Z7845,(R u7 Z317 7)⟩,⟨(R u84 Z1010 84),Z5048,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1814 u100 100),(R Z5712 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z7070,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z467 76),(R Z4356 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1149 7),(R Z5320 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6578,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2928 u128 128),Z7300,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z637,(R Z4503 u100 100),Z637,Z637⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5445 u91 91) u100 100) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2208,Z6833,Z2208,Z2208⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R (R Z7751 u28 28) u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R Z4940 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5619 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6955,Z2576,Z2576⟩⟩,⟨⟨Z334,Z4225,Z334,Z334⟩,⟨Z1047,(R Z5217 u91 91),Z1047,Z1047⟩,⟨Z1831,(R Z5758 u107 107),Z1831,Z1831⟩,⟨(R Z2771 u125 125),Z7146,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z491,Z4404,Z491,Z491⟩,⟨Z1202,(R Z5358 u100 100),Z1202,Z1202⟩,⟨Z2053,Z6727,Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z7364,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4544 u102 102),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1476,(R Z5465 u91 91),Z1476,Z1476⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,⟨Z3418,(R Z7591 u28 28),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7636,(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R Z4602 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R Z5494 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2405,Z6880,Z2405,Z2405⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,Z7782,(R u71 (R u65 Z233 65) 71)⟩,⟨Z897,Z4983,Z897,Z897⟩,⟨Z1730,(R Z5666 u100 100),Z1730,Z1730⟩,⟨Z2630,(R Z6995 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z370 71),Z4284,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5262 u102 102),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1919 u102 102),(R Z5808 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2853 127),Z7196,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4456,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1232,Z5390,Z1232,Z1232⟩,⟨(R u121 Z2119 121),(R Z6762 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z7438,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,(R (R Z7685 u111 111) u116 116),(R u65 Z33 65)⟩,⟨Z758,Z4656,Z758,Z758⟩,⟨(R u127 Z1589 127),(R Z5535 u102 102),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6897,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4078 u102 102),Z7822,(R Z298 u102 102)⟩,⟨Z943,Z5016,Z943,Z943⟩,⟨Z1771,(R Z5688 u100 100),Z1771,Z1771⟩,⟨Z2665,Z7026,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4323 u91 91) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1127,Z5292,Z1127,Z1127⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,Z7274,Z2884,Z2884⟩⟩,⟨⟨Z609,(R Z4488 u100 100),Z609,Z609⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5428 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2185,(R Z6808 u28 28),Z2185,Z2185⟩,⟨Z3320,(R Z7476 u111 111),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7725 u116 116),(R u65 Z65 65)⟩,⟨(R u76 Z796 76),Z4699,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1643,(R Z5593 u100 100),Z1643,Z1643⟩,⟨(R u57 Z2524 57),Z6925,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4199,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5199 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R (R Z5722 u102 102) u107 107),Z1819,Z1819⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7081,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z473,Z4372,Z473,Z473⟩,⟨(R u71 Z1165 71),(R Z5324 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z6646 u116 116),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z7310 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z646,(R (R Z4518 u102 102) u107 107),Z646,Z646⟩,⟨(R u76 Z1432 76),(R (R Z5449 u91 91) u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2244,(R Z6841 u28 28),Z2244,Z2244⟩,⟨Z3376,Z7552,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3727,(R Z7755 u28 28),Z141⟩,⟨(R u65 Z847 65),Z4947,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5634,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6965,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z338 7),Z4239,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1056,Z5228,Z1056,Z1056⟩,⟨Z1835,Z5770,Z1835,Z1835⟩,⟨(R u126 Z2809 126),Z7153,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4422 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1209 84),(R Z5366 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2076,Z6741,Z2076,Z2076⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7381 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z680,Z4561,Z680,Z680⟩,⟨Z1487,(R Z5469 u91 91),Z1487,Z1487⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6862,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3425,(R (R Z7595 u28 28) u116 116),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7613,(R u1 Z4 1)⟩,⟨Z692,Z4568,Z692,Z692⟩,⟨(R Z1498 u125 125),(R (R Z5476 u91 91) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6867 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3753,(R (R Z7761 u28 28) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z864,(R (R Z4957 u91 91) u107 107),Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z5653 u100 100) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),Z6974,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4259,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1070,Z5243,Z1070,Z1070⟩,⟨Z1874,Z5779,Z1874,Z1874⟩,⟨Z2826,Z7159,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z574 76),Z4432,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1217,(R Z5373 u107 107),Z1217,Z1217⟩,⟨(R Z2081 u100 100),(R Z6746 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u60 (R u57 Z3020 57) 60),Z7387,(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,Z7654,(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4624,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R Z5503 u91 91),Z1558,Z1558⟩,⟨(R Z2424 u63 63),Z6886,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z267,Z3935,(R Z7801 u116 116),Z267⟩,⟨(R u84 Z904 84),(R (R Z4993 u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5673 u100 100) u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2652,Z7009,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z396 1),Z4296,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1107,Z5271,Z1107,Z1107⟩,⟨Z1925,Z5839,Z1925,Z1925⟩,⟨(R u127 Z2859 127),Z7227,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4473 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u57 Z1250 57),Z5397,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,Z6774,Z2145,Z2145⟩,⟨(R u126 Z3209 126),Z7454,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,Z7706,(R u1 Z38 1)⟩,⟨(R Z780 u12 12),Z4664,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,(R Z5553 u107 107),Z1614,Z1614⟩,⟨(R (R Z2501 u111 111) u128 128),Z6905,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4088 u107 107),(R (R Z7830 u111 111) u116 116),(R u7 Z308 7)⟩,⟨(R u84 Z998 84),Z5036,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1782,(R Z5695 u100 100),Z1782,Z1782⟩,⟨(R u60 Z2674 60),Z7047,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z450,(R (R Z4335 u91 91) u107 107),Z450,Z450⟩,⟨(R u7 Z1137 7),Z5300,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7281 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z623,(R Z4495 u100 100),Z623,Z623⟩,⟨Z1337,(R Z5435 u91 91),Z1337,Z1337⟩,⟨Z2194,Z6814,Z2194,Z2194⟩,⟨Z3326,Z7506,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7741 u28 28),(R u65 Z70 65)⟩,⟨(R u76 Z802 76),(R Z4926 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1656 u128 128),(R Z5604 u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2542 121),(R Z6936 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4207 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1024,Z5204,Z1024,Z1024⟩,⟨Z1824,(R Z5740 u102 102),Z1824,Z1824⟩,⟨Z2757,Z7122,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z480 76),Z4384,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1174 71),Z5346,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,Z6715,Z2038,Z2038⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7333 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z652,(R Z4531 u102 102),Z652,Z652⟩,⟨Z1464,(R (R Z5456 u91 91) u102 102),Z1464,Z1464⟩,⟨(R u60 Z2254 60),(R (R Z6846 u28 28) u116 116),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3385,(R Z7568 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3449,Z7619,(R u1 Z9 1)⟩,⟨Z699,Z4580,Z699,Z699⟩,⟨(R u126 Z1535 126),(R Z5483 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),(R Z6872 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R Z4962 u91 91),Z882,Z882⟩,⟨Z1713,(R (R Z5657 u100 100) u102 102),Z1713,Z1713⟩,⟨Z2616,Z6978,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z363 71),(R Z4266 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1075,(R Z5250 u100 100),Z1075,Z1075⟩,⟨Z1893,(R Z5796 u107 107),Z1893,Z1893⟩,⟨Z2838,Z7163,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z578 76),Z4440,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1222,Z5378,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7413 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z7668,(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4636,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5524 u100 100),Z1574,Z1574⟩,⟨Z2454,Z6890,Z2454,Z2454⟩⟩,⟨⟨Z271,Z4056,(R Z7812 u111 111),Z271⟩,⟨Z908,(R Z4999 u100 100),Z908,Z908⟩,⟨(R Z1763 u102 102),(R (R Z5677 u100 100) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2658,Z7016,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z4304,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1118,(R Z5277 u107 107),Z1118,Z1118⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5854,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2864,(R Z7246 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4478 u100 100) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1279 121),Z5404,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6786,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7466 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7716 u116 116),(R u1 Z42 1)⟩,⟨(R Z784 u12 12),Z4679,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5574,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2506 u128 128),(R Z6915 u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4103,(R Z7838 u116 116),(R u7 Z314 7)⟩,⟨(R u84 Z1004 84),Z5043,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1791,(R (R Z5708 u102 102) u107 107),Z1791,Z1791⟩,⟨(R u60 Z2683 60),Z7062,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨Z460,(R Z4344 u91 91),Z460,Z460⟩,⟨(R u7 Z1145 7),(R Z5317 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z6526 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,(R (R Z7290 u111 111) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z631,(R Z4500 u100 100),Z631,Z631⟩,⟨Z1355,(R Z5440 u91 91),Z1355,Z1355⟩,⟨Z2204,(R Z6827 u116 116),Z2204,Z2204⟩,⟨Z3353,Z7516,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R Z7748 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4933,Z811,Z811⟩,⟨(R u1 Z1663 1),Z5611,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6947,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1038,(R (R Z5213 u91 91) u107 107),Z1038,Z1038⟩,⟨Z1828,(R Z5755 u107 107),Z1828,Z1828⟩,⟨(R Z2767 u125 125),(R (R Z7135 u28 28) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z484,Z4399,Z484,Z484⟩,⟨Z1191,(R Z5355 u100 100),Z1191,Z1191⟩,⟨Z2046,Z6724,Z2046,Z2046⟩,⟨(R u121 Z2953 121),(R Z7354 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,(R Z4539 u102 102),Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5460 u91 91) u102 102),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2281 76),(R Z6854 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R Z7625 u116 116),(R u1 Z14 1)⟩,⟨Z703,(R Z4596 u107 107),Z703,Z703⟩,⟨(R u126 Z1542 126),(R Z5489 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),(R Z6876 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,Z7776,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z891 84),Z4976,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,(R (R Z5663 u100 100) u107 107),Z1724,Z1724⟩,⟨Z2621,Z6988,Z2621,Z2621⟩⟩,⟨⟨(R u71 Z367 71),(R Z4272 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R Z5255 u100 100),Z1082,Z1082⟩,⟨Z1909,(R Z5802 u107 107),Z1909,Z1909⟩,⟨(R Z2850 u63 63),(R Z7178 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z582 76),Z4448,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1226 84),(R Z5385 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2105,Z6759,Z2105,Z2105⟩,⟨(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188),Z7427,(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188),(R (R (R u60 (R (R Z3093 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7676 u116 116),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),Z4652,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R Z5528 u100 100),Z1582,Z1582⟩,⟨Z2472,Z6894,Z2472,Z2472⟩⟩,⟨⟨(R Z295 u102 102),Z4071,Z7818,(R Z295 u102 102)⟩,⟨(R Z938 u20 20),(R Z5012 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,(R Z5683 u100 100),Z1767,Z1767⟩,⟨(R Z2662 u116 116),Z7022,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4320 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1124,(R Z5281 u107 107),Z1124,Z1124⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6002,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2869 127),(R Z7270 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4485 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1296,Z5412,Z1296,Z1296⟩,⟨Z2177,Z6799,Z2177,Z2177⟩,⟨Z3317,(R Z7472 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R Z7721 u116 116),(R u65 Z62 65)⟩,⟨(R u76 Z791 76),Z4695,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1637,(R (R Z5589 u100 100) u107 107),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z6922 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4192,(R Z7851 u116 116),(R u71 Z318 71)⟩,⟨(R u84 Z1013 84),(R Z5193 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5714 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2738,(R Z7072 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u76 Z469 76),(R Z4359 u91 91),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1158 71),(R Z5321 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7301,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4504 u100 100),Z638,Z638⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5446 u91 91) u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2209,Z6834,Z2209,Z2209⟩,⟨Z3372,Z7540,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),(R Z4941 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1680 u161 161),(R Z5622 u107 107),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6959,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),Z4227,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,(R Z5218 u91 91),Z1049,Z1049⟩,⟨Z1832,Z5761,Z1832,Z1832⟩,⟨(R u126 Z2800 126),Z7148,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,Z4408,Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z5359 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2054,(R Z6729 u116 116),Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z7375 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4554 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1481,(R Z5466 u91 91),Z1481,Z1481⟩,⟨Z2313,Z6859,Z2313,Z2313⟩,⟨Z3420,(R Z7592 u28 28),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7637,(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R Z4603 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5495 u91 91),Z1553,Z1553⟩,⟨Z2406,(R (R Z6881 u111 111) u116 116),Z2406,Z2406⟩⟩,⟨⟨Z247,Z3866,(R Z7785 u116 116),Z247⟩,⟨Z899,Z4984,Z899,Z899⟩,⟨Z1734,(R Z5667 u100 100),Z1734,Z1734⟩,⟨Z2632,(R Z6997 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z386,Z4288,Z386,Z386⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5263 u102 102),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1920 u102 102),Z5817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2854,(R Z7200 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z586 76),Z4459,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1235,Z5391,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),(R Z7446 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,(R Z7691 u28 28),(R u65 Z34 65)⟩,⟨Z768,Z4659,Z768,Z768⟩,⟨(R u127 Z1594 127),(R Z5536 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6898 u111 111),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4080 u102 102),Z7823,(R u7 Z302 7)⟩,⟨(R u84 Z947 84),Z5018,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,(R Z5689 u100 100),Z1773,Z1773⟩,⟨Z2667,(R Z7028 u111 111),Z2667,Z2667⟩⟩,⟨⟨Z436,(R (R Z4324 u91 91) u100 100),Z436,Z436⟩,⟨Z1128,Z5293,Z1128,Z1128⟩,⟨(R u7 Z1986 7),(R Z6226 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2885,(R Z7275 u111 111),Z2885,Z2885⟩⟩,⟨⟨Z611,(R Z4490 u100 100),Z611,Z611⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5431 u91 91) u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2186,Z6810,Z2186,Z2186⟩,⟨Z3321,(R Z7477 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7728 u116 116),(R u65 Z66 65)⟩,⟨(R u76 Z797 76),Z4700,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1646,(R Z5595 u100 100),Z1646,Z1646⟩,⟨(R u57 Z2525 57),Z6926,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4200,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5200,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1820,(R Z5732 u102 102),Z1820,Z1820⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7089,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z476,(R Z4374 u100 100),Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z5328 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,(R Z6666 u116 116),Z2032,Z2032⟩,⟨(R u57 Z2941 57),Z7314,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,(R (R Z4520 u102 102) u107 107),Z647,Z647⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5450 u91 91) u100 100),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u60 Z2245 60),(R Z6842 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3378,Z7553,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3729,(R (R Z7756 u28 28) u111 111),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z849 65),Z4948,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5635,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z6969 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z339 7),Z4240,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1058,Z5229,Z1058,Z1058⟩,⟨Z1836,Z5771,Z1836,Z1836⟩,⟨(R u126 Z2813 126),Z7154,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z519,(R Z4424 u100 100),Z519,Z519⟩,⟨Z1210,(R Z5367 u102 102),Z1210,Z1210⟩,⟨(R (R Z2077 u100 100) u102 102),Z6742,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7383,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z683,Z4563,Z683,Z683⟩,⟨Z1490,(R Z5470 u91 91),Z1490,Z1490⟩,⟨Z2330,Z6863,Z2330,Z2330⟩,⟨Z3427,(R Z7596 u28 28),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,Z7614,(R u1 Z5 1)⟩,⟨Z693,Z4571,Z693,Z693⟩,⟨(R Z1499 u125 125),(R (R Z5477 u91 91) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z6869,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3754,(R (R Z7763 u28 28) u111 111),(R u84 (R u76 Z181 76) 84)⟩,⟨Z869,(R Z4959 u91 91),Z869,Z869⟩,⟨(R u65 Z1704 65),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6975,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z344 7),Z4260,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1072,(R (R Z5247 u100 100) u102 102),Z1072,Z1072⟩,⟨Z1876,Z5780,Z1876,Z1876⟩,⟨Z2828,(R Z7160 u111 111),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z575 76),(R Z4434 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1219 84),Z5375,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6749,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u60 (R u57 Z3021 57) 60),Z7399,(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,Z7661,(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4628,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R (R Z5521 u100 100) u102 102),Z1559,Z1559⟩,⟨(R Z2425 u63 63),Z6887,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z268,(R Z3939 u107 107),(R Z7806 u116 116),Z268⟩,⟨(R u84 Z905 84),(R Z4995 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5674 u100 100) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2655,Z7010,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z4299,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨Z1928,Z5840,Z1928,Z1928⟩,⟨(R u127 Z2860 127),(R Z7228 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4474 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u121 Z1268 121),Z5399,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6775,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7455,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,Z7712,(R u1 Z39 1)⟩,⟨(R Z781 u12 12),Z4674,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5560,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6909,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4092,(R Z7832 u116 116),(R u7 Z309 7)⟩,⟨(R u84 Z999 84),Z5037,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1787,(R Z5698 u100 100),Z1787,Z1787⟩,⟨(R u60 Z2677 60),(R Z7051 u116 116),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z457,(R (R Z4336 u91 91) u107 107),Z457,Z457⟩,⟨(R u7 Z1139 7),Z5304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7282,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z625,(R Z4496 u100 100),Z625,Z625⟩,⟨Z1338,(R Z5436 u91 91),Z1338,Z1338⟩,⟨Z2196,(R Z6816 u116 116),Z2196,Z2196⟩,⟨Z3327,Z7507,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R Z7743 u28 28),(R u65 Z71 65)⟩,⟨(R u76 Z803 76),Z4927,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1657 u128 128),(R Z5608 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2544 121),Z6939,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4208 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1025,(R (R Z5210 u91 91) u100 100),Z1025,Z1025⟩,⟨Z1825,(R Z5744 u102 102),Z1825,Z1825⟩,⟨Z2761,(R Z7130 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z481 76),(R Z4388 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1175 71),(R (R Z5352 u100 100) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6716,Z2041,Z2041⟩,⟨(R u121 Z2949 121),Z7337,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,(R Z4532 u102 102),Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5457 u91 91) u102 102),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u60 Z2256 60),Z6848,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,(R Z7620 u111 111),(R u1 Z11 1)⟩,⟨Z700,(R Z4590 u107 107),Z700,Z700⟩,⟨(R u126 Z1536 126),(R Z5484 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),Z6873,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3818,Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,(R Z4963 u91 91),Z884,Z884⟩,⟨Z1717,(R (R Z5658 u100 100) u102 102),Z1717,Z1717⟩,⟨Z2617,(R Z6979 u111 111),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z364 71),(R Z4267 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R Z5251 u100 100),Z1076,Z1076⟩,⟨Z1894,(R Z5797 u107 107),Z1894,Z1894⟩,⟨(R Z2847 u63 63),(R Z7165 u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z579 76),Z4443,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1223,(R Z5382 u107 107),Z1223,Z1223⟩,⟨(R u57 Z2091 57),Z6756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7416,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7673,(R u65 Z27 65)⟩,⟨(R u71 Z733 71),Z4640,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),(R Z5525 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2459,(R Z6891 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z287,Z4060,(R Z7813 u116 116),Z287⟩,⟨Z910,(R Z5006 u102 102),Z910,Z910⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5680 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2659,Z7017,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),(R Z4315 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1119,(R Z5278 u107 107),Z1119,Z1119⟩,⟨(R (R Z1946 u46 46) u166 166),Z5857,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u127 Z2865 127),(R Z7251 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4479 u100 100) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1280 121),Z5405,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6787,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7468,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7718,(R u1 Z43 1)⟩,⟨(R u76 Z785 76),Z4682,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1633,Z5578,Z1633,Z1633⟩,⟨Z2507,Z6917,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z4104,(R (R Z7840 u111 111) u116 116),(R u7 Z315 7)⟩,⟨(R u84 Z1007 84),Z5044,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1803,(R Z5710 u102 102),Z1803,Z1803⟩,⟨(R Z2689 u20 20),Z7064,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4347 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5318 u91 91) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R Z6546 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7295,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z632,(R Z4501 u100 100),Z632,Z632⟩,⟨Z1358,(R (R (R Z5443 u91 91) u100 100) u102 102),Z1358,Z1358⟩,⟨Z2206,Z6831,Z2206,Z2206⟩,⟨Z3355,Z7518,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R Z7749 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5612,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6953,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),(R Z4220 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1044,(R Z5215 u91 91),Z1044,Z1044⟩,⟨Z1829,(R Z5756 u107 107),Z1829,Z1829⟩,⟨(R Z2769 u125 125),Z7139,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z485,Z4400,Z485,Z485⟩,⟨Z1196,(R Z5356 u100 100),Z1196,Z1196⟩,⟨Z2047,Z6725,Z2047,Z2047⟩,⟨(R u121 Z2955 121),(R Z7356 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4540 u102 102),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1474,(R (R Z5461 u91 91) u102 102),Z1474,Z1474⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6856,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z7628 u116 116),(R u1 Z15 1)⟩,⟨Z704,(R Z4599 u107 107),Z704,Z704⟩,⟨(R u126 Z1544 126),(R Z5490 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,(R Z6878 u111 111),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,Z7777,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z892 84),(R Z4979 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,(R Z5664 u100 100),Z1726,Z1726⟩,⟨Z2623,(R Z6992 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z368 71),Z4276,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R (R Z5259 u102 102) u107 107),Z1088,Z1088⟩,⟨Z1911,(R Z5803 u107 107),Z1911,Z1911⟩,⟨(R Z2851 u63 63),Z7182,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z583 76),Z4451,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 Z1227 84),(R Z5386 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2115 121),Z6760,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188),Z7428,(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188),(R (R (R u60 (R (R Z3094 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7677,(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z4654,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1583 127),(R Z5529 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6895,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z296 u102 102),Z4072,Z7819,(R Z296 u102 102)⟩,⟨(R Z940 u20 20),Z5014,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,(R Z5684 u100 100),Z1768,Z1768⟩,⟨(R Z2663 u116 116),Z7023,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4321 u91 91) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1125,(R Z5282 u107 107),Z1125,Z1125⟩,⟨Z1977,(R Z6022 u116 116),Z1977,Z1977⟩,⟨Z2874,Z7272,Z2874,Z2874⟩⟩,⟨⟨Z599,(R Z4486 u100 100),Z599,Z599⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5419 u91 91) u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2180,Z6800,Z2180,Z2180⟩,⟨Z3318,Z7474,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z7722,(R u65 Z63 65)⟩,⟨Z794,Z4696,Z794,Z794⟩,⟨Z1638,(R Z5591 u100 100),Z1638,Z1638⟩,⟨(R u57 Z2521 57),Z6923,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4195 u91 91),(R (R Z7852 u111 111) u116 116),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),Z5195,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5718 u102 102) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7076,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4360 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1161 71),(R Z5322 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6614,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7303,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z641,(R Z4514 u102 102),Z641,Z641⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5447 u91 91) u100 100),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2242,(R Z6837 u116 116),Z2242,Z2242⟩,⟨Z3373,Z7546,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3706,(R Z7753 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4942,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5625,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6961 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4228,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1053,(R Z5219 u91 91),Z1053,Z1053⟩,⟨Z1833,Z5768,Z1833,Z1833⟩,⟨(R u126 Z2803 126),(R Z7150 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4411,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1205 u20 20),(R Z5360 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2055,(R Z6738 u28 28),Z2055,Z2055⟩,⟨(R u121 Z2962 121),Z7377,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4556 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,(R Z5467 u91 91),Z1484,Z1484⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6860 u111 111),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3422,(R Z7593 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7639,(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R Z4608 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5496 u91 91),Z1554,Z1554⟩,⟨Z2408,(R Z6883 u116 116),Z2408,Z2408⟩⟩,⟨⟨Z261,Z3868,Z7786,Z261⟩,⟨(R u84 Z901 84),Z4986,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R Z5668 u100 100),Z1735,Z1735⟩,⟨Z2633,(R (R Z6999 u28 28) u116 116),Z2633,Z2633⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5265 u102 102),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1921 u102 102),Z5825,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2855,Z7209,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z587 76),Z4460,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u57 Z1239 57),Z5392,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7447 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R (R Z7695 u28 28) u116 116),Z35⟩,⟨Z773,Z4660,Z773,Z773⟩,⟨(R u127 Z1595 127),Z5544,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2491,(R Z6899 u116 116),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z304 7),Z4082,(R Z7825 u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z950 84),(R Z5022 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1776,(R Z5690 u100 100),Z1776,Z1776⟩,⟨(R u60 Z2668 60),(R Z7029 u116 116),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z440,(R (R Z4328 u91 91) u102 102),Z440,Z440⟩,⟨Z1129,Z5294,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z6322,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,(R Z7276 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z615,(R Z4491 u100 100),Z615,Z615⟩,⟨Z1316,(R (R Z5432 u91 91) u102 102),Z1316,Z1316⟩,⟨Z2187,Z6811,Z2187,Z2187⟩,⟨Z3322,(R Z7481 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z7729,(R u65 Z67 65)⟩,⟨Z799,Z4711,Z799,Z799⟩,⟨Z1649,(R Z5598 u102 102),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6928,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5201,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1821,(R Z5733 u102 102),Z1821,Z1821⟩,⟨Z2748,(R Z7097 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z477 76),(R Z4376 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1169 71),(R Z5340 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,(R Z6682 u116 116),Z2033,Z2033⟩,⟨(R u57 Z2945 57),(R Z7322 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z649,(R Z4524 u102 102),Z649,Z649⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5451 u91 91) u100 100),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u60 Z2248 60),(R Z6843 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3380,(R Z7554 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3732,(R (R Z7757 u28 28) u116 116),(R Z163 u12 12)⟩,⟨(R u65 Z854 65),(R (R Z4954 u91 91) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6970,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z340 7),Z4243,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1060,(R Z5235 u100 100),Z1060,Z1060⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨(R u126 Z2816 126),(R Z7155 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4427 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1212,(R Z5368 u102 102),Z1212,Z1212⟩,⟨(R (R Z2078 u100 100) u102 102),Z6743,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7384,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z684,Z4564,Z684,Z684⟩,⟨(R Z1495 u125 125),(R (R Z5473 u91 91) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z6864,Z2339,Z2339⟩,⟨Z3428,Z7599,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R Z7616 u116 116),(R u1 Z6 1)⟩,⟨Z695,Z4572,Z695,Z695⟩,⟨(R u126 Z1530 126),(R (R Z5478 u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6870,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3756,(R (R Z7764 u28 28) u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨Z873,(R Z4960 u91 91),Z873,Z873⟩,⟨Z1706,(R (R Z5655 u100 100) u102 102),Z1706,Z1706⟩,⟨(R Z2612 u116 116),Z6976,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4263,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1073,(R Z5248 u100 100),Z1073,Z1073⟩,⟨Z1877,(R Z5790 u107 107),Z1877,Z1877⟩,⟨Z2829,(R Z7161 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z576 76),(R Z4435 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1220 84),Z5376,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,Z6750,Z2083,Z2083⟩,⟨(R u60 (R u57 Z3022 57) 60),Z7404,(R u60 (R u57 Z3022 57) 60),(R u60 (R u57 Z3022 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7665 u116 116),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),Z4631,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,(R Z5522 u100 100),Z1564,Z1564⟩,⟨(R Z2426 u63 63),Z6888,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z269,Z3947,Z7808,Z269⟩,⟨(R u84 Z906 84),(R Z4996 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5675 u100 100) u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2656,Z7011,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z405 1),Z4300,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1114,Z5273,Z1114,Z1114⟩,⟨Z1931,Z5843,Z1931,Z1931⟩,⟨(R u127 Z2862 127),Z7232,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4475 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u121 Z1270 121),Z5400,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6777 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u127 Z3255 127),Z7461,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,Z7713,(R u1 Z40 1)⟩,⟨Z782,Z4675,Z782,Z782⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5566,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6910,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4096,Z7833,(R u7 Z310 7)⟩,⟨(R u84 Z1001 84),Z5039,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,(R Z5699 u100 100),Z1788,Z1788⟩,⟨Z2678,Z7056,Z2678,Z2678⟩⟩,⟨⟨Z458,(R Z4340 u91 91),Z458,Z458⟩,⟨(R u7 Z1141 7),(R (R Z5315 u91 91) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z6442 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2908,(R Z7285 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z628,(R Z4498 u100 100),Z628,Z628⟩,⟨Z1339,(R Z5437 u91 91),Z1339,Z1339⟩,⟨Z2198,Z6822,Z2198,Z2198⟩,⟨Z3351,Z7508,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z7744 u28 28),Z88⟩,⟨Z804,Z4931,Z804,Z804⟩,⟨(R Z1658 u128 128),Z5609,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),Z6940,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4211 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1028,(R (R Z5211 u91 91) u102 102),Z1028,Z1028⟩,⟨Z1826,(R Z5753 u107 107),Z1826,Z1826⟩,⟨Z2764,(R Z7131 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z482 76),Z4392,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1182,(R Z5353 u100 100),Z1182,Z1182⟩,⟨Z2042,Z6719,Z2042,Z2042⟩,⟨(R u121 Z2951 121),(R Z7343 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z654,(R Z4535 u102 102),Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5458 u91 91) u102 102),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u60 Z2259 60),Z6849,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R Z7621 u116 116),(R u1 Z12 1)⟩,⟨Z701,(R Z4592 u107 107),Z701,Z701⟩,⟨(R u126 Z1539 126),(R Z5485 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2386 126),Z6874,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3821,Z7770,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z885 u20 20),Z4972,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1720,(R (R Z5659 u100 100) u102 102),Z1720,Z1720⟩,⟨Z2619,(R Z6980 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z365 71),(R Z4268 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R Z5252 u100 100),Z1077,Z1077⟩,⟨Z1897,(R Z5798 u107 107),Z1897,Z1897⟩,⟨Z2848,(R Z7168 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z580 76),Z4444,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1224,(R Z5383 u107 107),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z6757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 Z3079 60),Z7417,(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,Z7674,(R u65 Z28 65)⟩,⟨(R u71 Z736 71),Z4649,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u63 63),(R Z5526 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩⟩,⟨⟨Z290,(R Z4064 u91 91),(R (R Z7815 u111 111) u116 116),Z290⟩,⟨Z915,(R Z5007 u102 102),Z915,Z915⟩,⟨Z1765,(R Z5681 u100 100),Z1765,Z1765⟩,⟨(R Z2660 u116 116),(R Z7020 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4316 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1121,(R Z5279 u107 107),Z1121,Z1121⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5962,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2866 127),(R (R Z7255 u28 28) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4482 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1282 u91 91),Z5408,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,Z6788,Z2164,Z2164⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7469,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7719,(R u1 Z44 1)⟩,⟨Z788,Z4683,Z788,Z788⟩,⟨Z1634,(R (R Z5587 u100 100) u102 102),Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4108,(R Z7844 u116 116),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),Z5047,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5711 u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2719,Z7067,Z2719,Z2719⟩⟩,⟨⟨(R Z462 u12 12),(R Z4352 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5319 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7297 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z635,(R Z4502 u100 100),Z635,Z635⟩,⟨Z1361,(R (R Z5444 u91 91) u100 100),Z1361,Z1361⟩,⟨Z2207,Z6832,Z2207,Z2207⟩,⟨Z3357,(R Z7525 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R Z7750 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R Z4937 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R Z5618 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2564,Z6954,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z333 71),Z4224,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1046,(R Z5216 u91 91),Z1046,Z1046⟩,⟨Z1830,(R Z5757 u107 107),Z1830,Z1830⟩,⟨(R Z2770 u125 125),Z7145,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z486,Z4403,Z486,Z486⟩,⟨Z1197,(R Z5357 u100 100),Z1197,Z1197⟩,⟨Z2052,Z6726,Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z7358 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4543 u102 102),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1475,(R (R Z5464 u91 91) u107 107),Z1475,Z1475⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7634,(R u1 Z16 1)⟩,⟨Z705,(R Z4600 u107 107),Z705,Z705⟩,⟨(R u126 Z1545 126),(R Z5491 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2403,(R Z6879 u116 116),Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R Z7780 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z894 84),(R Z4982 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,(R Z5665 u100 100),Z1729,Z1729⟩,⟨Z2629,(R Z6993 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z369 71),(R Z4280 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5261 u102 102),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1914,(R Z5804 u107 107),Z1914,Z1914⟩,⟨Z2852,Z7195,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z584 76),Z4452,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1228,(R Z5387 u107 107),Z1228,Z1228⟩,⟨(R u121 Z2117 121),(R Z6761 u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188),Z7437,(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188),(R (R (R u60 (R (R Z3097 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7680 u116 116),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),Z4655,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),(R (R Z5533 u102 102) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6896,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4076 u100 100),(R Z7821 u116 116),(R Z297 u102 102)⟩,⟨(R Z942 u20 20),Z5015,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1770,(R Z5687 u100 100),Z1770,Z1770⟩,⟨(R Z2664 u116 116),(R Z7025 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4322 u91 91) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1126,Z5285,Z1126,Z1126⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z7273,Z2878,Z2878⟩⟩,⟨⟨Z602,(R Z4487 u100 100),Z602,Z602⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5422 u91 91) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2183,(R Z6804 u116 116),Z2183,Z2183⟩,⟨Z3319,Z7475,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z7723,(R u65 Z64 65)⟩,⟨(R u76 Z795 76),Z4698,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1640,(R Z5592 u100 100),Z1640,Z1640⟩,⟨(R u57 Z2522 57),Z6924,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4196 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5196 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1817 u107 107),(R (R Z5719 u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7078,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z472,Z4371,Z472,Z472⟩,⟨(R u71 Z1163 71),(R Z5323 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2024 u111 111),(R Z6622 u116 116),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2939 57),Z7308,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z644,(R Z4516 u102 102),Z644,Z644⟩,⟨(R u84 Z1431 84),(R (R Z5448 u91 91) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2243,(R Z6840 u28 28),Z2243,Z2243⟩,⟨Z3375,Z7547,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R Z7754 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4946,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6964,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z337 7),Z4232,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1054,(R Z5223 u100 100),Z1054,Z1054⟩,⟨Z1834,Z5769,Z1834,Z1834⟩,⟨(R u126 Z2807 126),Z7152,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4412,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1207 u20 20),(R (R Z5364 u102 102) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2064,Z6740,Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z7378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z679,Z4560,Z679,Z679⟩,⟨Z1485,(R Z5468 u91 91),Z1485,Z1485⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6861 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3424,(R (R Z7594 u28 28) u111 111),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7646 u28 28),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R Z4611 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1555,(R Z5499 u91 91),Z1555,Z1555⟩,⟨Z2412,Z6884,Z2412,Z2412⟩⟩,⟨⟨Z263,(R Z3914 u91 91),Z7798,Z263⟩,⟨(R u84 Z902 84),(R (R Z4991 u100 100) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1746,(R Z5669 u100 100),Z1746,Z1746⟩,⟨(R Z2635 u179 179),Z7002,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u1 Z389 1),Z4292,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,(R Z5268 u107 107),Z1103,Z1103⟩,⟨(R Z1922 u102 102),Z5829,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2856 127),(R Z7217 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4470 u100 100) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u57 Z1242 57),Z5393,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z6772,Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7449 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,Z7698,(R u1 Z36 1)⟩,⟨Z774,Z4662,Z774,Z774⟩,⟨(R Z1600 u91 91),Z5546,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2495,Z6900,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z305 7),Z4084,(R Z7827 u111 111),(R u7 Z305 7)⟩,⟨(R Z969 u91 91),(R Z5023 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1777,(R Z5693 u100 100),Z1777,Z1777⟩,⟨(R u60 Z2671 60),(R Z7032 u116 116),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨Z446,(R Z4332 u91 91),Z446,Z446⟩,⟨(R u7 Z1132 7),Z5295,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6326,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z7278,Z2897,Z2897⟩⟩,⟨⟨Z620,(R Z4492 u100 100),Z620,Z620⟩,⟨Z1322,(R Z5433 u91 91),Z1322,Z1322⟩,⟨Z2188,Z6812,Z2188,Z2188⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨Z800,Z4712,Z800,Z800⟩,⟨(R Z1654 u128 128),(R Z5601 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2538 121),(R Z6930 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4204,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5202,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R Z5735 u102 102),Z1822,Z1822⟩,⟨Z2749,Z7101,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z478 76),(R Z4379 u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1171 71),(R Z5341 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,Z6713,Z2035,Z2035⟩,⟨(R u57 Z2946 57),Z7326,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,(R Z4528 u102 102),Z650,Z650⟩,⟨Z1447,(R (R Z5454 u91 91) u102 102),Z1447,Z1447⟩,⟨(R u60 Z2250 60),(R Z6844 u28 28),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3382,(R Z7555 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3750,(R Z7758 u28 28),(R Z164 u20 20)⟩,⟨(R u65 Z856 65),(R (R Z4955 u91 91) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5640,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z6971,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4244,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1062,Z5237,Z1062,Z1062⟩,⟨Z1838,Z5775,Z1838,Z1838⟩,⟨(R Z2821 u102 102),(R Z7156 u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4428 u102 102),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u84 Z1213 84),(R Z5369 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6744,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7385 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z686,Z4566,Z686,Z686⟩,⟨(R Z1496 u125 125),(R (R Z5474 u91 91) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6865,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3430,Z7607,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39754 ok39754)
