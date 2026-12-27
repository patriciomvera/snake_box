import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 864791188308672540) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 116561118134336) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108013067185963174) (lf 7674701293364533772296) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 106507) (lf 1008911876090232839) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 8265042159511796252716) (lf 3020201997) (lf 3020201997)) (node (lf 7449731147) (lf 123158993305676) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8191237158922709663770) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 15301959780) (lf 1237139) (lf 1237139)) (node (lf 20669964338) (lf 8265123228703135580212) (lf 20669964338) (lf 20669964338)) (node (lf 5839167513) (lf 1117015861346893920) (lf 5839167513) (lf 5839167513)) (node (lf 3293463) (lf 12751257662) (lf 3293463) (lf 3293463))) (node (node (lf 156132798865420) (lf 7896071238244798824472) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115557105825) (lf 1008906380545622070) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 1103489672254357546) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743))) (node (node (node (lf 1204359) (lf 9060728860) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 954868679756480540) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557309112516) (lf 9150611986836148224064) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638241481) (lf 7453232280287582666764) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835717) (lf 963882479503720524) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 963886876946251860) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284712) (lf 8191210140623480274976) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 98966248243332) (lf 963853888912588824) (lf 98966248243332) (lf 98966248243332)) (node (lf 105015642742935) (lf 1116991672091082804) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120770585) (lf 134699301781512) (lf 8120770585) (lf 8120770585)) (node (lf 3195173) (lf 15972810822) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 8265060162915189489688) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 12885426234) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 16443326538) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 100064618299446) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 981901273039798300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 8043744296414825070664) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 7010456384819777716246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302663) (lf 116557293273172) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 918833285130829876) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1117009264277127252) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884026638398) (lf 11140644902) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118209782145171) (lf 9150359763266782461976) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8412580088802280210486) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 1103503964831989786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 999903577189695550) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919820304) (lf 963853891597418520) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 1026937269984591930) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 134706147213382) (lf 1859747) (lf 1859747)) (lf 3490145))) (node (node (node (lf 1237127) (lf 112155286781963) (lf 1237127) (lf 1237127)) (node (lf 127555161325704) (lf 1032220) (lf 127555161325704) (lf 127555161325704)) (node (lf 121510062301381) (lf 1026930674659786824) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 1044917583901933590) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1026940568519524363) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 8043681235024925491252) (lf 11879686289) (lf 11879686289)) (node (lf 6376054867) (lf 123159932829786) (lf 6376054867) (lf 6376054867)) (node (lf 3326217) (lf 11409080362) (lf 3326217) (lf 3326217))) (node (node (lf 87971199107208) (lf 7527091320773662916632) (lf 87971199107208) (lf 87971199107208)) (node (lf 864796144030826654) (lf 7896161326730020814902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506491) (lf 1071978764487606342) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 1116976278928293912) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 126452293746746) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 738665110377365512) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506547)))) (node (node (node (node (lf 548869) (lf 954846692946640920) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1026920777309929500) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 963875881829974080) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 7674728314962298044424) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 12885426187) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 9150503889449974857772) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 9150611993433217990732) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 7674593220167616217120) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 12148170917) (lf 9150566944242804670516) (lf 12148170917) (lf 12148170917)) (node (lf 8120885321) (lf 136354877866086) (lf 8120885321) (lf 8120885321)) (node (lf 3293467) (lf 127556100358206) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231151776) (lf 126456051843126) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6510338129) (lf 1103509463463952426) (lf 6510338129) (lf 6510338129)) (lf 3490121))) (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1035933474257109020) (lf 1368103) (lf 1368103)) (node (lf 127557309112456) (lf 136352327729216) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040878251) (lf 107761535320076) (lf 16040878251) (lf 16040878251))) (node (node (lf 918828891648401546) (lf 13690830859) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 981901275455766612) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200461544) (lf 104464611000356) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 116560313335940) (lf 10200776728) (lf 116560313335940) (lf 116560313335940)) (node (lf 855784546461073558) (lf 963870381587251254) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691900407449651839000) (lf 1103509461182251016) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3211559) (lf 122059750096976) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 7896161310237346398232) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 954873077803057210) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564843680) (lf 16443621486) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342681))) (node (node (node (lf 13221568645) (lf 918834388602028086) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 14362001436) (lf 11879637129) (lf 11879637129)) (node (lf 5436448843) (lf 9150548940839411433544) (lf 5436448843) (lf 5436448843)) (node (lf 16040911055) (lf 91269531746326) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 1008923973335646294) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1026919677798334516) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 141303889002688) (lf 127554489745446) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7896026202252887867526) (lf 7379508360984463310872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 864791192469504054) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 16442982432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375413) (lf 8560226103384309628990) (lf 3375413) (lf 3375413))) (node (node (lf 123705863954585) (lf 981868290106933272) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907571875973) (lf 14362001466) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778806309) (lf 1103509466953613406) (lf 6778806309) (lf 6778806309)) (lf 3539301))) (node (node (node (lf 79791760533807327459983364) (lf 119852807700491) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 7084369473998944649260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 1117002667207360584) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859795) (lf 91269800181786) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 119855223881739) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8265060178308352278580) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1026940570264436826) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 1044928579018211370) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 819738703521300504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 116560447045686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 1103509463061299236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408193)) (node (node (lf 3422871587) (lf 819754091852234780) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 7822320312737077985344) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 6494019600652427411464) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 10201653272) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 105557411708956) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416009) (lf 981890280339488832) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 999873890375745544) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 954873081225707592) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 13691240524) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 107762877497376) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967253) (lf 1103458883646619656) (lf 8120967253) (lf 8120967253)) (node (lf 3440925) (lf 114362363281476) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 7822320290746845429784) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1116992771602710582) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1103489672657010736) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833))) (node (node (node (lf 1597603) (lf 918833289090400308) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1008916274136809500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175202411205714526218) (lf 112163608428616) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761194) (lf 122055186694156) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187979) (lf 963886877818667092) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 7527091336166825705524) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 1008922873220038740) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007261) (lf 127554355527716) (lf 2007261) (lf 2007261))) (node (node (lf 84022336846697872777953286) (lf 774702702684110872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220062870) (lf 12214288438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275530) (lf 1103486371706159116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 130856782774366) (lf 3326247) (lf 3326247))) (node (node (lf 35736342749213) (lf 9150539907251877609496) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681079912863791333380) (lf 13422362682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1103503967247908926) (lf 15504023779) (lf 15504023779)) (lf 3490139))) (node (node (node (lf 1351813) (lf 12214255627) (lf 1351813) (lf 1351813)) (node (lf 15637815461) (lf 15033171996) (lf 15637815461) (lf 15637815461)) (node (lf 5167996941) (lf 119860189937736) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 10066903062) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 1026938372113596502) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 7822284277342989189172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1026938371241181270) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7674701309857208188966) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 8043591147639215128600) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956091) (lf 109963377180726) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 1103496268653133856) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 8781695118660283990078) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454617) (lf 9150593950447406153752) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182341) (lf 1117012562409111610) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 675614715594063880) (lf 6778560549) (lf 6778560549)) (lf 3244399))) (node (node (node (lf 9731907717) (lf 1138746) (lf 9731907717) (lf 9731907717)) (node (lf 783720904639398026) (lf 819749698637578284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989720716) (lf 9150539935839179931724) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2040053) (lf 111061009776666) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 15033524320) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 7896161325630509187124) (lf 12282405043) (lf 12282405043)) (node (lf 122060220809366) (lf 1117012562812010586) (lf 122060220809366) (lf 122060220809366)) (node (lf 3244303) (lf 11811733552) (lf 3244303) (lf 3244303))) (node (node (lf 981871590588432522) (lf 954846689523875864) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 9150548930943806783542) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 16443031590) (lf 123710025195679) (lf 123710025195679)) (lf 3547567)) (node (node (lf 15235063971) (lf 954862082686615580) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 900825487046672448) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777123) (lf 9127378952) (lf 131407277777123) (lf 131407277777123)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 112159514787868) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 475164) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035269) (lf 9150593972437638709312) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 82472767504396) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 13422911560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 117659287601196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 8412679184486756958292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1117028512710705334) (lf 127554087092256) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147957893) (lf 810731499300290584) (lf 12147957893) (lf 12147957893)) (node (lf 11437512784544503480342) (lf 126455917625396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120868889) (lf 1103478674856214536) (lf 8120868889) (lf 8120868889)) (node (lf 3211553) (lf 13556596806) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 963875879145439290) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1103509463866605616) (lf 123710025113761) (lf 123710025113761)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 109959619084316) (lf 12282355879) (lf 12282355879)) (node (lf 13758980291) (lf 8412670170690432434248) (lf 13758980291) (lf 13758980291)) (node (lf 827469) (lf 1044912086343794700) (lf 827469) (lf 827469))) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 9150404814656219037748) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 93469628776486) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118207768879251) (lf 7895981166252251250712) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371814629418) (lf 7822284278442500816950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765570287405265141786) (lf 1103478675795738646) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260715) (lf 8191237178713918963774) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 8412679151501408124952) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 13690830906) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 134703730999366) (lf 1892579) (lf 1892579)) (lf 3277151))) (node (node (node (lf 188423) (lf 100064887291958) (lf 188423) (lf 188423)) (node (lf 127555161342116) (lf 1117018059967332380) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912724082885) (lf 1008916276150272072) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 127553416003606) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 1117010364392734806) (lf 2214731785) (lf 2214731785)) (node (lf 1369129474381414416) (lf 105565196386356) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916741) (lf 136353804124246) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 999890383050162214) (lf 3211529) (lf 3211529))) (node (node (lf 10805780631) (lf 810731504266543128) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 8265060179407863906358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008927827197329612) (lf 1103475378200330276) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3424567) (lf 8191291225207982391364) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079192) (lf 126454038577176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 15301640250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 693629114103578632) (lf 128108474179749) (lf 128108474179749)) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 918839882200645643) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9150548943038434689100) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 130852219371546) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 1035953267681312868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 126458870415456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 7231979457584931782704) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1116976278525132824) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 981884782781349942) (lf 106115691421857) (lf 106115691421857)) (node (lf 122610245099679) (lf 1103503965637296166) (lf 122610245099679) (lf 122610245099679)) (lf 3342661)) (node (node (lf 12013887651) (lf 12080021532) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 127552476479496) (lf 135805726941351) (lf 135805726941351)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 864774695634010119) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 900819985864507420) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 9150539929242110165056) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 8191210127429340741640) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 221195) (lf 1008911876090232843) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 8781559990880253329434) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 1117018060974129252) (lf 1269907) (lf 1269907)) (node (lf 169328347856932) (lf 8412697181293080428596) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510272585) (lf 126459138850916) (lf 6510272585) (lf 6510272585)) (node (lf 3326231) (lf 111063425695806) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 8043645190834743672856) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 125356540198966) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926440472734) (lf 134701583482922) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511))) (node (node (node (lf 1335431) (lf 8455946251) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 963875879145439260) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 1026926276613275712) (lf 114362699776136) (lf 114362699776136)) (node (lf 16712016073) (lf 96766418878476) (lf 16712016073) (lf 16712016073))) (node (node (lf 774698310208405636) (lf 981896874993221643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 8486484175180238897236) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284712) (lf 8560145022098342395936) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116558434287748) (lf 1008889885857382424) (lf 116558434287748) (lf 116558434287748)) (node (lf 135802505322663) (lf 864791188308705334) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792315561036808216) (lf 1103492968507588616) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3227941) (lf 114362765934666) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 112160387203096) (lf 12819095707) (lf 12819095707)) (node (lf 1017928978064244931) (lf 1116998268757737530) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1013431976714698912) (lf 16443375696) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178841))) (node (node (node (lf 9463472261) (lf 100059450884107) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 1026937269984591900) (lf 11879637157) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 8265105225299742343240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 87970996813846) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433735) (lf 116556688949259) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 954862082686664756) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 8412697199984778100822) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 111061815083046) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782210711) (lf 774702707247513624) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 8486367065097252634678) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 1103509462390210586) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244337) (lf 1044939574134489150) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919787536) (lf 8265123213309972791320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342661) (lf 14227767354) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1103503968053215306) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 1368199) (lf 112159514787898) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 136347898544156) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 126457259802696) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 1071939182068809750) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 14630469643) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8265042163909842763828) (lf 12953460881) (lf 12953460881)) (node (lf 6376054855) (lf 9150593986731289870426) (lf 6376054855) (lf 6376054855)) (node (lf 3178765) (lf 114360618450986) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8264961083723387158552) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 8043735279319965663286) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701911) (lf 134701180829732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 8781695136252470034526) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 864785690750451740) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 16643981370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867796758692) (lf 7453223270889304653832) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539315)))) (node (node (node (node (lf 155659) (lf 963853892201398296) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 12214255644) (lf 12148056227) (lf 12148056227)) (node (lf 4899512329) (lf 8412697187890150195264) (lf 4899512329) (lf 4899512329)) (node (lf 57731273498697) (lf 8191237149027105013768) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 918828890439909420) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1026932873683042380) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 93469226123296) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 126452897923174) (lf 12013723795) (lf 12013723795)) (node (lf 12685058213) (lf 981883683269722164) (lf 12685058213) (lf 12685058213)) (node (lf 5839069209) (lf 15436071014) (lf 5839069209) (lf 5839069209)) (node (lf 3326235) (lf 130854635290686) (lf 3326235) (lf 3326235))) (node (node (lf 6375612447) (lf 9150449835259330035736) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 1035927978309894198) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510338081) (lf 1103512761998884906) (lf 6510338081) (lf 6510338081)) (lf 3162443))) (node (node (node (lf 1597579) (lf 819754097288069172) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 12885426204) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044949476249731208) (lf 12885934144) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040681643) (lf 9395814412) (lf 16040681643) (lf 16040681643))) (node (node (lf 918828891447050372) (lf 1117004866834595916) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 8412724220483030745172) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 11006427172) (lf 2105589) (lf 2105589))) (node (node (lf 116560313385092) (lf 1116976278524887064) (lf 116560313385092) (lf 116560313385092)) (node (lf 1107989974220161190) (lf 1008906378532044854) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 1103469879031496716) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 127557308317776) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 963880277192015930) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430625952) (lf 1103489673596534846) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359067))) (node (node (node (lf 1155205) (lf 954863185621057590) (lf 1155205) (lf 1155205)) (node (lf 15637815463) (lf 14630469660) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921869) (lf 963880279876485192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 747680006213517334) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 1008923973604081750) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 12080070708) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 123159664394326) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 130853024677926) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 7527082313574408159256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35738356244535) (lf 7822320307239519846454) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 1103489671583268896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391797) (lf 8781587032269226901566) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454623) (lf 8412724187497681911832) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 117656200593466) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1103512765488545886) (lf 7047258181) (lf 7047258181)) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 125351036928011) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 7822239236948668891180) (lf 11745468587) (lf 11745468587)) (node (lf 936861435992506508) (lf 7896161338824648720460) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 747682205236772890) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1026943869671735392) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 112162266251316) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 126458467762266) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 1071950177185087530) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 864774695634288664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 9150539923744552026166) (lf 105015575691422) (lf 105015575691422)) (node (lf 105785658228184424395685918) (lf 1103512761596231716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440961)) (node (node (lf 11208532131) (lf 864790088797028380) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8043681241621995257920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 93467615510536) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 1116976279532273688) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 109955995090972) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 8412724209487914467392) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598311496) (lf 1044909887320539144) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 24740957888517) (lf 963880280480464968) (lf 24740957888517) (lf 24740957888517)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1117004866230616140) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 10737991712) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147957907) (lf 1032203) (lf 12147957907) (lf 12147957907)) (node (lf 11437260579116744491030) (lf 1008905281033994292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510256153) (lf 1103469878763061256) (lf 6510256153) (lf 6510256153)) (node (lf 3490077) (lf 122058944790596) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 7896107267041817853976) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 900825483422728250) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 134701986136112) (lf 123710025212113) (lf 123710025212113)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 963869285364187188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1026930672914726940) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973564586) (lf 127552744914956) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 125358553464916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007229) (lf 7231979450987862016036) (lf 2007229) (lf 2007229))) (node (node (lf 84023517438318590189256710) (lf 7084324427007554584600) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1116992771199549494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 134699570216972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 130857453863016) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732825) (lf 954846692342661144) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342723) (lf 1117002666804314170) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876195) (lf 1103509464806129726) (lf 1876195) (lf 1876195)) (lf 3539291))) (node (node (node (lf 1613957) (lf 12214951990) (lf 1613957) (lf 1613957)) (node (lf 15637717129) (lf 1117015860944044060) (lf 15637717129) (lf 15637717129)) (node (lf 44535388872717) (lf 981894678385999944) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 111060741341206) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1035945571099918422) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 8043645206227906461748) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8043744303020015894674) (lf 126458199326806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3449251) (lf 8191210143922015158310) (lf 3449251) (lf 3449251))) (node (node (lf 2214797335) (lf 8264952076524132401176) (lf 2214797335) (lf 2214797335)) (node (lf 35738356211759) (lf 9150485880549023481910) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 1103503965234642976) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 936856480001867844) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454609) (lf 1008889887871205400) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 15033172026) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134550210374361710628) (lf 8191029983444245594120) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3285391))) (node (node (node (lf 10268778629) (lf 9060728890) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 954875279644983372) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 114359544709146) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1117015862219309152) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 8043735278220454035508) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951382) (lf 125359358771296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260687) (lf 114361021104176) (lf 3260687) (lf 3260687))) (node (node (lf 119857371897994) (lf 963853888912834584) (lf 119857371897994) (lf 119857371897994)) (node (lf 175926223028256) (lf 963870384271835190) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025162959) (lf 1103489671985922086) (lf 123710025162959) (lf 123710025162959)) (lf 3178821)) (node (node (lf 11476983971) (lf 981883680853491740) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 7822338327135587500096) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726957799) (lf 111059801817096) (lf 135805726957799) (lf 135805726957799)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 117656804573212) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 8456192028) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 1008911878103760960) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 6272586616372495335436) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123788) (lf 9150548925446248644652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396576851988690042896) (lf 8486466160781729382484) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 130852622024736) (lf 2039929) (lf 2039929))) (node (node (lf 14295441541) (lf 864774695634042904) (lf 14295441541) (lf 14295441541)) (node (lf 105015642841255) (lf 1035926878798266420) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967241) (lf 16442785800) (lf 8120967241) (lf 8120967241)) (node (lf 3244321) (lf 13959299142) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 9150485864056349065240) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 1008911876090232890) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 16443228222) (lf 141302345490593) (lf 141302345490593)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 12080021515) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 1026932871938015260) (lf 15503581351) (lf 15503581351)) (node (lf 14698520779) (lf 116561655005256) (lf 14698520779) (lf 14698520779)) (node (lf 827437) (lf 8560226075896518934540) (lf 827437) (lf 827437))) (node (node (lf 1302667) (lf 14227767307) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 819754096684089396) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 9150621005030519259220) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 96768163708966) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985504407) (lf 8043555118842196099096) (lf 100615985504407) (lf 100615985504407)) (node (lf 1414164371814629402) (lf 7896071254737473241142) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 16442900502) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 8560172060188781084734) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 8486466127796380549144) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 1117004865827602490) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 134704133701702) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 319495) (lf 105557411708939) (lf 319495) (lf 319495)) (node (lf 1044931881714614408) (lf 125352782102556) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082829) (lf 8486529204579442917448) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 130851950936086) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 1117010364661170262) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 9150449850652492824628) (lf 11879702701) (lf 11879702701)) (node (lf 14832804037) (lf 14362329174) (lf 14832804037) (lf 14832804037)) (node (lf 3227913) (lf 8560289140584953397286) (lf 3227913) (lf 3227913))) (node (node (lf 10268893321) (lf 819738698957897752) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672815) (lf 8412634131997808754742) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 999913472794427462) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079184) (lf 9150620972045170425880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 1117018059967332410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099005867797004484) (lf 87970057289736) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359091))) (node (node (node (lf 13490069641) (lf 963875882433953856) (lf 13490069641) (lf 13490069641)) (node (lf 3020251173) (lf 105564659515436) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 8412697194487219961932) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 7231979445490303877146) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 15301640199) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 9150539922645040398388) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510272597) (lf 9150621011627589025888) (lf 6510272597) (lf 6510272597)) (node (lf 3211543) (lf 1044931877553094704) (lf 3211543) (lf 3211543))) (node (node (lf 156132798865434) (lf 83571339903000) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708973774) (lf 1103509463195516966) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162439)) (node (node (lf 15235113123) (lf 1116991671687872540) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 9150503900445091135552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996386) (lf 130851011411976) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 900803497418096664) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 918834384642424860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 954868682575216704) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 8560145008904202862600) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 1026926274868150283) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 9150485875051465343020) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 1008918475173527628) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 90170691190816) (lf 8523800663) (lf 8523800663))) (node (node (lf 1466515) (lf 125352782102539) (lf 1466515) (lf 1466515)) (node (lf 20669964324) (lf 8486484157588052852788) (lf 20669964324) (lf 20669964324)) (node (lf 8120967255) (lf 136354743648356) (lf 8120967255) (lf 8120967255)) (node (lf 3162395) (lf 114361960628286) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 8412580072309605793816) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 9150611981338590085174) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1004422578034032798) (lf 1103492970789290026) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342663))) (node (node (node (lf 1597575) (lf 94567328596012) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1008911876090232860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249731208) (lf 126456722931776) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 7674638245168773726220) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918813498284261508) (lf 1026932874287022156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 119860995244116) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200477940) (lf 91270471270436) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 116560313385106) (lf 1026904284635299864) (lf 116560313385106) (lf 116560313385106)) (node (lf 135802505322647) (lf 900819985864540214) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900401952093700120) (lf 1103496267042521096) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3309861) (lf 122059347443786) (lf 3309861) (lf 3309861))) (node (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 105561572507706) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 16443490398) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227993))) (node (node (node (lf 1122437) (lf 864791188308672523) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 14227767324) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 8412679177889687191624) (lf 1679437) (lf 1679437)) (node (lf 1648378493358686254) (lf 7010483406417541988374) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695879) (lf 981902375571374166) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 981883680853540916) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 119861129461846) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 114360350015526) (lf 17249018049) (lf 17249018049))) (node (node (lf 6715326495144419672198) (lf 810731499703140376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 1103472079396962336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260721) (lf 1071961172301365310) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972785569808) (lf 119856968712216) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125908377215173) (lf 1117009263874179130) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258211) (lf 1103509465611436106) (lf 7047258211) (lf 7047258211)) (lf 3539297))) (node (node (node (lf 1122313) (lf 117656804573242) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 98967589650476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 136352864600136) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7010483408616565243930) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 14630871130) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 109963242962996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054807) (lf 125358956118106) (lf 6376054807) (lf 6376054807)) (node (lf 3195149) (lf 122057199960106) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 8412535036313332006936) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550622) (lf 8265096208204882935862) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825364451415) (lf 1103492970386636836) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 2885984291) (lf 1008900880973791260) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1032250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 8781388844198808289288) (lf 1892455) (lf 1892455)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 981868287690473483) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1116992771199516700) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 119859653066816) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 8560172030501967134728) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 105561572507659) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 7896161321232462676012) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 126457528238156) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 96767761055776) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 8412724202890844700724) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120885273) (lf 1117019159881777254) (lf 8120885273) (lf 8120885273)) (node (lf 3375389) (lf 13153910852) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 864774699795087384) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 136351656640566) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332689952801) (lf 16443113520) (lf 53332689952801) (lf 53332689952801)) (lf 3195211))) (node (node (node (lf 1335443) (lf 864790088797028363) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1116998268757737500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1116998269160849472) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 111060070252556) (lf 15235375275) (lf 15235375275))) (node (node (lf 647215) (lf 963886874261880839) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 11543756844) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 123159530176596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 114360215797796) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 83571339657240) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 1026920777309962294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909905947) (lf 1103478675124649996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 130855843250256) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104918) (lf 8486457120597125791768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943860034904130) (lf 1008916274136809530) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1859683) (lf 134702925660222) (lf 1859683) (lf 1859683)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 963870384875814966) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 1026943867054456860) (lf 15637733513) (lf 15637733513)) (node (lf 5167996997) (lf 8265123239698251857992) (lf 5167996997) (lf 5167996997)) (node (lf 131407076245678) (lf 96767089967126) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 1026938371845161046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 7379562419573154644020) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 7231979452087373643814) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 7822230218754297856024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356244527) (lf 7896107283534492270646) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 134700912394272) (lf 15101305051) (lf 15101305051)) (node (lf 3424565) (lf 8560289153779092930622) (lf 3424565) (lf 3424565))) (node (node (lf 106113677861009) (lf 8486511163792654336024) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 1026940568519524410) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 5682272789415183171592) (lf 7047258149) (lf 7047258149)) (lf 3178857))) (node (node (node (lf 9740205143286557491204) (lf 125353654517818) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989769868) (lf 8265096220299510841420) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1728691) (lf 104463939911706) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 15033491552) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 9150503893848021368884) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068439) (lf 136354072559706) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 8560226092389193351210) (lf 3162383) (lf 3162383))) (node (node (lf 120407194820755) (lf 900803493190123544) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 954863185017077814) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 1103475378334548006) (lf 123710025195735) (lf 123710025195735)) (lf 3506497)) (node (node (lf 11476967587) (lf 900818886352863260) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 104462731952136) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571944439832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 112155286781980) (lf 12148121765) (lf 12148121765)) (node (lf 7047028745) (lf 8486511185782886891584) (lf 7047028745) (lf 7047028745)) (node (lf 128108608659657) (lf 8191291192222633558024) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42334217805837) (lf 1035937874518523976) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 8043744303011894837332) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 114359947362336) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441555) (lf 136348502573176) (lf 14295441555) (lf 14295441555)) (node (lf 11437512784544503578662) (lf 125356405981236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120868937) (lf 1103472077786349576) (lf 8120868937) (lf 8120868937)) (node (lf 3522845) (lf 127556503011396) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 8265042148516679974936) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 918839882200645690) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 1103496269726875696) (lf 123710025212065) (lf 123710025212065)) (lf 3244369))) (node (node (node (lf 1089541) (lf 981883680853491723) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 13422362652) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 7896161336625625464904) (lf 13893214411) (lf 13893214411)) (node (lf 15168258218) (lf 7231979437793722482700) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302673) (lf 1008922874092453972) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 8412535051706494795828) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 9150611997831264501844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 8191210142822503530532) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546408279848181766) (lf 7379472332187444281368) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 7379562420672666271798) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1103503963892465676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 882809985267433534) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 8043744270026546003992) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853827) (lf 109959619084346) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 134703328313412) (lf 15369789635) (lf 15369789635)) (lf 3162463))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 13221798021) (lf 13221798021)) (node (lf 15637815433) (lf 123153758814236) (lf 15637815433) (lf 15637815433)) (node (lf 5436448781) (lf 123158724870216) (lf 5436448781) (lf 5436448781)) (node (lf 811059) (lf 114359276273686) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 8265006135112823734324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 9150621006130030886998) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 8560145025396877279270) (lf 3383707) (lf 3383707))) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 35738356211743) (lf 900819989488533558) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 1103509462792863776) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 999906875724578884) (lf 3359031) (lf 3359031))) (node (node (lf 864779649745617040) (lf 125354526933016) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7822338331541218279556) (lf 1117015860944044090) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 6051225685288554807304) (lf 128108474425541) (lf 128108474425541)) (lf 3309935))) (node (node (node (lf 13490004101) (lf 8456192011) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 11543199788) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8265105227498765598796) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 122056126218266) (lf 2007253) (lf 2007253))) (node (node (lf 14027071633) (lf 123154363039840) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 135254360342678) (lf 9150612004428334268512) (lf 135254360342678) (lf 135254360342678)) (node (lf 3293455) (lf 122057602613296) (lf 3293455) (lf 3293455))) (node (node (lf 119857170497674) (lf 1026904284635545624) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926222913568) (lf 119858981978166) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025162911) (lf 134701315047462) (lf 123710025162911) (lf 123710025162911)) (lf 3195205)) (node (node (lf 12013854883) (lf 1008905279020367900) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 114358336749576) (lf 131407277777063) (lf 131407277777063)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 125353654517788) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 900825483422728220) (lf 15369412773) (lf 15369412773)) (node (lf 128106595131529) (lf 8486529200181396406336) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 87970325725196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017453136398098442) (lf 109960223506504) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846771849111306380) (lf 119858310889516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502259728) (lf 117661971955796) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 7231979448788838760480) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14295670937) (lf 900803493189877784) (lf 14295670937) (lf 14295670937)) (node (lf 105015642841239) (lf 136351522422836) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510157849) (lf 1103486371437723656) (lf 6510157849) (lf 6510157849)) (node (lf 3277089) (lf 14898937926) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 900803496814116888) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1026926274868150330) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 16443277380) (lf 123709890896033) (lf 123709890896033)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1116991672695062580) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 13690830876) (lf 15503646887) (lf 15503646887)) (node (lf 13893198019) (lf 9150539933640156676168) (lf 13893198019) (lf 13893198019)) (node (lf 630829) (lf 5903651740395191353366) (lf 630829) (lf 630829))) (node (node (lf 1433739) (lf 1117009264881107028) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 864790088797077556) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 136353669906516) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 104464745218086) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171548823) (lf 8264916047727113371672) (lf 118208171548823) (lf 118208171548823)) (node (lf 1414164371814563866) (lf 8043645207327418089526) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066955) (lf 1103503964563554326) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 8781532989073698357310) (lf 3326251) (lf 3326251))) (node (node (lf 87045020344130017658339344) (lf 117657945423896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 112158642372666) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 134705073340486) (lf 15504007331) (lf 15504007331)) (lf 3342687))) (node (node (node (lf 581639) (lf 105562444922938) (lf 581639) (lf 581639)) (node (lf 127554490237064) (lf 15435874332) (lf 127554490237064) (lf 127554490237064)) (node (lf 121509793849541) (lf 125357748158536) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 855766397270605846) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 117656804900950) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 864790092957876276) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 1117010363788755030) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260681) (lf 8781650069469870669862) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 7084369463003828371480) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691372719) (lf 112162400469046) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 16443015204) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 1044949469739221062) (lf 3391803) (lf 3391803))) (node (node (lf 8265006124671624741008) (lf 136349643374616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167501956) (lf 125352782102586) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099005867797004452) (lf 6125057697579801018376) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391859))) (node (node (node (lf 13490135177) (lf 963875879145439243) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 864785694911365164) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 119860458373196) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8191210137324945391642) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 5839167561) (lf 136354475212896) (lf 5839167561) (lf 5839167561)) (node (lf 3227927) (lf 8560226095687728234544) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635340) (lf 7527136356769936703512) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744817) (lf 123157516910646) (lf 141300197744817) (lf 141300197744817)) (node (lf 8265145767599913156766) (lf 1103512761730449446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591)) (node (node (lf 8338730055520019054755) (lf 98964502642716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 918839885556187200) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 7231979435594699227144) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 900803497686532120) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 954863182198259740) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 882780298453483528) (lf 1908841) (lf 1908841))) (node (node (lf 614411) (lf 12886007872) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 125358016593996) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 91270202834976) (lf 8523800631) (lf 8523800631))) (node (node (lf 1728659) (lf 15435874315) (lf 1728659) (lf 1728659)) (node (lf 12685058227) (lf 119858847760436) (lf 12685058227) (lf 12685058227)) (node (lf 6510272537) (lf 15301853284) (lf 6510272537) (lf 6510272537)) (node (lf 3277083) (lf 122058542137406) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 8486367048604578218008) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231151792) (lf 1026920779055136822) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 1103503965905731626) (lf 1843297) (lf 1843297)) (lf 3457353))) (node (node (node (lf 1204363) (lf 11543085063) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1026926274868150300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839309448) (lf 1035933475868033088) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040878283) (lf 104463000387596) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046280383705464964) (lf 1035940073541779532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 9150566961834990714964) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905708437736) (lf 93469494558756) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 954862087250788484) (lf 1035911484024258584) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 135801968320663) (lf 918834384642457654) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449786056728) (lf 1103503963624030216) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3162407) (lf 127556905664586) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 918817895323631640) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 918844280247222330) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005126304) (lf 16443572328) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277145))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 116556688949276) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921925) (lf 117661166649416) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 90170020102166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 981902372551442443) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1008905279020417076) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 9150566962934502342742) (lf 14295916691) (lf 14295916691)) (node (lf 17248821441) (lf 122056931524646) (lf 17248821441) (lf 17248821441))) (node (node (lf 7895918115861830975622) (lf 7084360455804573614104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565801316524) (lf 9150449851752004452406) (lf 105565801316524) (lf 105565801316524)) (node (lf 999920078253801626) (lf 1103478676466827296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309873) (lf 8191291221909447508030) (lf 3309873) (lf 3309873))) (node (node (lf 106113677910169) (lf 9150566928849641881624) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853765) (lf 116556688949306) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264549) (lf 1103503968455868496) (lf 57731139264549) (lf 57731139264549)) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 117653516009483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 819749694074175532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 13422805064) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 90170288537626) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 119855828156506) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 9150485879449511854132) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 9150612001129799385178) (lf 5839052823) (lf 5839052823)) (node (lf 3244301) (lf 127554758180906) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 100065759117336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 8412670160794827784246) (lf 105565935485086) (lf 105565935485086)) (node (lf 105784551419033653416149022) (lf 1103503965503078436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375425)) (node (node (lf 2886000675) (lf 11543085084) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 136347898544186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 91268592222216) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 1035911486239457304) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 100064014286876) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094345) (lf 9150566950839874437184) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 936823494653034504) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 105562445430848) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 8265096202707324796972) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 136353133035596) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 104464342564896) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 16644030584) (lf 6510256201) (lf 6510256201)) (node (lf 3391773) (lf 111063828348996) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 7527172385566955733016) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620096835744) (lf 12214845494) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 6510223393) (lf 1103486374122078256) (lf 6510223393) (lf 6510223393)) (lf 3244363))) (node (node (node (lf 1597587) (lf 900818890580885556) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 105561572507676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 7896125307828606435400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973761226) (lf 114358605185036) (lf 15973761226) (lf 15973761226))) (node (node (lf 81605370723245044590002182) (lf 963886877550231636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 7084369478396991160372) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 9150593983432754987092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 122056797306916) (lf 2105533) (lf 2105533))) (node (node (lf 47832447000599) (lf 6715389545532692463640) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 1035927976698921014) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 16442818572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 127558247841886) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1026930672914726970) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1103492972131467326) (lf 6913040483) (lf 6913040483)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 1026920779659116598) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 1035951066443415580) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 8412697192288196706376) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 104463671476246) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1026938369496236043) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 7527136372163099492404) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 125358687682646) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 855775193363628070) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 8265042165009354391606) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 1103492970118201376) (lf 14832853205) (lf 14832853205)) (node (lf 3473717) (lf 8781650082664010203198) (lf 3473717) (lf 3473717))) (node (node (lf 123705863905425) (lf 123155503644696) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311429) (lf 14630469690) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 82472499068936) (lf 57731139018789) (lf 57731139018789)) (lf 3342697))) (node (node (node (lf 9740205143287027277830) (lf 475147) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452195) (lf 100067101294636) (lf 11745452195) (lf 11745452195)) (node (lf 990904631520952460) (lf 116561923440716) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1108019663920054450) (lf 10335338522) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456905) (lf 15033171979) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 918833288486420532) (lf 3959873587) (lf 3959873587)) (node (lf 135254830145746) (lf 14630764634) (lf 135254830145746) (lf 135254830145746)) (node (lf 3211535) (lf 104465416306736) (lf 3211535) (lf 3211535))) (node (node (lf 86871821664394) (lf 918817891968040984) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356162593) (lf 117659958689846) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 1103478676869480486) (lf 123710025195727) (lf 123710025195727)) (lf 3522881)) (node (node (lf 12013838499) (lf 918833285130780700) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 107761266884616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 105557411463179) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 125351036928028) (lf 11611185285) (lf 11611185285)) (node (lf 99135754491495030974873608) (lf 123158187999296) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257893) (lf 8560226073697495678984) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123812) (lf 8265105209906579554348) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 8265105231896812109908) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 122056528871456) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670931) (lf 774702701744455704) (lf 14295670931) (lf 14295670931)) (node (lf 11437512784544503578646) (lf 1026919679543509044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704851481) (lf 1103473177297993736) (lf 5704851481) (lf 5704851481)) (node (lf 3178785) (lf 130855037943876) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 8412616101106624823320) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 954868679756480570) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 1103503966308384816) (lf 141302345490641) (lf 141302345490641)) (lf 3260753))) (node (node (node (lf 872488965) (lf 1026919680147488820) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 1117002666804314140) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 8265096218100487585864) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857051963562) (lf 8560145011103226118156) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433745) (lf 1026937269984591883) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 1026937271729553492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140753864720572) (lf 8560145024297365651492) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 100615582834835) (lf 100615582834835)) (node (lf 32439015923739) (lf 7527136373262611120182) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 1103509461450686476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 7674728344649111994430) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732817) (lf 8265105198911463276568) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571876035) (lf 1008918473160097850) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1103509465208782916) (lf 15369789603) (lf 15369789603)) (lf 3244383))) (node (node (node (lf 73735) (lf 100064618856502) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 15301640220) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167947789) (lf 9150593976835685220424) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 122055857782806) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 14362001419) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 8412580087702768582708) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647172) (lf 1035945570495938646) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178761) (lf 8781505954281794551846) (lf 3178761) (lf 3178761))) (node (node (lf 2214797321) (lf 9150395792063801491480) (lf 2214797321) (lf 2214797321)) (node (lf 69823350956087) (lf 7822338321638029361206) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 1103473179177041956) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 1044942872669372484) (lf 3408183) (lf 3408183))) (node (node (lf 1008894837821472912) (lf 1026904286380720152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 123153758814266) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 84671522357256) (lf 125909316706469) (lf 125909316706469)) (lf 3342703))) (node (node (node (lf 10268844169) (lf 900825483422728199) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 94566456180780) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 117661435084876) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 127553684439066) (lf 2007221) (lf 2007221))) (node (node (lf 14027202705) (lf 123153758814219) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8412670159695316156468) (lf 12282388643) (lf 12282388643)) (node (lf 135254830145686) (lf 1026943868799320160) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326223) (lf 127555160834096) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 10201022488) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 9150566945342316298294) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245099727) (lf 1103492970520854566) (lf 122610245099727) (lf 122610245099727)) (lf 3227973)) (node (node (lf 15235080355) (lf 1026919677798285340) (lf 15235080355) (lf 15235080355)) (node (lf 5436416071) (lf 8412634137495366893632) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526567) (lf 122054918258696) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 229387) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 918839882200645660) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 125357211287616) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016101) (lf 91268860657676) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552868493) (lf 954875276826345483) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580074636) (lf 8412724198492798189612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858317001) (lf 9150548947436481200212) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956300009) (lf 7674701306558673305632) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295670917) (lf 918817891967795224) (lf 14295670917) (lf 14295670917)) (node (lf 100617327796375) (lf 12080627764) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967193) (lf 1103489669972656136) (lf 8120967193) (lf 8120967193)) (node (lf 3326241) (lf 15570108486) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 7822338305145354944536) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1035933474257109050) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 2007110) (lf 141302345375905) (lf 141302345375905)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 98965107228724) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 1117004865827602460) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 954873080621727816) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 84672461881366) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 900818886352912436) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 14228111444) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 107763280150566) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782161559) (lf 94568200896536) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 8265006136212335362102) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 1103509462121775126) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 936853181466984510) (lf 3178801) (lf 3178801))) (node (node (lf 87046200935750735069642768) (lf 9150548914451132366872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747322053) (lf 963886874261880890) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859779) (lf 134705744511046) (lf 1859779) (lf 1859779)) (lf 3440993))) (node (node (node (lf 1122439) (lf 109960491499578) (lf 1122439) (lf 1122439)) (node (lf 127555161342088) (lf 16643981340) (lf 127555161342088) (lf 127555161342088)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 8191210135125922136086) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 117656200593419) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 7822320306140008218676) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 104465013653546) (lf 3293449) (lf 3293449))) (node (node (lf 10805780617) (lf 7379517368183718068248) (lf 10805780617) (lf 10805780617)) (node (lf 106115691372703) (lf 918834387998048310) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 1103486373316771876) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 1044957166320730182) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453030032) (lf 10201579544) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 56630151028807) (lf 15435874362) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 90169080578056) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424627))) (node (node (node (lf 7379382255801213173892) (lf 981890277923356683) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703013) (lf 7822320301741961707564) (lf 3288703013) (lf 3288703013)) (node (lf 6375989323) (lf 8412724216084984234060) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 8560145018799807512602) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 15301640203) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 117659824472116) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120885333) (lf 15033417824) (lf 8120885333) (lf 8120885333)) (node (lf 3277079) (lf 107764890763326) (lf 3277079) (lf 3277079))) (node (node (lf 156132597514252) (lf 7822284261949826400280) (lf 156132597514252) (lf 156132597514252)) (node (lf 141300197744801) (lf 9150593966940080570422) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926708973726) (lf 16443064362) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227975)) (node (node (lf 1351717) (lf 100059450884124) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 8043735284817523802176) (lf 4899528713) (lf 4899528713)) (node (lf 1071984270166999206) (lf 855758700689211400) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p35885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f401e8096a1a300bc1ed50cf8116069486050cd820600ca865c19b0199432601883daa18f04f427a4f7d80923df2849d09317bd431613e86f381aa4092117c05b045d02be37980aea18713945b950c181ee284624580cc8e4f1c9c04d49ff93fe0d5c50850bf85ba033285ac77b0dad1bd60ea85a48c8f02bc37a87bb0faa1ae432346ef815e1e3437750278556409a823c77d0f1b1fcc3c6477f811a0adc06646f1815e411c09946ed815e1bb437887f10fca1b5c3bf90b507c542f6190836aa177018c15c80cca173101c24c406f80de42de83581c2a16b002403550b386de2872858c3110e5d42be01b809aa15b1b6c39b50a988ea015c1cb90a8a157015c854c3fb07c9429e3c8849a8def1bdc05750a5815e1bb43f886d700d5428e02b815102653e162c68f84a1431b6c3ca509f8dda02ba814d029045d1f763fa87dd0cb1413e02b904e8e871b6c3a1509d81b2426e02b806ea09f00e403342d786de0b5a818c58d09391cbe02b904f0f761cbc116800f000e40c2827c0570dbe1c048275035815e40d40e1473b8f761cea84cc1a706551dde3f287768f0b1d943c247278e4e02ba84bc6ef015d3e16057849d1f0a1bb284ad06b0379424e5c483591a15424636d86e6a11f03f40984265866a0992846c55d19ed422e15d8366a1130214132508786a20dc2842c7fb0ebb1fd43ae47398fa61ce2841c73b0f761baa819c08901d20a44819508183a216aa83fc7eb0ed541f633d869ca0f71fec3d6c7f50f591fae3f687ea9f831bd4057479b8fea1e6a3adc2eb06011cce3998fc105a11b561b886d50eb541e6121832aa0ef1a142b186bea0eb0bac17f5073a0de0e3a838c2ef06b20cea837c0e720411fde3fc87f7201d41a624680cc8da30394368503785d641a239ac267015e40dc39a506d8fe21cca395c7e50e5541ae38d86db8fca1b6a834c2ff0d4a0cea833c7f90eb54196064836aa0c7402c34e504b8e6a412c1694fb7808a3eda82ad00d0d391b963f986e48e53021402d81e720aa099c39490618fe61cd282fc05b20a9410e04480eb01451e0e0c28179015e0264393c6ed0fe21b8a368c0890086028a366c7270e5e1b3436886d70f06410a82ec6f1015d410e821806aa0b71f943bf50598e5e1eec3c150578e8e0b4a82ac1e7045d414e05786ed0d9a1cfc169505181fa4112827c067000a04c2826c09705a21b94825c7f30e81412604784890199411682280ae8dfb1f9437e50478dfa1f9437850458de63ec409847478da21d1a821c00907c9410623183a28df31fc437c502181124082811c067015e408c36b503f8fa61c1a816d02d0e4d40f60c68130a0770b1419750398fe21c9a3bdc7f10ef540de3f986eea06b408c38b5033809a028a396c10102891bfe37f87d30e5940c60988067205f1be4816c7f10dad40ae368872ea0531cbc05786d10de905ce045817282ef022c0bb502783ce08b20bbc10902ed409616880af0e7e408e3f886eca043012c051501f816a407605b836aa03708747e64f6f811605da1b2c67b1edd0d8e1b280c706c53fce33a83bf0aae1372352cff30eb507de33a86a483eb07d40fb866ea03301dc0b050178676195c299501588aa1642809c13f065d40460b2817aa01f19ec35f4fdf9fbe1d6a806c30120171fa43a5c7f50e951b4e3f586d30ed60dc2804c1ab06ce032c2c150078d223fa2802c6570601400e7d580328dab1b543b35001897a14ca7ffc6870d7d3ff60dd83729ff70dcc18b8ff98ece1d563fc87549fef06e41b9474d8e9a0dcc369876a9feb1fdc7f9c7f90e913fc617483009fdf01f42144fed825e0c5a7f5c68f1fd31b147f3c6710d491f7e3ef86588f3b1fb43ce47ab8f561fe43864fe581ea0e3a7f1c7b10f861d827f0c7f90f553f7e3fc87e69fbb1b4c3ac83169fb71c447ecc7ed0e993f5e1608270896f154421d8468895b12b405c84b68bb719cc2ed4fd58d0e0d5c18a4fd3803600bc1ea428983da0a241384fd18d5a1ad42a981d903ae06741c34fcf861204140904fcd8cee0d041864fcb82b23f2608081209f8f321c7e2cc8f0c123232354c6c30d51383e7dc8e1707fa383a7e1c2d30e4e3f063f8873e9f7f02d405c85809f7b0d0c35b4fbb817203240eb4fb9881e0fdc7094fb780be03b40af807e9f6b0024002800108ee0fdc27383e302663ece3c08fb18fa61bfa7d7c19f0b013eb605f80c500653eae0f781f10cdd3ea6347857a9f4f124c0664fa5820e134a7d1c55508d93e86331866909e53e7e245819f0af93e7636286a89f371a3435347b58fe21ed27ccc1591f2f04040914f958aaa11c20efc0b30182076a0ecc1df016a07627c9c6710d513e462cc8f8f891612d27c6c0c703b53e2e1c08f8981e60b927c3c4990ef63e163f88790841f044c10780329f070af432644f789ee1994278459f8b3e167435b45938b2e164c35b4f81891612d405a85809eff19dc10e85e29ef7067c0ea81d70d8e165435b457f811e0e647bd457b8afe03242bd4f7d80be03c420d807e9ef7116424484429ef3132c266866d0cbe0c34112c225042600ca7bbc1f304e13dd62aa86b69ee7128c25580cc9ee319ec30086050c0e18fc7b7c69d0d7a1f9c7b6c7f90fed05c608881709ed73dac65684ff19953dae282851119393da626284c700653d9e177834b06713d960f982bf0481) (ReplayFast.packedGroup 6 0x472e2a984dca39313242a2412b820605ba092c12b003604928e3c3c10bb5471626e86690bb5470e2618ff2a383130c26e51bf892619321eec61f0d450f4e1e9801f07b946f6027845f23770e641ea51b98cd617828dbc43b22a914e62b28538a36b0d4419e51b38d2e13e28d8c697065946be36385a0a35b0ba41ab8316a35719a42ee85db00aa0e6c1ea51a986821ada8d3c3cb0bc146962e08032a3471d7c8d0cfd90eb5467e34b813f065946762d9862ea337154421d8542a3331a5c09f84f2a32f0f142ed51958b6e00ca8c9c5610a69464603e842aa31f0b041b3518d8eea1e4a8c5c5b70b6a00ca8c4c4c30a85461e33986b6a30b06bc2d25183a0fe0dca8c0c21d061945fe833870ca2fb16cc2ee517b85d60cfa8bcc2df070d45de0418081037205f28bac4bd0a6d45ce04384810f1545c604480e7019945be2a88548a2db013c05250e181ea4382712c0dd01a2036c712516b872e10048b4c3e522cf42d40355165833e03d450851638076036c206806aa2c316e4317515f80760fd41f2915da16a01a28adc043014916a60d0810902dd05c629f81708b4716a435685a2a21b025c88681bea2b3043c0b751579f3a1aa40ed5155899215342b68542a2a7040c8a8c19902dd04460b781730222150a825c27520950a468a6906f00960a4c14881d9223619d42cf514f807201aa86dc5c121b545361c080f320de012c14880a52236155c33a8382a2970dec0ea5149818e07528a3c3bf08d1451615d82e49f3f0c447cf86ff0459394e7298f0287070e0c1c086b6a287130426e502da05a08b28a0c6630d4544fe178830ca27b11e43c5513b81d2408289cc061034e033289bc037080e114c89ac0692267424404c513183520512897c2bd05c944b67fc8370a25716cc2ed512982b20752893c2df0da1432e03090caa24b0344891c03700cd4486079859f095d447e2ab86b6a23b0aec0d590c09f4f06ac7d3472383ca099c3918204a237048c09581050619446632691178b7218d288ac4c11fe5444e2c78498a2230e4c1f1510f8202053286fc1a700c2437a886c6e50e31442e81883d8a12b00dc0bc9094a213124c8725107854a17a43224fa785923e9a882c5b30c69440e2dc8600a203426c8508498a1ff0bac19c50fd88a6026287dc09720ae1baa87cc2ff0e961da41b850f78b1e06fa87ac0b7016a0d9a232c0eb08ca0292879c03107ad429e3c590a6a1e300b411350ef9f56089a876c6db00d543ae06d84111c1d43a62ec825ea1cf1b3c3a450e585921932871c59f03b543862cc81daa18b069c85cc101028942be0838ff2a15b01340738295014542ae36d909aa1471b6c0334733810a09d40f28732a13f03d40eb505989c60f8a826d0ad00d5412e15181e52096099a818c39d073619ba814c1910f153ee6033902f2079383e23d849a8ff31d543a447238e461cda3f8c2a501aa00f413e87f08feb051c198c69706550ca6194866706611fce82c83e480df015c037473385461cca3f8c08120991fb604090c48e4f020439347e580b640a23c1c0d30f051b3602e86cc841f04641074265810a09923f1c0dd21711f8623c903085af0a9c16b47df8c0e383a3ecc18721451f5e23b90aa8fab0204857472985561ca23e9c4111f7101ae02b806a80cf015c033406d80ae01b2034c05700d1059e0418166845b016c116409b8102026a133c08504cd05a6041816887cf01741f343e580ba0f9204bc081012d10c6043843087c701741f143eb80ba0faa1f4c05d07d108c602d823082670164099413580b204d2098c059026110be043842e8133020404c409d81020272350c6710d411f2e3f687de8f871fb43e547598fda1d62387c7f50e1d1e963f287a48e471f94391478b8fe2427a365c7f10d951dc63f8878a8edf1dc43b747638ee21d8a3a9c7710ea51c563b887148f831f0c3e047b18f861ec23cfc7c30f3d1e263e187888e271f0c38947878fb21e1a3e3c7d90f8d1b3e3fc86ce8ecb1d943eb47cf8eca1f3a3dec7650f791ea63b287a88f331d943cc47798eca1de23ddc7bb0fa91c963dd87248f731f4c3dc47a78fa61e9a38ec7d30e3900563f980148eeb1fcc3ba47218fe61c8232cc7e30cb11f6e3f086588d9f1f6c32c40158d9e0052365c6cb0029425606c80572129409e02d9026a07b03f402c903c83ef1a3c0fb4fd7811a3f5a354c6710d513e6e3388f9a9f9f01447e74289811a0a227cec6711f393e4607a8f908887023c22140ab811202aa053c089014d177633985dc8483018c1204271811a09c27bbc08d1eed05160308144829701840a5414d80c2053203fc05f00fd029604480a48147022405140a9811202a20a4c0610291051e03081468bc719cc2f145df8ce6177a2f0c6730bc1137633a84dc861b19dc18646a38ce21a8a353c6710d4d05c6045817082df022c0b74175811605d27b2c0631ec9437e16490688e671ccc13350dd82ae06fa84ad09500cd1cb60cd806102b21cb2037c58f082201ba86dc5bf0065423e36486b68d431a3c35042d5854e037c16a4f9f831e016c188908e8e0f16647cf42d586de0b520b5c08302d509a60cf858482d705ac3838268a1b316042c1873989921522383c7390e0d435e07a84b0871b1ab435a8386870b0e3435783849ca73b0c1888e528e0b1fc438250d5891a11b2869c08101aa)) (q (ReplayFast.packedGroup 6 0x3aac7708e2b1cde00e40f182ab01a23ee47cf830f240d206e357855b22ba0fb406280c30166018402f8021002e37c46e784e9096a16947c5881b068a04a493c915310ca23140b28dd6a5a3165c2ad915d07da0314059806100be203c9728df11b9e346c25a859f02c24b446ed52e5901e156c8ae83ed018a02cc030805f096a0ffc7288d9f09ca0554405859f02c1203e407922787fe489a3dfc40b082a3d5a2cbc59707fe1efa950c021002e0d1409047bf8b2e1efc913c4111e35417e155905e8f7f1efc78e859900c2017c0b092a110213b7634b92269ba7030c06083609027098c7b345978b2e203a3fbc7f720f9203e02f88099be20fdc6fa45978f7e374c031806100be165c2cc8df11bce373c6ed81611dba0ff4968922b102a204c33d907d0a2a1f9c4048f6d25961aec2f6880ea5c7384c1f88e0ca5c30a940f1827d0e4e026c1ef86e70e5608ba96fcd2107e2347a96ec153030e070a96dc68125b3418c7f852d78042005c0944de984f237a26e9d15d1ba623523dfc7bf11d94b563a58ff0a5a7104420a8f5ca5a3054c273880aa5931e0482d8fb120ba002c09947bf8b0e4b247b1806100be146c28e87bf102606bc0b047bf8a36143c28e8503102622f446c811d255a20f434b88550b221efc7f84783890a0acc041803d0f054b3e334866309e94b3615890b0a5971a4c95646038e960c122ffc6030cc617fa964c05f07ee10446f852c79dc209dc77852c58cf61aea961c43b0c5d4b061a8900ea57f0e5c2175219831a486295ad2b51be14af63118896a2d31d343ad40078026001c8b452bb807601a495cc3b10eea1b6295bc55123514ad61fd84071e194ace36b877b07c54ac6348926ca1f30ba487c515f8726457a957c68f2559439e87382fe8e871d0c1694f61818a030403085831ec21602956c0612449374e030805f1ba6139c7084f6380be3d8c6fb8f6300c213dc0318f1d1cae3b1c1ff84e711264aac34688d30bd6188c79752ab8c461a9a7b1c0c5018201842c185810d1e3d8626484f49dbb3b74030805f1ebf054c6e74edd80be376a76dc1511d2d3b667af8edb1db2179c76e4f5f9ec63d7c2f48f609ec717ac2f68f629e633c742f68f30a553030c060806300c20ca4348926d06cd4a9e1ab8fff254b0dc4951c76f10011efe7ec87bea543018402f8e511be20544749529f844246e68dc830ca53b1b743c083fb07c6002403447e5854a1f92366c6cd045d3fee0c6818f1ff54a6e1c983f107c54a660f19297856608ba94ac3e5015a08ba876c49921da1e52949c04301ca01fa3c7c7770f1d42f616290bca113117c81fc39908851c2615480d520b9059e19a82770e12059c002800f21111c26384903f0e761ba41328007012d42261519088a52301640ca8fc0a51f039c051528d89960e861d0866ea51702cc058839900a600ca944c159028d4a1e1e880510bc14a162d0915d1ee54a0e646863d15514a0607a85a48f571d843d8853282fb1eac0be527f898249f634b866ea4f71b1c7de5279898616648a98544a4ef06748f65275887611ba931c5b124c546ee2ee85db00aa46ea939c69709dd49c61db83c90065434600d90d0a22f0d5c1b94f17811e023488b4dfb9e2e37ec1fa8f20a4df1a34936c6c50d4549ae044808d04420a72934cee71c6609dc77b5267811e02343318634a4cb19947f352638c2a176a930d26108d542560c29094a4c302fc05884b4a47302fc058808f011248e292fc1d1071d497625285aaa4a701f40b047db811e0234882808900560064929479f8f3e1f6a92dc63f0d79496603e92578c36109a92ac08f011a4412929c46f08da12941ec52518d2613d2927c35906c94926047808b0a9e49227f6c68b1fd9493633a86b68f431d4c3d0524b8112023414d524989861522923c089011a0a722f8c5f10cdd48ee1a2923aa48b023405f80bd011e490e88c8632a48300dc8b5c47d22d548fe04680890d6a0b7c14d523d8d6a1ab43968388a477085414e4fdd9fba1ff28d4c677235148e625a846ca46f0ffc7375235804e006433b8675025148ce2b08532a46300dc03490910fa948be34082ef06021fe418b522d8d020bbc1a58ffaa4571a3c7f352298f961ff28e9c34323a521b635a838e90c7218c31c886ca44f04fc912c4c109e9488e3a5828106094886355921f83f207ec337521d8b0602d4259521b81ee12ca240c481072e17b41f5521981fa1bc290bc08708fe1e2a90ac1550269484e0d1816ea4231a0c35e520f81e648360cf80cca4170adc141920983da09c2903ce931de23c040ce920585760dec1b04337866e1f72901c02f23c63da40915201808e01fa631c60f18c547fe31d8d06a3fb18343048c5ca3f734148fcc63b15551fde3fb87e6a2bb018427b507ba2ba0f8a731d07b0a65398629387a90dc1392e7308e630bd2392a18cc47707f6459c1f443138626194c18c51f7806e112c04c51f58a5e10ba844c27721111cf63b2873ca113025c8419088a3e71b0c35b51f1a142126a8f7d091012d47b604682c1019947ae15d8368a3d306741b451e78ed20dca378c0590de1479602a8032a3c716ec34a866ea3c30a8c0f2827504cd477e24285e707c947760d081090299476e3488fe6a3b33f643b551d785760daa8eac4931f05474e16f838ea3a3085418651cf8d8a1ada8e6c5530d6d) (q (ReplayFast.packedGroup 6 0x4fe62478582a6cb0094402532fa7f64cbc9b293f8a7fb017c0b053fba7fe4ff49fd53ff992e32bc2848c36a7fb13fc28a8c42a7f7315c27e8ccca7f3327c2818c3ca7ef19ec340867d17154fd62db820d0bc14fce28f85050a36264a9f8d3f10a1a148462153f1932a14244db53ef817215f274fce9f1e8e163c7504e9f8b16162474f53ed8b6e07f29f5c6210bb5414602c9050a00b401429953e984a21782952d2a50d794f9e2b292c4a4c70f1493153e58c321a8a937c61924dd4f8e30c8f9aa6cf1b4421251c184fe4e1a7adc54f23813d6626093669c2b3d647ad83f51c294f860da817a9987158466153df83664da27a9c5650ac23332204c40f08120ff47a947c38aca33222f7c7c30bdd4f762a784c309ba4f6e1cc93d980a60f5a9ebc5b7041a17729eac6930cdd4f4e0dc91168da71b4c34e50f986ae43e29c1d38309dd4f4602a83d8a79f06e49b453cd8a222dea9e5c68f0cdd4f2604a8e30a78f196c32e85faa78b180c3f451958bc617741e79194a7871a5419753c1899249ca9dfc695275d4ea633e93a8a77b18fc9be53bb83a216929dcc203270d0e861cf83a0a76f13fc2888cc8a76b124406653b3809a02929d8c4890b414ebe11e8600a6d30d5c9b453ad8c722b3a9d5c26122b60a7a9d4c6090d394e9e80284d6a74b1a4c2fd53a384320a5a9d0c70f0ed14c1e98384f6a73f1d6c18082e916594e760dc81b313954d4e1a1935294670594519539b8c1e2b9299dd33b144d4e660648368a72f194435f50cd811e13741cc90cc9987158c66153958686473a9c9c10302414e468a985a4a5c30354970489b804a226a9c7cc671a16182c683538d82ca45ea9c5c1a306cd4e26017801f024d4e1e1748302a70b129c06651f38ce247ca9c1c6690bf54e062658032a6ff04fc27b537d8d0e0d5c35e537b8d2613ba991d32321fd4de635290fe9fbf0d4483e8fdf21fd4dde3ad9375a01641f29a4d3490ff94dce288851518a94dc6334866309dd4dbe7f8936d9fea1af20bbc1a102ed4dae07a84b4a6d31d347f8533d85be4cf29b3c68f09dd4cb6289932ca6cb141428d8c348fbf133433747d38fbe1f4a9b1c5610fed4d867f891d906e94d7e30787f6a6bb038c853535ba21e05828e7c671239d4d6606381dca6af45ec3529074a6ab0d445e4535385be0a7a9a8c4a50b414d3e30b85dca69b0f3c9a5c2230bc14d263f5907ca68f3f647f85345843217829a1c351206d20be012882ea68308642f14c5f8a1e144462f533f8432177299ec219053d4cee0da8984a67300944485337837205ea99ac61b0bfd4cce0818128a66306e4614532f8a1e144427d8c48a65b143c27d8992a65714144d453298332076a993c2e1053d4c961ac90712647421435e53218b12163c6a9531f835e0d241c5531d8cf61a0455d531b8a1e144457350ed81ba43b20b3c2a702cd4436069910c80df0374037529d81ba4a72384c0810e11437606c90dca43b122c90e431981ba0c6270bc4951c2d026e01e809a802b016c00a47bf87fe1efa93ac55124e949fe33a927e98c7182463150fd81ae43f229cc4bf0a7144de06b913684cb0ab413247e181c21f8216bc0df05ad4bd623a92f4a633069485852eb81d24baa3edc5550fb54a260cd9288a17b069c85e531786ae3ffa98ac0eb014943860cf90e08fab03443ea428985820a22935c34524d54c4e361922a82e306940b84465809611927bbc2bf1eed4c460268226800f17b4003530f810602148bd530d89260b0c066530b80620902984c6231f394c1e939872ca60b19ac30053038cda0cba1f3c39307cd4c0607580a88d9b09d416a4007800e1b3297fc1ab0b014b4e02881289a1b1a2433f86851a193b8607b80f30b45385e1fd8ee08fbf4b4c3ef47d3a5a61f4c70b52d387fe4b4a62dcc5f23fa316a8f7c03723dd456e072915aa5fb0114080815b02454bee2618544a5f3069409552f78b7a00ca97ac395088e10ba979c0f1083e01fa8f7c0d123de019a894c19b01ce44a294fc345253d4bc62df84390c5d4a3600f928d05e20482977c1a706d14bb60f58240a5d70a1c974c04f014546362018453007e035c23b8393231a4a6c3be905b0eea1e541d78513093146362018453007e035c2808507075e463424c52e78a02141c2868caea5cb012420e807e9193075c93d81d4916723244598505115d232628884ff11914b462598422a52f17b494b52cd8cbe196c27c527987de3852903c52b0af942c62a08f6ea147061c06f86f09f7319cc93d4e218102021c7104f9f818202cc0ea4f57832a13a40994eeb8db2019a770cee1080e10347ae4ee19ea6104c7ab4e0783264b326e7c1b105a123562a8846c90cb0acc1558eea901f428c38d4015810a079c00a472f818200840b745978d26180204dc27d01350a3e0f1822c804b0fb406280b3004a005c147880f0b2e11841ea8553095d165e02f8293852637c42058f0c85270ffc1f88dee851f203c1f680c5016612d4149828f0b2e156c8ae80c30182018c030805f07fe3bc47288ec101b606540aa84e5054a1cbc858880b061e3c040b081d106c10a4e2cb855b22ba017c1498df090370ff42048e068527138c46a428f8b2e4b4440786b30d5e0b2c2ad83ed018a030c06080b300c6018440d84b50b4a06bc1c18f8b03aa0a141478293029e454c1ff8e511d82) (ReplayFast.packedGroup 6 0x225488a915d114e16047ad83c50c7223e2427c55709b920de96b8837004a225c34b80c5018244548ae85811eb60f1442482e9109e229480693a8909f18e447e4849909218e44274837818a03048ae85811eb620bc88a83c5106320c431c8836aa7f018c030953d8cd6198c197553b8a9e1ada99ec34326794d462aa9350a53b11dc94e544b8c36512a04dc0d5013553ee2a694faa513040494452038062480a970c05d25c1438e07590e2a08b01648224ffb830a3fea964c05925911fce2f687f3252d41ee203803b00d11f660a8929d07f63ec43ec8011000a41ea90cc083243154e60239002aa6f154c2d5553588a205faa99c0531fa6048aa98c04500fd47461a291d0aa5f176c9eb9270aa5b0d1435b552b80a60f52a94c0f520d1549e80895259fb61d6a8c1d1830d39548e15e920ea86750cca6755218ac23ffaa8fc089011e11baa8ec08b011e1522a8dc14109e954660a0832ea98352dca605517826e0cbaa8ac13f233219b48d855138796176aa88c5b1277d543e2da83bd0bb5059e06a8166aa1b16dc106823505ee07f2a85c66b0cc60cb2a84c5b7041a541e11a81fcaa0b0cbc196823906cd17e62fc866eaa0712f426b55018ab616924adc35112b553fe0d58366a7ff04f40b04b6596ca4ffaa69c5b7042217727a9c053024d331e7a98cc719c55056a698c2c9a1b1a5ca0a4cd79a1a335a8f1c2f123c54db61a8936d20e953f628f8c6ca9f715b48e454f99d6238cc13c8ee6a9ef156c35f54f5879611c2a79c56d0b4953c632986be8fbf1a4c3ef54db811e536a533c35706a2299aa77c351067553b6a5b927ca9d7122c2c154e98cca180293ec4c924f9539e86c8546a9cb0adc15e8630a9c70adc1385427816a509a0d0c1a1028d3bbe7778e2704fa3aa2a70c0550bb543f601f90fca9bf058409f81a706d553760d081090289536e1cc8032a9b304cc005878aa9af0e7c22154c7865e0cac0d3814696cb2d9428d94c68e9b1d3417f5459816a5162a6ac63f0c614fe69fc8548a35b1a1c8d654d397ce0d2c5c854d189ee4cbaa67c35106e55336178927c8feb1fd419454cb81fa428aa64d3870ff246b2a63cb4b169e14445a954a98d2a52dc3375401a9525002a62c2b90bf94fce1a88b24a7e34fcc9f854c3865e0436086866ea9831a5c3ef54bf8bba19ac18654bd85e60bd401954b785ee52daa48c06301865242a5dca851546143c54a54b983520582a5bc2f9006512be24584aea94f529c4c8851f186d529e28c8511132950a61638240a8032e8c1ac8b46a7f73c142c78e8e998f158c6634cafa8024feca148cae867b0d4435f9085067923d647a88e70aba2372658c697099a0be43374c6998d2529c65854b5827e0ca2a59d2730d2e52c6336832a96530d441ab8b28a7ff4ffc5b54c6998d233042878d00a94f14542888c58a8234df4a5386bc975714545d549c386a20ce24bdc34b12f526d64da89c30aca26da996d32d282152be4e4855d138152b66568ccb09fa3152a55cb9706b22ce2a54c357294f0d4459954a5828646caa51c3510672421436054a1981e158460c549f8eb21ff2a4ec105020e19ba5b8c67b16e1526e05c80c903b9526617c832aa92f067c2c15495833a0d9aa49d07506a24de2a48c06101820d9c1944cd78cfa335aa47c5710b454d269a492c4a91b2bfc2848ae4a917336c2848c66a91304fc92954858a1a26baa41d4852906145c2808c48951b32f44ee850119b129fe53f85150a3224d253fca7f0a4224da4d4c5150a4226a249cca8d09fe146449c4a8d951a143449b54878d2617f2a42cc9f1362142c61e5483933613f44df4a9b952a2a6c2808940a90313d489884eea8ff19eca3ec67f19b551ee33d8681171d51e63048b18a8ef1b0c8ed547585ca095aa39c2b704ad51c605b80b506d151be03f82568fe30dbc3f8546d888e43b2a35c25f24020962a34c60b1a11519e36391a8a8cb156c98b5463a89a0c32a30c35706e1517e555820316395176252919096e31a143438b70a8b74a8c35e545981721612664c4a9094203324e5c9cb0a1a3322a2bc5050a3e26e2a2ac5051931514e349866f25ef16ec97b540d8b7a5032a28cacf222a2b32a27c5050a222a32a26c20b043600caa25c695047a16ec30054498c361802a23c6972025511626585bb27a9510e26591e2a88301f4213543f9fc24002a1ec0e30552414aa1dc51909fe26da3d0c7a109ad50e6245857c815f02bc3dc8566a1cf0ba48734e638d0a12fc2b28e630d7d50de2b08563198950d698b8ff5270d26d62b08563136950ce8ec8300a863123c2be5385893e4e12a17c03109a550b631186a0a823504461a85071321504ea098c430a022652a15c0b90b0550a628e8c3ca84f03242575425821a0522a11c0f503ba508606484b2a83f1884a0b541d804a225aa0dc4cb074550667b6925aa82f08742ef5415899619baa09c4fd0a2e26daa08c5030a3a26a2a07d22b188d503611b8600a817091421354098d2a1802a03c01d00620f52919c4bd2465501610f85e2a80350049fd54038a22145428c8994a803144c28b8c56996332c428d8c3ea7ff2dfc2878b52a63708a457dc2e90d020c52573c72d09e12b7e56f8ae71622143c57d4adfa7fe4c6c28d8adea7ff2b8c28a8af496cb2d9428a8b4ea7f727444cd850f136110ce245843308d1)))) (q (q (ReplayFast.packedGroup 6 0x169424083850352018492282dd2181120636385530b4a06a4080806109b2014c33a924d06820d0c1bb8121132e375492292dd06ba0b24162910f10ca137c0198fab224637742408de29bbb00f48698de9012d12066ee8de50902378296ec6c70b4a06a403085ab09160334a6f9458a49b1b1c2a9924ca3531b1c0a7810100a646a40905237a43e09c2738c48f0a8240fa720c48f207d37662a985a492bf14ac7b740938aa61b1c04980d3001605e40d785a525f2257c6eb4dd5a43e3f5a4cbc1ab064a13b49ad495f82f248da4a4c4890961203e40781c2900f0624720480589ce148a049d5810aa61b1c0d785a50916014c0bc80d300160db42c384d525f246a440280930956252440392dd0e361b6c3d28dcd0a46139c6ec4949a5f220140bc80d31baa06a41b684d50e3a1e9c0e185230312137c8878e6d03520d747389138900f05e471f480582f2053c0908101132d024e04986c70aa6034c0058179035e169433a92f9235249ecac0836d0b0e1354ac38dcd0dba1c743d381c3030606240c3852309be39b42a986c70b4a13640298675100a04540b08061221e0c741928e71206246943374805900e560c402896d12923324917835d12bd561e363855301a6002c0bc81af0b4a4be46eb4529872e11f41f240938d8e154c069800b035e169433a92f9235249ec2c384d501264be40bc814f01a614a43d38dd58dba375c6e6c03700d1024e029817901a6048401681010126265e0ab81531b99024e26a9583126a252429483cb01261e9cab489970dba080c0348dd4ab0b02d406484b0ab07263c04a8934ab0306bcabfc6c72a6d293e00d8a4eaafb0bbc19d557b94ca1d6c53a503d834a05ba741c1a9029539c605f92490b09002e0d786c70aa6002c07885aa9c3702140418e1a9cd7175cab44a4f805e0f5a432c031005e0bec818400b835e1b1c2a985a525f2154c36381af149e053c00585ab02b6219470c85530d8e06bc527814f06da161c735818503861c6437285ab0b4a106c0bc9173088a0f2c04e863b14ad39ae0d786c70aa6293c0ad814f001638fa432c46322b508c60bc803d0131003e0ad8e488017154c36381af0b56061c2d2848b0836017c1b6858703861c6c38c87170dfa1cac738903d026a04c426f800b001e55ec1c2824905be0b7425890cf08b239ac11888650bca3e0a432ce6b00b207ec74184e710c939ae2738e6a9d0708b43c58e831cd555ee26c81ab025606ac245917308b215242c25173891612c2738c5530d8e16ac26c85a50916106c02f957b070a06ac92292f914223e9c1508e711cf311642584e7180b215242c284df026603f473891731cf13a0e23e84851d0555ee3c6812d0916106c12482dd0962111422c92451422394cabc839708fa10c2abccec106223c02527cf7d0b5528a634892aa924f293c49381bb14514a6636185aaa1ef038487b41a1821206824c0c0451f91049e02281268e6317a494c87310f9e1842490c981037606e44904981930206d45114a5594aa306c4c681b5145d2956abc8a550366274aabcc1bb037224b2889c3f7222555de9498256aaeb10ec8b75573820205229d8c56f2762150aab8c13f02c155be06d874300d555b616392ecaad711d424d556980aa089aab3c68f0d4d450610e9567061a1abc8a085dcaacf19ac2ee5565822600ca914d2290d7d558e2478442953719b433384f2926f2a6c49e8511126d478e54a8aa30a26250254dc51f0a322a3a49cc93915353bee33b91e29dd3155c2384e399e863bec71c8fd704ee3ba2ab0c2cb04bd557e25a843508dd557613190feaab7071caacc35f0709555e1a0913ea69f16cc9a755558682554e10e913eaaa30b041b545ef8bde1ff2aa7d26f0c3e4ac47b28258aa9b038c23c9024aa970154a6d54c98d0e5322aa4c5ed0bd23c7a7eec6871fba3ffaaa3d16509dd429602b90a4a537120c94d554588ee139c94d4a1181e2017c0d58a10aa8711f41cb83e2a26b102c227913483f709c40fd862ea1bb162c0c590dcaa83042498c52fb86fe0de435b52d18c4245f2835c621201b16cc99f48d98b6618c2459c8b30ed1234e2a792fa918b036c03548a781a245aa2e4c5c90e4522960ff860704b920563428fdd20ed1cbe39788dd106e23b4030805f0a0a141c48a88151fd2077c0b0472f8042005c09480c50182160c41b80630e5e229c7b188a510662364469884d201a2314763500da01e3dc696a87fa91a7018c0308f1d1d8e0ca4a9f83490fee3dc42f588d2914b1cbc45380c50182160c03088a48e5f031406085830986153c397854491eb3fcc47a4837906e077c030805f0042005c0b081209db73fd43ad4903a546533a47ec34b11f123361a8884090f721ec1ab884c9143395c76d8df6912f3c2c2f68f008fe712140f187f2906f20dc450889691671d7447c48a191da141401288930cca0314059805f11663fcc45092d1004a224c1e288cc91f30bac19d48f5878a2284466c6391199231603083111cad22ae06c81bd20d601a2453c8ed11ea158c2b088c4901720542b1880a912f20dc4768025112e3d8c98488930ac6227244bc83711b223b406280c100c2160c44b88a59e3a139c72b4897922a158c46c4895909a158c42b4837a5ae20dc34780c50182226c88a915d115616047ad83c50c72240a41bd2d70d2603140608025106e) (ReplayFast.packedGroup 6 0x37c8ef497b9c7e05e470c495b92b625ec1ab835912d5318e070913c98b7316c6318c64a09f19342488634a05f10d48b04131826240bc827456b8b1a15aab24c5e507d1591e24496468a7714ec7b751a38e8e468ab23c4191cf159161fd9402ac87078c01c9403040a1c9639286dea3bf0aa482e46f188ee061c0a983f709ce477c00686f0a3bf054c1fb91dea593124415e9626a3bf061c27392c8802740e43bd92970026477ab20c5b30bc158fe2588555096941a607b9068ac6b58d409945f9862208b22fbc5f70bf1428685092ec9f0b062c7c2563d88f60ad482e5069857a41a2b1dc0d902ae01a2964d2c907c558e637087990fc158de1f79110ac6b40bc84d56338e061e141f4563189d20fa2b17c0dd214958b60d3814cac5711d41ca8430ac5309241c251a38546468a086c10b02193e1623c8f84a9b31e543c886fd29b1589e02f80ef019958960c482a70f15479681891e4a94f06a40a3540381ba01aa976c0e30939468e13a82d28e7b0abc133873d0c8932be2f6848520b61cac1f28013252d2f8613a87288be7468c47c45f18be617c25c5ccaf170f529ca0185210a3626aa5a1c30d168301440914b2f8a32147c6554a73931a29cc31d8a7694fb2d0c5f0834b171529de5c38c2306962f72539c63b14e329a45a08359173929a61ab83511659299e5a1835706a22cba4c6c98d14d229cc1ac8a7c931b299c538834b14ed25ee4ad897b131925a6976826092b7256c4b454159bb605547214b9ba802505259fcb3f06b22e6a8f1cd1906de3472544c639151124de49b91e2a36352dc8d8562381be412ab10c18709ce04d2b0fc4770b1e0fdc24e5045810a4112b0ec05507b548c60689230ac37012c09455c5809e19cc33a95c4ac33014c09455c587325712ab5c4472ad543263398675003a4322b0bd6170bd217ac6e056179afa179c6ba561587320f62378c6f12592584e00883e2ac2307242d1495d839216924adc95b12b92cae1a883571655583e2c094e7019958360789530a7e7249431c891e98130d5c9f94bcb96da2f1c1a58c0496e72f2c5b9834b1811582e0bc910c9c1b0fec1f78e0cac13007401883d8ac0f06e4808560589824f52873c68121cd240692a8900a4cf08f412f48cb843a4d3a45ac24f085122c645884ff0a22232a458c8b10a0a22d2484c0950301240678b89011212499a91dc089011a48eab01c5570796547ab00c3c52285242630489089ebf3d7c98b55ff811e022423654e7817e02ec047808b29cd57f6044808d0d5e0a72822c2ad20893f8e7f185368bf7199c33585faabf73a3c0a88e4ea8670baca1955f98d221a9aafbc0bd01760d9aaf9c0bd01620b92963c5eb258e38aa933d26712214c163339304a4cf499caf955f58d2257ce30386a6abe3023c0468634abdf05e40df51038f0a440a8bcc34322f157b6018802f05f557ae01784cf22de40f42a1534b87a24d2aaf4c29d2bcf03a405255e5868a085414b545b86a2516ca6748b386a222cca6755e38d621aac2d555e1859218c2aefc49121c9577684887d4abb703b490055d9847a1892aebc6050c494ebe32e865b275d575630489d8aba70fec6df55d1a8f22c52ae7c19d2361365606e80db1b2942ee85d85fc83d3078c0f482feab9b1a048319386ab971dec3d150b5a16a550a4a4c45b01d62522ad4c6b10d5656a406655c783c608be152822ea64318e46404d51a642571c6a855c98ef61dca7c3cf872a85571e2c5858f1b8d571622f83daab37109c214959b2b87118c8b655c18482095aadfc07d084541ee06e907aab7b112c87655bb8d621aacadcc1c92b6f15d42d255b58d621aac0e495b383561692ad8c6812305317e33b86710cea2b7c33994bb040632d462f8cf4ab5f1734a1a55ad8ce219d465e55ab8cb6197c0cf819b09e556a62b99284ab4f19ccad0851913aa568430495a2ab4b144428c89ceab4714644ec55a18ce619d4acfccb30c1232e2acec65b0cbe13bc2458428ab3703ac0728428ab331ac435594af8956073c2d549d3936a52bc4e943338d2a0ccaacbc5b90c6156562ab91ceab27040c98c5591a93a00caac7c67506560cbc0d394c324fe051aac6d16f2b174be42a150f3803a43caac4c04b0155561e07681d6ab07155c1e584dca983530401955238926548aac0c6910d4554ee26494d69ba3015c02c805d1ba107062c681c0aa531a5ca6fc13f09e952c633a953aa6ab158496252dd8d6a0a6a3c7c39508621e3c1d852b989824662951c5532503014c26e524d86b20bbc19c4fc384fa03547e14cd58206041c2a24cbb811a0b0ca944c279e0217ac75e49db99aa276c2808cba973f1994a584b43984e2e7c1ac8b42800f121400351a980760e5422792b92247034403551038312038437b46d59ece0d2c36a4f5fa546445a6f4d2810b411d16603935519b51bae881864c838b1c9437540938e3a1d12005c0d3001607140498de582ae3d7a6f1c02d0241378601583d69bbb00dc04b499781fa04ca38cc5b3132d024e0498929035e034c0e2800b02c11206325826f0c6107162a986c7035e16942d584d900a6024c069800b06da161c33a8061020206a48d481c50e361c6482d86db0dca1204047857f0732536c2b685c1221e52dc3378325070a265ea7290c08903154c36385a503521364240812b0a91120636385530b56)) (q (ReplayFast.packedGroup 6 0x39cc74a803d054a05e487d571191b23e0c14c915b04ad5c3e7b28241058e2362a79c5d50bb209b40fe88d9058e19321eec7c129e61abc34783dca9e71f04b8794f317862f8c28a906b17615c3e1a28b1d15f21444587970ba9f615b4b8554f38f8211141a186b50d5e5c3c52f8c291a1e50cc0d781b929e633f2b87c3432e1e1444b84855b0ada305c67f8edb9db64b02b87d06b09921ad43578c3b0a3632b42b693b12bf55c368388ab6a2a353ec2b691510b4d29de0dc943294e329c453b4f61906e3d82b85c5a909ed1f0635786b527225c242ad87c0ae131ad48e4c4c9239216a42785391a9f615b49c850158c72341a5eec35111f11f0631c834506861f046798a57068a0d0c60f8bdd1629308e2e094ec97bb06e452dd43317b11f0631c8c2317ba296c67b8b1703721d6c3a887130f8240540c046ff98ba146c6794339aafa0ce44cb86ff20bd5c1e085962ca6df0d649b756a3ad4615225c8c10f02e91a2e5b8868b17215c166638cf0ac63045408d8032abdf0614af745f9856217e2b10c4832c611bc607086f0ac3f054cb10560581c2587a706c3f91c1957ae33a9604a75f186c9d74437886e57aa118c0d304615c0e06d909aa76315349d857018cd253a20b3c18f02cd4afe23e92beac57111cb1556ff81ee08aab69c6c72da559c62559670ad071554b41563788ee58da964c08f259126060ad8980890316f424053eb8b664faa735c1f11cd556b6ad095ac9b9b03446e65123806e448a94dc4e32535335e34d8cd6a313153c8c44e1b8102386a951c4c12545450630f9140ab8703acae152038056480a946c697251954e602f9538a9870be4a61543d88f650f2a66c0db22d501be0ab806ea90719dca664cd78cf6335a4c8c99129055bf62aa925c886715442194c4d9882314c2b18c4c92d325a412f56fb81ce45b2a18c5412861400e0289002abdf034caf756f9824204940298f5a932f06344cb4ddd84ee3772b7bc05903263f02b7ac05102415bce027839908be0f5a73cc4891cf14c0e0d191ec8a770694081853a86fb0ddc1be86b6a1f7035487d52b58cca4c0a323c1970c8d382695a83ff07ee0fc470452b5a56a3c6ab78c555094a0f0423456c58d8a5b128abd15726b55bbe30d8feeaddb1d6418a56eb8ac65ba2b31c19f2cc55ba60dc8f5eadcf187c35354058c425012b72c3b509b94e0e3499382adc70f049a0c62126815b8631096a6adbf0864b6ed1a70cd2560ab6dc1b3299d5b6611e83289eeb19cc7ba56d78aa616822efc20d0bbd5b56163825eada7154c9dd56d182ca0d44b5253a386860b7c9d155fb9bd212c42d0541399de0594530502399e2059453143ebabf637b2115c48d0969019e068803700ce1b5c37c877b0102015c0ca84831eae13a48118011026a08ac1f5532d8fea051264bc1192ac930de08582fa986b10ecac684d10246014c02592749383328428c89c0935318d43178993858619324c8c9910a1226a24c8c9910a1a146461a4991932213fc4c949aba65a504c61b89ab0a16325a39ac0850e694c1e98385a295cf2b9c2d256cf89ea0404a404fd584523f52b66c61f25615b2e7438e4902a2379ab64c2572d8f0b1412056c586825b0e18686671fcd5b061b18e8ead7f0594abe4ff99ff20c52b5ec1cd2d555aee264919aa4b71e6c26b464f8b5a193c92d8630ad735944b5bc6692ae95ad63a5875aad6744545ca56b190021afab57d64d0bf941de1a89076ad5b3af47628e871d823aec72482a70de15aae171838e8fb311dc3ec56a9830e06fa344c5af0d12196225bc4c308765632026c5b32ca2590493a804d051612da7bfc6211efd5a9e1e085e2ad4b403c80bc7fb0eba1eb480b56a382de05d40d28542ad4300740168122a29302dc8a45195805a00c4a03919507b15a7e029910a8153039c05455cb8906162c27183e32b96148ab4ed69b08452fc61a5835917e15a6e2448442ad330fd4b4b51f588fe47d2959d64508ee4acab4bd1672a855a5611a9446a703041c9c05629ac520ca280cc1cd20315a4e11c835d2969562e2b984f68e73562c39c5691a31608842f0531580964c52b36c1032cd95a3e073968d80960292809c693047a404c09f968b8cda13d259dcb2916755a2631a829d09224222a34ccc71a01316e62d94690c1e18346815469a8d23412b43c07d2d0b186c13056838cb649eab40c03104e20b0c97845dfa316177aa97c34b036656c2a02d52f27ae462c93894049feb4e1c7fa937cacff1ab4238567d80a2555ab3dc2f1233d4cd611e9334ab731abc35a95b8acf30bc4a2356779e123b9c19a8e76aceb19ec6775673868a085489f507986820bc4aab9079070d59c60e785a2a5cf00bc00f8120993f4b9c64f85190a3e325a9dac08f00c60b1c9da520d811e123c9064c9fa5ce327c666566f894a3e5264fd2e70a26327ab36c1991edd59ae63e863919c959a62b08ccaaccf157466d566599c250dc677543b9eee18c2a18c1a528614cae4ee932b287626aa995c511265526964cf89a10a222692b31cfbb0b055986332866d0659597e2dc85b30c4950566f29414acbb1304ac1565b8aa254b633b952cacb3198c8cb5657888218bab2ac31709ca3ffab29c1ab0b05594621d8634896f028c07584b6ac9f1ab4234904308dd593633586630655592e10c934ea3bf11e40cb878aa27b) (q (ReplayFast.packedGroup 6 0x59d482a497f82024b3a48dc34506862b62156c34318020ab435a86af0b4a0d0c593931306860d1401182ad181a1ad435785a5035e246c5de897f1746549c56d497f8a2a2e4ca938acc92370d0c01182ad0d6a1abc2d281af22ba37a42d09351094613dc09f8139248a0574865898312364dec265897e95db192c8b0497f85b60b44b43491b8d5e1ad42d0834309460d140118c0d123610b42bf953b084e13bc303867912fe1a724c1ce47185925fe25e87e90e961eb429b8a2b02ca37aa48dd37113510ab6011834506861abc2ad82ad1236260c5ff85190a2e303c4b5d42d17d5246e357891b172e2b44510897f02ca0bac9898c030a422e541808be9035e1d243a896fd1fc21c4c5f995350a69246e357896b1236145c576942d143925ae3578b4712d6146428b8ba3169350b45c94b47897a2d1a156c34300463034156813f0d2e2d2425c84f49693377c1a283430ab62d225deca2d0a2a28725a4ca2b168f2b643e5c1650f950ab6011855b068a0d0c5a4931305592cf60b284bd0f952ce60b284bd1c990ab61a2834304e6377c5158b47167a0ab459c4b4786b22d1c6018c9317fd2d1e3438359055a2b4c7b886be8f9714cc8d087ae8b932ef438d42ad897a059429987af0f663f6438a876320e22ba48bd88f9168e0bac0bf82ad0cf60c0c3e5803d0b912d265a48a2f174a2b746088c05097a059429993470f5d39363d5957c9c8f2e8c5168c0f168e05940bd917f20e137ae5918ff11579377e1a18ba099270594b524c8582ca2e52611c0a1078659ba5fed4d709e92f1e05e94b7178d27fe4a589fe815f020c297847f015d0b4610482170065024e06f82d10126070a5dec6fd132d252e4a58bbd145d2fd67e99618978f1a5c81d91b0977b0d645004bb782f247ba593cb270de92e9e26091ca972b05ec388870d1fb23f848024b378d2e489237acde90de92c9e0cd84f6961b13042784aef835e5402576ca21145a146448d4ae9957a41c45574a3b9fb228ea567d4f129dd28ee3ad8ada944b463c14c49a7869655f24bdd39b1639252e1a8834b141d1a8650e850f14490f760dc94ce866b06cca1940238d42252c514897b2e1215b4350869700460f7426483450686537c4d2833513431464a7e497d8d2e13d24bdc6a10d2e13244bd48d5887623524bdd5750b5213d24b0ccfd0a2632f24a5c6a10d2e1324a6f97090ada008c357922b1715247e58689f703722b5a47ed52502f520de2d987f18c3e4cfa391cbc70a222f9a390cf71262d1b062b691c88d430f741a283430d6a1a846158c91171e13248db957519fe29845f28b1f02c606e447e917f02f51a8626486a117422fe45a283592aea466c0b1855b20e242147ff46a18d42156c8e446a18d421fec3a5875d0d8210ec3904701a0ae1c02390cb5d1fe22baa360c4c90a9245540b186c115962cc450c93cf17a51b065ee970c8d434c5c5ae8b3106a21afc360843b0d0618fc8b08b8882d7028409040238046132435a958d0876008e35a87f10d5e4e448a183c7076a1c8c350816b07ba0d141a1891f106e008c1ee84c90d6a54741a283430d660cd44a58721177a28545ca8bb7279e308c593472187ba252c1a1872117ee28ec6459433037231fa390c75b0e923db401183dd09921ad4a8e83430d66170413694ed0c621c8431f85cd192219ec35e936d06b22cda4a5c34506862bbc4f78acf15822ba433d81b928b6170413694d4923f5be466a855b066a247c4a589610eb61d247b692c117ea147c4be496192de147c5db494b934e147c64247f182d61ad49ee87f0923f2ba428f894a8fe3132439c472387ba0d141a186b50d5e181c9c8891f03ee0cd439187f0923f132434b8edd09ea0404b7c47f197fa2b3c9bb8b948e471c8c57789ef15622b045748351037256c2391c721177a2edc59393cf14291c86175937720aa1a045af433595da28fc5dd8bfb190629dc649416b87ba132435a951d0a560d1435986af0b8658047ad83d1077a0f2c3f8814f022a20dc39c802303c216dc10891c9263253b42bb826d123e13b47e5815b03ea0d0c1b1827312c20cd4158827302d50cd67558ea71bbe399c1ff8335174d0ac615882ad1d7105ae39080050072376c6eb8deb03120cd40b547218e4608147458deb0e42036477549619bda3af476f8ea9055600e4391491fa9a613d4928866729e51fc635786b52c023d6c1e583d1068a0f741a186b327225be495081d9005a335408081050206156c2bb85790b6632c4af58363123e5c3ca0a915b1efa01fc10c9331019e3a14b5681531c9a3864727897b0fe2391a48fc97d12c2269c48f96e913413a167468e431d1e3a1c7428e1d054a078c7e185f8a6630b6c170960e906f1324a8e93912c621f0641b92ac87bb1f041ee900ca1f745b414c4f61939e26240dc89288bab33f49988a5e87bb132435a86070d5e0d143e083dd03ee1114b00951d06861acc26e939107a217541de91c90ab63d8487d94ed293a19bc1b1803305ce07e427a88d91f9618fc256971119fa2e346148d0f06ae4feab88d34928f6415458f50fb8d5e1ad41ee87c12c020d0c34b83630992199c9c88345106e1a4c26e83bd0bb254742bb857925f213b4a79963103b25c3c22286b504e612b4b88826b050a0a34b0780cf2d5a43ec7118e2b1c3238bc70e82a50de143ee22a8ead1de6) (ReplayFast.packedGroup 6 0x2c9448d8bae9073580476e939e8f8b25b488a960112de18e44ba47018d6a217c88a960110c50d3e76e834f0b2330245da434f8d6a4454b00888e869b18e45dc433b855a0d1435a833b158e1444561851b157e4454b008ac10c722b2219dc345055a2c3c38088e700460d141a1869b06762b4c0dc834d069e156c4458b0a869f130495c8ab3069648b4ad88373025a181c28d876b09e62b843f586932cb22c149d48b02869b008c1a2833b055a272219dc70111ce0ab4011834506860cec0dc834d0a222b421a6c343068a0ab4473870100460cec1a681b9069e3b74557835915b90d3e1a1834511ce324c56e434d83720d3a19dc16520221c3438a87131fc21f143b6851106762b441a6834f8ac22b721a6c5350b22146c2249450867705941ee837306ea0d2c1a7834d0676156c28d883886770cec95c8aba907314d42c88087089211d40718839214d1c0647382ad00460d141a18701128a25444a9894702ca4cdc389876d07ba2562380c70111ce0ab401183450686147c56a8b0103664044389876d299e2c4a473c2ad068a1ad44fa851b0a2227b44f891152c02239a4e4cb010a222bca19dcafd06a20cec649490ba96e00cc2e0927e91cf27dc31c89ee908300646f0433f867e2174420853490bb10b413191049083158460247ab86a224b2380c345159514ce2bf862e86772bd42b08af2862f124422142ad86760ab4299834b05de1abc35a87ab2626008c26f8345062e1c0418087490e963db43aa90670ed23d9cabe930f20461a1ca199411262e46b48438487055e054ca65470196422c244fd816520e21d843b18713100221745779316862f0cec15685330696008c35786b52626210426f834504e621cc4738317163e242c3ae957d0e0206bc445922d0ab604b427b470192020d2c17784df0b4a16ac2ad85751ee6222c9538fdd0542037c0a98701132d242e35a86af0ed21fec1b98aef2581239e340834b2b621a740d787e90fce16943ae8f6d0ab655f496089fd02ca2c2a18bc27309be0ab419d853310e6239c340834b05de1abc35a834512161484307831713924b042ad85a5035e533c91687690ed61d743ac83390629272658b964b16350c5e17787fb0ffa1d743ac831506720c5a485c27309be0ab419d853310e60d1457248e7868a183457248738d020d2c177922f06021d243a5875520ce1da457d957d06e60dc41528ffb01fa054c06f8701026514ce35786b50f5614cc2ad85a510b31cb427b4533855a14cc19d4721a6d23fc40d787490b4a3db4a324533868a2f943908aca86770ab41a287ab0686008c420931316621abc35a853306a20cec2ad88591db628345bb816510e62f7242ccab313d2324c55c433b8d5e1ad42d281af06a250cc55989e915720594808867b0e1a3db47f090670d7a0cec8da863f0cae098c29b842d0c6514ce5bc8a0f157621640b282eb0eb61d243a88fe120ce1c4c19d917b02f605fc13181af036616944ad855b0a6614d425e842d08a22f2c5af92a3174e045431a83b9234921ce3b087630f6220049cb853290830d1400b802110824abc094482190e6215c460882111ce0d2c59c4841939245742ad83430f560d8c0318021002e0ab41a2812910824ab443988571216245441f867905de0d2c61390549083018402f8345254221040b081af1ebd2106420882b1db621524e4c021002e0d149658128913b00944238f5f1139271e2ba94a49363022414c495786ce5452496c37320fe41f23d5c3430f5656e4328c13f0d2e194248cc34321162892445c35128660dcc3b487670e1e3db4807885d961240444fd47ab90ba0ab4011834506861ad43578acd164e1eac445855b123224b4523851914c5246648c89c913662cf44ac49198366246428c8cf12a4e2c8248ccafd190a32a23d5c85d055a0d141a18023159a2c9c35a86af0f56156c445c5a50dea050c44547ab86a21eac4ab89190a322cdc4f84957961227ec4ab81b3159d1eae76d8b47136224ac4e38165097a1eac5ee4b479db650cc0d98a5e923324646498950966f0d440d98acf1612240c8074acf86a20594808870d1eda419c5674b27a54604840808b369647009c0904acd8d5e48aa517c1252546048242ec87110b92616017801f0251246e8c58acc911f2ee431c8bd890bb1ad4357885d0aea050c2d2888b9536573a42ec85d0d2e0d141a1949111164a8c9738121296e0404a82488b90ba0d14092485d8d2e0d0cadc813f0ca35a2c8cf9447058a0d9a156c343055a246c42e888f0d5e1acc35a8345004607dc951888b06021d243a990670fde26143288b271459194618087530fde1d4438987491fc241f45178c11202205940d785a50ab614cc3289054930b2e9483e8ba2911f0b9c17482eb24fe2c8a445c3430d5e0ab40fb888b1746223c5ce860f0c725acc5c9488b8686008c15686af0d660d140fb891b10ba4a8c3ad874920ce222c4c28b27981e30b40b288f928022b366588a1f9dba04824c2c2ad0d5e0d0c01181f712362174445875b0e92419c4478985222a307c50ec63917f126165f785210c1e18344c28c0b183a404c0b28a7111f1223e303885d267d222e3038343145a222c99f8a269117183c31c8a1d222a287a42ec91b0d5e0d0c15681f7159a240442e888b26ee223a566c5c1055a198c9568ba7073a4a8c4bf80329307))))) (q (q (q (ReplayFast.packedGroup 6 0x2152410c80b104224320efc1df105d208642388110a2223b426a949109fe019e02f806102c2019c41084f710ad2086443882110af21ec46e48218ab606bc2b688211ebe2332033c1af108e0094443806300c2017c6e98e4f1e023af46f688570c0e566c2148e2721c2019c7834857925a56c442b40c3910e030c060830f06ae0da444a484780c2017ca0a814f1f3d20be03093fc804b221c405889b004a018c030884706520d2444888af113a3b74449867f035e018c02f811d105e22961b987690ed61d2c3f58305114a1a7244ec80b108e227444d48af9f3e224244ed339113a4b5a448c06100be224244ed53f00c2018c95a8025290613fc449484780c2017c423889182c250549b24847818202cc0ea8025108e06bc457880b1136221c448915d0ab62272457c80b11361a04443806300be047441782e920aa4d843039560912b018444a84e71c9d224644885150a1222ba448c89309fe2242405c80b2552009495e489580c6018457e480ba83a188c44380c3018202cc031806100be0da4354956711da3d8c44a8b01101607740dd96cb07d60c447214b01aace0304059805f22ad2bf6abc8e5c95eb0f149f54af3a58619a48cd4ae1954a18f46434ad5848e575a569c62f0c6a0b0c91b4ad19c2e383470946a38c3a0f1435186ad23892b3e1b18f00959b1a3cb734ac98cea527426c9002952f0be48cf4a8fa89e2a5c27f8a8e958f112c3ea416782f2059a561cac31c5e038c7114ac381aa035c7794ac18d561acc1c74abf8d5e169255dccfd26e632b255cc023053d2ace0419050955f14f424794d6954f58cc0994a899d2e38c40bc8e74950f05947314a81890a0fa2531c69709ea4b3c3368a559a1a5302523cc9f2655290627284e71e810e7e047839f192d28e62688a3894774e049284a39899e00ca1cfc39f1df5289635c8a549443139c7804a1d88f6127250dc1932089285e2d5819f0b4128562d98a1395da26a2507c4d91f49283630f95809413119c8b64a058b664d12501c07701f3073c07c49fd93fa2fba4ffc5210a1226f219ac9dd17c630a458e83351a1d27f66328c6715ca3f7c5d849fb9ed633f466c84fb197927de2e0826d0c6127d60aa9634900f201c0c6818703263992403c807030a063c7224807900e38f24f8cf650c6127be27f948493db3e84a4349eb811a4c324f4c0832051272627289969337068c8ac474381b61d0c8b1496f81a2001a4b6c0b5019212d24a5c9ff1296286a3e1c7c319ed25ae2b0855d189525662df85c12c61254e33a911e92a352ec54985150a222a024a3c05f008a56424a2c3212d8d13ce26484f292370b04af048e780fa1892431c43f10c522ce23d935c91173bb471d82771df9218e2a6856f0a8d217e1b18f049073139caa1481da2b22e440608551086e52f240ccfb3132d1f1604282a320b91e7607b84b48e47137c9f88c570a0e266a352d2bf208e550a2afd3f1137e312428e8ccc89af138c2728e5c88a311b49748468889b1134644863d154d113631d8a88869f18ec31c8a86867f124481f433b84da1704a8342ad80ee095a14ac4c7024105ae263816a82f708d412e4023959a0cec52f82ad0676008c566855f0d4a05ec5ea8ce302ca1d6c3a4875120ce1c4c19f417b80462b3419d8ced159a0cec0bd816517c505ee352829509aa157c0dc833b00462b340bd87110e1a3f643ce8fe1089a48cc391834f20e911363ad8bd0852b157c0dc833b00462b342268ca7178a059419d8acd0abe2f1414a86a4889b135c2af833b00462b3435281b9089a114226bcacd06761ad426b89790f8a14745d947c5ac0244545ed86391775135e566833b0abe1a9476e84d68d433fe41b9455f855a0d0c60b802306860cec357855f181e07dc5ff850f12d5157e19d834318521abc1a1855f03ee30022afc2ad06861a94357850f0abe1a3c3518b490f1e188c350478f82ca549c3ad858b287e1d222afc33b055a008c1a28343174628b40b2855f200228ec3d746a58d5e48ac352470195a627ac0b28abc8d4b0d1419d8b1c8abf528461644d796664f3c5f34451a86633c2226d5252c0d0f767f886a5134d0d3e25e900122ea135c287855f089a1744020878e867f2f7499b8d00852b22cc660428d851a0a542f091bd0c690cee19d851b0e010cee19d834f055a008c26f83450d6a09cc380833f10e611441ee87c52c02450c88a885f103220e428f93f29033207431c881890bf281431c8a0890731f041da83c7022a242a3e2c75b0e961da450187c51ffa3b7448e47c586a228e21eec75b0e961da43a8871307ba581c62986b52c024454b35445186760d3c19f875b0ea21c4c38080230f8a581c22847c58e02144452244518a221d6c3a5876914820f74654433f8e020d0c19f851117de300419d834f004644543ad87510e261d247f08343143a289c6058bf702ca40440bf858b08a214d219fc02306861c0419d834f0d6a0cfcb008bee867f14443ad874920ce3f841758bff1442059419f4701855a0d0c60b833b069e1d6c3a49067055a008c528870102ca3382380cbdd19fd0d3e1568bd3069e194e2888bc2869f0d0c5d086b5069e146c50991152c02285431c8a16869f146c38086b5068a147c28d87c5022a0ab43e084c109ba014c19d86b3069e3fdc3b4876b0e961fac7f88301060a194c34e85cd1072) (ReplayFast.packedGroup 6 0xe12745c54d0b5616942b88890847f0d7411f8e5d0709399e34a823d1c9a2404303944b1c8601f4334865d178e0972723ce471ccd3a161da8bbc9ccf512c11e86951202181c03e8e4d24ce09741688e5d05ca5164b384e5d8d2a3972732c6752df216e4a4e4e47a89608f434a89010c0e01f412e8e471c9a24349694e5d85760af4b574e4d85f2545a723c675098604545e34e45a0ea47648434e438c0e4efa71ec101065d38eea6194c69c5b24b452a4e298a3e2752711c90d2aad383670b8cf30a3e275476e8e0c9c2f33cc709c511196538362828cce841f0d14178820f0619381e5ce93d49bd7132c5ca4de183a65aaa6efc103024533261ac95210ac2059480b4cbb897a1e843ad4ca9833a40740eb4ae78982154c5734ca783a20e12621c56d09e530262aa85aa96a731342b0856518850ce619c8c64902b159425f8ca88e470d647b690670e463ffa39cc12f10291c8e2ad957d02c6234a19cc339194e2d4c5d88c6716a231744bd8a3519922fbc6e98c510986153c6048cbb18aa141462387390e4532ee2a784c3197530262a789990a1a311c6048c049ba70d640b28cf18b9a40da664d3df133233c46648c5099e305942e693428e7310ec39c4cbbada64be465d854899c7154c93d4cc98986153c08a96a3197710ec9ee4ca9a452171ca1a4ca786722d4c62d811d133214346238c9f8982313e34996ce96a72d445d8833916a6319c51a907d0fee1fa42ad875d2afa058c0b288d318a13026363939094670b7cabb93528673319461d8bb11466319c62e8b5105de0d64604897b23fa3fc428c84ff245e1d243aa9067067130265d88a3318ce2d44177867b20aa2b925f8c6c724bd0ce619c8afa9467319461d8a3309fe4dccb858c4697231b1c2b693ba946731945198bb118ce2d4461d8359068214646288a3526e6266464986c703a220cc1c7855b23ae3b842d285a3019258fa5aac5552a592d4e1ac8c6694672d4c5d8859106c6212c10a91d11d522e442e68e6d1466313a5a9cc650b222d4c3f4875d16a22ec462896bf14692d4e34e907d0d022d525a6cb5309fe2d325c9c6490c96033259acc5b1e1116462c88b350b222fc45c945918b220d2c6048b54992f0b9c8cf417d82fa14da644c8b9053128de2608b94946328dc48e851f1461321666a96f898a70b6c17080cc989737b49188e26989302dc7c64c4181ba45aa616c19b0295307605c80c903a9304629786a4981f099431b4c0b9816303c22584471c51303e78784531c59302e7178f23089e3c42432c86507ad30164cc851f18a9300e3128bff84ba09645f9c0ef00fd2fae15e96d497cf0964b13825c97a357641304b2585c62c92564c1d30b55005e00b8ac893d7005c4f54a63802e298a51cc0171471295600b8a54873f005c1cf4a3b802e28ea4acc01712b1242e00b890a978f005c80142d1802e0b425dec0172c612eee00b8bc6976b005c9814bb3802e325a5d7c0172d212e9600b920c9747005c8ca4b9d802e4e025cbc01725ed2e5600b945296f3005c8244b77802e47925afc0172a952d2600b9068968f005cad44b3d802e52a259bc01723152c9600b90be8e33005c38c4b21802e32ea58dc0172a8d2c4e00b95649617005ca914b09802e5012582c01729b52c0600b94ec9443005ca5e496f802e3322496c017296d245600b9384921b005ca2648f5802e4332476c01724e1237600b92768eff005c3bf48cd802e480a460c017241d22f600b91ec9173005c8b848af802e4592452c0171f4d227600b911c9137005c8674895802e4302107c017041d089600b82249127005c7bc40cd802e0332448c0171ee500ce00b8032910f005c7b4487b8aaa1c8a42bc1b322d10446088854690ab05941ee484d84c618c2425cc5d109318ec5414847805a50ba408c52f18811c8e618863918b9177e30b91ba8abf19bc132c01721b504c600b9462821b1c8c2af40c1802e177a059c3b9109d025eb478063824242bc092406181b604c202fc03d04f2079404b908304c900960808146804304340a34017a83a005c9848024802f018c408806100be50540318021002e211c0128123018202cc0eb855328cd211e00b802100c60482415c2b312dd20861c983ae8e5f0e4c3f940639056018c41088b9023a1cba410c82b108d018e012806100be208403188b9108f23b4288890c907f0884a5f4833868220c636381d1071120be2aa946690570094030805f104307440b047c181fa1f02405c52b08851f06295816883bf087496840c59ea23b5c2f58f448187290472f406787824faa031c11d0f810096423881103be009403180610186019c06292b51dba23d48e540c59016030c03380c500be01840128161035e221c410884d26d22372410c55300c2017cb009115244a13dc33c90e1109210a2062c025023a154c4199601222a20c2033c0c31016524403340c39042031446080c32922212a062c0c5023a20fc061949110550316405867f00be01840128161035e018c17e92d7105e0ca4062885500c239442718e56818b19fc26f80c50182017c8708585084610a48e183c51093181c82a82e91091215642a8063108e017c27384e51be23b0478e90e11e360374703485580c220f65108e4e905f221c031805f06922292405c821101622f402f806102c2202c08e883d035e221ca48891526d2)) (q (ReplayFast.packedGroup 6 0xa5a564cac919714306073829aa17f1a6c19c50af8c7a24fa853d41317c942162d89512a107148428d89cea0ff0ef4834c2f31925415e2ba8ae6946f19d451b5051898202cc5de4b598c7a2d62824c1151f65411e33d86bca08b1534b51503b947205b48b74c998a12145464c50298a9a54b2811c0b7047651aa7eac515196527b6174820327723fd4a1a94c90e9218fc2ad812d0eaa3f544f650178202529a809c0b905c94016170807704c1400ea4e81229c8713347b1497b910e13720bdc17b0c0e16cc99f912b12f60f2c1e28e430c1a2a0c31e8c309c8705ec30385b3267e2404895897b2a1e4f5c72183cb250540068e585e3098a3fe62638fb29fbb18f4575497b82f6181c89585b3267e3fe44bd8cb91526183461d83c10c7a31ba4bdcfdd12f618340bd8607225616cc99f9001078213fc7fd500189fe311a4bdcff91fba25ea7fec63d19213fee54c863d18ed3fe60bd86072a213f767ee817a9fef25dc28c8bc29fcb5694656851f135d3f7634b86731202181c2d9917d225632c499f93d71f662d7c1cd8ad29f67087c10680329f4f07445f8889d8712169444e85aa9f430d7419445b58b6a16dc6494f9f922a10927c6c0b7019612ca716c3bb1c59390e2d883d11c852aee28d8aba9ef3486c7f284b29ee70e0c2d349c78982271a658c6730b6632c2639c63d18e531d628884ff18e93dc6480860711da2cdc2ed4f6986be04ec1944f638d2e546a7a2c927036606e44e64f0fa7660a6a742c9010c0e178c2ee83d1166d10ce2198582993702e406481da935b3a1464d850d13593a1628c84ff1375337e7428f5a953f153435b4a919522144454f47c38f86337a77ed28906513bee2e086309dd707ec3194ee183a254da76fc4c30a9e5a8c08185489daf00941974e6b899215e4a524e67816a50aa732c675098619ba723d2810065390e33a8887167910ae1e38045085532aea2a8caa919b007c46648f5a50223d2649c11f1dd531162ab8c3909ba0ee45de4c39898a2ef2578c583034a15224a7cc4509fe30e24a6c94f129a1434578494f89fe14644a749c1938213fc28689b28f9744e40b045c7835603320bdc69b02f6171c3e58c5b1926182434d8e430c123b7cad14c938f9605ec2e3869b18b6182434d8c931c8732e488a8efa99271824564c51119f11bae1da80328b8f05ec304869b1c861bac62d8cd30b8e3b843048ac88b8f05ec375860919a6171c564c50d13b1171e0bd86eb0c12309434d8c5b159232e408e947917be1824669947f0d36324c67584bf0b8e1fec7a28d0a9927470c77d4ac98dd605ec304897b89fe334a494c89115920332375c17b0dd639ac28689290dd605ec4aa96730c7624fa494c6eb02f6183c34d8e6712f659cc42446eb82f6390c3078e470dd6311c7338e230cea154c31d927b15311bae0bd860f0dd63d44286892882eb040c0ba49298dd60bf434a817b28fe25dc4f78e65138a12fc2e38f6313bd1bae7238e430d8e24a411e869502f6183c3038e4d1dae399c6338bb10dd63c3c6288565192621241a491789c8f24a417e86951c8605ec3078efd188e301c72389bd0366146464e8e65198a549c5e44f518a1a266277ec17b0c1e390c77e82fd0d2a27bc2868e65131227147a889769ec71fec9f3863f26693d4625f817b28fe171c3fd89df1e8b15949604efd847a1a5448086071c9a391c27f8c3b02362e5c9df4929949224a40bd860f1cce28d2494c50d1251171e3a582eb20ea171c3ee4e4382f618247218cf90a0a334a77dc6391f893b6e1da84269c8705ec3078e4318aa14146234e439c863832735caff2ce618ec54c4e5d89fe2be2721c6951202181c11e944b00fa3934933825d1cba0b4472182e501ee3dac33a919109b22f1a721d44b12021a5411e8e4d0c0e01f412e82d1121a499c721964d1cd60d7c99a8b490849388e64e8519137938367068ccb0a1a273a706c51f0a0a26f24f3c63b13cd296e31d8aac82f71a6c4808e0d02f61a5c3e58c5b14ae341c76f8eed0aa613048a192a3076a24b452d8c1f1c4604840a0927318860cb45ec855b1db5296e52b89d50366242c08b8a5b16293b6e76d8ce49ddb32cc28c89d49dbf181c09f807d2ae207440e48edf04720ca4845825e9dbf24043038ede9c47045c7114edb8692324a431cb432d42050453147cb8c0e16e49df43278ada4f0211fc4bf0f9505ee6678eed14ae383411f869b18b63b8460f8ccf1a0e05ec77d41cf876611a20bdcd071c1a08fc34d8c5b00fa24040bd86631db62c54b398aa51dfa08e41938161039e07248a9886301993bf634d8c5b00fa181c12f825d2416594431e8fc69db7383411f869b18b63b8460f8bd906a205ec33186650a9a01f466789010c0e13fc6598f5b022a0ed476d96a3177a156c27184e5046a59c47288f0104be539421f913882f7333c27f869b047e316c03e89010c0e32ccad084c31eb6046c08a83b500662f1c0bd4eed8a1a275211fc23f13aa14346674eeb822e00ca11fceeb1c1a07445ec8607047e333c52b89011a0e3bf47764f0f8a9a5c04b5146eb8bfe12443754efd83a21b1cb7e8e8b190e33942b28c930c7a0d24552834307113bee67285652da22f62775cccf1dd63bb62848c5c9dd7391c7064ee19202181c0e8807d02c204ec76b8edf91223fba76bc35d05ba329a753c1d305c6) (q (ReplayFast.packedGroup 6 0x3c5c0e6922917264bc2051c34104a22fc410a821d0232053c362941d24de5af492280a3245200bc1c885bf1fd252fc1e98213088a4adc4d48fa908e620244b58e250dae1dc42188f249c4b37dc712909aa97f382442552799d820fec7624c338c5610e4af44a85a17e30cc31e8a849c23413c3184e0b9c1649e470854bd858609c2a5dd4ab1f06413c2df8faca96f1f4c19c54ab8c6218cc0478264a9532b4419c54a586821b141c754a180a6400aa48c05307b1427e2cf909ea90b3f341799450a06b034c81a42799d4a387c13c8eb8a8cf3c1c72b83111d8d513ea278f9ca38b47141c45465805e007c0915463816e518a80ed06512da407425a5463818e075aa2bcbf1265d46e68e283848e4b0eec8dc42078e4a081aa2ac69b265d284650885a49daf2d243024c4d85e21a54195835f05e21a5476b4b53868219dc0b0935b071e0e141848325073e442cb27421396be0e6410983d892d72d4c626896b18b1501662a94051469505ea0b8e08a8a7097cb638386a83b1b141a0942f023212b4a0b8fe7017e12243328663245250741d15451ad920e1aa27c2532d894b8e3df92e2a777122c2d24ad1a7762b4420984051bdd513666c8ced0aca343aa21c11f00fd37863638de0a87f41bcb5580a2999b333428e8503137d33364e8850b199950de1a084c7109e0ee408b9227a0d204c2404d2271011504667e851d13b94f561a0821d27aa46e2a00c3cb095908be0f18fc3045d339ea00941097b7158c78e45bd8cd60e8a2ddc5bb0b7a324a5c2ca5917b62e1459c8ce6a85f0d045f886c728ee5b0c12791d6a857125c647541d88c2473aa0bc79d26d60e3aa08cccb19fe1594b3254059762319c5a88cc918a15006a1b96672cc941960659064a7fb06acb2980cb06d54fce07a84b29f2f0c340288f9696831a4c86684f5061a13345a053e59e423b2c2f58f32a7ab176483f8fcca79b0e3c6548386a7834ac434882f12aae1b1483c835f048e3b5a9ddcf2b1bea103478853b98c461aa29b9c68d27c92aee9b98abb1875400631083c520012cde59b892d24fd275ea2c85a28a1b334428689d69373148428489b8a76f01f42528422a767295c0b28ce4a75341bc05184a90b554a3e18686af023259bc94796fc975f0d145d74b67a79a2d9a5d7d26b0232044c5d783bb24514836260884e98db2f0c27f8bc8977f32dc27f8cd097532ea42848bbe98d731b42828c6a993332742848c3a929f037403443c99932253a110c22124d60d1494f830d076e0f24510483f843a01f4310920d04c220fcaf9539dac064e6e1e5958327ea30e29cbc6df0e8e0b629c2cfb3269d4e064d78998a6f708442f0537184c6493253cc1b514f14da62d895eaa6cb0a9caa652b387264aca9b0c66721994d76b0683f51bf14d467b28256a687188410e96a6a6770ae41204c13852e0a7c7b295768b6b469cb0185b4924b24949ce933b18252c6e0658b1aa26b034489a51918c4246428f6c62123d94ce630d93be943b038c50e468b8cfe1a2a842c54d272137760688ddc974700a45d1456b88f215aa82bc0e12109070607081c08fb303643ec49c7938e415a66fd24919bd3b863638ee0a66b15d4b0853318c3a5962507c39b141d10de2a88436a6571b148bc5327863a5c1a986c6852ca91bb602e86ec9c7309cc71c4fc3854a3f0a981d6890c614a36017928c986b154461a4b4385e22d0a97bc05929b122ce15488b2963702fc58d5135807e44d2970c03d25c14ace1fd92b2a5d300ecb4c4ba3803a2e8a25bc551096d4b5e06f962498c7062c631456b831615aa889c4132ba5276e2a8958c935b26b44ed40078566001a842c477222507060c581c0975f49ac5d74719a4aa1c62513c61721092496513892503762932965cf151e3e0fbc795497380a6446a4b8c97109fe14644b9497192e214345df52bd813e4c9a95cd4e907454abe7a18e0507ea3cea956c6930cd61812954c05307b54a86337903109b254aa941d22f239526ce28a852113652aee34d8aba935f145429089aea4ef0bc434a823d065e19dc0a09443121949c6284851519412d8608e8b60a19f00bc867525f806603340e49170a453288491444c7868219b42639233898a04c2917c3b5192548b616f8260856f08dc12c825d03fa0adc03d82e49397515c4e55229962600b4098520f8d5e0a5a8c8c4a5232148360898b08a407341c3048d0aa3fb01f48e251ed8cd60bcc17a88ed282d479660f860918494766aea89d4a35b46b45b451d783a220cc8e2d35b034e05828dec2df042a5a1a8d8caf90a3225528d6c51912cd420636390809c471b1c0e896fc93df27bc7115191878246428d2cb7d0a222da28d0ca5d0c12295a8cfc17b170618245c44a3b86860b7c5f843c38d2624043039441281a0ecc1e18033027228ea8caccb309fe333a8c5cb0f22ff144457c4bcb97862f2c1a894aaa2e304040b0516f85d22cc28b5ce4f02aa37b28b4c17b16d145961df847099875b945de47c399861f0a596d075270e2cb253ecf65052d299e5338a7ca2c718244dc4caba76e32aa8aeccb70a32275a380c70115d1455e0d1812aa23f0f1c1da8a20a23b1304b6750db835613e2867c4cb2901433633682f52901432e0d581a709ed191e24386468dd724043038693022a046ca20940d0dd520fe1a2883e95cf15b45734f0f9e1e) (ReplayFast.packedGroup 6 0x313c52a446b811e02c405f963f08d5313e3348f6304c9218e356964f24724adc4314b538e4a028c178967d0b76155c93f811715a348e4132485986825212392cad1248a2d4c2dd80a306821c94186901b00a2082c3128b8b2452313c12f89692d8e032c21b83851f5e2162627c3410e4a0c3480d8b8b05c601441a08e5b1f011c9605183410cda199c17a82f32902046491484370e4a08743128fa904be25a4b6380c70196313a7d4c0a305ea199c336948102320d04914872505c6396c10e8f818c4a52da392c341294a1c9416e86252199313e1c2858110b12d4e05185bb16a6082c10d86930cee0c245ce8b9502265b3a5a9c8cb01460ce434983411f9a19b433582f505e64f24a408119245213bc21b8f81189e0b7ca718b531c11313e12b8385047606ac1b54ad18b764914a1b45bb81463fac2dd83412aa62b4431285bb0682554cb3984ad0fa6212a568c34105e2028c11e9679278629fc7cb43119caa3c141888ec48b7716ec7f580a28b7716ec62782df05ba12b47d49237219a08741e98ad1150948de2dd8c4f05be0b7492280a3068219dc12886251f9a224c33382f505e648dca4081191fd13ea62dd8c4f05ba12b47d490cd043a52da866cfcd04ba0bcc1204fa9a48a4f5431245bb895a16ec7d488cb07a652a27d4c4ad28ad16ee92280a30b7657ac349811d2199313e7d48c4f095a529410e83d30c4a52a2a52c0a31f9a095c336866705e65b1c9e48384989f3ea492284ad014619dca5280510612082c5ce8b950226313aa52c26128af185c1e99072a7931cb427a53c19f7641941c252e38d5a0e34654838ea0475b1ca2b82409f533ea433381170146130408e94809f53045c08f9245023a028c1a0830d203628dc10586252791218e178867710c527d607e89f49c3316ac2d280f722e5017e0bc805e90372e7408084f88f7f1efc40d92e28157386405583f5080e3cfa70ccf371bfa0fec79a4c4d8b72381a54ad03f135129fe2dc95ea928329fc54a8517128124d601783d8919b555c1b540ab9bfe0fbc70040a38682028c08e80ab28860b8c0768de1294a0432055c0a3015638647d4893500a6233408b95571f9a45f4130924505e6288419c94e305ba0b8c1dc93c0919b24d4051821d04162334420882f283923360558341014624d41059417189a097c7d4811d192616fc46693c92046513e9048634919b16fc01783410cee0bc44668b7706460e141c386c71f7626a2a0bc08f0732324a626c21d1c32028c055893505ba0b8c62692450416014c64983b9005e0ce490593c18fa656146074c4d85ba090c105893500a63134051493581563864051912b126a555c7e6826104ba491433682f306720b741718c9304824f0421e843909622b429e4c25f28a625a4b6386c728ad4f062dc83a2989b04746268117245b482ca5d4fa9842a48b270ccf9d0157028c33b80ab00a63864b2f8fa9022e3f34922866d0cce0bcc83f8b050c4a2b4c16f9161239f17d412b4fa98156028c70c821d248a082c6498399098e189433b83090be2458270cc3410156028c26d91ce931f513c4e740ab814602ac49a95571f9a5904922866d067250dc8e584ad1c1124d60518215043a49142639437239612b4a5f40abad8a028c1a0959524de1b1408e82150436082c1238251278249140558887294a55cc7ad91cb1fce518c7dd8fa90c9a505c4b589351c3237da49ac935131e4f2448e53c1823a4f0293cd2791bcd41ce7048338a06740cc8394ccd823a0436666810ca9a7213cb018886a8af518c1c2544f892e268aa0ec4db077248e46494ccda7e233328dcc55708dd028e1a08677014646e47e686670cd60bd417980452006513ca0e9457265e2fc416e94e32975515e0518341237219dc7e6866b008a199c801944f28ae4c1612a8249260950768dc80a30cee3f3433580450cce400ca278a3b265d46e6051825323723e744c851b9a372028a95bc08f087248a28dcc341049e2fc4a27932e9cb712d405f848d25e248a2051d1b901460d0495b8e5b2aae5a844b98261283a59043124e5b843a086c105821529860a4c4254e19a99605547288e191056396aa65c1551c91530e1e983d907324bc42df94bd0c69530631a8aed04e14ade05192b6a373028c1a082dd2372555cb5089732c824adc120825d2d8a1892a17d62f214a034471752b7a4de26428dcc0a3237226428ebd1d70bd217ac79051d79d82179c76551b984a23e72051c1190146555c9228fcd14420bcc1a091d704c2095ca0e91b9039a071c95b970f0c495076362926f28a1475e08c80a31f9a19ac17a82f305be538c7f48b532aae4914510941d0672475c1cf8e08a83b028cb624fe9ac822c148824b53960a18d2051c20b0682028c5a98bf11fd24cba95bcb930476458421e80cc9fd31b14958926f28a52d4e5a98fe903a24cba7f4cb531fd21b1c9974fe9a2e2058416e82e3042a082c08c83410712069c7eb8fe9105e303c84085a30a9a52aca5d86490b09303e258848d16f202fc6074fe9a65e2d4e10a821d16a6212a792c0dd21352d4ea1783410232028c92292290fa60e7e25696ff25e1028e10a820b043a04641a082510146597c3128b53073e07340e3924524522e4c97883d3297d0e7e1c291b9073e38967eb863496a70d041288bf101460874312821504160464256896d16a6)))) (q (q (ReplayFast.packedGroup 6 0x236e21b855129ce00ca45fc61b0bf522c6640851118dd224e8468ce8899b11841a08893022644fc10580a31686047408c84cd14fa00cc45888bf11e613ec46d4a7d899a0d04449913f041659cc051846100fa29f46f58f771fae408c12f4deb912616fcaaa967312fa243253ec5bf28960b749058e10899b11841a08893022644fc10582f12ce6046405186772cf65a4c7eb84cd1f51224e23081190682491491485bf0062028c03e8a7d042a37ac44983871fae41944be8f791c4a0e64211489380fa224a6f5ca7d1bd60c2410a846102320d049229229014601f433b86c51c720e641d092570d31224e2df82e3048609449058fcd0c6a0e6444984249bd70c24230811906824914914802f0cee37ac10a846102320d0492292290b7e00c4051807d1c724adc1cc904508453f36017803105ba48b253ec0a308c201f41a08fcd05be46f453e82569f9b49147e686670cda118408c8341245216fc01880a300fa19dc56992b70732109c211861b208b3e34420485988824112230c46110b208548624b39997a2e3452f8ced16722f8a862c82f153541e60ca8e7490b3118436380a30cee3f3433686670cd60bcc9229283200601d442c82df20f121661a0913f01465a1442c507988c2491405186771f9a19ac33682f32506199c801807505ba538ca508e1108c23f34051924523da186c212903b894a2432819c66b0cce5122811c251048e406e77e83849f5f108412984229f5311ac5ced5f114a913362dc933888d716fca558fad0c991186230846b099a2e7276dc6631c212e760518a471687188c958446b88c213342358309014619dc5ce83bf1fe619943348e3b048e502a4bec4390c691336230846b06120d0476d8f9706822d0c266897c9db711ac10e82150146445448646378b7e18da71cc5bf0c5e18d4161944e928701ec12f44c7a7f21512230c943098e118452383410d8a4f3270cc5b915da513a263c461248a11ac10580a30682131c64983b525c613724b0c96113b9331e64786391a090eae1d58cbc95370874486494388d6082c922834108c24f343568943042a0c247cb8b41153630d45cec46b043a2d4e10a890c95c33f944ee4a9ba7822a6c2c084f69537031c90492cf1c212a16238890c9287028c64983b5228505466fc8e9902a2396249dc4b3085124be61a890d869e2b82230c46b248a24bc4868215043a0404105821b19260b74128824f014619dc213842907b61164230891520760e0c3dfd4150f7d24c631d8d04925f11ac128824f0436028c0178edb0245224e0178b970bfe4ae424684390965157666394692e0a157466e446b81463f3444983412aae491423580750cda4f3488d86ad223e137244ec399087a12cc21048939f9a11ac16f866b05e64c14445c2dd108309c4708446b81463f34aab82f308d6098412b861b204511ae23580a3068221044b984269083555c16e90cd1f9a0bcc335866d248a028c649911f084a17ec1d1848d0872486a3dfc725125e245c498893d127633244a147258c7627522ebc63b19e6144c659446b85be3f3417982dd04e2028c30d866b1c21084e9fb869c8147084c23580a306823784a98811d17e2093c124825505ba3f3497e92451536562c2ba8be6842711ac05183410cee084caab967d05e21a5c1229679065e01fc0a0820b016204c42df8a548427084c23580a3068219dc922901b043a224c333866b05e6251c3df804520060ef42f04213842611ac0518341042a0b7c7db8feb070a1c949d595e520ca4af486588bc8427028c235884104a6175c105824f008e49141a08fb7173a0e3c1c286ad113a198c3498c5b06722a1408e807702262c4c0ad846b049e011c36880a3219613dc7c7888b07a6084c228488b86920e8c4a8848f117a38e41fb888a950b1a4c33186d12c1a01fc05c833918b64b2c542846d283a5852542d533282e26a244ec46b1082011c92280a304162e743df846b1082011c92280a304162e741278fb7070a431427a484181463fac7e6846b0cce19b47db80a30e4a210412c8385058a42f486d836a90833f3423580450cce19b405180ef00fe1efe0ad84f48e4b3f342358fb70146093412a8625255a0e1416490cb06d5175e347926c88d71c94051869708d61efc2eb834117e248947218b428baf0d040518bf12aae1a5c178867702823e5c2608ba724fe3eac5bb85d7105e21023dfc0a30e4a1a5c23586c70f7e0dec83c47bf8e4a11ac36380a3068219dc8e695710d2e0bc4aab83411f2e090c19747258e4a085423587bf248a1c9402883410d8e0e3c39680a3262608741058b9d24a21894a2947bf8e4a4914235821d1c320dec5a987bf105e0f4a3dfc725248a38641bd8251068211ac10e86c701464c4c44e85550f7e2a1270cc2dd068211ac6f086c701460e2439681cb2b160332392c46b0146386416f87249c333f34333866d06821b1c9e4838e8e4b028c16e872506f638640b0813d119938662358e190e492d4e363943716a53866051915729f60dec7e6866b0cce19b43638677105e2d4c801801f20ca110c5694b538aa63862392c3411f9a11ac333866d0d8e028c9e4838888d7028c7f587252ce611aa2ddcf17189911ae39285bb16a611aa627c089011e4982431c697173a13d2235c0a30d2e0bc41a095530cee59f488595570416218c35b903308d6) (q (ReplayFast.packedGroup 6 0x431c997493ba2b64d423edc071023217d491d9229042a04748e8866b0cda0d04364952d0ab2110431787db127630664d480c9092604ac2a5493b80fa18bc324861b200a24ea3edd1d10cd60d04364952d0ab2110433683d30745052608e8119256e1f6c0a49229041616fc4974b41a45228e401788589627567c65e4ad3973614545e541318c3601f4b43813104b924e6130933b04b90c3649c8149861a046433686670cd6052254dc2450c0117d654d80710bea086c10592b7125e16fc2dc8b13022611ae04680bd08d52a6e54d85f492e70d0453948db91b610dc0138b129273086c10e820b0cee4adc497866b0cc616fcb4f8c4f162524be31a94bd0c5d0e9e1d383a918e117d618682f30cd6199c33680710232044c33b8149121a0c26b208b0515a5052633b92b715a501c60388309277205242fa8215044225cc88d804b2cde4894038830902924ee42fa821512e6446c025966f00ea4744110834106c64d84ab991ed22d517d6497821d0bea1c96392893e8beb24bc2fa8149043a24e44f789308beb0524497821d06820d8c18485f514e645ac1298363168219dc60c4e39a406343a60cc90d0aaa46dc35b84f70ab6166c7848b3923ca46840d98e8e925f0524038830d0cd625cca0f911b00960c24230d66f12190e7e8a48f8904ae098430d824086130c24038846102920d0410e821506c6188cab38a73125e15ec1cf49619fca25824bcc1b503663062184c30908c208741a089791c723d848ec89dc92f3118410a83410612087471c836314e63c244bc91f90c12147c67c4e39829217d45a08a468613118410e821502920d0412983090e4a24da184c1d906123e5c71c4461829201c44b9911b00ea11842134ae18b9a3aa2230c149223601c403a83410c462b8418681d908c250524bcc36303b225e271cc36314e60faa6f5c0c7016a3f324e8c6692be2221a4bcc9251d1d05260a4821b043a08541059245113b324c44380b3121905260388341061a045c336866705e6052444e8553250602ec05f92492bfa25e437a489d80e20c340a4889d2476447a44ec071061a19b40a483410cd64d84ab989d11fe6456c5a9807b05e648ec649889d07452d4e12a829e93a307641b19245282a447c4ad8f5b1bd50ae64e881b913150526038830d0cd605243109196829319b47f9890c82630ae41724071829204c4a98929300e203c45a9911b0416085410e94c31f2a24325a9c14902623edca9880f10b4602e403880b5016238e4105821d1926221c0598b529c730c3408b866d0cce38e451080b312c625e6a40858487df0fbc79d43f387f20fcc79b42f5a0fe2772098d245029225e409891d1042a19b433382f513c252044c8413192f204c48a0821d061a19b433396cf132104c64bc9465029252448de89790bea41cca3281490cee48b400d81310cda489a916c123020e489e4c8859309e148964d1863913a947b65388639239b2d746488359177146f648691818aaa47ca890d141121941fe30789d492f30d040a486770aa641fc8e882150cda0bcc6498e3909ba02cc4f0833912f23074b7d829f224220228abc63916b9278636196c292f30d040a4907f23a219b4333811f0aa61374b679573282a085471c82f3192602cc4b182f5160a19ac1738339260618bc131863f22ae168c2ad89ff131625e4a5189e0a2af570cac28b49053d41fe0a485530682045c08f91ed09ba455c83f83d721e60e741cc9181229209c431a51818292154c08b91ed09ba047c8ab907f07ae0e641ce90f3068246f4ab9941523e6256c1b183392982473283fd07f230147b63369232a37b045c0a4834106c64c4c5d3833922ae327c8de941512b6473662d86251c0a0ffc7a151bda17244c4ac285a2a2af0ee491350cda416097a865c3f51d25303eac284b1019609c4607508d8b0a169a0a4d2450291258e9ee8ede8beb3e5c230d3612ae50e7e6738f06829311848e882f50292199c33694811355052623091d10cda0bcc6498fa9042a199c2fa834106c60bd40ec96cf029215ec086941527c61a9c4ad89d318260e7c1258e9f28ce258a2fad531252603bc14f446188c217d4846821b0246041c4d590c58d1e5b3a846c5f51715411678487bf9e020fe478245f588c2082c64985f50b7e087410583410f7e54c41298245016e0434811868d0c01408e2df88409f5300bc2a784412d451efe017814903b220cc3df45f586821184105821b043a17d231bc0c7016a0b922facc930b7e00bc44381d90cee0c24626866f0d1e0ce462d86250bea3d840a8953101e202dc05c82710c9a18dca0b92ca9ec30d8c0ec895b1ec23a8a4c3cf45130d17d60a280b512da510c3e9446188c226ac230911b008a0d0418682f30cd6199c33681050bea02d47d44fcd85ca57022fac5f51f53051427a45f5818e032413882e50c62098412b85f50c99118618684611c7341fcb204e258c622e167bb825688c30c34179811f170a02dc1388461121932d6673946716fa141c5b74b8586820c341798c9310660d8c65a895b170a37ae2bd8ce993a63c1a65acb8528860d040ec957328292e169b0830c94fb3de47d748cd8ab62ce2419c4411dbd175e5c28cb4899b13342eb8724899b24fc549851315411186335897d14410d061a084cd08c2028c419807d03a205847118a3b17e20b740d38a9b1199) (ReplayFast.packedGroup 6 0x48e41b1826516c229cc5b686d12c1a01fc2368e67087632d46744b6d83b2095ca0a94e505ca399c07b8e9f101226525b1d4e516812cd603886af24562cd25a9c6d12c1a11c259acb63169601c435a83ef24720d041b1834516a645f42d99641079e0eec1798b8b022600cc5b68951166a2cec4d4843b28092db603886b507de48e45b1834516962d4cb2083cf07760d048be82f31716044c01985b316c20d8c4a88b6d166b1b4459a4b6d9676095c3ce880896a72d2c03886b507de48e41a08363068a0ce43128c5b15a62e2c089811904ca2d4c1d981ad04c24abc31780f71cf12d8e5a583ef00e21abc08e85b503ee047c08b862517fe2d867b286b515a252ac1638e10969701c43579373169633349974b538da201dc5a685f529212d3635a955f08e12d2e03886af26e60c1c35a83ef068a2ce43498677269e5a7c1a08b8b023216ec24082371682095c368807708e211bc4b68b78968344ec17280f708e12ce61838a7e87df01c41a2912107dd2cd612a8eee965316a488781a90a8928c65188f3707ee3cd2518c3f108063cfa235c46b04c92736a72825687df01c4183867707de263c8be86170b66590434c92a0931f01c41a2890c87df12b41a0807106c60d145948b39131e0fbc2d9964100a60f54a038399086d0fbe19c862507a60fba4c7cb3916520d0403883450d6a047408f8117166a590492a8e85077a324c4c7941118c9263e59a96410b6645f40ec84ad06c62d2c03f824d081228c45a0898f0a363cfc7688f4b0bda2732518c5210a3e2fb45a88a312a5e2eb25a5c1d9095a0d8c59d8a95239244c48b58b41131e3cfc1ff8e0096834fec4ca4b3b819602e470882e503e6095a59ac3630c4a2cd259cc071068a4d3c4864b2986822e6c2c882f3023a14844ad4afd947215124f0ce9902a63962466cddb21963a4245fd12f28520962453c409225e3f341638256903b58342d548118d864dca3f9c0cb273116f626593ca880b17a42f38ece87e719b42de43ef87de0fcc79a84051e7d0fbe7a183ef1e911f6e07884b28e5f0874b2045fb8b7e17d6b40897c8baf00e4620445797ae306c1a58b80886f26a40658840881302dc05c864c874f108424683a687672fac326901312d108861108b72827b3824129813c874f12cc7c6807b24ae1932143c6870d7a5bb43fe422196760d645948b98842b16bc2e9413d88124b2a038c071023217d48e882150cda199c335811d027a4cfcb25822124d64a7c8a08baf0c0e236c91483991eca46744d483a7091a02e4064849302ea5a34277829f221e09541a082f306c64d6c0d7828707662d347368f071ca6135c40843b3987a2fa4ad88b4a850f0d041b1828707661454a2643b3876639b457e8e530a5e328c1f08c9487672d845b1856516d90e9e60c919c85e72b4c2c841ad9c0a3d241fd8f42827b01c408c85f5027a48ec91491d1042a06b44f0811d257a0d0433392ab0cd619b41b192b71cb64bc49f189a91936124c27782f31d3e52b2179cbcb0b22143ca5642879c063d041fd8f46827b17d410a91d10cce06b44f092ab00e204642fa821511b64744333866b023a06b491d922927c63d941a0836307a612b48f686a7050e18bc220843d027a456c5a9413d84ae0b84704877f027a15ec4b58eb51e823ce47a7872f1da504f609e8bfc850f19ac336862b074506b603881190bea08543ed91d1074e2d54afe922905e619ac95b83b325e206b431289a91272124c250815f0b4506b61a080710bea085408e87db23a20e9c5aa81192bfa48a41d9833915a64bc495b8437103a4af41b18b930392115c143859f02b623340d6459fa39e0982143c21516aa57f491483410cee0ecc19c8ad30cd625f495b84370cce19b41438fa30b2613bca268b3888af0d041b191d116aa072431f833902320854afe92290cee0474335866d08ae056c0d6855b0aea164c822863f0c0e4d249384457839217940b0813d03525844820836324e2229c1b243a780e21f6c1d3807d068217d410a811d23a20bcc33586670cda09cc08c923b11b648a45a091ed0b3e3d9412b95e7198e0fb41b1814f08ae0e6454a862f092613bc2eb44579eca0e441f68363029e0e8c31584571e6a3acc76687f31e79115e1b184568baf175c8ca44579c4e115c625459f868201c42fa91d1042a0e9c3ed923b023248a41798b4123da05d403e827306c6053c33b85e50c365a1c45f84292bce30cc2cf88a70bf52ede31c8c8e914f389c6f68ea91e023c0c01e88a68bf739fc7518e05176e38da2ebc63918950e9e1a080710bea085408e833915a60f4c3ed858723a20bcc1b18119247648a45a081751d6e313c2fd833915a60f4c1b182e1074e458421e9305096202aa1d3c2e106722b4c1e983630c922e4c25896110ab6175c1d38efe9d6f09cc0a7862518b6401449c8eb71cfe3cecb46815f02b6010471b8ea3100e582a2fdc33915a60f4c1b185fb189f0a7c8ad9315015517ee3358667189e181412585fa989f0b8419c8ad30c922e4c25893352c22156c1e4935f24e1236eaf482968fb701c408c85f50fb648ec91491d111b60ece1d9866b0cda4adc1d148db868201c42fa8215023a04643ed833915a64744364952d247648a417988db257a19ac333866d06c64adc97883a308ce0a7c62791d50c4a316c2778ce71e99313e333866d1726))) (q (ReplayFast.packedGroup 6 0x18c47bb826f04ae18dc7c485811d3e16ee67983ef8c762a821cfc19b221d0ade35a86af295d04c60388131043602ac0ef811d0c360d0441f83a7068a38641cc83db08b23fba098c0ab0682077c038834502625a1c07b96ee83bf01c418580ab03be0adc1a080710d5e1ad41d383ef08c20d1402994652d420f6c1cf925c856f01c418583a701560f1c1df82b7068201c435786b507de11849dc83450cee0c1c08b84d9114e263c54242b780e20c2c15b446180f63df429e42b780e20fbc15b80ab074e232c2dc8f170c360d1435a86af068219dc183805328ca5a8409185bb07b6041c2528c35125e10d42f882710c6217dc12c863717cd0ade05583a700e20d141da8f170b72447c917820b056d0fbe05580710d5e0fbc23080ab00e20d140ef89371fca24c2230c3a7015601c41a283bf078a243215bc61b06820adc64943a7874e02ac03886af07df188c7c943b3876618c47bb90cd04b90e9e038834501563dfc1d383ef121a1abcb3790ad2df90fbe1d380ab00e23dfc1a283ef08c114f650b81d50b551186038830708c20e9c0558f7f068a1ad435783410cee1e0c34c8807103a044c08c928f150a00a401885c1167626a433789cd088614f4211863112ba09bc448481dad420e7c81d85aa900f01c41838461074e0d1435a8341023e045c8e58f5b150a19a42628b3b1352273456984428f0701c41838461074e02ac1a286b50d5e0d045d393910f06044c08c928f150a00c42e08b3b2d3a26a23c1d6a112fd1186038834501563dfc1d3878307df1b4423043a781560e9c403881d07de201c34c83a700e20c2c18380ab068a0d0433b8a470226046454280310b822cec33789a91f4a108c4e692c324363892403c3a7100e4bf496780710156201c1d3807d2d4201ec1a083451efe0fbc18586b513ea22fc4b94807868201c41a283ef0616201c00e811912ff2d2c6f586690cc642e427a4807874e01c4185830707de02ac1a286b50682201c0898a850b822cec4d489cd29562b4c7bb82572436108a403d6a1024625fc5a543a780e20c2c18383ef01563dfc1f68341068a1ad48a1811f023a13747ad81d92ae619a44e88175100e1b4403d89f512e608cc8dc83a693eb1b44486841f08e1201e1b188070af650544ad89d31d42397c73e8e0301b229044fa4a8588d62d2a4b9c2690c623ddc12c48a78b8211aa40ec07d148d1e0e92b80aa87df01c418583070156186c1a286b5068219dc78b85b9056e08dc213807d00ea381c5234269a9ca0b9211bc11f12f502ae03883ef046e1e0c055830b04d102ae3c180ab067208744b9478380e202ac1a287832282212a3c1c0ab0e5e0ce2055c0ab061601c22fdcb051f4502ae1f7881d046e02ac0388269a2820d142fd9141068a1abc1a0811d04d23f9c3318783229238447c58b848f071ad435785ab0b4a122c4d4857f08b24f72240d4b926b507ee4f8825681570fbc40e9141046e0d040388363068a1ad4357830714e602ac3688fb703f611bc2408fb7253107ee7db86d103f6229c078848909623e4c2d28445049a4be43c183f11e011e0e79a8f3d1d6638d473d8ecd1d3a01743c148a78da2450454241fb811e01142048627046601fc0898a31006617d460740ab94e60d8c0558b35114e18cc7bb947303f5229e453848d0b8226a259ac36314e602ac4e68489166a2ce63318fe6966b18c45698f77096203dc12b4ad38c623ddc5b18256939b189c11988a6903b20744b9cad30b6608dc1f78071068a1ad4357834112e6467488289a9081244bc7bb848d0926095c7db85a692e7014c038830715a625cc11b83ef068a1ad4357834107320f5422c89cd1f6e16aa4e6c5b3139a08cc31881f304de095c7c485aa846718ac827823303f927362d9970f139a2102569c97300e20d142fdc3d30bf652424b9c23707de01c41a286af068219dc4b9965f0c4a57c41e583d1077a288426c82691926263e3378b3b0d32421454a4973846e0fbc03883450682047c08e826917fe24e41d98f651df5207640e823706821cbc3128c5b06c62b4c79d83f11e852076038811d022e047c11b834506821cbc3128bff1eca52ac204807f0765120607891730b4909a635a86af023a3edc40e423780e20c2c4658269068201c41f78811067216e478b8363068a1ad45698973088a17d4a48898f022604640198481046e2d0412b86d125fa3edc93a8175100e3c041f88eb31c6a3b349708ef8931f16e45a9898f04763ddc5a08b34931f2d4c4e68b6c92e7232c4c745f1818e4524846426980e21abc35a834507de0c1c1858341167219dc08e811f16c2120411b826906c62dcc4b98b9884d3047c08e85b9068219dc5b684d90be24584961843508b25b5c13485aa973343cc77f497380e20d144b94b7380e20474185811f0cee0d141838b61046e12041a086b5074a24345b6cb4116a6095a5b0c5b91e2e221c2f886311eee09c4a7180b728dd17c62fb85f117fd0fbe038830b07dd10de1eb8a4f160a16fc21b4b4d99364daa5a5c8a7108218c4a728b84966b167c31843ef96da2cd403886b507de48e41a289ab022604641328b4b0da201dc5a685f5292245049974b4b80e20fbc5a583410d6a0d1459a8b6d135604640898b612472099412b863729ca05347c5816096db2cd45a5807107de0d041a2811d0b6a047c08b95730d6a) (q (ReplayFast.packedGroup 6 0x1bd6b2083c507a216cc8d3807110261bd45298ad195a218f4618851b1901294e5958a95019602e42b98e1109ee26040808a529657154c36046f5a7ee1a6c34e87e90eba1a647328a950dea032c7088263061a43fca464ad19542146c5414aa9997e2a4c5b48af918020d5c9c3827f0da52a7e246845094eb31f431e8a9c94b332e464e83e1187526ce21689b293a329947f88a6e936718fc8ce49af9bda3af47828ea91012590a4c7d381135e146461d4979936630fc28c899c90671b1c54f48138c0e45f23edc54d0a891cbe46c919d04e2032c81f46f5844214242c8430d861a29d22dac0b528411336136930288d724542384437a3f616ec4c78e12868302d49f7432f98de18f4549430d8c7a2ee2185c42d22090ade537863d16b9087644885aa8247048c641420b8c7231ba0a0ccf514b206e4610412389f631e208fc421084e12243ed41198c0e44aa08bc6f51555044e252969a80e301c41788113047a045c349832b068257dc08982f10d2608f49e1814124ee0adc08f8a36822f0d0408980710d2a0bc411e832b2786069c08b81191c9a57dc1b38b970592181208bc07102261a54178823d0cee16e471d4113824601c434892ab022e082c23580712ce6048c348821d02320c3408986b506162b4454282b6843b1a4419795f923b6091c554411780e2048c514846b0aae082c09180710d220bc433b9239022e047c08e89d0841701c4a3b812380e259cc23581230416133434b8b2b23f5082e0389673024647ec105846b00e20bc4b398341043a554c9a1872f0b66495435786b5079e26445428113102617d4137932f150a10dc06489a908b2285a21bc96f231e0ca494485aa841711ac03896730682047408b811f086e229c419820b0b6a25e259acf1f1e2a4d749654b2b843a16d433b872f0b660f3c8014ad3879e178255fc0b100fd246e331866512361182554c6af227d0cbe03882f1056e0cbc1858f9688d701c4b39890d00e259cc23549d184ca2742516c553145a5b5a546c84101962a524e8d58f0cde08d44e84a85846a29ce11c884087570eac6474a53811a3d94132826904ad29063058cfa91ab09b446d48cbad1e4c542d5481b8d6a2afa37ac63d191d048e091967300e1192e40d803283fb505491241238246232c0fe44d38dea51648b9853c83fb048c10e80712aa61ad435782f10d360d0433b92550e5e4b442d9805308d616d41dd84d30d2e264408985f5046a07f4325815b0652463c0d5895d29a1192e13782350d362cec12b864d04d23e2407b92c328b2169c99744d380a619bc801949d0bea08d4a238a8503fa134c13492eb01ee2352235c21d0e5e014c968864b023a044ca03846b1fd1192e10e872f25a216cc0299255068254cc32583bd19262a5405c807f1675239e01c9644913b42bc4d146f5abf6032437a4833886e17d2266c11309990ade178832f21320ada325c117023e099489f86b505e20d042618fa9192608d40fe826f08c21fd419481a90b52234a2fac2650bea00ca266c11905e20d0433b967b2cf257dc11a826514a911ae7bb8fd729c629cc1944461a71653fc2a242ada95602341329657006508ce078825684370ab4066412380e20bc40918a5300e2048c10d8117023e0bc4453927e843708cc10d820b068211ac0388123022e227421bc0bb2bee57c40a3950a846f107426e423380e244fc35a8123022e047c23582f10d360d0445395f112f208cc11b82352b1e07f433284dd152a03248c787f4846f047c08b88a72be208dc917843684671a6c0388123023e045c89f88a72be225e435a86af068211ac17884c32d4613344b18233046a52ac13784611c1913369248833192511ae08e812380e20bc41a081230d2a08f49e1832b034e16e4302864b06cd0ade178832b0682422c5424149993213fc28a8c46824719dc038814913de0bc4091820b04362e7472188a682470d04038814913de1a6c89f86b5099a390c091890d00a601141d38625148208e412e414980e20bc41a0867702320adc1058113029259ec5ce95f704c9052615b830b02922a3215bc07102321a6c1a0913f022611ac45388e7108208d454682b70c4a097412c807704d12a364c78caa91cf08e4a72825711ce096215bc07d056e51d20a4c14912192a161978a73a5fa095a529c695047a16e408e958e94832d4c5a08260945b516429e4979823a047c17885f5192608d4ac78c030cca3fca230c4c3239611847458f8904ad06ee0dd897893b710ec4ed49f5892626a24f3d04308d111ae08c82f10cee59e411a8b9d022611aa4f2c9e70c76059454e49cd8c7629ba4c7c3ef0c76262e2888a9292ff2f6431d8a74917f269c45f8f6692f306cc4f2445788ae2cac59f49738b724e92495c63b154522fe13181632d7120fe4bc883f0376294a41fc98b12f228b240ec3bf1dd1204e2d981fd1fd1201ea67945b0ed218fc3ae881311b11e0e1a88357166117c631d860915510ece2ad863f15e50e9e029804b2cdd0c1e0ea85a2857303dc13441fb8c762a4a0efc9ef151904c615c892a81571b244a9407180e202ac0ef83b3056e01f40988341074e0d14183830b00a6044c54288a7167626a4134823303f50ece038830b068201c41a281310156077c03e811d107e0e9c1838053022629cc1b18a85114e00c459d83b313520f6c20c82330876) (ReplayFast.packedGroup 6 0x25e240dc8591772206c42c8eec90372eb442c860f217e04940e8881b165301f45949258975701f45d54bad90b22eb45e0cad112192efe3a5863b13a12eb642c8bad177328ec4864baf91ba32225d6d47b00e21b048d8481b80e2074403e881a975703c4258481ba2e205840949619003a006440d81a90846224416e96c9194d206e0e8807d02c21b1c2d196710b4a206c251923d17e20b7489c4ba990b224325ced28109ba293c09045bd8ce216f25ccc3cb29a5030600e80c08d17137c345497d8b7e25f2059c4c501651a8e99886a2972f1b1c7b94b8780e243ba057c191015d0a362d9828c8c8f1a1c9b742b5856a191a5c2c0e11f092dce1b68f44812f012c04b40c180520302559c18d156528560658a1496db153c6424b638332234a5b0c1830af92d4e31c8c90966f1d7487f48b18c7222c2595d07d0fd21d2c3ad888e92eb4ddc4ba851917812b4633a8ce2955318e45754a95aaae2c52054d301015255fa539ccb70a2233dc8ae8bbf0a2a29cc6304a8da2060f8a07cc4ab00f203e2545c08b011e151a4fecba909fe2eaa4f7d24909862cf242cd34f01491bd65958a8a8ab34eec2d54233a4aa5904658885882733b7459340a5827216cc05292552c820ef41e8892d24fe0f14a4581390b66029492a9641077a0f44496927f078a0e041198071027216cc05292552c820ef41e8892d24fe204c1e28bbd046a4fb4131869b291a27f42848bc91fbe301a193cbb90eb62baa052c327014a335c409869d0fd21d2c0388af90eb62f0a193c0a5102601c427f8cd70d3a1fa43a58aff0eb62f22052c3270d3604e411980a50de90c9e09c82330dea59042d989ef064e14ce54a8c1d0ae6168c2468532814b32c42d9964124aa008c33986c9230e1564264927d05ee0294939829f1cd615dc62949ef8b66590409f80230d2e310c981826b26fe54a4a7f96608deb1bd44f792d1170d1bd69688a8d13de59042d9917d027219cca2a8697027e1bd433691b31baa442446c46f58d2e511c125824d0de92a362d9813925a22aa24f7d2d113de5904a0385b31fae18d4aef88d893df16ccb208ad11fa6501c4208a8d018e05bca7d89ee95a316cc09c8aa9950a52d40a44a7383a2522242cc3d1077a2cda3fac4c125023d8c09046f584ae0c6c95042ada932529c194423384660ab4b2083c50dea0b7c56846f5a69e08cc09c85b3055a59041de83d124aa24b41e2927f27e2556c37a8a95017245b49a98ad08deb49fc1bbc4c30a9e04ac26342f38352234a156d64125a24d3ca0382f3055a0b7c2d994e510810bce9a792d10b6659041798aa926a50bce42c9640855b59049688fd3280e4d3c15680a526a50ab6b2092d11fa6501c17980491fd252f415642f3a5a204e4b2085b3269e501c5398256846716ccb2081390ce61b1c37a8553078a338c35b934f06ee130c9d88a852bf60bcc2b885ab0e3208cc2584377a69e59041e89255077a24b433985530d8e1adc67185b322fa2a1454a8a8d16a6032401683770fea420438c96d296a7154c5428a9504ae02e4972908109165b4a37ac6c72c821bd416f8343053e5bec1c746f58b66590492a813925a24d3ca038a850dea2a325a5c4190b4129967ee8a648f4331441d284bd0f412cfe20e8b29a2e258623d0c7a11fe12b9e36385a5070a06ac2c246c1a0aa4b641758b30827304e436093532746592c16f893a955345b405c8a9493ff420c6024979a38a120435a85a48fab2c3c28d8ae48d834b4456887d522fa185c968964102721b1c3608fd312f21534a7d91512b0a05ba4bcc13925a21f54b20917d0c2e1b0442cd4070b662a32360c6c715ce1b023eac7d525a22b423ead17d0c2e1a6c34c92d12c8216cc09c80710faa2fd42a6867307a2130c76f8b29293a048477090192c8d1f5630b86c117e91bd6420885905ba012412b46c18aa60ef42d98a950d8246742bf9563235d1b062468493235d0e064ff8f51188d0bce1c08fb704ad07160b28b0682731b0437a85b3269e1f5410280230b6659041e0934f07764d341e592550d364c0c2668f6500660bcc1b185b32c820f049a78023079611148be88130b86071422f919d135218fc249836509ee04e44bc47d5ac821b041e083cb02910716139829f04aa3aa47138ebd1bda00f40f181c4840b10ec96185511352124c0648110838b08140e287d4935f57748924093854e0dbc04946c18d82590403892d117e91b062d986f5269659041de9255167e008c46d826d00660f148be85c30d364d3c7b286c1135e2a52360c54f0d8126be011836304e602e48b6829f04aa2aa425688090b2226ba59fcb3f25a2052259fd641077a16cc37a934b00e219cc34d934f0d322d2c59f8a949697032c708826d293a3eb2052c04f014a102415648599fa6501c1ea8a3910b12d06110859107c2299a59fce65293a153c26182fb2d4609b44fb843f08123e0c87d4aa98202562a529c6b5053d1bd68be86170de91b06a5886c10d911bd637a807110264b4455446f58dea0b9c03896410b66204c34d91a7078a0d1c9fb8a530a9e52c436486c120aa523259dcc91165718f45564a53952a2a3406581f91c211bd6b20807110261bd452983c115534fdc34e87e90e962aa428a8ae51fe22d42554c69d0fd21d2c5544a538dea4fdc038881325a21a743f4874b065e145415b8ff115c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c4f391b89457466c96196512aea399c0d289ea9433186c9334a0b8986131a501ca4118ad27b68cd843b0e01279611e93c293a331d463549b180a2089a2fec695047a186c5c985fc934f10d477549a5a7860404a6349a385ee5a52253c4a708452686ae4882092e712a404f82e11405252e0e595589253221c5ce48bf803200ac1ec951e90e70ee421c83a287e7221c33a80330abe0ee421c83f290a702344d8484d805a0bdc11a94c6852b0a547f9481b910e330a0b5c071077e3fccb3793b702d520562dc8b93274913362e084cc8e0327d431746eb83da095a360c6c120f238fa360c18d0322395a307c0e301b637d22f8c69b134226922e5c41909b91716906905112b20824266442b8d8e3e9a0e2c07103890f0e7a185ed1da90d3e2ab8c39198507160e286eb0d02172c30785c3217e10ac1a785f1103616e4426881507860d2c2e2941319e117161a588570c0e374c4e28701198a13fc2828ca50d8233821e1cbe5179e4f7c4bb83c30b8a17345e484bf21cd20562dc965104c6214c40a8f6690a72f949ef89770786470c636484d974230ac6e98359181a4b0cb28863f04c64c8a40dc42b038a1bac2e58609069e170c8f28bdf109a22fc40ad3470ebd1bae2e586eb156d17c60e285cb0dd60ba434085c308560d3c4a591a114c2286451585b90be2292c380881514911c0630384df13da21ca2f8c8bf0be24b0a375c60f0b8642fc303842b069e282c8cf8b45171e2cc41a8885712ce0f0c5b784ff0a0a45a45be86c1877e51720e2c34f0856172c3038ab70d0227e4360947915b22b2c0e28b1f160e0d2c3b196d102ca398c400855b15fe1af431f93828d8310eca3c8ad9038a2c7c8b085f18ec618fc59541c595b22b2c45f81c5134d172e2e592db0b962cc49bb8b8e8b9710ac1a7931d0d3a1fa43ae8ab70b9617c456589a7038a27e22e5cadd157a2ba42e5881b02c65ada2f8c8bf15950ece9be83b3262d172e3808adc8867156c579442b80e251ec1a786c10c1e10ac2e190bf0be21bac21991150af6339c30785c3217e0efc2e58f12909b1824a3c8d0b171233ac5ef8dd314b91bae1a786c10c1e10ac2e190bf0be21bac30785c3217e0d3c7b583c31fc91bae3048ac88be32b447118124885710ac36085c3069e183c2f890bf086644542bd8ce7077e170c0ba85cb12fe279474045f18d82183c1a785c3217e3f947b583c30be110ae1a786c10c1e181c2e185550d8e1bac85f84a5077e59bc21593a88dd7296c1a786c10c1e170c85f84a51c4615547fb8bbf0ff646b48d7835929ed1b0603886eb28f61b02375cb1f00e21baa219c43b098644541df91892aea069421946eb90a62134375907d0fd21d2c7f889f9160e2c3c6648aca90a724a442686eb069e273483e87e71eda2dd44298b7d26aa147c31f896725e227dc5de49298dd641f43f4874b234a3fc48c5484d869e12dc37591a5069e21342648f6a909b41f43f4875d2aea058c838865317a51bae1a786eb105f2b444178a3b0249206e83e87e90eba493c926863f10991bae1a7882f0c7641f43f4874b13a10d3e2e18071069e18e434d89730c1e3f1464090bf0a3e268c28286eb18ed0d3e325863901fe07fc34d89730c0e2404307834f1f8a2d7451e8bf9217e0ba49c389290e9231bc2a980511036221c6618c9127be268a40dc02d03de28dc63b881b19210d3e31c834f15a228ec6378519244925ce32580ff03fe57348ab46eb80fa181c4b984290dd6123425980f516512ea602890f1024129a6175916e8e472eac24040ff90b203fc3918c8690370d5c447472380e2216407f872314d22f6440d817b01fe216458b8cd105d619fc82a4a698cf61c8c0bd869d10b229a45d7864a94d3216407f8bd88e4701c4391488f9eda1d549864723975a2ea440d885901fe341c42c80ff14d22e0c325888f199e1c8c9d98e6319c91c8e3918749273d2ebeb5a87e8975b216407f9195103701c440d4b2b90024df240dcbad02f6216407f881b1656341a5d6cba90c7a03fc42c84df0c962e0c4398bd89753143442c80ff183d2cf6011834681ff01c431c80ff19210c9e18285d1274d03fe07f817b20fa1fa43a58639064d2a562dc8b3c9163098c4e140ff80e218e44588aeb0a1a2fe45ae8a3d11522d4c174835727be17342e28ff521f250d4a64874d21ce1394154848701fe428a494cff109fe1d2463b8f6d12e64ef464848b18c7201c48ab86810d3a1fa43a583268a1b143430389291751143628688b110b2341a539d223030122c603888591656192a286c8b110b22ea416f850d0a3e146c2828a950c7229ccb4390bf1dba30ba54ac85911622ea416f850d0a0a2a5434d89290c4a01f412b863906860a5c63b8edd1ec92a56286851f14e72164912450d8a1a4c823a0c78d0e8125d6486892986860b7c9d548b18a1a21644588e1690372164325caa91629143642c8bb91252206c0bd95570d8e216434d8ba906860b7c8bc8bad1bc20e3c1a4835d06be2ebc251864b12ea5b5c2ad87f70a1925d642c881b125205ec53989751529192e3258eec92532f045688ba88c97154c3638697174e271c95183b5024200b401381010c962eec2b989289783216491286390a3231ba5d6c2df175a2f4412b4bada2b64d4a039c1d12ae2390c0398128903701c442c8bc1103525e60e886c700fa) (ReplayFast.packedGroup 6 0x17c5a1807b04ba19d4307823720360d7c0958a0b0af62e3c0bd8ce71e5d0bce144805f0cea01d411a8239049a091444382f306360c8c337807b06be03345a1825d06f20d0c14b93ab0c5a172a1bcca9f0e510bce1c29289048a24fc11a950b17a109762ab825d05be093c394425d9fa2110a02fc28900be1a5411e8a190c36213416f825d044e006c81994c680bf0a245a18a4700be0de416e82e305be0a245a186750c1e0bcc1af9021175218142ab83bf08d50bce194810116862e3c09080511fe6143202fc2891686291c1bc824304960b7c1448f7705ba0b7c5a1805f06be0e3c8fd405f85c60b7c8108b4305ba0dfc02f82f3101d017e5c7817502f63c2474c8df91dce3ac47198e7701b2017a407d50b1c210e3e28683bf1f3d0dfe7dd92891f06542c318437985122d0c523828916860de412f8607071e0d7c0958a0b06fd183e3328adc86ff0d240b98b8f0af6339c73a87f7214d0de61448b43148e0de4221838f051242f4191831b046a0d7c1ae8b4306da04ac505837f04c226c41a1860f0516203c0bd8e991bf239dc0a890951c65203e2bd855d11422772307d59b05350dfe0958a0b0cea0db4123837f06864d4c14b804b110e19bc31686050b9724548a3437f9eee3844334837f1fe65622221c6ad10d90dfe2e5857b22ca183a1bcc38f046a0d7c1448b4306fe0de440789532d1e110c494480fa2a6282c1b68f771362075c07a857b12a6183e30780ff0ab9110e1239352871f0e1477e82891686291c144838f2a1608e4407889b14220984221828b1c21110e1c780c916860e1411c827316ba4b9c6e8864d033e060ca85862f08862e3c22283bf02f63c547848ef71bf23c7c7978e33007e036c15384830e4d28461c28247127f025c9a9489b8512203c1a18239070a226c494c675213e10a244dc24726a63eec45c480f871e542c542460581fe331a1c7d28907090a2644d835f051208f4302838f05c6095403f801b028e54f49df438f8c0a226c60d86c7101e0d741c786b5142216aa302c2891836203c11e889b06be1a5449482e30c0924a636391d30d2a213411e89b104ad203e7db889b06f60a2411e825725123f3c9e142899136306c8038929127e0a241719530851324fc40786c705120e3a394c0ff08990a26949862518b651ac764825908120a247998ee724d25524394493f901e0d7c187893f164a189462d84731d9209746fc8e9900b6482c06c8ee7010a409c155872b20ba061c0c28e59034239da49fc62504bd203e36391d306ba0db485e8f77101e4a4c124824d048a316c7198e991dce308477b8e591d620a8c02c81870fd9203e36391d31eee42f411a8587127e0db4125824318b63a646fc8e5902a23ac406c8039030e203a49fc62518b609840a8931124d224fa494c89b1836401c0e9837b12521894a3549299f6e08d444d8c1b06f20dec36390070c4a264413085531866085c4a989289137306c3639007061e45e461a838507120b7435a85ab0b4a225444d81a92db20ca4b1494150c4a316c7bb8e991bf239dc6108f091cb23b9c06c80fd143530d660d81cb186a1a5411e96d92932051a61acfb71836072c8038c350c4a316c4c88da70aa60e0a61ac6c722f230d41948257028e00b400d8226986b08d4619c62513620982617cec109063b1a610c4730c9a3c7c2428f329837401c0864c1982f60d920f3c05b03cd183e77a860f1dea3b943998eae981f187cafc4c058b6e2ffc8e541e783ce0aac39a4407880e3852601c4dd077a2ef25fec34306f62ff2203ce0b07f6101c7aa45b78b6e4dea5ffc6692696221a5fed0c11e1d28f68e18cdf098600747d58a3c89f315449ca43d5ac961a5c99e8bff17ae2ff409f89a31dba16cc6588a05009e0f5458284cb0e0213e25fec21905be2ff25ffd33d0ce6028460189a317fd300e10c82df2dc62ff69d1954f17fa2e2a5ffc5b31c5a28125fec21904652eb634b8bac97eb0d0c99e8de122da28125f8c48f0b4d2fb62a98bbd110e0ef426e4beb894a1554b6b8a17165616125f4c55304392efe2d98bbf2c812f9e12985e097cb18845a1811717bf12941e093671f2928363638a0d022e0f2c9fa85b310822f44063802497af4fac9688cb1076e3eca5e8ca851f4221025e4c55108765a8a2d8c23d0b62185ca044bc181665b747fc958295d316cc96145f59eee08e43488fe70d5a28a44268e1115d2542c5ce9281020217d25dfd40710810f3e1dd83cf1259269634a89a497773f6c0c04957a8ee02fc05e80bb011e022c91586ad21b2255a5dcd55f095918162dc860491f3059447c4bad85f2546254fc0b9086a2a7c7754ba19c222a149048256971f33f44ee850719b12d8e1af80c9018e01c43268b6305be55640cd950b0c5e4b9c2214b638192031c3268eeb088600c48114b5dacc62d8a51bc2f7146d10f616f91fa874710f41da83a28c0b2e4c3024b2780e22c9a595c0b9086a12842284b29874e0a52574c669150a2ba2579c5b910e52ba6348867115bb19a43368e3a85e706841798a0a9593188cab34abd898628ac8cd95750cd60684804832c94c3006c940866d298d01ce03880728bfb01f411e8a191ed20b8c2fe4a5b89f6311a524c409225d282e2a78a0a8bfb16e42fe4a4199fa50ac6324a3da43e236a19dc11502362ef4168892d067528de104833a93cf)) (q (ReplayFast.packedGroup 6 0x319496c86071576052489591b70f410ece0888c5d0b660ecc5a8875b0c8e1d2431f90672aba18c21d9c09518ca05ec9bb4111812a31940e2817b18ce41f45d78bb0812b044404a8998822328d40888c550e7222644248ae501462fbc1d98b51023a0bc461d884b09f6083c62385bf0b790ece0888c5503721ce462e8c672dd2445c2b087670c7231447b683b3186121260888c55119a1ce462e88491876296c7f58bef0372226c8f3484982223154633884916a2401c5f781b928662ec2424c11118aa319c42493cf17dd212639c8c5d0d8a212431c834312a630c2088c73902222fbc43d8a3b109521ee0888bef01462b94a3b8b5105d223344cc8ff10e921d547f68feb188d0446361811123b62d42088ca350222266463393df11410446361940f10f604445d8487b8e7221ea088c6c318ce23cc2ad85650b4237a44ae8c510222122473c894924ea57ea479cc67262e200441588a0919b1ce44258c6711e62d441ab88cc91e72ec46338351200e2fba39ccc0f11421ce45668c468e732ec46338b5106b20bbc44787491fe1144e30f8f9c812b228404a8bb0862b1a1c18a949f1ffd025663382eb012a51dc9898b51188e0d647f692d50ead025662a80950a2630ea04ac8f317de1b141758c67012a07dc5a88c4706b21ce2479cc6706a2215c51a48cd86924cac5f74095a8ee31544668a83146a06d4a93875b18a21d44261871327c206040b180952aea30c2466d47718aa28d40da952718a2153c6339433272a2fba458c90320ed22860388ae491371e6c3a58326912706d4a93486d80322afa415c7530eb5203e111821100651f960a38b010289048e0918c708fa307bc61b47c38bda12143f2479d80ba021c23e905c8e530a9414746f389ea13dc2648fbe8d83053c4938b73036a305234acdf31bee14bc6eb43f38aba07141f987c319a1195675e8ded1e02389c4158f0a8c9f07b403882268c5b1954458864e8c1f441450a92088beb592c2d982048b8b008c3ce829e842b597467a892b042a23cc011855709824a0403881211792171210ac0711622130442783a52cba33d42ab9281222a19d401681050bea2dfc7f8874f0f8e08540ff82030c1e2a8a10ac8f3189a33ec50182148c1f130401185f516fe01c45888ff10e92419c081884f02024b3caba8bd526064dc468045f59c8613042ab9281016623cc48545e381aa1f12009d17d2256170c74d919d1d26121474c80131bb60914743824f1d1a441c3e88caf07da0fe474a80f11cf1004e2f384010c22179c24287cd0f9e1dec37083e50012004c74382450486376c4628e8c888f11d422387e28b971be43bd84e90906584c7ab450d807601a483d80d91d11135e6458b5b06ae2fda1f9c7c311250e3ea4d840926b21932061c4d701850df649089b686f3162c4db432388260fe46ff431b8a160882144c6c316a9006e00d893484bb526c9b54061821a018409286911fce1ab453080a9a5ce04844968e3c80c302a408695f900c2002c125824d095a076497393d91c12266412e92e727b23d6c092425d895a38242bd896b1bee3a5c7898f291e3a228477a817500ae036401d806b08ee0c8473a86d71e0e020c96b4061821a57e40868691047208d4005824d0496091c09292e70aae018412e896d29d60094144804b125a0d9c1964289804a0764139829f053211bc48c812b0c565984263828907d622844b581d9119a28946fd428993a637dc7188a8923dd09760058235049a092c1238061024a155c238804b12f5018609281d9021a1a4455e806081530434afc89ab015208f4334824b049a08e45d040618af60c3c1e683f301f6040408194150d82274c6fb8ef51d5e018472b4237891a1932054c90d001608f40ec85570c4a1a441268239157a2a7c2bd864d0bea213c77590f5271642f48108e79282a274c4048a891239002e02f800b0152400411b825d17c908deb718bf481532bd41bc400b864605ec11b828900be154c7dc8323063616c41c7800b240202dc204920911b1002e18d832302f6017c339860f0512154c7dc85b1071e1434764830f04be37e49058ee7204e40e436b837d015238cc8918b350aa619cc00583831d310df6339837d2a250e3e2a980a5071e58341e592931f2914362ec91ca871f19cc12b80a5234e0df61be964c85130a2402f437f843228ca191c05f05125b344c885531f7216c4506431b80be0c6c126824522f90c6e02f831b15ea049218dc12500be5b3411e832302f604342a98fb91eee08e41bf838f0486308418d438f814a0f2c2f1431b9bf2015c773836d061e252c77b80250256036c1518e591cee0634559831b20de05421bfc23d048e2f040524379ad9a291a191c05f047a0a242a98fb914190a26b66810c80bf017c092425d82f608de4b889c126ee253202fc05f0d8e0a2433a855304ba183c9408121005a0404194835d06be2fa41bd8379046e0c8c12c437984ae0c8e56889b085e7418c182425d8512097403a824d048a0a544ba425d80be0a2411c85530cea1b1c12e835f25f62fa212ec23d04721b1c12e824b084e0efc214889103963a2c5b1425d8d8e45e411e8239129600947bb880e80bf0a245a18a470512017c03a825d289608f449689a484bb19d4144805f00f62d0c12e82f3049226041be832886373bdc70d92690de638ca179c2f30512) (q (ReplayFast.packedGroup 6 0x36761839701ce3a1c0c580e91d7601740f88ec508f21d9c067800d1d721f1482d9058801b013c76180e901ca379c0f88ec5001a068414590e90c9d06866f388e71d4900360f88ec50dae1dec00690a8800703a475d81f11d8a11e43b3800325d900362f284088007039c74380e51bce01740f88ec508f21d9c06787950f22416c44c8c63000627a4006814f2d9639a41f184df034122660748ebb05520a8c404c8091d9521ee36d912290bb05e4734400380ae1e543c886db18c6000c03448538ece07c49768ec49097379c01b81f11d8a11e4ade876783e23b141fb8ec0864b212476141f181d603c470f8de7064a44940788de70ece07c2423d2131cd11d9e1ff8ec083e303d474381f1030a061c2d4ce690b5239220f8c6d90dca1b5c3bd81f11d9603c46f380eb1c3e03d474380f71d76033c05a87671d82044442384191d7e4a6c76388491bba2022424c1791cd2040c85848478db21b9436d8de700ae109c2bf862b1d721f146ee8c2f02f215047344831a63239a2412d23104ee20263158eb88ecf3b0c76086d70ef607c476580f11bce015c0758e1f010203d474380f71d7611f4aa1852925ae138c2f28ebd22123b1a384c58b1d8d0c960788de701ea055c74341f181ee03c40758e1f01ea3a1c0f88ebf1bce00dc205963b0db6015c75d87671cd2061419287088ecf1b5c07b8ebb055203c46f3805701d6387c04080f51d0e033c19292d70f163af40c3853f9c9204249094325890a3b020f8c0f71d760aa40788de700ae03ac70f8037010203d474380cf1ae23b0424283ff2c761b5c36c86df0ef64b5c3c586e50e8e3af40c58185030e3b1c7348e4903e23a94869827d1b9d07c608480b103e2137c27684eb07c60e445e341f1821202d4058910f264e0c945bb903103e23eac00b853f108d1b0685c96ca8d3345f421d860e8beb086442c45e1835253aa1ddc1ff10250a1610c828522f90a363608986850b16ccb7182190ce6469c2f082850ece0a3410c8285101219cc2f087670d32592c10c82991eca095c42985e1077619cc2fa8023141e487c4a34699ac96086414288090ce617843b380230c3e1a62404c82504320a1414c88090ce617843b3834300461ad442983bb234e4d3430f96e300e226444b99619020200b44188257057e497a418c24d02be0ca42d282c129fd209610c85e12dc619cc14287670046469c30f932e901319cc10c85e1050a1d9c35a8809086a43548ce48098432178433982850ece469cb71828c8f43202408847678d6e119c14f445d882243b2198c92d06610a1622e919d2dc608642f083bb05c2095416d82df234e4d3430f964b1f06413c05f80c9050a09b47ba803303b645c45c5445d8432178416d964b0ce6117435b82851c211c063ad87491fc2419c8ba885d22f519fe2048f831e1d191e7f881b517750c2e131830b0a6d171e22c8e7921e6293c94545bd9736071453845b19e2e2e4a2d3c2c70b3f3d9470843d589c60fc494d87810f4e149a1d9c5412ac50e8624585c686ff00746f1431f82f60712184cb8d046707145c141378a5615ea052cc5b0c4a3caa045c07124aa022c052800a8117022c92a807307a902960458a0520d64cf40278a372d9a495403980a500660ef499740a5811641acb66925500e60dfc017808b140a41ac92a833b1fa5022e2d9925500e2022c5eb92d11612002c10682f9026e27945e8408ba4aa01c4052800b1962022a052d6cd0b66495403982330b622a141848f69005a083417b950927ea09bc10d816f014a10fc1028a0b0741029692a831f046e02941bfd39b265d02962bd80a4863f15ec8ce89a70afe029605283b284372c9410d4309846616c42d98a8510820d74a72901a846716ccb4989a30b622102045d25516125b340398071001608cc7d9807124aa022c005423384662e2a045ccb10b6619cc34b80710062007c2658d0d01160c7c1bf96f50611022e00f803124aa19cc531407380e201cc04585bd0015022e323807380e60d7451d808b017e023c04691191dd5022e0e88a3b00e60d7c1ae86c7011619fc2218eeb0e02169c24988a500ee446432692090b3d1c06775848d019a01dc2048e190b3d19fe0458a3b00e60d7c1ae867f16923baa33fc07306be2c9404581d114760d7477584930b450e863078bbe81170744363808b088616ac33f8073064a0d7c04581d115820c741d08137064228ec1ae848912de2eac12b8fb3121919fe039835f0116074422186c706ba16ac80c8b7881170744039835f06ba0b8c5928b79091e168a039c6c71d4e45e403987011062074465386b505ba022c33f813b164a1d9c7758b7917e11d9e5a484930b4d022e038808b0052023400c8089011e240492a8635044e5934125967729f22092380c07100160234013808f0176051ca8586348cff0ca4a8596d91509191e0388019164501ce3238edd00e5191e03885bd964e04921d9c55d14823ca21bac7010a850d26b2593a3267a0b7c10c893a85e706ac45e414984fe0dd2088c8a1012a319408880ff186218e431e8c5d04322a0a088c09518ca0ecc1a4811105e6263c0a492db18ce2d4433d8c9720a90bce04a8c65022205ec5a8947b0b7904460888c5d079604640888c5d07960254632964103fe5974623867f05e516fe9bc875a8767319c1d98bb08b7b30ec0888c5d012a) (ReplayFast.packedGroup 6 0x43f4371870500424c9c4cd94591c921f04734402183e23b140728e1f05ee3afc87e86e90e3a03bc75d800300de0e44743870b0cd6199c3b380cf016a35c475e838509d60dbc03c8a23037a00841568e49025e2802275cebb1d0e3af41c290b285ef0bdc6f380e51c3e000c1c88e87016a13ac2afc17922b239a2275c55f05ee379c0728e1f000601bc1c88e870e1607c476290f70e3e1e6427585a907323b04761844b20ad13ae0f88ec50abe0e44743800300de1c2c2c782f71bce039470f80ef1d7613ac886470b8312061c75e85e3a64e39222d4c0e51c3e000c333866d016235c401e8ea5020a54e22afc3911d0e01bc001866b0cce02d46b8814f02a6008472442f787223a1c0f88ec505ee392476084ed89ce1f6217bc00300de02d4085814d05e20bdc94596191dbe516224ec39100de000c3358667016a35c40a780212d950e4603780030cd6199c05a8d7101da379c24e83911d7e02c405c80b711823aec05a88b91c3e03b46f380030cce19b43b381f11d8a35c46e686d720da13b42258ec3073204140298033178e07e475291e11d7113ae00180b704e609f427544ed8ece373436c86e5000602dc918809b04e613ae13b8ea51d7207bc1384391816202e405b88c11d7602d445c8e1f01da379c00186670cda1d9c0f88ec5019e35c422984eb246209cc13e8ea5020a01445e38b870722170c95d44eb816a03b46f3806f000619ac3338d71093b053c01094ca864b14ac1924353acda14ac2a08325a5ea3b0a037c32500de3b02133c1531c9101be0378ebf01ca387c01f81f11d8a114c26f96370efa1e343728266864b137c0378ebf03e23b146f38ec100764aca037c1f11d8a013c03741859bce1d9c84e406f80de000c333866d09ea000c18e901e81f301c4094406f817202dc0588ebd00de387c07c8e8701da230475d82a7030a063c8a98e68830b379c01b80810ece033c85240f99d7a06bc0c28de701de01241c281851bce03bc75d836f054e06240378e1f0102137c001876703e23b1405a80b10b1e03e40a781531c9242e4760892d00ba0e4454640f9810240d4440887701f2200a0c2c18900de387c04084df0ece07c476280cf00ae00dc2c78157030a58ec36b86dd0df21e2c38e83532bde48542d4406f83e23b1407280e901ce379c75d8e8706de062403741858b1e055c85b963a809f11dc76040038006387c0c28de701ce3a1c0ab8767213a07c47628ec108ee000c70f80e71d0e163c0748ebb0ece4282001c1f11d8a013c75f8003034346347604003809e3afc22380b10172000c05b83251d0e230475d81851bce1d9c0f88ec51b9a48c436b86e104ee1dc43cc8eb921d63b2c315962b1d85013e22380b10172000c05b83251d0e230475d81851bce1d9c0f88ec50342373491886e104ee1e6475c90eb1d9618ac027845588ea3b0a0d0c447016202e400180b7064a3a1c46081851bce07c476280b51ae2053ca658025020213b42759031178e0684760444783e211547624325830a379c01b80030ece07c4762858f2c76055c36c86dd0dc21b9438e87992bde39a42238ebf064a1114225849c864b1d9c0f88ec5019e02d404c849908ea0c92223c1851bce00dc3b3963b0dc21e6436c86e503e23b142c78003016a43f42238324830b3b040728e1f01da3a1c00181f11d8a02c46b885e31d7e012439b844508963b0c1cc8aaf1c820ecc2958e6902f20614385816901f603f42af8e4909da056ca53470b8e161e64b02473783e23b1423b80ed1d0e000c3b380b520ae1e543c9905b0f1a1b94133800907c6137c2738e4902b60092133c0e51c3e03b474380cf016a0264133864f82f214ac313c1731cd1178e0768e8701ca387c3b381f11d8a114c01f90570f2a416c3bb95451042392426a92fc83433aec75281a12122026a29fce69093b39c47614267819e02d404c92bf0649078626f9542821303946f38ec10ece033c01d80690dae1b8436d879903e23b143bd963709be039c74380e91d7611dc02e8767019e55ac24e8ec30b0e50c47348083030a44f43e28808800707c47628ec70b12000a027c76703e23b1406791f12245000e7638ec10006387c0278e8701da00344258ec2801b03b46f38037001a07c476284790ece43b40798ebb01da379c040805d03e23b1423c8767019e02e405a80b11ae21114229862b0c4e3afc75c8399207e0a8c0f0873720c21cec36d9097252237340d081911c92053c02a8e6902121f920f0c2770546017413391e103c23a945af887b0bc606440ca8e6902123922027c08100ba07c47628767170a00340f88ec508f21d9c0278de701de3aec1518eb910a61e543c9905b0f1a18ac76183970896550c8fa842f09d239a429581771c91013e0f88ec508f21d9c067804f0f2a115424c404f806e1d9c36d963a801b3b2c0068ebb01de379c0798e8700ba1d9c0f88ec5016a013c3f087950f221b6c29f87b51b9a190c2b5814f2d96137c012453f8ece02d482d86db150258846e684df1c92053c012404f9bce00dc743808103e23b143b38c630dae58ea006c08100ba07c476284790ece033c1548a1d0f221e2c8ef89e9032a3af429f8e6880073b0402e8ec70ece07c476280e901ce3aec74380031d86021c0068ecb05522e12006cec301ca379c0f88ec51d8e1d9c027800d1d7d013e23c803b28d9)))) (q (q (ReplayFast.packedGroup 6 0x2be0218ebf109e3d6c26087072cda4a247638e691c92139440c929a81530eb40e2852480df3b041f88c4709ce138c7248ec7035250e2031c9bb22c626fa02cc9d31d8d010e000814f00de3a1c02c8ec500c6379ca65819b25121cb434b8043015207748038b8b09822c6c9b540a980de3a1c0318de729964a240218001029e066c08081d5014628ba021c06f1d0e018c6f394cb0202066c0b780e51d7601bc74380631bce532c0cd80591d8a02a42518001019e22f475c82a30b323b1c2c3928909be1cb40218e1f01a2015c0a78d711cd253ec0578ec3251a044a067c0591d8a01bc74380cf0151039e0cd81d681cb01bc74380631bce532c0cd814f000202a48a580591d8a01bc74380cf8b32018c6f394cb251252cc39640a980de3a1c0318de72996066c0a7800103ad018e02c8ec5029e3df40378e8700c6167402280710139018e02c8ec5029e3df40378e872c1a01140388063013b0494090810709b9018e03886ad0d6a07647dd8125052a3de2021c0591d8a01bc743814f0002010c6f3806303ae532cb4784a50151018e0218de700ae016476295c31d7e01bc743814f030606640cf819d1cd23b1c75e808305225a3c75d844508b6036c1538ec3072a11fc37791f48087053c949804322b601c40314059819e01640378e87029e000404e81d70aaa5a3204ec0cf00b201bc743814f033a02740ec914d0719033e0a7800100de3a1c067809d01ca075204ec059029e0274949915b0da205ac010409d80de3a1c0cd809c81cb01640378e8720de35c4000814f00de3a1c06781cb1191033e760805d00b201bc743814f0002075c0ec81830332067c0ce836d1cd23b1c75e8083019e1b44893827326ca3aea067cec100de3a1c000814f03ae066c724819f1d8e13a40cc8e690106067475e81831f760764a31847700ba016424a8de724f20374b47914d088a3aec45982a71d964174326905b2c9102a6025912901463f2a02cc0cf00b20276a658de680b301bc7438059033e3b1c0cc8e690192033c724809d1d7e387c0a78001009201fc03883ed09ca3b0409283bf11a640fc761844b182101660678e490152027475f8e1f00de3a1c0a7800101ca532c6f392e51f6e3b241f68059240a3af202ccec109ce240403c805901ae02040c980e71d8e2c2c76591d72c7a416c54040e79d82035c040858901ce4b24761844b1f0d039e76591d7056903960a7800100de3a1c8a58328819f033c0a7806f1d0e066c0a3802702960004038800b03a9033e0378e870336053c85c8bad00de3a1c0cd80a9013a3afc0a7800100a60754090837b05e24cb2058c05307360e74a418fca81533aec04e8ebf1c3e035c040806f1d0e053c0008d7100e202a4972804928d60964760805d08ee02c47248121024a00b40818fd1078a39a44d8818d04e6414c1538ebd033a2322058c09d1d7e02a40378e8700e201247e540a9813a3afc038806f1d0e379c12b80551f96532a001c779000502760d08e1e80f311ec23c8ecb16163b1a037c26702ae379c0a78045020201c4090402180e20492006c44b0931000e3709122800302c405a80030cce01bc0008e1f01ca00340a786c105e2012c054400d8002387c0728de700423b1c0378e8703e23b143b39639213900060108ec700de3a1c0f88ec50b1a11e43b380cf0102111c24c87930f221e5c372871d001a070404c8001007a00dc6318ea51bce093c75d82cd013900360378e87001a02d40bc862680df00340108ec72cda39a40c8800300de07bc05a80b7017222e470f808101da379c01b80f31d7607c476280211d8e11e43b39123285e1b6415482a30dca3b2c75c82710c5609cc5638ec280df02d405b80b91172387c04080ed1bce00dc0798ebb03e23b140108ec708f21d9c7529123285e09f436c82a905461b947658eb9158e18ac761400d8a5600340378e6900f2387c0bc8e8701da03cc073805104ad039e001806f020a008446980f880f30084001866d00de234c2a580b1020a012cb0d8441144101be00180b522b100360f88ec500423b1c2c480791d0e03b40378e1f00423b1c4258ec1001a3b0a03cc1f11d8a008476384790006033c05a858d0316039c75e80791c9204242b387bd0e3e054c0df41098042139476340e780423b1c0f88ec500de387c07381c106de3aec07790dd1bcd039e0108ec7031607c4762858d010211e43b380cf0e2e1c7c3da87990ad2126435c844b1d963b0c31582b10f160174760406f83e23b140108ec708f2000c06780b501ca03a40738de71d763a1c02b858d00de01e475e838506de0a9c0e0871723be168c44140798216062c993831d09be05142b3814f0f7a1c7c0df406f83e23b140108ec701ce3a1c2c680e5019e3924b6596a90e361b6c0c2402180061d9c0f88ec5019e01bc1c88e870e160bdc75f80211bce1274286803b0dae1b6436e87050dca1c740978e6900f243f445581bf1c3e161c07483411d7614ac1b781691d7a03f42f1407980f2387c17b8ebf00421274084412f85ee3afc3b381f10722008424e8de70a1a1b5c3b880031d8a02d40878f6f26320c9203cc2f71d7e1d9c0f88391004212746f3850d0dae1dc474380031d8a02d40bc88491cd23b0c0878f6f0a564bd2010c3911d0e000c05a80e51c3e157c17b8ebf03e23b140728e1f000601bc1c88e870e16) (ReplayFast.packedGroup 6 0x6f470f81991b9a02640b086e103521e644248ec308ea00320dec0e100860004b46844508be3b0c23a91008133038402180371b9a1b6436e86e50e3a02648fb95ef088a14fa09acec508f216242ad80e71d7e014c04a8059008604d47438f991c9213940ee81bd1bce057c27b89b6837b0fb402181bc83bb13940ca80430df21ed44e485671cd20706295966c837b037436b909a826b025402c8135004206bc929419980b2010c6ef885d124504d60738ebf02130164080806e81cf3b1404a83ed00b2010c0848ec70b1211e40738e87026a392497e8de702b341ec370879901521f8a09ac18b01c211e42c4804309ca06642b585670a5604d473489c90e061e640ac41358086040c0548f6f0932068c3ca92f71d7a1bf41ad8134833303843dc879702b302a424c40e79d8a042476384790b12010c00080e71c9213940ac81951cd259b40cc852b03ae159c0af87b71bce1b6c83d415982123b1c76280e71c921394021816f1d81039e000815901cd04260de8e87033e04240af95868213000402c8095074a06f474381c11c92067c76280431bce41ec0eb86d70df21dc41a98e69132e137c08441bd874a025402c81bd1c92070697e8422837b02540de8de7037f01f402c8020837b04b40d7805900ca06860b08020830b379c02190aa82df2064b1b40a9800211142298146812b02a404a8ebf1bce05162058110812b016404a8b8b0002056c0a28ec51f1e53420a2c0a91d7e100c7db8e870b1e025402c8abb18ad04262bd852b0086379c83d86d70ee24bd4761848f292e52e42c1409581523afc08480011f1e3b14201809482131a6c0008ec7021248ac34786ad0d5e1b140a28de7008a01fc0ad84f6828b137c76380a91d7e010c0008d710076102c0b78e87028a16247628bb912da438a0a2c0431d8e137c0548ebf0076102c0b78e87132a149c0ac87a31c9213cc37c814482df162c730963a82131a6c0548ebf02de0424743416f9f6e4a246f38e4908161394623410981523afc021858b07aa3b02058c04308c6116470f81131d8502a6054805300b203e2054cec100b2010c0168027005e041c08081031fa639247348445031a02a426f8bad132e1bec38186fd1f621b943cc871b09ee13d42ad868f16ca2e2c6348bb315be02c46f38fb71d0e415c76284631c3e08c40bc80d3286a06f2058c6dd00860ffc94e8dcd1d8a118c70f40a980b2006c0808e491d824cbc2738c4707fa187c764406f80e2586202ccec100b23b14000806f0212163c2c48e871d8e067c0ac81d680df02c405484c109be016476283f700de000472484f709ea156c34b81691bce3edc022807f1d0e04742c786f115c631645a7835b05d20c520b4c043253a13b47d88e87028b265cb368e68816302a426f80591d8a11dc0378043000249240588e4909ee15e42bb80cd05421bc47438fb71bce037490c92f91cd102c67ad8053249202a402c8ec5000204242c785891d0e3b1c0cf81590e5a15dc0ee80b1019a0d7419841098152137c02c8ec507ee01bc26a8043132a148c0ad87a7253a379a054c0591d8a0fdc0378c4709c6139c7638e4903520ddc2bd406f80b205140378ec1084602a4007c4e7001e0422054cec100de3afc1f680591d8a1354021963708461e043d385230b1e16247438ec702be02a2037c14500de0fb402c8ec509aa00041df83b5083a379c76080cf028f5a3470f40cf8086373436e86e10e3a1e6406784e309ce3b1c72492891d0e163caf790571cd2112c1d98ec2819f010c6e686dd0f4e1b5c37c81130a463b0c2c785891d0e3b1c94483b3019e39220a2c05900de3b0488a84df07da3b1426a804300025a3470f81451d7e0ed420e8de7253a044c7d887a71d86148c2c785891d0e3b1c0cf83b303ae39a40ac89971c910516b1b803f08a62682037c06f00b23fba037c06f00863b044de810989c6139c76390171c9101be02c8421078a014c76483ed1d8a010c26f95671d8210a423b80710242260407d81031c9239a40c6806f154d02a60cf958680df275430489dc80b301bc25680a91d7e0424761839500de1354021800107da016408e968d1c3e00fc22783af0ee61de43bd86e11b9a379c4c08ec11072392202cc0a902123b0c0a28f5b00b105161f68ebf072a135426f914308ca387c01f844f075e1dcc3bd95431d81042603780fd800203f202cc0430af60162054c06f000202a407ec489096502a6054841b1bce0fb403780011d82135476180fd1d8e122c25940fd872e010c27195cb02263a1c057d68f1c3d02a6256806f9d82111426a8043015e3a1c0848ebf109e3d6c1f883930982572c0378ec7093e15f40c181ab034a06a41948e691c9203f427381330df61c0c3ba87a9015104260578e8709aa010c23184591c3e3b0c1cb8109025e379c1ff81132b96137c2f08ec6825f056c7be411387fe0392084c4591d8611f42318e211c3e02bc743805d088a13540008e4909ce04241fe8ec902160ffc9728de682173a1c7248043022a058412982551d4a3aec04d86e70dc61bf496b8997108e3af2084c4e7072e010cae595430d4a3b1c3c0852b091616047d881a5019f265c73440af808602bc23183bf09b2116470f8ec3019e3edc0ac8de71c920ffc27380e5a16a3732067c04300023df46f383ff03ae06640cf819b133a234c76384f11369)) (q (ReplayFast.packedGroup 6 0x3c75f83f10086139c0088c47094a3b14234842302de0084734815f02064c642d1401189ce04b4000800d1c3e40840078ebf000a010c6b884f70ada15d401181730b2639a40b78ec4801b00fc0078ebf07e200142c3804300223b14252800d1c92139c62384f70ada15d42cc81731d0e0164734400d807e001400780910aaa0034237403f801e3afc1f8804300025a3470f803f1d86113c0318e4925fa379c89a8dcd02261b5c26f84e30ee24a2476392bf1d0e06a43274063807e3b0c23e80012d1a387c0078ebf089e0fc402184e722221a943c0852b1f62265c0ba8e68807f0004b468e1f00223b1400285870086003472484e7007e30bc2cc8e8700b2564c73440598b9257ba006c0111d8a003c75f83f1000a010c97e8de71b9a1b5c3bd929b1d8e16640d495411d0e2124006403f801e3afc1f880050b0e010c27391110f023ec43d389970a4e39a407f8103016100460078ebf07e200142c384770152035c04a84991bce1e5497e905b2a8a3922007c0050b0e010c760800f1d8a570c70f80111d86016401f8de71b9a044c36e84e309ce1c747638e490b3206a474395ef025639a201fc0591d820044761847d001e3b14ae18e1f000a161c021841b025e3edc7248e8709ce034c01f8c4702f2455427b85750c4d016676080111d8611f40078ec52b86387c040805d00a600142c3804307da0ffc1fe8de71d9204bc7be8fb704a6095472480711d0e3a9475d84e7030e00f413e8093221a3af40bc8e692666068c0b9810b231215bc2228baa8023003c7628ec1000200446f383ff0002003c76280111bce0e6422c808f2b86387c76080530086373436b86dd0df21c743d3805909aa54ac1ed841922fa018c08081031c9239a4273899680c708940944059800a161c02188050a46392426f84e302024a24763931901c9004620d8e78801f3b04021800108ee0fdc03180590f2a1e4436d800f1d8601e470f8dcd1bce4bf4010815f1c923a1c2738187002101e622f968c80b33b04031809907ee11dc24a8053000a161c02180cf1bce037402c80790932387c76184451b9a54ac1ed86dd08521c743d385d901fe149c26f84e309ce3b1c72483b32512039673495ef1d0d033e7608063013200840af8e8720ae111403e952a813301c44c24079800a161c06e805903321262007c3f7000a161c021905b0db6550c26f84e7001e39246f392891b9a3a1c0de8e1e80c73b041fb8477000a161c0008099005e0e640598ec322da387c06b844b00f212646f3879500c6416c0f0409989aa3b041fb80e500c6379c06e809901ba0fdc23b80050b0e016424c8e1f088a033a031c4d51d820fdc23b8495000a161c021800f188e148c20e86a9077e0f143d187a51d921dec3ca92ed2a860fa475d8ec30bca475c03192c9067e057ca4740e589b2135476083f708ee125400285870086137c29187a30f4a1dec3ca95431d864c1c2b6848f2ac642242228e1f01ae126203cc0430822373437087990dba1c7406880050b0e126423c847b08ea3b1c7658ec32632023c4128e691d7657bc03c8e8680b3570c76280012d1a00142c380dd0822016204cc1850f29025600285870086056202cc44508be115424c403f830e5aa427380110e2d0036734803f000a161c021840b001a44dc89a8dcd088a3b1476186dd09121c74af78e870b321cb494486972a7613ba006cdcd01a244ca002c005001a000402c845b2d19016604a80590132379c03e80208133026475f8095001a039476083ed1c3e010c6e686d70ef64a6c76386d90dca0194002848900b200040738ea509661114918809b04f23aec3bf819f03520682073c095001a010c002848900b2000402883ed00e2188409484b3005a111411382732461039604a80650132109a058c07125a502be08080712c35001602c800525fa379c04c8ebf1d860e54006809507da010c760847d015e387c6e6844f01ca1b5c26f84e30ee23b1c217848b0352481a057c04b00b2001408080f8800b3b0c04c8ebf001a02541f6804300023924002841f1d82379c273803b01ca550c70f87810f0a5a347d886e1088a265cb1d86a51cd2070474340059d86026475f809507da3b24002804b008a014470f8de71d4a173c8d440059c9206347248ec3015e010c04a83ed1d82550c3c08fb1132e39a404c8ebf00b2377c0af8e87030e587c099830f000a02c4222844f22b6387a058c09507da550c3c087a70efa1dd404c8ebf072a010c35283b10a5607140b98527034a1c22057c099084e025204cc00d012a0fb4021841b1bce3b040848e4909ce026476180e52b86387a04ccde71d82392427380b101f9003602c8ec501ce3afc029800d0b1e3a1c7cc8e491d8a00342c78e87026a3b1c0738ebf012a0fb40218ec109ce026420e8de702d24a742958fb1132e39a42a08ec30d4a039422280ae81330254762800d0b1e3a1c09a8ec7033e0004214815f03ad013e24980cc801b039c75f8ec500b200340df8e49009e02620dfc0531f31026604c818d89ce3b0204cc00d026a3b1c0008d711d8202640c9818d1d7a39a4994853b25f506662258e1e81333b1404a83ed00863ed400886d70f46149c04c894f1bcd0266006805902be3f92006c095037e0032008c77b0df20f8c0088132801b3b1474380e1026a3b1c0738ebf00a602541f680431bce) (q (ReplayFast.packedGroup 6 0x447409241d780e208140fd81d712aa142c1bb420583ae08140388513162908163628fe703ae198c332926f200e081408e8353156e2c7c4fc8acb161e332458389ed155108160fd81d7200e08140eb8071161e09e45544205840a13ec65f42058c7218ec10284fb15f1081636284fb16d22f0c5228a9318de3324b2d8ca483f7075c362922b00e22bfa0ebc6c524563f9c19f8205072207ec7c986230222327430f8ccf075216bc174867903ae18ec6628639153213e463b41fb840a0bf43628f930c46187c088835d09fa140c6568a3b03f50e4610286c51f2648ac8038b6f16d2188c1adc4fd0221081610286c51f263f9c332922b06b60dde984811086b7472c7ad857b19ce213c1f6835b095a101a17ec2050d8a3f9c3328f932456188c08882fd2396213c7ad835b095a339c2bd840685fb0bf40924205840a1b147c9922b0c46187c0888ccf0a1627541aec6c52456333c28184fd19e60d4c6594205a00e08144e686c5040a401c19f85af0b860e947c9860706ba07fc2e987c90ea641d4598435d86ba4e54233935286bb0b7c36291d306863e4c311926f200e43cc7db9450840b0ba419f85af0b860e943628f930c0e3f9c33c866324de48ac803863b06021d3c3a487c70ba607fc3678623040a0d0c16f939518264d4cb5e8a08840b243454c8205097e2a72178c2f1149d0d6e12a84dd1f6e110a19fc6c5245649bc7c9833f0c460d0667c832519a50cfe19f834106a70d4c2a986c51fce19948e58f932456074477081610c46187c2ac85c704aa3b7c57343418d8a3e4c311835b1f6e1e8419f86c51fce19947c986230aa60d0417e861f173a472c331926f0942171c4d4435b8d8a3f9c332833f2396014c1a985531f2649bc2d592f3282a276219fd26f19721b149378f9324560cfc669850104f2276219fcc8d0c72334c681861d09fa1ce213cc33f0d8a48ac80381d109023f9c331926f1f265a0c2aa820504f2095457343538d8a48ac8039573221e06a419f434180e249bc58c433f83a21b147c9922b200e169435a844304aa4712198ccad064b140c08842a18686076460e83250662452435786b52a5a008c150805302420d0c76f8a2d0cea490c19f8b390c5d0cfe11b862906531a34a4e42a186861abc01186b52a5a472c04e83290cd24d2c15043318d5e1ad4a96834303b20c94198819f142e2db42bf8335a4ca472a198c3430d5e076435a8023064a19d446480f5145a12dc41b89628653027405091b8864b0d0c35786b52a5a008c1c0817886471f4c088431f8266195218dc95b0636164218ec60b022105ae038826681cb05ac07243038eb62f4a0ddc1bb122e24cc0dc893c837706ec53c89e285ef187c48642f1805a009c622801a857b56fc31242b5838e4ffa030ca292bf2187c03042b182f61a72156cfd90fd64e1c1dd869c85431b0c4b184d2831b1b0c0c64291878a3012142c4c5074509e62aa8b2a800b102c0024271ac062f02060c02d0181099e0698b1c846319248174227809650fa112d51f08d507c6343880683df19d44f741e18b72229a0eec3ed1281075e25e879f2a0507061a8862c837b1a0487c835703fe06f20dfc219050a21620dec8130da506b60bd907c834b05947f191b4834319d42608af3152906667f88b1681cb0efc88a84a523960394b3f84c3204241bc4eb418d8d8a115a0c2cd0f06a230a20bcc33514bd05de2a691f282eb1834088416f8c1a27620b4d1a710b1059ea5e872e82b302743349286828f0f142a98051013904e626191aa826b53842ee41339e020ffc6f6412f8d064a92096c1650e01044e7848e771d323b9c77b81671c65042e0598e46821301c455b410785020c0a07ec04901da01fa073d42729d503968e18bea81af06b41918f3f08023802069c0e501ae013457c8515022203e4069860e81af034c072821901ce2162069c42d163e19ec56580d3160e013457c89f902ca45d43d787b30fd61d8c34e907101ad03e6b70885881a7039407c80d310b103e621d80e781ca013457c851523165bc408840e581ca2bfc0268e5c81cb2c540728b0f01ce03f4088804d15f218e457581c50a32255471180f915b103f6026851515f103e69bf855b163e1fdc1a88aca81cf0c7c58a40e5809a45fa069c21914c901360268a6501a62c5402685f481a72aa4026c0e701ca013458a81c501a62c3c09c83bf2919039e0698b0f009a2c540e28139074e5232072c04d162a07140698b0f027252342ab84a5084601f404e404d8796046458f965d28fe2bfc1e5869d0fce3db43f487ad009a2c1c2b284bf27ce26cc29840d782f62ada069c5870a0a1f5488a8afe819f574458e40b181b6478401c904c815f1fe483a40a986a2306204cc35725490256a6e8e83284a1512049cd09173601a203cc0012a924f92034cc271e11018e05b82bd2175016616b92d70e7d010e578857a807f154c1e94011881e0442007c49702210036295857e800300047604005807658ea000c00f1d7e00142c3804307e2003426a855309ba041c0008e4909ce20143d1877b0df2172caa189971d8e20c47614001800a00342a9800f09ba041c7ad8ba709aa3afc1c983f10b0e010c000928902ee3a1c73495cb1d8e529c0ad8de70076036403486d90dba1dd438e88212bde11140a3400d801a387c00880af1c91004601f80050aaa) (ReplayFast.packedGroup 6 0x124cb29430b8c2a5442181c409046e123473c8a1285f30744b698ee109161c8a15ed0671fc20594185917a85132ffc60142858cd6199c1298a9a83ef15345c841ad8ec649320d2d12d15f5066e10c80f882fb0c14b3a906282e7066c590405f80e2017a0a4c2c1011a23743e540878d0e4c92042c5170221020e0ff80fe810302040b9808311fe05f40e24083810205cc04288e3010641f4489408380e220ec0408083010e05ec409811910a207fc10c8829270e18f43a488a91fc20f2c1ca408580e2052404081a5038a05cc0408083010a06b448393f70d3a05d447f886f06ee03e20d6c081035a41f430388ff01060214b25934f0d3207fc9ab830c835b020c042890510ea0ddc9a741a582e602040bec1ad122505ce43780710fd21d74987814981a6020202fc05300bd0206142888902920204414414980e220ec0b988ef121e18ec0a48c0f11fd0526428881f22ee1c4c3b687111fb206e40a4938682e7243c31d82bc81030ce40418087010205cc474882302fa230c0d2917482fb243c0be817311ee1b0c411833911d2020c043808103ee237c25f8537034b1ecc38a817e82e705f4477890f106e243c361881f06720a140418085034a21fc47082890d6a0d14011883510d2231c1a8868510ae0cf4406855b28ee25741b181731cd90a2619c890f23020be20d2c90f0d86207c0be8671010e02141448303072218e446780230d6e154c45b84bd034a21aa1c8c28507210c0e48782850722020c04385390f621ffc2b284bf010a069498b947710850a2648782850106021c18188792302008c144887d0ec21ec429c4303921e0a140418085075a1ecc3d887630ffe46d41d783a30aca398ca3b931706050ebe487918110c10eb6041808722ea14e41d6802311ad0eb648786c30ce21adc8c08553113d0e8e0118866872b45d445d417d903e0a1419c890f0106021c040839511d222348bb81b90e1a05f47f084bd097e14d446188df0ab63d621cac083010e0e548bb870d1fc2464c19c88e2872b0a14444433992260a1419c8888872318e444243398106021419c881f22ee1c3483391b510dd0ce648782850106020419c881711061b0c2a6952d10b620b498787610e2605fa19cc86f121e0ce41c8883b205223ba1c8c90f010623bca3b83dd10a10dde0ff93568513243c142885b10f2220c987828910590ce636188ee860721141a8884285f318e445142bd8d52187c47f428583ae243a141c675171507f61818b0e83f7276c9ec40898cea008c5d392a3011259741de85b3027a041408a87df2e1614ca09ed255101e235401940898112023c09980b3236e2e9c0298023098219d409e86930b7229fc141949d20d20bea09ec09300a6189462d83630b7a3c22044c13300a604f4044809f03fa15cc2ba80cd1426198c4ac807103f507f60998ba708c61304983413d8266008c2a9867508da164c2a9813325461304586810103c2491431a826d021504ce0498053098204cc7db872d09ee49448708f808267024c029813d03fa331c0e2811106c629c4780813307ee0be478241fd89b6008c33a908e827b0ce415e809300a62e9c0fe8f5b022204f41428293828218e451f8bfb0372320a142cf5b023a2e9c0498053038a03fc48f81ff060a1d247b68285095a302a142c4d718fe31ec645952116b504f6149815b09ee3efc24784af25fe04f41428a308673024c19c8e9506c304441fb8e9286733a4c04984ad0126014c17c8ddb07fe0ce217cd60d02b603c4ac584b0857b4c548ad80930f410a1607f8b9a85073eac26641fd82620714492409383fa014c04981c50509024e0498ad10505024e04981fd00e2047c02981c502f1024e038811f01260f1c090810100a60f1488a80230cea29c41b18e4f244a45ac0a9807b057a3dec27b42bd94e25b02142c093078a4454663428383fa047c04983c5222a331c7148cf283fb047c02984c12189024e038811f050a01440908101057a014c8a186ad285a2e9c0ec8283193e44549a082f908ca4b747b281fd03b2107c1b18093038a24945388e8e85f33ebc14242bd974e047c141914300a6110c654838c85070b7c7ad811f050a0a0c1278051174e44540ec807125ce0484b4e8101282a44149124285a2861ab4a16911501fe4d04663411f86ee3d6c88a811f00620be208fc37722860af491f8bbd06ee008c8a182bd247e256414286ad174e445453e811e857b49141bb8f5b222a0af417c8bbc857b01f41bb8ba7222a2564a0d828522861ab40fb811d00a6008c21184650b6a3e3490d829b06c218acaf68a7f1eca2bd466381c514e20c7a08fc37722861ab40fb8115023a2e9c08d911500a6008c33a9641248e236c4ac826b04da2ef417d944528363d9408f82bd00fa095c17085b516f10be62e082f886ef0ed408d9115022a07841bb8cdf0066023418b4377876a4454011867504da27dc31a8317087e28f4349867e85f309b418b405380e20e4417c8a1f00a6014402592a306ee44542ab91b908e210d42e2437780a60ddc1c880510cd64a1c30243178c620c5c31a4391a4fe390c2d981e10982014c028884f0c0a0dde8a186ad245504c641f813086bb049426d87f485eb0bd408843539de23c041b78e92867f1a4c867404f833e013a17ecb710d16337213cc045013905c60b892812725081631c8b8283f7))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc13b82a30e85050e315829a827704ec12085e51b4e018c6c68d1b1b3e368401d94cc82770e94358846f0ce619c411e8da71a5e36842278fc681ef36742318d2e81d3105408840dd807600e46b040639b3e018c08883ff01ba03a46d340dd80c602fe1fe811080c748d406e824b027602fc25980630d661aac0b091c5096602fc0b080dd04a2050c09d83ed1ed203da0b0c07d0965050e30d80dc82770374128824b0c3612cc03e80bf07da058407b81a70276086a07bc06326b603dc1878d490002346c6ae80d9094600e405682ab056635fc6d48b490c5644246d18da11aa2112422e40f78cb61984195935a81df196c330832a817f02fc259814f01ba0fb4031807d0496094468d80011aba078c01c806d0dae40e40778d9b0bf24a2469d40ef8576525205fc4b303a2071c32d837b029e03741f680630d62198432f8d9b02be346c1258251065600046ae81e3007201b436b90390bf234ec8ee84c70af602fc6d240e984aa346a06ec67701ba19d409240dd81ba032405c80cb0cba3fbc5a48b790c5d037606e865d01d2566413480e900fa1ac43558c53039252e44ae40e981d2314c07780630ce6197432f890d1456339a077c0e900c6160c6d240e981ba018c358865b0cc219c432f80c701d204ec6d3832d02f606ac230855d1b4903a606e80e9033a086a074c0dd00c647f410d40dd80fa018c35986ab01ba2c940e3838906be25e407440dd85ba1ac406480dd1122420206ecda705be01f40a7865d0ce203742fe817b1a12367c2f58a850001037606482e305be0b7403186b10cbe03bc06e8b79112a150c6738da481bb346c1f68da31e4a1b843cc86d701ba03246cf842501ee00b4864814d088a34ec70785cb1b52124c6d240f78ce619dcab4893881df032403186b10cba196c32f85e50c024f1c1218b4909264ed42a180bf1a4e37246de8d671b8e175c6e140e985be0db40a780630d621acc355865f164a071c1c496530346151405f8d531a4e350484a82271a6902fe339867107e5018e05f80630496369c48080e91a36367c2008111095e12ca05fc0e902ea1974223811101de02fc0648207093903be03180ef248a2c92077c65d02ea111c08880e900c602ec077842b12da1272077c65d02ea111c15a8671050503a6112817480c7050c33986710492018c07b914508fd018e0ba80630c36044412a849c80c7092431b95f302ea179426f865d05c2018c17280ef01d2165c1218da31a3634bc6ae8d9f007a0c62031c65d0cb6032c03142e18c6e57cc32e865b01ee2d24a6282e4849309240a182e10356069c96642e185b60da2124c1430435089632e865b04920954300421b8ce619c423f41438436050c0ba865b0cc2197c11e90db0665086e0ba8661043603cc11e944703a9086e0ba86610ce208f49d794470436578c141421b8d6219cc33a80f7040e02fc45f84b0840f197432d8ed682eb10f4338867302ea086c10382e1096609543128497044a123e07981da844b12cc24b86750cee1ac48b88b3f2c3608943398671198d0b86338867302ea094410d84990c4a0ad417084cc856b1ac435595ab2b6d081e338867302ea094410d849904aa092c31286ab087a081c07f96fd2b560b847c442078ce219cc3128661040e511c15a42078cea0fb43038673038a35740008d1b042600e40f187e90e962cbc5b3806d1fe2081a21ec65d29c90ad633a8fe4843719d433b8125087a05d417182df05ba095412582510d62196c32f82b5248a086c2778895091e114407f443d85be19cc33891fa82eb19cc3388175087a369c0ba84bf0ce2134c8f58b9b1b35134e3388d090cba031c0648f831b5217a42cf8000897f19c425f86750cbe54a44b044bf897e12ca170c2e105b62d1a266c6b10d563e2410e44bf8ce219cc6d38c5b0cba01f4add95992b3a1dfc7c18630896719d433b812488571ac4359842a895f01f415a959d164905d60ba84af096619d4338867704261fa4133889b197112ce0ba86731a0512be339817b038a340a0bac65d29ca384491a8da702ea05ec7b296170ce619d40bd865d29ca1ac4355864d23aa032494284768947078c816914e893b346c1fdcda307f6367a24cc6b3248e57ca24bd5ab27fd11fe2de8d9a88f74f4c9d093368513154c144420184020bfa23cc1c519e5048e547863d0245101e10f840688ef071434d8b130a2233ca236ca930c7632ca1f4c51507d10c360ff830c88d7573415b44698c0e471c0ba8cb888cf01c4069412393a2048a232d171025111565f3912a88a74fa4895434d8c9641d41a6444b81fe07fc3a5864b20ea2f62223c61b0b2d10be12787d2884348fcaff4205840a2d6a186c30d14c90f0e7d9807d22e103160618cd307860312207ca8b15f9084e1588212880b187c35443c3880a0f0a203cad310b10f8e2aa8fb8861b41d418642b182f641f41f1947d05610f8e1f1805302f641f4556840702f641f48ff440787c659741f1805302f641f437a817b20fa3ff21f4c51b19590f8e158867d02f641f4685817b20fa16e465f85152672319a1eec6751f5626c2040c65d0ce6575a02cc08100b10f6e04087c287ab0204b7b43c781021bb21ddc08121490ed6040943c8767020485143af81024a421d6c0810d950e8e04086f6872b020482e439181023f021bbc08120a50cf604090248673) (ReplayFast.packedGroup 6 0x36c46295c70dbe468c6b640379aae417c6ac400787da018c06886d70ef640e401b8d5b1ac6355c05880db000e0b246b5403787da018c01b803b9b2635bc6c8839301a900de1f695c7007635cc1c9852907ce4a6c1f28d7709be35e4242808f006e35f202bc015007a001468d804300d6106402083ed00ae023405e80d10dae1dec6a480d902ae367c6ce915f07ce4a6c24284df1b4a00dc6d440d180c658ec4628d46817b03d446e405780ae01b636b83ed118a01b202bc2c508320fb43bd80b100ae36046c183e725360e4c29484df1b0e0f946c281ab090a023c44883391b1502c61f68d631ac20e4c29483e725360f946b284df1ace121404788af006e35aa02bc77b00ae0fb403181e50162364c6c8839307ce0eb426f84e701f634e4190962c81630fb4058406b87da018c6cc8d6901b600e403586d70df240e4ae38d7b02820b1403186b303e602f4075829f1fad02f604683a1227223745da8dc91a7e05444e48d428137018c13040438ce219d404d89fb002a00142f280430cba196c32f84f5017a25140f98630817b018c12b409b800a00f402184ab013606ac45e865d0c61026e01e84ab000a1ac432e86ab0b4a237431840438bca439201ec005002a19cc3388111007a18942f280bd25be34540318d1902221ac433986b30ce219d41e98463088a22fc14f8d11008609f404d84a10952077437395b50e560334ae382c51a2d02f600a8111027602f201ecd29027635a201dc0631b26571c6ba4005800a005401e803b0c3635a201dc03d000a00ec30d8d28807700f4002803b0c3636fa01dc039000a00f41f685e500c6197432d80ef083236646d98601278e036c153803b058e01ac06880f50dae37243bd8ba50a523712077c00524ae00f2068c19701dd01b61f680630cee01acb1d806d01a2351c0a7809681ab078c94a403d802a044405e8111002a018c33986750276346468e8d21054e01741f88d1f07a6116423184451a46344423e803d01aa09f43938189032e344c7c88d268277044403186730d6619c433a840b07fe36d46c983d308c6111414f8d3304fa26bc0a781dc817b34541ff8d628087044433a83e918bd00160028015008604ec05e8dc91b66065c6948d690072018c6cc82a701b603bc6df414181623622077c3ff02e502f6355865b002a018c35886730ce2197c31283ed094a2d2c27785a50082050c05e81411ace365c6de82a702ea060c0c9818f112234f46a091dd047203ba0bac0631b2e036c03586db07761e742428dc31b9618ac0588d868283018c0cb81411b2236d406d82a70906138c1e340bd80c6363c05e80db22cd05ce24183ba8283065c02b806302e601ac36b877b2536364c6b182a70282485c6e08db90c5602c46c14173ad1e03420a1c0631a32347c68e8d211a4e0a9c02e84832536065c82d839501aa5a3c6884141832e121c1dd413b8cb6001432f86710cea13bc4fd40d180c6036c0688d2c817b36ac6d6929b1b61010e32e808d017a3842002c65d2be205cc03180431a5200546b4813b1b6e355400286df0e8e096c0318d991b661b3416a8d8904e63dda021c0150276010433986710c4a0fb40b980dd02ea12940a180db00d61b5c36c86dd0dbe1b6c3b886e50e3a1d1c0d380db088a018c35986ab0716122c04d8043054e05046a58d4d1a56116c6a792e9257e1e7426f852b16c1010e24586b10cbe36ac6d68d3108b636bc97484df008505060ab80db0ce619c433a867703120dbc16a81c3180214440a0820315b5050e33880630ce61894252844507da00540208d1f1a26347469080df23c60a9c0c4814300ba0e4c688845b1a4611f43ce833d0eee18ec1d84175802a010406e81751a35069e6af82d71a8905d603186b30d560e2c6a486730ce218941f680db00d61b7438e8d9b02ae036c33986710cea06241b781c31802161c288829281bb018c6c6404181ba347c0208d1482e71aac0b98599115e45e462441738b3219d43398671086d050e33a86710ce6018c3598091053e10da09dc6730ce204ec20c8624827700540318d291b3235a46d98dbf01b600e401d8f91115e16641f68f8d00d6111423186d91a6e1b9404d403b9a5200e40318d99054e19cc33a8d55031200ec23e8dc507321164954403b9a52018c6cc80db07fe0eea01bc6b10d560b240d5821d0671005600a80630ce61acc33b8d1b1b3a015401d824703d6369cab48d9f080204ec2f285e72b5a36a4ab6817b006e57140a140379a36018c6c680db0cba19c433a86771b4218d41458d2f006e5a5c27385011a7627740b98464827736746cf840100c6363433986750cee04ecb0e83991b4214a43c293890dc2053cb81413b80c6363406d8d9d08b203dc9208da0807700546ce8d1b00c6097c20c811107fe367a00ac01500c619cc33b8d8d1a3636a4154803b0276097c6d381eb081a55bc13989b08277346c00a82470002018c6c680db1b5219cc32e865b0ce22b546cf83ed000d0056031813b04be196c33086750cee363468d80011b3e00ec15283f507260444462861b0dae1b643bd929b1b4a442419581750c5635fc00a80fb25a505d668d83f50076018c6c680db1b4211f497483bb09be060c273910f1a7504ee339865d0cee091c0f5813b26220a2c31a83a5084e252209dc2c703d6091c031813b0c56363468d8da71a5e)) (q (ReplayFast.packedGroup 6 0x26458483290d8a16cc09a86af02ee4f5c92a8a390d5a02645648c0f06c6053c04a837500d2334c533883c8133053c92a85b3026a4f5c51c883702224f8c4f684ad0fa601fc05b8840812f1104047d255177901a621f85b324aa04d49eb8a390bca27b441b8177029e023c564809708120e3caef8f830c9a264c05380c7058e303c0a5800100d2263496389e0812f16cca1d8078811f17942d9813522fa044425687d300fe0914204807881030ba41ab874c80db1474088406ba0fa1fbc3b787e71eda1fa43ae8bdd1fbe1eac96090870152064415780df090e1cd2031c31702ce09bc904405786ae1d243a58f6d0ed24c5c5778372807b01b401e8ced00ae01c4583806327c633aa031c08128ee33bc3418ce516ea2f3c53485af069620ac98986591002331427086be80af101404040438752044201ec08f138a00f402b82b10086018c3f48ce511363292031c057008632940bd803d02fa14540ff80f90221015e0408063007a010c65280570a2a46440884043979e00f403581c505621fa43a5907505d6010c6778c0d0fde1dbc3f4875d299e421cb1189c280d701c4583806b012e5b7c04b8081011e03fc111821111ca2fb44e2409794ea023c9ce89c480d701ac031408f810201c40a780970222023c04c809b165203fc0ff814700c62c0c056d3c50561026e047851919490266036808f19de01c40e282b10fde1dbc04c89f32db62b1204cc08f038a025c15887e90e960444038814f0102146418281ff01fe2ca465240978a42023e6768a4b00da020401e947719de4f7c5ba408d81be0dda040cce100e22c1c5e78043181a292c0dc943319dd01b6606804383ae33b4677804302f601b49bb8bce80db075c2338cec80d705ec5e682eb1305010e0eb804319da018e0e28ce48087075c676803d0086015e07f81ff16ea5734303900d14e9010e01e8b75008604641e583c1194a013e28a811080870ba44c1403d80e22c1a01dc1c5183d00e64fb8346802b0c3c0e28c1f061e0714683868106ae00e400a869d06ca1fdc8c187e70fde121c0c587550ede0dc415480df0076191200ac071061e071400a403b8eca1eec1d183af00b60c4a01cc5e506ae1a0434d807100720264a30876b0fd61d6483e85e915f6033a01cc071061e0714340869b11f6295c13380390d3a1fa43a5803a80730ba41ab8681007a17a4321864115f61a843ab81b703621d2c01c403d86ae48443fd874b00e200ee34d8ff104cd00e68e08376802b29c434d826717b229a401d8b830d36099c60f8a710cf600e49528015034900e634d8a71183e099c5ec8b8314d200e447d867b059a0b3c01e8015208e4db43fd8275166d0056114869b14e2307c1338bd9170600e468185b90c0e18fca438015199e1d242848731165900f614386a1062a121c322818b0f760e4201cc67b0c0e00e416582cf007a010c82580af15f500ee5c188fb183e00ec0278039825e0dc42f48038809f19ec30382cb007a0a8c02182870d420c5424380df03160dda021c607045217a412c81ff26d900f687f94930ebe07fc3ac931b04b100ee33d8d030b7200ec01e85be8083121c1d9403d84c618c431f936d17c20a1a01dc67b254a391436a92a7090e079439e40398ed61d6457d401584ce333c5c18a69111d00265fc937d192100160048161000900260888d9f07fa369c00480050cb619c412680808013002400a800500fa19c433a8960802b002400280151b3e368c01bc3f702210056078822a8013005408880091b460fdc6cf40158012368c31f80050d621aac3388677002a369c20e8d9f0b5616846ce815f0ab600dc4ee918d012e34ba01bc0050cb619d432f934913824bf427a401580c6002448080050d62196c33086b30d5619c42d58a170b4203b4452804f070e366c163832b173601f42d895a68013001432e865b0ce21234004841f094a369c6cf8015000218042f58d091756569a00ac0050012107c6d38901094a12343388675058e224415a8bab03bd0026246800501e2018c6c686730ce20444258800904a618946ae8d9f049a1794000822f07e203da004c1111b4e0ff46cf400788060442002c6710cee099c03180051a363654004811101ba001c339825704be07fc303861b00020a94259814f21361b5c36f90390e8e0b4c49895cd045a084c80581e88013001424e4007800a368c0038063000a346c6ca800904c219cc338862507da181c0318d8d1aba005413f914f0dc21e6401c80631b1a19ccab780ad05520a9c24d83652029005633986710c4a35740318d8d07da453c3708799007219cc338867704ce3414101956f015a18e424d40079a3600240028063002a36341238da7000e08e488981eb00c6365401b82730cee19cc33880cf03fe197471c8e1104c60a2c5f18d2f29264e5c89140378ce219cc68286b10cea19dcab493111b3a11c41d54015801219747b2956d0c61002668d8005002a00246d340158c360fec08840098bca0054002803707da08f46d1803b0f9a1f3c3bd86e11b3e500c00487d680770fb42f28613038a184201bc1110802104c6dd4015800a349400a811107f2348200ac607000a10a2003c65d02f6169c4f84005802a0014303809a800b001432e8489091a18ba002cd1b007a0fb40028015008601ac20c804100ae001c05e806d00c61dec81c80370076) (q (ReplayFast.packedGroup 6 0x12942aa8439039d036e16d826b052e25f416840d585621f9c7b6817b1832403c9b1863f01a9036631d8071038a0ac43f4874b2af502862a1803c80d3234c01e403b93460272017c69b0245009ea448019805e00640e881c90ca1006600c8c49005e01c401d9495152e4b4c00c802f1892525409f966100d2008c07f92bd03b6067c8cc4019805e268c0348019042e0b7c07f80a1157100660178e43005e006401984cb2a510066038803b0032009c094406980e206bc017803b05621fa43a5870f00d22a4406c8511161e29341828281030103663878a4314e62bda034c2b10fd218ec4c58b0f113632b201dcedd005f00bc0e881c500d100be01d802f023e035e001890c8077035c01d81c5039a071c0388e13038a2dec58788eb25b6181c40a847681af07141b6801516cd0356219803c81a71364a4840d1803a025a067ce090846044205ec3d300aa006c2fd403f8d86302401f9298800b001443240b1800a3ef2057c005172d02760028a54813700145ca4097800a442a047c00524f501ee00281f480eb001490f404b800a0e0a01ac0050d6d002e002866e8007000c7f986652555000e038804b000644540728035038a002c4e5404b80160efc2ab815909b900d688a80e5171e002e025800301ca00d40e283bf0236002c4f3842d0aae137425c91c3007a445413883f30a621ebc7ec939e809700d408e80d2806b09c48fd800b8aae0efca8f834f01ca445400191c3077e16dc08e855709ba19a425c826d13ee18d431f842d07e600f400582fd0a621ec43ff86bb1a1d002e01e81c5046614c43d787b11fb21ffc96281988007000c88a800b094a01ec706400b80160efc2ab807100f60272005c3bf00ea108a001c07100f644542ab83bf2a3e002c51484d5088a0fb414a8279006a012c1d3813103b23a447498e1d1bb6000c410407b8aae0efca8f807d12b2046c62284dd00f608d451b8b9f256a40844f3881d086a437c0a4863080f70efc03d84a680c7263c023c063008e27fa031c063005e495404d809904a6543c5de4063813208340174047813200bc106802f0132026c0238063011e00ae018802b17d9018e01780990136093c2a992012bb602bc2d9820d01e24a4c03892e70432094c05b94f508aa00142d983471082018c04b86b6815f407c1c240638b66018a054c2190131026e054809b013201c401781110a42255405781ff043211aa057c1110a4200bc92a809b0c0e05bca878381270a04149b440a984e200ba04dc02f273a00bc04c809b077a4914824409b8136026401780a70aa613747ad8669098a495418b81ed17d9029e2568e090221026e04c821f005d0266088802f102616cc0b4869b00e2099c96d851516d101fe2a8803c80f3518415b402f838a00bc034c015170500be034802f038a1a6c088852112ca0bd496d406980d201e4261807f016607ec7ad407980d2071408883e903ee0f22034c1c500d2044403c81c50a12333a03cc07f00f207443639537005e1a6c5d389c70afe49144b7830925b62bb462d407980f2044428d85ba80ff243403cc1c50dfe2b440e280699faa0442017c1c501462c52009c03d013244ac00983c500d21ab42d9813522fa4954017863103da23b4905809b0d92029c03f80b7057e097c20d807d00f20c1c2b689ac814f15c40b6840e813700142d9802f0c6245f48958013076e07b409a809b241618bc21f80690d5a49543638385014e525c580970f22560f1412f807d12c1029e2d9863122fa44ac0f6925519aa23b203fc5b30c6201fc8be409b802645f42d9802f0c620b0403fd06b241100be89580130b664f5c99f884129ca0b1c12f807d00e20f140924013a7ae026c09c80130d5a16cc09a912b160a0dd2009c09b027244ac356802d1fa6004c2a188f50a89004e002802d0222026c357917d00265c3c1228cb10fa6164c0734013a4aa16cc09a802f2256026c7e9802d00264754204825f177a01fa009c09b022201a4009856d00f234242848cd2802749548be912b1fa6044425680a70fa601e4aed801314ba27640da8cf8814f00bc0168bbc813716cc09a917d24aa10ec574965103da28e44fa919a813300f404c964b012f16cc053809b2a1e45f492a8fb3012e0014349949c812f029c04d81390d5a45f404b93d711ea386204bc00522fa16cc09a80a70136543c0f793d724aa3ecc70c843f00d2527435786ad081e025c08880a9015e1b24a4b842f070902be00286ad081e04443578833177a166c3e9807f17e6562405b920902260c6c3df40a98d5a246c36393fc814f45f421d8e18813716cc8be91bb1c31026601e85b322fa4cfc04c85ff2b2e08ec9044099800a16cc92a917d026a498c8e393d7267e2c2451c86af0c9202642fb809b014e486c45a40a780e2097c03e812481370014419809b128616c42b8816d0fb5026e15c88b4813316cc92a917d026a0c2c9eb8b09147201c43568667021e1f44142840f09ea16cc8e386af0852025e00285932439025678f84e31e5d01a6ab3809500d24f8c35781770b66495409a93d7147228ac2568111106e1b1435683752376025c607884112b60d8c05b807f01ad025603492550b6604d49eb8a39106e01c436286af02ee1ab48be81ff1592303c9f188412e1e031ca7284c704be058c03e897712aa256c81b4069800a49542d986af02ee) (ReplayFast.packedGroup 6 0x34e264803c803f007c973402b8736034a00fc01f005504762d9845282171a4472640799fd6255a027c557021500ee027807906b200ea08cc4e309ca392a08bc111044213f45e5404185d60ba4020400980123412089c00913b903fe004818481f7002409840f98012342207bc009042903c6004945e81df002452040eb8012045a072c009198d038e00491fa81b300245db40d5801205e2056c0090ba902a6004844c813b00245cd409980122442046c00919b1020e0048c288103002452f407980122daa035c0091555018e0048cfc80bf0024687404f80123302023c00917c501060048b32807700245e2402f80122e32013c00919790056004889313b9002600a8009004e011c0718af51219009e004802704e20ac400a807101b225fa013c2b10fd21d2c020801580e2017c01780ff04320054158844b0fd10056013802f01fe086400a803a805f0024071800300a6044402f802f13720024059802f01c6000c029811100be1424468833a809b130c01e402f84e20022013c04d007a009c01782b10fd21d2c02084b700110136013802f009a022c031404d804e00bc15887e900e21d74004805f009a013c13d806b12fe4e3452b406b811600ba031c05f1549013e056802e808301c418680fe805f00bc0048af5008d00be013800901c62432013c009004e017c054802f008e024c56889ca805f009c0048047248a038c16f80ff0412085c40d8443071a071caa88bfc804f119c15887e90e961d6c04580e480130024017802700be3bb2013c009004e00be0cd804f005d00ee02f8204804f00bc013803b001228ec2888478807701c40048a3b05621fa43a5851103f9009e00a805f170600bc01d8027009d00ee02f9194805f002401d8111005e086442c804107c60fa2020ccbf1802002401781bf0d5e086442c8813015219ec0318c190da618fc165919d140a117c14f403b8012017c0cd8cb2805f017c65940198102162ca1a40098d360064004806b005e03bc4a8402f801201ac656801907d2147c0888067005e18f44cf402f801201ac01d846700320c3c04c81ff2b9a240410683e90222046447680fb00ce32b428f8505005e30040208c72805f002401d8019061e02640ff846707d2044403e95cd1202083408c83b700ce16cc30383c3039a071c01788152e1e222c12f406b8076119c00c830f013207fc9c387510e26145408880670a220024528806b00121a6c2f8863d126d01ae92a862122560edc03383c3035e32044848aa0807701ac01d817b14d6002400c869b0c7a2d5c0338b6480d7006401d800902f61a6c2888b6514da019c5ac403b80760ac43f4806b01e232fc0048cad00320cbc04580d500c730041a88bc280772da400c809903fe00242338511060a4dd45c040098076013c00c80090116018c03382b680c70064004808b0132495401d80630232146428a811100ce0edc041889c80c70064004808b013207fcae684668013018c00c8467001241f43f4874b00f20c3c9c381ff013101e6031800920fa1fa43a5803b0032119c04680eb01ee16cc203925503fe083417f82e7013a01e47fd408d89fe00ea004c01900c6119c0bd881303fe002404640419fea06f4a6480410101023653d8a6f104e3fd40de94c9010250d424382a9032a0232004c03b003205ec00480f7856e01e6033804e8013018c01d801908ce05ec40981ff0cf6146427f863d0c0e4f5c2d98407055a14543b587fd0222019c7b88bf900f2002407d911729920106a1a82a9008103c600c80eb81f2013a031c019007614540888067167500ee65f801900763004039809903fe16cc33d8467060a1d4c3f7869d00c611a41974063803219ec233803b180201cc04c81ff060a1d4c3f7869d0232183c2d986c701e2018c2ef81d108b2302201dc01901d600ec08880f1803203be033832e807700642d9840724aa14842848b69007607fc42c9641079e03bc04e8c9c81df00640bd84672a1a098c7ef8bc280770ac43f4874b003216cc203925508ce41d417f82e7193a00ec4bb40eb88ce19ec156875f0ffa4df431f88d904c63d9c5e1409981f2026200cc01908d9039e2aa80348033243434d843701ce1454088801900fa01c41d384648033039c27f805f0032333a073c5190e4902a60cd80a881cb017c5ec40e38006011a06cc69b175e099a066d6bb0079020e0e883c280bf071403882b10fd21d2c02f85c301060d3202fc05f038a0ac43f4806b88ce07fc301405f88ce017c0e280d905621fa43a58a3700d6046c3ad811510e200cc132888710e501ae23381c505621fa43a5875b12ee039c290811080bf017c23381c505621fa43a580cd180201ac176820080d703640e2817b05621fa43f38f6d08ce033407180e704e601aa071c75d007a2f0c65f82eb0cf653bc7ef92c1038214b419b406b822205ec1f485092e1632844fe88ad00d50336073804e80bf0364922882f038a170c066805f01c9033606c834305be0a5c1359353038a4af434d924506da039c0bd85c32ab603342398435046218947588f271dee07140bd869b01ce170c312844501b209cc2e88f152b863cac78f80e3072e0b643a0843081cf000c0e282b10fd2119c301874b0eb60c0432b85d124b62f0a072c467038a0ac43f4879b0e9603941938cac81cb119c0e282b10fd21d2c3ad865281bb)))) (q (q (ReplayFast.packedGroup 6 0x1be3c4875080ab034c0bc4053823a054409780328057018c0b38026801757e4123810b00aa0784afc85d900aa51dc005802b27a224b42ab9238805757e4123810b077201ba005d5f90bb21a44015800a80a3058c027c14902a1005e7f886af0d6a015c02f4005800a04840b08005009e01ec02889010c0e002402984c10aae213c059801701120364622820906c602745704017800a01c4011804f00f6014462d86931202014c16f803514fe16e400b920f020a09b417d4051800a024403d809b0226014403680f680a301d40288055000a026c048804f00f6014c25680ef07ae3cac19f862480a30014055807b0146026c089809100ea130442780a700a23f2204dc18f013601d40c7820905be008c9258c4502c102460c780050112012e51d804a80eb02ac03a849501ae001403d8091022601b40314091800a01ec03a80ef092a155c0c795ff0046024490640d79dc200ea055c005009e038c04dc04f000a04cc01180890155024604d905080eb01c4048804f00f613040b0855701ae483494082f108b20454250924503c2414431a89a90d2601d206bc0f10122013c03d800500a602741b180fb0112035a07dc25d01f63a3a08ad20d0aae01ec91c9051031e008c04d40f182c21304427809102c2118c027800526a6038a06bc009013a0d8c0788ea88137491c1368959053a117c31a4091800a014c08a809102c200140278f2b01c601ec027920d05e213042ab9281000a008c16f8421052e189482881f901350246038800500a6044c08d803b031e099c9a9809101ad063e0028121809e038a08dc005022601c403d811b25460484080809282c3013c00280e481b3076407d8e9901b2004408d404facba013a06bc02f00c6191c040404f800a035c027808901d5013e00280d7009e1b240388b3d0069046e0ec80fb1d2904561b1809d1e09035e002805301530d2407540a7895a03bc049ce5502aa054c6fa8fb71d29013e02784db0aae154c03d80711302029a027c0930aae013a049d2cf09b64d1203dc0930006013e07580058d1e014c88e931300f6008c08a84c101521a3c0028557241a13d491c815b009e48ac1049221053a570c05487a0800b014c566868f24561ab48a1811b015201c4002407b823613040548071159a1a3c029922b27c61ab41ee914301ae01ec1eb93db09ea0e740ad82570b4e18ba03dc0d7098201c4566868f24560f743569313022a02a491c84f5009e056c03d825681af48ac34793e30982075c08a811b2be6292406b804f244252aa06bcacd121902a6566809301ad014e0548c0f00a65974054405380a603aa054c07102c21ab491581610aae02a20b0d1431dba0d72054c053015104b6040812d004d04c609885a48287124440541318ab2058208ec13102860542068c11f011d02c601d8a3b01c502be2dc8e1902f224bc9a786650cda0134068404192f200ee03881d704ce02bc03981d7023a044c0ca8749005e010401d808c808315543638041230a0662020c149031d00ee3aa80410a023fb401d800302d902be057804b8096075c040404b80e6075c038826700961d240ca404b83ae012c03882670d8e06540cd811f0161066e83383430ea21c4c02388f9263e40420c9c081008e08fc046411d8096075c363811d0aaa064c8bc8385035e074c2cc845102d605240ccc0812a4e011a0cac0410601064e08e882f0356075c039836b05920b0446c80e2823b075c07586c723a61654058404b83ae0b7c07586c70aaa04740e595b703ae012c16f80e3144e185c5ef8990823b075c04c804b04622c92057c1d701d5012e0c982dd0042154c057855305c61b1c57a811d233a012c73c85aa815f475411b80ae8327075c16f80e2831f034c050414b9c5e3bcc13e8eac821f181c06c8f9b01d1036606c83cb01d2592c07540d98012043c07485cd01b2038c22c85b90c6a20bc131805f008e05aca498082821f03a448081850296018c25680710aae0ee422c83cd04ce063c26080e30b7218d40d08a7f04da0bec087804701022ef400a8150831f052c0bec063064a02320a5c1850301048e09180a081d3052c07481850302316a0bdc1d72759052e0eb80e9029625b40c2817d061e181c0c9817b2ace53ac88780c3031d064e0748185029606440be8357271d0646612831d183d063e669831d199d05eea3887f30969052e074818502fa0c3c303841b000616d47c681d706d20644ab3818f0296508c0bd419183ae181c18785b51f1a0da4ab3818f29d6052ca1181910326305c60385071311064e1ab8b528323030c1f589bc82fb03a4afa818502fa2e0a0c7c1d72ace4d6c2478968830b0f14a00417dabea05f418e800322ad05f6afa8b8881d303a41e2817d0303000c07240e981d205f630386a882f727546838c1f17060d5c1f540e98c0e316c07483d11202181c9eb8bec81d33df40bd80e9017e37c20bdc17b1efa37e40ba8f1e82f73cac01b8f1e82f3052403f892f02a20284016903c807b058c01e4111882e04420bbc3df022105d61ff811082e70fc4088416f882204420b6c50b022105a61f0811082cf143c08841618a56161201ec545007905662a3803c82a3152401e4149887600f20a3c43f0079050e220803c828315c401e413b8af200f209cc56d007904c6267803c825f134401e41238a9e00f208fc54d0079) (q (ReplayFast.packedGroup 6 0x3c140af8e9501be1e740c1836680ab0a9402a80df02be3a5202ad02b0e5611f43ce83d5031239540ae8e94809f02fc0ba8df51e5609545618e2f1de6017401d82531d5a052c1268001054a078c1178fc3051e4a5c0bb8f2d009e0b0c1648ee31e0a079c1aa8732809f00cc1878001054a19348df87f31e523c14188819702ba1fb41b78e94807700249f18f1b006600ec74a804f051a00940ba80bf02d237d4795837d25260954129814b157206ea027c009007601c494c8553024900ee78d817502e637d407e8f10804b00ec0498009007600940029313010a01b46564025804a4a2474a4025804a055c6fa403b801200946fa814f1592188c9dc8f2b120200ec02781551ca9013e004807100c230b201dc0251bea055c74a4025801201c401d8e95029e054c72a8101024e001400f80252ae64a6405d806080770024076814f00764ee4a98403b8066053c0ec4039819202e4065848b007500be58f800515fe00cc56c800900aa01a403182710d8620448ed8005009e042458c8b1502d20c742d7802f0bde4df2017c009006618fc03186c300d2039c9228039188a25540d980730ab6159401740739ebe0024a3b8ab680d700cc56c40698012018c202864a80c701540028b0f064a2bfa02ac00914520024019805500e21a8c56b800302f5015602a807100121a8c0018ab50c722ac202ac05500e22c3c02fd3b900110156b74855b0ac201a40b1847a80a3014402a805f197e00cc6008cad2dd62da202fccbf00aa2da4004805100aa4ee49f184df14b200cc6008357159d01560049477001232b40288a2906490146028800919662b3464e40518012014465693131939014665f8071193a2be4105807500a21a0c65c8053a7c60022028c03318022f0c1a8882b2d61013e341868519a5012e3118008808f187c00440419746030201ec63b19e500ee5bc8016806b257c34a403383ae0022015c02b02e605146ff402b9bfa05d479a40279bda05d4780401f80121ab47c98009004e1ab47f3866509b6007a013c0090aae0bda011c6190011007e8e584dd109e007c00486ad1f26033c8ad825304aa294a00fc0090d5a3e4c31184ac802b002436183350046007c004834506fe154c0eb82a125321b0c2d28171004e04c400a8fe70012570c0d480c70cc61a343488303048250544ad831e804f01340a895830b8e213a00fc00900460d142a982a1003e013441b8b9c804700242a991f2803f002436192992b0a04c2004c071004e002401980350b664d2c01580990522154c00f8023051200b410889f704da04f431a86af0286051cafd88cb02820a6438c94e5118254da011c02301a900d601380ea8067009c072402b80460024002805f00a60232013c16b00660024017800925f2155c0388027009a013a013c55b04ce00240028192804700ac0048035009a009c0118005007601cc8e58ee100820be422c80ae806b05ac019c0330012001402f8565032500ce0048005011900ae0048ad1004f002401380030046498c0724027801200140be40238012008c57a8180804700240138005005604340138009000a03e49ce8c5b0c4a008c78f402f8292005a015c00900764e74058402780120014013802b00e60be2015c4ad01de00ac04580a4805700ac0548c5a805700ac0548624805703bc25680f9001200140118f5c804f0024002803b0219008e0b4808c802f01340914015ab6604c2004c00901d601c400a8009004e020c02380e500be008c01781f1015a047c133802b011a005c019402380460234038802b8012017c3428027008e020c1a880e50b66099c2df875b04c61d24a0c863080470024013804701ca16cc00a802301a6520c133802b023e00ce01e80348057011c041805f00c629dc0404027802a0344031802702ce002483580e4802b05ac0048047025a0392004c01500aa038c004882f005500260388055008e03fc00a8009004e010c13385f31976058c1ad802b00fe05240ac81390119005600a80550012009c04680e300be0144017804713f61554047803301fe012a029c04700c6020c05688b080670154004814900fe0054046868501c6009c04c808f01ba308c041804706a20204019863f0d7a516c3fd81b31136044c1078266806702644fb8053020600ca028c08d00be1a1425d805100fe0524035808f094a3e8c0418047013e0bbc03d91610c6603e413181ad0d1101ee177863f26fa021c3fd81630fba05642d6814113d618d2035c07b01190146187807b00be1554047809d008e012e5438080802b01c4133805501c6008c00a802f00a2155402580e70106011c04088550079014602f8063002a00bc0238081199201fc0698149019a04ec0958150802b015403580e3008e20bc031807104ce02043ad87510e260224089801527c201fc069805081130204023802729121e3c0d7807f01a605240a8816311f901ae038808300aa009c00482670102226c3b4809106e606bc05684a50b46011c09c81650be501560b5806b01020154023816501fe17ca02ac08900aa008c035807f230e011c01ec0d301fe1b242f981390079015604480470b6604b402a406b8102009c044807104ce026c03580470b660bac02a84bd02ca0af43868749020e05fa04dc82f2dc600aa048c0ff008d0226013808d00ce0d6a03dc4fb00c501d62ad85610199) (ReplayFast.packedGroup 6 0x7c048806d0cca13741d2800d0b4a025c303809d0022001c7f8874f00ae1e1c4ef811100ca1202008c007001a002c029807100f601d403580330022024404e806d010e19940b4835b02da021403f801f1bb2137424083a500ca3fc403781108023018c029807b000e00944b680690022001404394eb02d22f6a008c01d00d1001e0098007013a004405c80070176001400b802382ce32fa00bc0070176001400b801d82ce021200bc0130f06004600380bb005a004c0414007800e017c00880690026001c24a804900be004467f8b7d00e22c3c4e793df14a1004600984950022005c00680831d3d005e0098495000e0124741805f27fa00440068e8f27f6393c0a989ce8023001c02580930026125402480cd014a141c055400780261254006800b00a6001c01f8361002200dc0b7858f1e3e37c412a824d1de2000402d801706a64ff478e818b003a41948728f20803b00f41da40178076021a009c0550026001e00380888027029c02a801d049a0004009825304aa002c0068361006e038402d830f1de23aac15287290e563f0c71596f31e3211d41ca818702b63942009c01301460154038806110da0072009c0551c86001403880131ea6049c00b4013801a55c44d1813f00f20114431400d8026008c0064017800e05bc6f7400d80260034057401586b60162006c071001600340258015002e02747db801320ca035c01540178036586200ac013004600540028013001a012c0299065002e034c0134017801a012c7db4015801a012c00a816f1f6e37c200ac00d0096001400980251f22123400b830f20ca005478e8f211e02394435c84e519b5005e0098025091a00340258f911e3a3c8400b8023814602ba00bc00520ca00547808e510d72430a00ac005073d004e009800d0096002c038801526d63e440e4803102ea057c01182f10b8e586401a80168063003402581c91f22057c78e800b00e237c40a28f0d05e2171cb0c8f19002e14bc4af8e6e804705cc0ba8dee802b00340258025003a057c009c013013a013a009c04f002a004c006804b0016028c0118091033a285c2aa83d30061008e029800d0096005400980a3004602b4120800b010222e407980ed04ae02f406740158026014c006804b001601c400f804f015a024405180b1001203cc076801504822ea412b4013801a012c038936b21ae004c06080c68053225c0004013801a012c9b590d7018e0a84010400d812e013c039866501261ab405f809702be004c02480f500520034023849f292e028422c8426808f3e342da921d16f20282014c003015e4fca006c0bf012e04dc05380530016057c0098049084e00347c685b521a208dc0a6802926164aa2006c053012e01cc0af80130092109c0068663093e26a2009c0d10645003e4b694eb096a1224050400b81aa020c023809300e6198c09a85db27ae025c0058af517320614012802d019a003c8e6400b81aa020c023809300e6198c2ed80c90bba4f5c02980130c1e21041cc800d0196202c0128067001600b601b8f008053020c01440238046020c01680d700160262044c0371e1901061ad83308063035c016c02d1e7e05cc79b402d800e00dc79a4029818a424c05981191db10026004807100ee0dfa011c0232c1100760b780371be10026004801d006200a4496808d046a027c1954009816a0024016800526b601c41bf402d80e200b400e8128801703340b380a8801303d4076803100820014067801d00160c8c02383d701e6102405b808f011208d4426800904ad022607680f301123bea05bc00b0136036405b8edb00d9036600580ed01e602267b286ea808303d407680232c12033a011c047041a0102005c08900465032004c00b001100ce019819081af00cc08b40d5981e002201fc03f0011034e0198b4080c3018400440d180662d32066c18d001103263f88008818f460400440c180660d1a05fd567001102ee564800880f301e400440b98066115a059c033044102c6019853c815f00cc64d40ad80664522055c03312b502a60198bca814f57e400440a580661d12051d4770011027e01990f4813b4c4c004409ba3b6002204cd22b0011025e354800881273e4c00440918d860022047c69f00110236348800881171a3c00440898d1a0022043c033180d02160198c00810700cc1b140818066075203fc033131101ee0198c2480eb00cc5a240738d4e0022036cfe7001101a60198c1680c700cc615405dacd2336a028c051148901660288a06809f00cc0ec40498092002201dc033064a305a012c009007628a4019804f004a256c42f405594520022027c009007601263118fee807700249f1800900763c6c0ba80bf02e637d47958f1104aa3bcc027861f049a094cb7980011d5a3c8c02c80490e52015478282c905823cb477185ed17c101260048f1b02ea37d401d80bf1e56187c12682531d5a05cc78896f31e460164063800103c60bc412a8ef3009201c4187815f1d2a01740a680050d1e025caf683d880bb037c0008e550622061c16483db1e59016601981751bea00ec031830f00b205748f4831080b300cc031830f08fa02fc79581751bea09547798001054a009474a80df00b2395418884e724320da40d18e7280b300cc23e805d25de01647824063806602fc79581751bea09547798001054a00ec394872b00aa))) (q (ReplayFast.packedGroup 4 0x4246803900ba3cc200ac4d502ce001400880a32959004e00880a3000a014c1a040058022028c0028007004a004c09f80208027022c3798f8f09ed00460298013002a004467c8167197100460038025002640740068011002e005400e83571d1e0104256800b00e2006c6568af9196632742c580190c76026478381ff15261abc95e8f8e8037004400b8013002a001c012901d003a0d5c02084ad0016014c0b38cf311e2332c021809907de3bfc357801b2c12036c1208237005100760118cfe802f004c00a8b7d02ce2da200ac007004a004c4b6901d00220014887801516de0c945be4015800e00944b694eb002a0d5c67f832519b500560068e8f01863c1c2c58cca8027004402980710122004c6858b1917120ba400a801f00ae0c0200ac05300260274669835b1971004e048809d0022002c0388013002a005c0b48ccf15fe336c31c8c770aaa1c8200bc09d00260054008801719b60d5c0418f00802f0d6c0284015802a2dba009c09100da19940038025013a025c008800d0016007c26e85a50ab2004c5c18b6f0c7605a4537816d12ce1204ae1807704a6095414c82f306a5004e00f8091013a0044038801302d22bfc3908cda8027007c048806d0cca13740038025001a3a4c009814f02ae3df46f8401380e2004c01789f88027) (q (ReplayFast.packedGroup 3 0xc26a8001001a01c403e91712c32000402594408007000402580730cca024c356805500be02ec0038025001a014c0028c9d0006137407485b5243a443c20d8e991e5e37949ad8378800b0004025805500be02ec0058071000a32b4004800f1e5e4ff40548f08801f021465f8b6915f256bc65940098ac632fa002c001009601cc33280930d5a017c05d8007004a000c26e921d021e0252000c007004a01c4008809b01461ab44b684ad24720014a758061002600040b48041064a3c746228cff0aca0024026800e8003005400980110146026c3568007004a12b491c8071000a01844b694eb193a31140048235096a) (ReplayFast.packedGroup 0 0x2000c26a80208003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35885 : (runProg 6 (evenMask 217) (s35885,get4 s35885 0) p35885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R Z4953 u78 78),Z873,Z873⟩,⟨Z1828,(R (R Z5614 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2663 u99 99),Z6851,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4441,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1095 54),Z5251,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1993 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7374,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4684 u56 56) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5390,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2246 44),(R Z5852 u127 127),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3428,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4829,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1646,(R Z5493 u127 127),Z1646,Z1646⟩,⟨(R Z2451 u127 127),Z6462,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4118 u78 78) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z4981 u78 78),Z908,Z908⟩,⟨(R (R Z1865 u99 99) u108 108),Z5641,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u84 Z2708 84),Z6965,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z292,Z4518,Z292,Z292⟩,⟨Z1129,(R (R Z5295 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2058,(R Z5760 u127 127),Z2058,Z2058⟩,⟨(R Z3118 u108 108),Z7458,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R Z4742 u78 78),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨Z1384,(R Z5417 u127 127),Z1384,Z1384⟩,⟨(R u44 Z2262 44),(R Z6002 u99 99),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3489,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),Z4852,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u108 108),(R (R Z6546 u28 28) u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4314 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5013 u78 78),Z969,Z969⟩,⟨(R u117 Z1914 117),Z5672,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2842,Z7179,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z327 71),(R Z4586 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5329 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z5788 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7590 u28 28) u92 92) u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4782,Z535,Z535⟩,⟨(R u126 Z1539 126),Z5437,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z6282,Z2336,Z2336⟩,⟨Z3546,(R Z7779 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z782,(R Z4875 u127 127),Z782,Z782⟩,⟨Z1750,(R Z5545 u93 93),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6650 u99 99),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4379 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1961,(R Z5697 u127 127),Z1961,Z1961⟩,⟨(R u121 Z2953 121),(R Z7276 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4627,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5355,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2190 44),(R (R Z5820 u56 56) u120 120),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3359,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4802,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1600 u93 93),Z5464,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3595,(R Z7831 u99 99),Z3595,Z3595⟩⟩,⟨⟨Z811,(R Z4903 u127 127),Z811,Z811⟩,⟨Z1773,(R (R Z5580 u93 93) u127 127),Z1773,Z1773⟩,⟨(R Z2611 u118 118),(R Z6799 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4010,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z4960 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u44 Z1832 44),(R Z5624 u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2668,Z6858,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z5741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7418,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4700 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1322 74),Z5395,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u44 Z2250 44),(R (R Z5866 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3447,(R (R Z7739 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4835 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1655 u92 92),(R (R Z5500 u56 56) u120 120),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u44 Z2459 44),Z6486,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4243 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z4986 u78 78),Z917,Z917⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5650 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u117 Z2758 117),(R (R Z6993 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4543 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1139 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R Z5767 u127 127),Z2071,Z2071⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7522 u28 28) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R (R (R Z4748 u56 56) u78 78) u120 120),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R Z1388 u92 92),(R Z5422 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u44 Z2268 44),Z6022,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3500,(R (R Z7760 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),Z4859,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5522 u93 93),Z1726,Z1726⟩,⟨(R Z2505 u108 108),(R (R Z6566 u28 28) u92 92),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 Z1927 54),Z5678,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u117 Z2863 117),(R (R Z7217 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4594,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5334 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7595 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z543,Z4787,Z543,Z543⟩,⟨Z1553,(R Z5442 u127 127),Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R (R Z6310 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3563,Z7789,Z3563,Z3563⟩⟩,⟨⟨Z791,(R Z4882 u127 127),Z791,Z791⟩,⟨Z1754,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1754,Z1754⟩,⟨(R u54 Z2567 54),Z6702,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3783⟩⟩,⟨⟨⟨Z163,(R Z4391 u93 93),Z163,Z163⟩,⟨(R Z1049 u53 53),Z5209,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1971 u118 118),(R Z5707 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4647 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5366,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5827 u127 127),Z2207,Z2207⟩,⟨Z3376,(R Z7671 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4812 u127 127),Z621,Z621⟩,⟨(R Z1604 u127 127),(R (R Z5470 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2425,Z6394,Z2425,Z2425⟩,Z3615⟩,⟨⟨(R u1 Z825 1),(R Z4937 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z5588,Z1790,Z1790⟩,⟨Z2620,Z6818,Z2620,Z2620⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4038 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R Z4966 u78 78) u93 93),Z897,Z897⟩,⟨(R u44 Z1836 44),(R Z5631 u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6866 u99 99),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z247,Z4474,Z247,Z247⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R (R Z7445 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4724 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨(R u44 Z2254 44),Z5954,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3454,(R (R Z7743 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4839,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5508 u127 127),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z6502,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z4995 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u53 53),(R (R Z5660 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6998 u28 28) u92 92),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4556,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z5316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R Z5773 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3205 126),(R (R Z7529 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z514,(R Z4770 u93 93),Z514,Z514⟩,⟨(R Z1392 u92 92),(R (R (R Z5428 u56 56) u93 93) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6066,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,(R (R Z7767 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z761,Z4866,Z761,Z761⟩,⟨Z1735,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6590,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4359 u56 56) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1009 84),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1934 54),(R (R Z5684 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2940 57),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4600,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5342,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5806 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7600,Z3326,Z3326⟩⟩,⟨⟨Z551,Z4791,Z551,Z551⟩,⟨Z1557,(R (R Z5451 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z6330,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,Z7796,Z3569,Z3569⟩⟩,⟨⟨Z803,Z4887,Z803,Z803⟩,⟨Z1758,(R Z5564 u93 93),Z1758,Z1758⟩,⟨(R u54 Z2579 54),(R Z6757 u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3821⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1070 u93 93),(R Z5221 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1976 u118 118),Z5715,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7356 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4664 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),Z5373,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5837 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3385,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R Z647 u78 78),(R Z4816 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5479,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R (R Z6410 u28 28) u92 92),Z2431,Z2431⟩,Z3620⟩,⟨⟨(R u65 Z847 65),(R Z4942 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1820 44),(R Z5597 u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2640,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2640,Z2640⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4080 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1856,Z5636,Z1856,Z1856⟩,⟨(R u84 Z2701 84),(R (R Z6907 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z269,(R (R Z4504 u56 56) u120 120),Z269,Z269⟩,⟨(R Z1125 u118 118),(R (R Z5282 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,Z5755,Z2052,Z2052⟩,⟨(R Z3069 u127 127),(R (R Z7451 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4735 u78 78),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1366 u28 28),(R (R Z5409 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2258 44),Z5986,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3470,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4846 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z5512 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6526,Z2489,Z2489⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4301 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R (R Z5001 u78 78) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1903 117),Z5666,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7020 u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4578 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5325,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R (R Z5780 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3231,(R (R Z7568 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨Z523,Z4775,Z523,Z523⟩,⟨(R (R Z1469 u30 30) u61 61),Z5433,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6190,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3522,Z7773,Z3522,Z3522⟩⟩,⟨⟨Z774,Z4870,Z774,Z774⟩,⟨Z1743,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6630 u99 99),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4368 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5045 u78 78),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1951,(R Z5692 u127 127),Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7255 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4614,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5349 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u74 Z2171 74),(R (R Z5814 u56 56) u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3352,(R Z7615 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z573 74),(R Z4798 u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1566,Z5457,Z1566,Z1566⟩,⟨(R Z2396 u78 78),Z6354,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3575,Z7809,Z3575,Z3575⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4895 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1762,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨Z2602,(R Z6772 u99 99),Z2602,Z2602⟩,Z3830⟩⟩,⟨⟨⟨Z185,Z4427,Z185,Z185⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R (R Z7361 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z386,Z4674,Z386,Z386⟩,⟨(R u121 Z1277 121),(R (R Z5379 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2241 u99 99),(R (R Z5844 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩,⟨⟨Z654,(R Z4824 u93 93),Z654,Z654⟩,⟨Z1635,(R Z5487 u127 127),Z1635,Z1635⟩,⟨Z2440,Z6438,Z2440,Z2440⟩,Z3641⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R (R Z5605 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2657,(R (R Z6846 u28 28) u92 92),Z2657,Z2657⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3997,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R Z4954 u78 78),Z882,Z882⟩,⟨(R u44 Z1829 44),Z5615,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2664 u99 99),Z6853,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4443,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5255 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7387,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4686,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5391,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u44 Z2247 44),(R (R Z5854 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3430,(R (R Z7735 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z705,Z4830,Z705,Z705⟩,⟨Z1652,(R (R Z5496 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2452 u127 127),(R Z6466 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4119 u78 78) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z4982 u78 78),Z909,Z909⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5642 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u84 Z2712 84),(R (R Z6982 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z294 u78 78),Z4523,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,Z5763,Z2061,Z2061⟩,⟨(R Z3119 u92 92),Z7459,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R Z4744 u78 78),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨Z1385,(R Z5418 u93 93),Z1385,Z1385⟩,⟨(R u44 Z2264 44),Z6006,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3491,(R (R Z7754 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4856 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1706 u99 99),(R Z5519 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2502 u108 108),(R (R Z6550 u28 28) u92 92),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4315 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R Z5015 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1919,Z5673,Z1919,Z1919⟩,⟨Z2843,(R (R Z7192 u28 28) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z328 71),(R Z4587 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5330 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5790,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),(R (R Z7591 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z538,(R Z4783 u127 127),Z538,Z538⟩,⟨(R u126 Z1541 126),Z5438,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6286,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3547,(R Z7780 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z783,Z4876,Z783,Z783⟩,⟨Z1751,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1751,Z1751⟩,⟨Z2560,Z6662,Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z5056 u78 78) u127 127),Z1023,Z1023⟩,⟨Z1963,(R (R Z5699 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z7277 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4639 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5356,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2194 44),Z5821,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3372,(R (R Z7647 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z599,Z4806,Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),Z5465,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2407,(R Z6374 u99 99),Z2407,Z2407⟩,⟨Z3596,Z7852,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z4924 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1787,Z1787⟩,⟨(R Z2612 u118 118),Z6800,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4014,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u44 Z1833 44),Z5626,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2669,Z6860,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5267 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z5742 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R (R Z7424 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4706 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1331 74),(R Z5396 u127 127),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u44 Z2251 44),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3449,(R (R Z7740 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z714 7),Z4836,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,(R Z5502 u127 127),Z1656,Z1656⟩,⟨(R u44 Z2461 44),Z6490,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R (R Z4988 u56 56) u78 78) u120 120),Z935,Z935⟩,⟨(R Z1870 u108 108),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u117 Z2761 117),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z298 u78 78),Z4546,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z5768,Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R (R (R Z7524 u28 28) u92 92) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R Z4749 u78 78),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨(R Z1389 u92 92),(R Z5424 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨Z3501,(R (R Z7761 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),Z4861,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5523 u93 93),Z1729,Z1729⟩,⟨(R Z2506 u108 108),Z6570,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3733⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4330,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1003 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1928,(R Z5679 u127 127),Z1928,Z1928⟩,⟨(R u117 Z2864 117),(R Z7220 u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4596,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5799 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R (R Z7596 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z544,Z4788,Z544,Z544⟩,⟨Z1554,Z5444,Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z6318,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3564,Z7790,Z3564,Z3564⟩⟩,⟨⟨Z794,Z4883,Z794,Z794⟩,⟨Z1755,(R (R Z5558 u93 93) u127 127),Z1755,Z1755⟩,⟨(R u54 Z2572 54),Z6706,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4399 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1053 117),Z5212,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1973 u118 118),Z5708,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2962 121),(R Z7325 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4652,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5370 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R (R Z5829 u56 56) u120 120),Z2228,Z2228⟩,⟨Z3378,(R Z7672 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4813 u93 93),Z625,Z625⟩,⟨(R (R Z1605 u93 93) u127 127),Z5471,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2426,Z6398,Z2426,Z2426⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R Z4939 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5590,Z1791,Z1791⟩,⟨Z2623,(R (R Z6819 u28 28) u92 92),Z2623,Z2623⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z4967 u78 78) u93 93),Z899,Z899⟩,⟨Z1837,Z5632,Z1837,Z1837⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6867 u99 99),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z264,Z4478,Z264,Z264⟩,⟨Z1116,(R (R Z5274 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5752 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z469 74),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1362 u28 28),(R Z5402 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2255 44),Z5970,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3456,(R (R Z7745 u28 28) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4840,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5509 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6506 u99 99),Z2482,Z2482⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4278,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R Z4996 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6999 u28 28) u92 92),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R (R Z5776 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3206 126),Z7531,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z515,Z4771,Z515,Z515⟩,⟨Z1393,(R Z5429 u93 93),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6074 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R (R Z7768 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z770,(R Z4867 u127 127),Z770,Z770⟩,⟨Z1739,(R Z5530 u93 93),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4360 u56 56) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1012 84),(R Z5040 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1937,(R Z5686 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R (R Z7251 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4602,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5344,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2131,(R (R Z5808 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3333,Z7602,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z553 44),Z4792,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1558,Z5452,Z1558,Z1558⟩,⟨(R u126 Z2386 126),Z6338,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R Z7798 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z804,(R Z4888 u127 127),Z804,Z804⟩,⟨Z1759,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1759,Z1759⟩,⟨(R Z2584 u58 58),Z6761,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4418 u93 93) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨Z1977,(R Z5716 u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7357 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4668,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u108 108),(R (R Z5840 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3386,(R (R Z7692 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4817 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5480 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2432,Z6418,Z2432,Z2432⟩,Z3632⟩,⟨⟨(R u65 Z849 65),(R Z4944 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨Z2644,(R (R Z6842 u28 28) u92 92),Z2644,Z2644⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,(R Z5637 u127 127),Z1857,Z1857⟩,⟨(R u84 Z2702 84),Z6920,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z270,Z4506,Z270,Z270⟩,⟨(R Z1126 u118 118),Z5283,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2053 u56 56),Z5756,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R (R Z7452 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z481 74),(R Z4738 u78 78),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1378,(R Z5411 u127 127),Z1378,Z1378⟩,⟨(R u44 Z2259 44),(R (R Z5990 u28 28) u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3471,(R (R (R Z7749 u28 28) u92 92) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),Z4847,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5514 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,(R (R Z6534 u28 28) u92 92),Z2490,Z2490⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4303 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z5006 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1905 117),(R (R Z5669 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7029,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4579 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5326 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5781,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7578 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4776,Z525,Z525⟩,⟨(R (R Z1470 u30 30) u61 61),Z5434,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,(R (R Z6194 u28 28) u92 92),Z2325,Z2325⟩,⟨Z3524,Z7774,Z3524,Z3524⟩⟩,⟨⟨Z777,Z4871,Z777,Z777⟩,⟨Z1744,(R Z5540 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z6634 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z5046 u78 78) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4616,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5350,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u74 Z2180 74),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3353,Z7630,Z3353,Z3353⟩⟩,⟨⟨(R u74 Z574 74),(R Z4799 u93 93),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1571,Z5458,Z1571,Z1571⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3589,(R Z7824 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R Z808 u78 78),Z4896,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1763,(R Z5575 u93 93),Z1763,Z1763⟩,⟨(R Z2607 u118 118),(R (R Z6783 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4434,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 Z1083 54),(R (R Z5244 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1987 7),Z5726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z7362,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R (R Z4681 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1282 u93 93),Z5380,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2243 44),Z5845,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3424,(R Z7716 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z4825 u93 93) u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨(R Z2448 u127 127),Z6442,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3642⟩,⟨⟨(R u65 Z856 65),(R Z4950 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,⟨(R Z2660 u99 99),(R (R Z6847 u28 28) u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4955 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,(R Z5616 u127 127),Z1830,Z1830⟩,⟨(R Z2665 u99 99),Z6854,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4447,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5256,Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R Z5737 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R (R Z7401 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4691 u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5392,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2248 44),(R (R Z5860 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3441,(R (R Z7736 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z4832,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u92 92),Z5497,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2453 u127 127),Z6470,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4200 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z4984 u78 78),Z910,Z910⟩,⟨(R Z1867 u99 99),(R (R Z5644 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2713 u120 120),Z6987,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4530,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,(R (R Z5765 u56 56) u120 120),Z2067,Z2067⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7491 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R Z4745 u78 78),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨Z1386,(R Z5419 u93 93),Z1386,Z1386⟩,⟨(R u44 Z2266 44),Z6010,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3495,(R (R Z7756 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5520 u93 93) u127 127),Z1712,Z1712⟩,⟨(R Z2503 u108 108),(R (R Z6558 u28 28) u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3727⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4319,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z999 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R (R Z2848 u53 53) u56 56),Z7193,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4590,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5332 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5793 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),(R (R Z7592 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z540,(R Z4785 u93 93),Z540,Z540⟩,⟨(R u126 Z1544 126),(R (R Z5440 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u125 125),Z6294,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3548,(R Z7781 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z784,(R (R Z4880 u56 56) u120 120),Z784,Z784⟩,⟨Z1752,(R Z5549 u93 93),Z1752,Z1752⟩,⟨(R u54 Z2561 54),Z6666,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R Z4386 u93 93),Z141,Z141⟩,⟨Z1044,(R (R Z5205 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1965,(R (R Z5705 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7298,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4640 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),(R (R Z5360 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2196 44),(R (R Z5825 u56 56) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3373,(R (R Z7649 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z609,Z4807,Z609,Z609⟩,⟨(R (R Z1602 u93 93) u127 127),Z5466,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2413,Z6378,Z2413,Z2413⟩,Z3613⟩,⟨⟨(R u1 Z817 1),(R Z4930 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1788,Z1788⟩,⟨Z2613,Z6805,Z2613,Z2613⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4019,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z4964 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R (R Z5629 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2674,Z6861,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4467 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,Z5268,Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R Z7434 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4722 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u92 92),Z5397,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u44 Z2252 44),(R Z5868 u127 127),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3451,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R Z4837 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1657 u92 92),(R (R Z5506 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2463,(R (R Z6494 u28 28) u92 92),Z2463,Z2463⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4989 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5652 u127 127),Z1871,Z1871⟩,⟨(R u117 Z2764 117),(R (R Z6995 u28 28) u92 92),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4553,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),(R (R Z5771 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z7526 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R (R Z4750 u78 78) u127 127),Z493,Z493⟩,⟨(R Z1390 u92 92),(R Z5425 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2308,Z6058,Z2308,Z2308⟩,⟨Z3503,(R (R Z7762 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z754,Z4863,Z754,Z754⟩,⟨Z1733,(R Z5525 u93 93),Z1733,Z1733⟩,⟨Z2507,(R Z6574 u99 99),Z2507,Z2507⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R Z5036 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u54 Z1930 54),Z5680,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7238 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4598,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,Z5340,Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z5800,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7597,Z3318,Z3318⟩⟩,⟨⟨Z545,Z4789,Z545,Z545⟩,⟨Z1555,Z5445,Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R Z6322 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3566,Z7794,Z3566,Z3566⟩⟩,⟨⟨Z801,Z4884,Z801,Z801⟩,⟨Z1756,(R Z5560 u93 93),Z1756,Z1756⟩,⟨(R u54 Z2573 54),Z6748,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4400 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u117 Z1056 117),Z5215,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u118 118),Z5710,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4662 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5371,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2234,(R (R Z5835 u56 56) u120 120),Z2234,Z2234⟩,⟨Z3382,Z7680,Z3382,Z3382⟩⟩,⟨⟨Z638,(R Z4814 u93 93),Z638,Z638⟩,⟨Z1606,(R Z5472 u127 127),Z1606,Z1606⟩,⟨Z2428,Z6402,Z2428,Z2428⟩,Z3618⟩,⟨⟨(R u65 Z843 65),(R Z4940 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨Z2632,(R (R Z6839 u28 28) u92 92),Z2632,Z2632⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R (R Z4968 u78 78) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u44 Z1838 44),Z5633,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2695,Z6875,Z2695,Z2695⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨Z2030,Z5753,Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R (R Z7448 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4730 u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1363 u28 28),(R (R Z5405 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2256 44),Z5974,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3458,(R (R Z7746 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4842,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5510 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z6514,Z2484,Z2484⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z4283,Z35,Z35⟩,⟨(R u84 Z945 84),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1900 117),Z5663,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7001,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4564,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5321,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),Z5777,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),Z7536,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z518,Z4772,Z518,Z518⟩,⟨Z1461,Z5431,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6090,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,(R Z7769 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z771,Z4868,Z771,Z771⟩,⟨Z1740,(R (R Z5531 u93 93) u127 127),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z6602 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1015 84),(R (R Z5041 u78 78) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1940 54),(R (R Z5690 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2946 57),(R (R Z7252 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4610 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),Z5345,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z3341,Z7603,Z3341,Z3341⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4796 u56 56) u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1559,(R Z5453 u127 127),Z1559,Z1559⟩,⟨(R u126 Z2388 126),Z6342,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,(R Z7800 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4891 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1760,(R Z5570 u93 93),Z1760,Z1760⟩,⟨Z2589,Z6765,Z2589,Z2589⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4419 u93 93) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5718,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7359 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4670 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5841,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3388,(R (R Z7694 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4820 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5485 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2434,(R Z6422 u99 99),Z2434,Z2434⟩,Z3633⟩,⟨⟨(R u65 Z851 65),(R Z4945 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨Z2646,(R (R Z6843 u28 28) u92 92),Z2646,Z2646⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z4979 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1860,Z5638,Z1860,Z1860⟩,⟨Z2706,(R (R Z6936 u28 28) u92 92),Z2706,Z2706⟩⟩,⟨⟨Z271,(R Z4510 u127 127),Z271,Z271⟩,⟨(R Z1127 u118 118),(R (R Z5289 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2055 u56 56),(R (R Z5758 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7453,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z482 74),(R Z4739 u78 78),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1379,(R (R Z5415 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u44 Z2260 44),Z5994,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3472,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z4848 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5515 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R (R Z6538 u28 28) u92 92),Z2495,Z2495⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1909 117),Z5670,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7173,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4582,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5327 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7588 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z526,Z4777,Z526,Z526⟩,⟨(R (R Z1471 u30 30) u61 61),Z5435,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2332,Z6222,Z2332,Z2332⟩,⟨Z3525,Z7775,Z3525,Z3525⟩⟩,⟨⟨Z779,(R (R Z4873 u56 56) u120 120),Z779,Z779⟩,⟨Z1746,(R (R Z5541 u93 93) u127 127),Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z6642 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R (R Z5048 u56 56) u78 78) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1955,(R (R Z5695 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u121 Z2951 121),(R Z7258 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4618 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R Z5351 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2183 u108 108),(R Z5816 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3355,Z7631,Z3355,Z3355⟩⟩,⟨⟨Z577,Z4800,Z577,Z577⟩,⟨Z1584,(R (R Z5461 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2402,(R (R Z6362 u28 28) u92 92),Z2402,Z2402⟩,⟨Z3591,(R Z7825 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z809,(R (R Z4901 u56 56) u120 120),Z809,Z809⟩,⟨Z1764,(R (R Z5576 u93 93) u127 127),Z1764,Z1764⟩,⟨(R Z2608 u118 118),Z6793,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4435,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,(R Z5246 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7367,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4682 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5381 u127 127),Z1288,Z1288⟩,⟨(R u44 Z2244 44),(R (R Z5850 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3425,Z7725,Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4827,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1641,(R (R Z5491 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2449,Z6446,Z2449,Z2449⟩,Z3644⟩,⟨⟨Z859,(R (R Z4951 u78 78) u127 127),Z859,Z859⟩,⟨(R u44 Z1826 44),(R Z5607 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2661,Z6848,Z2661,Z2661⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R Z4956 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1831,(R (R Z5622 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2666,(R Z6856 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4458 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5265 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R (R Z7413 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4699 u56 56) u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u74 Z1320 74),(R (R Z5394 u56 56) u120 120),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u44 Z2249 44),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3446,(R (R Z7738 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),Z4833,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u92 92),(R Z5498 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2454,Z6482,Z2454,Z2454⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4241 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z4985 u78 78),Z915,Z915⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5646 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u117 Z2757 117),(R (R Z6992 u28 28) u92 92),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z296,Z4534,Z296,Z296⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,Z5766,Z2069,Z2069⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7502 u28 28) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4746 u78 78),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1387,(R Z5420 u93 93),Z1387,Z1387⟩,⟨(R u44 Z2267 44),Z6018,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3498,(R (R Z7757 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R Z4858 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z5521 u93 93),Z1724,Z1724⟩,⟨Z2504,(R (R Z6562 u28 28) u92 92),Z2504,Z2504⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1000 84),(R (R Z5020 u78 78) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1925,(R (R Z5677 u56 56) u120 120),Z1925,Z1925⟩,⟨(R Z2850 u56 56),(R (R Z7205 u28 28) u92 92),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4591,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5333 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5794,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3306 126),(R (R Z7594 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z541,Z4786,Z541,Z541⟩,⟨(R (R Z1547 u78 78) u93 93),Z5441,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2345 u125 125),Z6306,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3550,Z7788,Z3550,Z3550⟩⟩,⟨⟨Z790,Z4881,Z790,Z790⟩,⟨Z1753,(R (R Z5550 u93 93) u127 127),Z1753,Z1753⟩,⟨Z2564,Z6678,Z2564,Z2564⟩,Z3780⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4387 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1046 u53 53),(R Z5208 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1968,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R (R Z7310 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4646 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5361,Z1235,Z1235⟩,⟨(R u44 Z2198 44),Z5826,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3375,(R (R Z7650 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R Z4810 u56 56) u120 120),Z620,Z620⟩,⟨(R (R Z1603 u93 93) u127 127),Z5467,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2423,Z6390,Z2423,Z2423⟩,Z3614⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R (R Z5586 u93 93) u127 127),Z1789,Z1789⟩,⟨Z2619,(R (R Z6808 u28 28) u92 92),Z2619,Z2619⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R (R Z4965 u78 78) u127 127),Z895,Z895⟩,⟨(R u44 Z1835 44),Z5630,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2680,(R Z6864 u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4468 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5270,Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R (R Z5750 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R (R Z7444 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4723 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5400 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2253 44),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3452,(R (R Z7742 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z4838,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u92 92),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u44 Z2472 44),Z6498,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z4990 u78 78) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5654,Z1893,Z1893⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6996 u28 28) u92 92),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4554,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5314,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,Z5772,Z2078,Z2078⟩,⟨(R u126 Z3203 126),(R (R Z7528 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨(R Z1391 u92 92),(R Z5426 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,(R (R Z6062 u28 28) u92 92),Z2310,Z2310⟩,⟨Z3505,(R (R Z7766 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R Z4865 u56 56) u120 120),Z758,Z758⟩,⟨Z1734,(R Z5526 u93 93),Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6578,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5037 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,Z5681,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z7248 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4599,Z334,Z334⟩,⟨Z1196,Z5341,Z1196,Z1196⟩,⟨(R u121 Z2126 121),(R (R Z5804 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7598 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z546,Z4790,Z546,Z546⟩,⟨Z1556,Z5447,Z1556,Z1556⟩,⟨(R u126 Z2380 126),Z6326,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3568,Z7795,Z3568,Z3568⟩⟩,⟨⟨Z802,(R (R Z4886 u56 56) u120 120),Z802,Z802⟩,⟨Z1757,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1757,Z1757⟩,⟨Z2576,(R (R Z6754 u28 28) u92 92),Z2576,Z2576⟩,Z3800⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u117 Z1062 117),(R (R Z5219 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u118 118),(R (R Z5714 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7355 u28 28) u92 92) u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4663 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5372 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3384,(R (R Z7688 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4815 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1614,(R (R Z5478 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2429,Z6406,Z2429,Z2429⟩,Z3619⟩,⟨⟨(R u65 Z845 65),(R Z4941 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z5595 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2634,(R (R Z6840 u28 28) u92 92),Z2634,Z2634⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4071 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R (R Z4973 u78 78) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1841,(R (R Z5635 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u84 Z2696 84),Z6876,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z268,(R (R Z4502 u56 56) u120 120),Z268,Z268⟩,⟨(R Z1124 u118 118),Z5278,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,Z5754,Z2041,Z2041⟩,⟨(R u121 Z3060 121),(R (R Z7450 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4734 u78 78),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1364 u28 28),(R Z5407 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2257 44),Z5978,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3469,(R (R Z7747 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z4843,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5511 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,Z6522,Z2488,Z2488⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4290,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R Z5000 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z5665,Z1902,Z1902⟩,⟨(R (R u117 Z2771 117) u125 125),Z7007,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4567,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5324 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),(R Z5778 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7537,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z522,Z4774,Z522,Z522⟩,⟨Z1464,Z5432,Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),Z6094,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z7771,Z3521,Z3521⟩⟩,⟨⟨Z772,Z4869,Z772,Z772⟩,⟨Z1741,(R Z5535 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6622,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5044 u56 56) u78 78) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u54 Z1943 54),Z5691,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z2947 57),(R (R Z7254 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4611 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5346,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5810 u127 127),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z564 44),Z4797,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1560,Z5454,Z1560,Z1560⟩,⟨(R u126 Z2391 126),Z6350,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z7801 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z806 u78 78),(R Z4893 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1761,(R (R Z5571 u93 93) u127 127),Z1761,Z1761⟩,⟨Z2596,(R (R Z6769 u28 28) u92 92),Z2596,Z2596⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4421,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1079,(R (R Z5234 u93 93) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5722 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7360 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4671 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5376,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5842 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3390,(R (R Z7695 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4823 u56 56) u93 93) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1634,Z5486,Z1634,Z1634⟩,⟨Z2438,Z6426,Z2438,Z2438⟩,Z3635⟩,⟨⟨(R u65 Z853 65),(R Z4946 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1823 44),Z5602,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2652,(R (R Z6845 u28 28) u92 92),Z2652,Z2652⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z4980 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1863,(R (R Z5640 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u84 Z2707 84),(R (R Z6961 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z289,Z4515,Z289,Z289⟩,⟨(R Z1128 u118 118),Z5292,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2057,Z5759,Z2057,Z2057⟩,⟨Z3102,Z7456,Z3102,Z3102⟩⟩,⟨⟨(R u74 Z486 74),(R Z4740 u78 78),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1381,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1381,Z1381⟩,⟨(R u44 Z2261 44),Z5998,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3475,(R (R (R Z7752 u28 28) u92 92) u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),Z4849,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5516 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2500,Z2500⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4310 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5010 u78 78),Z961,Z961⟩,⟨(R u117 Z1911 117),(R Z5671 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,(R (R Z7178 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5328 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7589 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4781 u56 56) u120 120),Z529,Z529⟩,⟨(R (R Z1472 u30 30) u61 61),Z5436,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z6226,Z2334,Z2334⟩,⟨Z3545,(R Z7777 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z780,Z4874,Z780,Z780⟩,⟨Z1749,(R Z5542 u93 93),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6646 u99 99),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z5054 u56 56) u78 78) u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z7262,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4619 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5353,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨Z3357,(R (R Z7643 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z583 74),Z4801,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1585,(R Z5463 u127 127),Z1585,Z1585⟩,⟨Z2403,Z6366,Z2403,Z2403⟩,⟨Z3593,(R Z7830 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1771,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1771,Z1771⟩,⟨Z2610,(R (R Z6796 u28 28) u92 92),Z2610,Z2610⟩,Z3837⟩⟩,⟨⟨⟨Z189,Z4439,Z189,Z189⟩,⟨(R u54 Z1089 54),Z5248,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1992 7),Z5732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7368,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4683 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5387 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2245 44),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3427,(R (R Z7733 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4828,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1642,Z5492,Z1642,Z1642⟩,⟨(R Z2450 u127 127),(R (R Z6454 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3645⟩,⟨⟨Z864,(R (R Z4952 u78 78) u93 93),Z864,Z864⟩,⟨(R u44 Z1827 44),Z5609,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2662 u99 99),(R Z6849 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35885 ok35885)
