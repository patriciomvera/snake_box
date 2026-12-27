import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31410 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035947770123173978) (lf 909818391173873702) (lf 286725)) (node (lf 125905692565637) (lf 1080958476085968940) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 8855464088253328293964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040053) (lf 1130514568956166192) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 1035911484024553496) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8855419039062914973748) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 119855224012890) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3383707) (lf 6124994647185017716744) (lf 3383707) (lf 3383707))) (node (node (lf 3691192343) (lf 819740897981153308) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1026920779055136822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821457) (lf 1130507969470382092) (lf 17248821457) (lf 17248821457)) (node (lf 3211601) (lf 7010438369321756573716) (lf 3211601) (lf 3211601))) (node (node (lf 990879889489035404) (lf 1116978477548781596) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 1117024657037197370) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 1103478676466827296) (lf 16175177901) (lf 16175177901)) (node (lf 3506559) (lf 1071939182068809750) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 7895909108658213191704) (lf 936853188446388286) (lf 1089541)) (node (lf 12416508069) (lf 819754096684089396) (lf 12416508069) (lf 12416508069)) (node (lf 184725470445649) (lf 963886875604074580) (lf 184725470445649) (lf 184725470445649)) (node (lf 16712130775) (lf 16443179112) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 8043744270026546003992) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1080962875072053300) (lf 132503030849709) (lf 132503030849709)) (node (lf 2039961) (lf 1035953267077333092) (lf 2039961) (lf 2039961)) (node (lf 3424537) (lf 747672311913824264) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 1008892084880883740) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 7114063930) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 134700107087892) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 7674611227969055965204) (lf 3440987) (lf 3440987))) (node (node (lf 53328528777241) (lf 819749694074175532) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 1080980466318344256) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436039342) (lf 1130496975964553252) (lf 131957436039342) (lf 131957436039342)) (node (lf 1008900883591462956) (lf 828753601639006240) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 13221601413) (lf 810731499703140376) (lf 130854232637544) (lf 13221601413)) (node (lf 58827831877675) (lf 981883680853590068) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 9150666041026793046100) (lf 5704933443) (lf 5704933443)) (node (lf 2105595) (lf 134703328313412) (lf 2105595) (lf 2105595))) (node (node (lf 29138736029715) (lf 9150611964845915668504) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 981884780365217846) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 1117024657439916144) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 12416393365) (lf 85770363207708) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 1080980466318344250) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273482311) (lf 138001058545686) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178857) (lf 828747003898052630) (lf 3178857) (lf 3178857))) (node (node (lf 6644097059) (lf 918828887084367916) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1117012562409111616) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 1130507971215212582) (lf 132507191877809) (lf 132507191877809)) (node (lf 1116992772206690358) (lf 1071957877122252832) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 1187977) (lf 819738703521300504) (lf 999913472794427462) (lf 1187977)) (node (lf 3020251149) (lf 8265096207105371308084) (lf 3020251149) (lf 3020251149)) (node (lf 186922681647172) (lf 8855473100950141190230) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249018081) (lf 1130525566220091472) (lf 17249018081) (lf 17249018081))) (node (node (lf 117110136283283) (lf 774704904928591900) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 954863185017077814) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973774) (lf 1103496267042521096) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522881) (lf 738667311682322444) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 8855401011470265925660) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1035951066443415610) (lf 1597507) (lf 1597507)) (node (lf 135255904018598) (lf 1130500273828397082) (lf 135255904018598) (lf 135255904018598)) (node (lf 3252619) (lf 747680008495218710) (lf 3252619) (lf 3252619))) (node (node (lf 10773348923200854310916) (lf 8265105209906579554348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 126452293746752) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 138001058709546) (lf 2023669) (lf 2023669)) (node (lf 9060565056) (lf 828755801064947750) (lf 9060565056) (lf 9060565056))))) (node (node (node (node (lf 1161964990027153412) (lf 1117015861950873696) (lf 8781650069469870669862) (lf 1161964990027153412)) (node (lf 56628540137507) (lf 1116987274044571692) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854109071898083468) (lf 9150621000632472748108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 83571339952152) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 8855446060660679245876) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951382) (lf 8855464099248444571744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 8191029983444245594120) (lf 3293449) (lf 3293449))) (node (node (lf 100615582834835) (lf 7896026204447548293148) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1035927978309894198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 137998105378828) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 6125039689778361270292) (lf 3391829) (lf 3391829))) (node (node (lf 778273) (lf 1116978477951549468) (lf 778273) (lf 778273)) (node (lf 11953940561512599404548) (lf 963882476215304256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1080994217999302828) (lf 1130507970812559392) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 83571943931928) (lf 1071939182069088278) (lf 83571943931928) (lf 83571943931928)))) (node (node (node (lf 4630585349) (lf 702645111867277336) (lf 909834889216999492) (lf 4630585349)) (node (lf 12416508041) (lf 963869282075623476) (lf 12416508041) (lf 12416508041)) (node (lf 16174948559) (lf 9150566961834990714964) (lf 16174948559) (lf 16174948559)) (node (lf 16577650871) (lf 1103489673596534846) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 963853891597418520) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 954863182198292534) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 9150666049822886068324) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 936849886690279432) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527668744) (lf 1116978477548388380) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 483373) (lf 954875276826345530) (lf 483373) (lf 483373)) (node (lf 1603338648727339076) (lf 137998642249748) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375457) (lf 999900282278887444) (lf 3375457) (lf 3375457))) (node (node (lf 123705863938201) (lf 819749698637578284) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172895966150788) (lf 1008923970718318656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913489) (lf 1130507971080994852) (lf 62129856913489) (lf 62129856913489)) (node (lf 954862086109429812) (lf 7674593220167616217120) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 7231862348606289805445) (lf 8264952076524132401176) (lf 882809987549134910) (lf 7231862348606289805445)) (node (lf 1342130966965354539) (lf 98963160563764) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5839151123) (lf 8486484176279750525014) (lf 5839151123) (lf 5839151123)) (node (lf 2105581) (lf 134704133701702) (lf 2105581) (lf 2105581))) (node (node (lf 46731190542357) (lf 1116976278525526040) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 100062672191542) (lf 3557187621) (lf 3557187621)) (node (lf 14832803997) (lf 1130485978969063432) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 12416393353) (lf 8855355975473992138780) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 1008923970718318650) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 137998776188950) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 6125039690877872898070) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 1026915279751872556) (lf 12013838499) (lf 12013838499)) (node (lf 1486246156249423938) (lf 123152416636992) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1153054011731837104) (lf 1103492970520854566) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 117656804573242) (lf 8781505950983259668512) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 1207006483456303108) (lf 1026904284635545624) (lf 1071967769371410506) (lf 1207006483456303108)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681532436) (lf 1080981566769725526) (lf 186922681532436) (lf 186922681532436)) (node (lf 3187075) (lf 134705073422430) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 810733698726395932) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503578662) (lf 8855401025763917086774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610177982670) (lf 1103463281961631756) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342661) (lf 855785093665898508) (lf 3342661) (lf 3342661))) (node (node (lf 88521223397525) (lf 8486511165991677591580) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1035953265466703930) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 1130511268944838682) (lf 66528037642343) (lf 66528037642343)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251))) (node (node (lf 15369281699) (lf 9150548925446248644652) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104460) (lf 1117024657037197376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 1130514568553513002) (lf 2007219) (lf 2007219)) (node (lf 1117004866834595916) (lf 101166210400294) (lf 1117004866834595916) (lf 1117004866834595916))))) (node (node (node (node (lf 1597573) (lf 126452897923174) (lf 7674701312056231444522) (lf 1597573)) (node (lf 161635054829607) (lf 7822239241346715402292) (lf 161635054829607) (lf 161635054829607)) (node (lf 14966972619) (lf 112158642618444) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 138001461477438) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 918817893981454360) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 8855464075059188760628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711950551) (lf 9150621011627589025888) (lf 16711950551) (lf 16711950551)) (node (lf 3244301) (lf 7010483398720960593928) (lf 3244301) (lf 3244301))) (node (node (lf 963853893275631750) (lf 819740901202378780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639129) (lf 1116992771602710582) (lf 12416639129) (lf 12416639129)) (node (lf 6778806307) (lf 1103472078591655956) (lf 6778806307) (lf 6778806307)) (node (lf 3539285) (lf 7674566191972782178324) (lf 3539285) (lf 3539285))) (node (node (lf 516119) (lf 7822230229749414133804) (lf 516119) (lf 516119)) (node (lf 125907840311491) (lf 112157300195392) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574823) (lf 1103496268653133856) (lf 69826572574823) (lf 69826572574823)) (node (lf 1116976279532273688) (lf 101165405372442) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630683653) (lf 774702702684110872) (lf 12348883014) (lf 4630683653)) (node (lf 12416589961) (lf 1035926877187293236) (lf 12416589961) (lf 12416589961)) (node (lf 132506252353741) (lf 9150611997831264501844) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161192) (lf 1103496270666399806) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1026920777309962294) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 1117019159479009382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 7674701293364533772296) (lf 3162407) (lf 3162407))) (node (node (lf 10268893333) (lf 963856087936139292) (lf 10268893333) (lf 10268893333)) (node (lf 532509) (lf 112157300195386) (lf 532509) (lf 532509)) (node (lf 1603338648727093284) (lf 1103472078725873686) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795))) (node (node (lf 123156108116120) (lf 963864884029112364) (lf 123156108116120) (lf 123156108116120)) (node (lf 1468229559387742274) (lf 1080981565829988416) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1657386792662138960) (lf 134701181108260) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 1116991672695062580) (lf 7010528447911373914144) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1122313) (lf 8855247886883911794712) (lf 8191264200311683235902) (lf 1122313)) (node (lf 11544125602) (lf 7822338320538517733428) (lf 11544125602) (lf 11544125602)) (node (lf 14295916691) (lf 8486511197877514797142) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 16845176902) (lf 1941725) (lf 1941725))) (node (node (lf 46732801187861) (lf 6715389547731715719196) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 7822338321638029361206) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 1130496974085505032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 7674512144379207122956) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 954848890023739420) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564846) (lf 1117010363385823290) (lf 1564846) (lf 1564846)) (node (lf 108203214782563847118798918) (lf 1130525562327777302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375473) (lf 8191075027137100775446) (lf 3375473) (lf 3375473))) (node (node (lf 15235113123) (lf 1116987273641459756) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1035953265466703936) (lf 120410282221763) (lf 120410282221763)) (node (lf 1153054011597390000) (lf 1103503965637296166) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 9060728890) (lf 792723701350400036) (lf 9060728890) (lf 9060728890)))) (node (node (node (lf 95118293049477) (lf 1116976278525132824) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8265105214304626065460) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 8855446081551400173658) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 5460866824533992112136) (lf 3252619) (lf 3252619))) (node (node (lf 6641530511650192507012) (lf 7896017197248293535772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730988573316399126) (lf 981884782781349942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556818464) (lf 1103469879031496716) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260743) (lf 101164465848332) (lf 3260743) (lf 3260743))) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 125352782102586) (lf 15235326147) (lf 15235326147)) (node (lf 1621361844068098150) (lf 1130525562596212762) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3187075) (lf 855766397270605846) (lf 3187075) (lf 3187075))) (node (node (lf 12148121765) (lf 8486511174787770613804) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 138000118644778) (lf 2023603) (lf 2023603)) (node (lf 1117009264881107028) (lf 101166210678822) (lf 1117009264881107028) (lf 1117009264881107028))))) (node (node (node (node (lf 1335443) (lf 6641530511643681980440) (lf 8781505959779352690736) (lf 1335443)) (node (lf 15503581351) (lf 8412535051706494795828) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 8043744303011894837332) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 134703731900490) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 954846691000483864) (lf 14026940553) (lf 14026940553)) (node (lf 1369155863667154988) (lf 8855473082258443518004) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 2040021) (lf 1117015861346893920) (lf 2040021) (lf 2040021)) (node (lf 3227925) (lf 720650714149552136) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 918820090991296540) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 119852807749690) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 134702523645972) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 828753600833699860) (lf 3490135) (lf 3490135))) (node (node (lf 2214830105) (lf 8486313016404165951532) (lf 2214830105) (lf 2214830105)) (node (lf 13758931077) (lf 1008922871206674496) (lf 13758931077) (lf 13758931077)) (node (lf 132507192058031) (lf 1103512761327796256) (lf 132507192058031) (lf 132507192058031)) (node (lf 963856091224653852) (lf 828752502127362080) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 11074084997) (lf 8486276976612030644248) (lf 114361558171728) (lf 11074084997)) (node (lf 101166211170440) (lf 98964502691892) (lf 101166211170440) (lf 101166211170440)) (node (lf 8855446076609906966672) (lf 1035944470984310868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130745) (lf 134702925938750) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 1008889887871205400) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 1116992771199549494) (lf 3691405331) (lf 3691405331)) (node (lf 9224362949183415074970) (lf 1117019159881777254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326247) (lf 5534689831825006821388) (lf 3326247) (lf 3326247))) (node (node (lf 101715094462601) (lf 1035913683047809052) (lf 101715094462601) (lf 101715094462601)) (node (lf 11658630516849915559964) (lf 963886874261880890) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1099004218327990436) (lf 1130496975025029142) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 936830091722801172) (lf 3457381) (lf 3457381))) (node (node (lf 2617548835) (lf 94565114003500) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 1026940568519524416) (lf 14027366537) (lf 14027366537)) (node (lf 132507192107217) (lf 1130500274633703462) (lf 132507192107217) (lf 132507192107217)) (node (lf 954863185621057590) (lf 101165807747104) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 145137145552900) (lf 819738699360550936) (lf 8781650082664010203198) (lf 145137145552900)) (node (lf 3288703019) (lf 8486421107193269551156) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 1130517869235929162) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 86321931657363) (lf 7822194192156302082076) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296319124) (lf 8486457137089800208438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8523620447) (lf 1130507969201946632) (lf 8523620447) (lf 8523620447)) (node (lf 3391803) (lf 6124994649384040972300) (lf 3391803) (lf 3391803))) (node (node (lf 119857237680274) (lf 8265105201110486532124) (lf 119857237680274) (lf 119857237680274)) (node (lf 4362592289) (lf 119853881704506) (lf 4362592289) (lf 4362592289)) (node (lf 135255904018658) (lf 1130534358420930582) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359091) (lf 828753600967917590) (lf 3359091) (lf 3359091))) (node (node (lf 55528894341157) (lf 8412670155297269645356) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593524939) (lf 125352782102592) (lf 119860593524939) (lf 119860593524939)) (node (lf 811091) (lf 1103512761730449446) (lf 811091) (lf 811091)) (node (lf 119855827861568) (lf 855774093852000292) (lf 119855827861568) (lf 119855827861568)))) (node (node (node (lf 774704907479523460) (lf 963853888912883736) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062944631225090188) (lf 9150548929844295155764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 8855473103149164445786) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 666607516339306504) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957683957892) (lf 810733701947621404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 1008906380545622070) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321377) (lf 1130496974353940492) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 8781505939988143390732) (lf 3195211) (lf 3195211))) (node (node (lf 720662262378037388) (lf 8855473069064303984668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 126452293746746) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 1103472079396962336) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 8191237156723686408214) (lf 3383707) (lf 3383707))) (node (node (lf 15369412773) (lf 1035922479409578028) (lf 15369412773) (lf 15369412773)) (node (lf 121510062301325) (lf 9150548943038434689100) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795)) (node (lf 1080981567373705302) (lf 8781505954281794551846) (lf 1080981567373705302) (lf 1080981567373705302)))))) (node (node (node (node (node (lf 548869) (lf 1026943869403299936) (lf 8781559997477323096102) (lf 548869)) (node (lf 125906229436549) (lf 94566456573996) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707800064226900869260) (lf 9150611993433217990732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007269) (lf 1103496269726875696) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 83569997774872) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 981883683269722164) (lf 16040468655) (lf 16040468655)) (node (lf 14430134423) (lf 1080983765792981082) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 828744803935240200) (lf 3178761) (lf 3178761))) (node (node (lf 5838675991) (lf 819740898383806492) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 1035927976967716918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101206689) (lf 137998105100300) (lf 15101206689) (lf 15101206689)) (node (lf 3244369) (lf 7674521155976508391444) (lf 3244369) (lf 3244369))) (node (node (lf 270363) (lf 85770363551772) (lf 270363) (lf 270363)) (node (lf 55530505150469) (lf 131949851967546) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906676941) (lf 1130500274231050272) (lf 15906676941) (lf 15906676941)) (node (lf 810731504870522904) (lf 8191264178321450680342) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 872488965) (lf 8264843990133075312664) (lf 999903583229689918) (lf 872488965)) (node (lf 11208532105) (lf 98960341942324) (lf 11208532105) (lf 11208532105)) (node (lf 14027448525) (lf 8855401042256591503444) (lf 14027448525) (lf 14027448525)) (node (lf 16712130743) (lf 16845832296) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 8265105198911463276568) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 1116991672091082804) (lf 16174686383) (lf 16174686383)) (node (lf 1117015867253227672) (lf 1080989262411546724) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3490073) (lf 855785093397463048) (lf 3490073) (lf 3490073))) (node (node (lf 1261025489527685140) (lf 1026906483658801180) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11584834533905444192282) (lf 131948912050234) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1035953273856082082) (lf 1103496267847827476) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 7674638249566820237332) (lf 3473755) (lf 3473755))) (node (node (lf 53330676293661) (lf 819749694476828716) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1117009263874179136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 1103478676735262756) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1116987274648551468) (lf 7231871362397781671968) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 11074183301) (lf 810731500105793560) (lf 882809985267433534) (lf 11074183301)) (node (lf 58827831861283) (lf 1008905279020466228) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933395) (lf 1080980467258097748) (lf 5704933395) (lf 5704933395)) (node (lf 2056429) (lf 1103503967650562116) (lf 2056429) (lf 2056429))) (node (node (lf 46730922074131) (lf 1026904286380720152) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282388643) (lf 1008906378532094006) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 6272559594774731063308) (lf 3178801) (lf 3178801))) (node (node (lf 101715631349897) (lf 7896125283639350624284) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 1117009263874179130) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273482279) (lf 1130507970141470742) (lf 57731273482279) (lf 57731273482279)) (node (lf 3309929) (lf 7010456384819777716246) (lf 3309929) (lf 3309929))) (node (node (lf 3422904355) (lf 954857684640202796) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 119855223881792) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507057660081) (lf 1103489671985922086) (lf 132507057660081) (lf 132507057660081)) (node (lf 100064618856502) (lf 7231979448788838760480) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 1253513) (lf 83567179153432) (lf 122052770775110) (lf 1253513)) (node (lf 3288703013) (lf 8412670159695316156468) (lf 3288703013) (lf 3288703013)) (node (lf 186922681647124) (lf 9150621006130030886998) (lf 186922681647124) (lf 186922681647124)) (node (lf 17248952545) (lf 134704133898320) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339658901) (lf 8855211860285916020764) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 8412679167994082541622) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373654) (lf 1103503963624030216) (lf 123160269373654) (lf 123160269373654)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 963856090620674076) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 123152416636986) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 134702523695130) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 855785094336987158) (lf 3375481) (lf 3375481))) (node (node (lf 10773348927598900822020) (lf 8412679162496524402732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921869) (lf 131948912394304) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437)) (node (lf 131950455947328) (lf 828759099599880230) (lf 131950455947328) (lf 131950455947328))))) (node (node (node (node (lf 1106053) (lf 123154363039840) (lf 792726999885283370) (lf 1106053)) (node (lf 161631833481250) (lf 819754092120686644) (lf 161631833481250) (lf 161631833481250)) (node (lf 14027448523) (lf 1035940072937799756) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 134701986414640) (lf 8523817079) (lf 8523817079))) (node (node (lf 113261375783046) (lf 7822338305145354944536) (lf 113261375783046) (lf 113261375783046)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 1761493) (lf 9150612004428334268512) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 675614717875765256) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 8264961085922410414108) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 1080963973644107830) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 1103464382010146836) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 828750302298767380) (lf 3424597) (lf 3424597))) (node (node (lf 221207) (lf 6715425585324827770924) (lf 221207) (lf 221207)) (node (lf 13758931139) (lf 1008918473160097856) (lf 13758931139) (lf 13758931139)) (node (lf 1957999) (lf 1103489671583268896) (lf 1957999) (lf 1957999)) (node (lf 954846692946640920) (lf 828753601236353050) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1409392645) (lf 8855139800492854706200) (lf 936856486981271620) (lf 1409392645)) (node (lf 12416589989) (lf 981883680853540916) (lf 12416589989) (lf 12416589989)) (node (lf 15101206733) (lf 8486511196778003169364) (lf 15101206733) (lf 15101206733)) (node (lf 1117028512710705334) (lf 134702925660222) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 8265123213309972791320) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 963870381587251254) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 1080989263351119972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 999900281473581064) (lf 3227941) (lf 3227941))) (node (node (lf 88520954929301) (lf 85770363158556) (lf 88520954929301) (lf 88520954929301)) (node (lf 483357) (lf 963882476215304250) (lf 483357) (lf 483357)) (node (lf 1603338648727339044) (lf 1103512760522489876) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408225) (lf 101165002719252) (lf 3408225) (lf 3408225))) (node (node (lf 123705863938193) (lf 94562295431212) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 1026938369496236096) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856913457) (lf 1103489671851704356) (lf 62129856913457) (lf 62129856913457)) (node (lf 963869285364187188) (lf 8191102054232423186464) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 1122439) (lf 8412526029114077249560) (lf 8781532989073698357310) (lf 1122439)) (node (lf 96218878664867) (lf 1080962874132135988) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430150867) (lf 8855419057754612645974) (lf 14430150867) (lf 14430150867)) (node (lf 2105565) (lf 138002668585030) (lf 2105565) (lf 2105565))) (node (node (lf 29138736029701) (lf 9150666008041444212760) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187605) (lf 1080963973643763766) (lf 3557187605) (lf 3557187605)) (node (lf 14832738461) (lf 1130488177992351752) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 7231790286609372577804) (lf 3326257) (lf 3326257))) (node (node (lf 6789122479188201341064) (lf 9150503880653881835548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341879) (lf 1026938369496236090) (lf 8523341879) (lf 8523341879)) (node (lf 61029808365607) (lf 1130514567211335702) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457387) (lf 828750302432985110) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 1035922479140831276) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188948034) (lf 1080987063388209216) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1085498367919390896) (lf 1130514568285077542) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 123154362794042) (lf 828753601907441700) (lf 123154362794042) (lf 123154362794042)))) (node (node (node (lf 1207006484530044932) (lf 1035911484024504344) (lf 999913473465630800) (lf 1207006484530044932)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832803989) (lf 1117010363788755030) (lf 14832803989) (lf 14832803989)) (node (lf 3195139) (lf 1103512765488545886) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 810733699129049116) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 9150548930943806783542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 882806691430170636) (lf 3162439) (lf 3162439))) (node (node (lf 88521223397517) (lf 1008892085552283676) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 125351439925306) (lf 6644359235) (lf 6644359235)) (node (lf 66528037642341) (lf 137999044624410) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473785) (lf 999900282413105174) (lf 3473785) (lf 3473785))) (node (node (lf 99517413499043) (lf 8486484153190006341676) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082885) (lf 131949851967552) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 1130517867088445482) (lf 2056439) (lf 2056439)) (node (lf 963886877550231636) (lf 909828290939273254) (lf 963886877550231636) (lf 963886877550231636))))) (node (node (node (node (lf 1204359) (lf 136348502524010) (lf 8781505956480817807402) (lf 1204359)) (node (lf 12282290339) (lf 7896026217641687826484) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 9150666036628746534988) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 134703329247300) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 9150503878454858579992) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 9150611980239078457396) (lf 1450033) (lf 1450033)) (node (lf 2040023) (lf 1035951068054077536) (lf 2040023) (lf 2040023)) (node (lf 3293453) (lf 720650711867850760) (lf 3293453) (lf 3293453))) (node (node (lf 7896026202252887867526) (lf 8855256896282189807644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 112155286831162) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 1103473178103300116) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 8191075026037589147668) (lf 3359063) (lf 3359063))) (node (node (lf 778263) (lf 7896017206044386557996) (lf 778263) (lf 778263)) (node (lf 125908377182403) (lf 1080976068271767616) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 1103503965234642976) (lf 69826438324327) (lf 69826438324327)) (node (lf 83571944439832) (lf 7674701303260138422298) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 4630814725) (lf 774702703086764056) (lf 130854232637510) (lf 4630814725)) (node (lf 828759099600830600) (lf 98963160514612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16175079633) (lf 1035944469642133588) (lf 16175079633) (lf 16175079633)) (node (lf 25233924214) (lf 1130517868430622782) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 1008889886529028120) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1035927976698921014) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675210) (lf 126452293779558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 8191210127429340741640) (lf 3211559) (lf 3211559))) (node (node (lf 88520954929289) (lf 981870486714056732) (lf 88520954929289) (lf 88520954929289)) (node (lf 434221) (lf 1080976068271767610) (lf 434221) (lf 434221)) (node (lf 125909316706469) (lf 1103473178237517846) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 8191210134026410508308) (lf 3375461) (lf 3375461))) (node (node (lf 123156108116112) (lf 1008900880973905964) (lf 123156108116112) (lf 123156108116112)) (node (lf 179227241136199) (lf 1117010363385823296) (lf 179227241136199) (lf 179227241136199)) (node (lf 1657386792662138928) (lf 137999715991588) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 98965107228724) (lf 828759099197227040) (lf 98965107228724) (lf 98965107228724)))) (node (node (node (lf 145137145552900) (lf 9150395792063801491480) (lf 8191291221909447508030) (lf 145137145552900)) (node (lf 11678343330) (lf 7896125296833490157620) (lf 11678343330) (lf 11678343330)) (node (lf 14698602707) (lf 1008923971389489238) (lf 14698602707) (lf 14698602707)) (node (lf 1153058959936815324) (lf 134706147213382) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 83417800140907063963435012) (lf 774704901707366428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 918834386655871030) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338139) (lf 1103478674856214536) (lf 6510338139) (lf 6510338139)) (node (lf 3408183) (lf 8191020978444014092300) (lf 3408183) (lf 3408183))) (node (node (lf 10470252690) (lf 8855392004271011168284) (lf 10470252690) (lf 10470252690)) (node (lf 12819284142) (lf 117656200593466) (lf 12819284142) (lf 12819284142)) (node (lf 108203214782563847118798886) (lf 134700241584150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408241) (lf 720658410730946582) (lf 3408241) (lf 3408241))) (node (node (lf 8338730055520019054755) (lf 94566456229932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 125351439925312) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 1130525563401519142) (lf 974947) (lf 974947)) (node (lf 112159246352448) (lf 855785095276511268) (lf 112159246352448) (lf 112159246352448)))) (node (node (node (lf 112710479093893) (lf 83571339903000) (lf 112710479093893) (lf 112710479093893)) (node (lf 792728653582860428) (lf 8412679166894570913844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 9150593986731289870426) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 6124985639985762959368) (lf 3260675) (lf 3260675))) (node (node (lf 7822122132367603810436) (lf 8264952078723155656732) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556703776) (lf 1103472078054785036) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293511) (lf 7231979437793722482700) (lf 3293511) (lf 3293511))) (node (node (lf 121506840682645) (lf 1026906484061798428) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 126450951569466) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801067) (lf 134700510019610) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 7674701301061115166742) (lf 3219847) (lf 3219847))) (node (node (lf 11611185285) (lf 8486529189186280128556) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849485) (lf 8486466156383682871372) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 134702523875376) (lf 2056419) (lf 2056419)) (node (lf 116557293273172) (lf 1071957877524906022) (lf 116557293273172) (lf 116557293273172))))) (node (node (node (node (lf 1597587) (lf 6715317487938654404632) (lf 882809992917844030) (lf 1597587)) (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 138002266783818) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 8855392002071987912728) (lf 11879587985) (lf 11879587985)) (node (lf 167133284016172) (lf 9150620987438333214772) (lf 167133284016172) (lf 167133284016172)) (node (lf 1745049) (lf 1035953265735155812) (lf 1745049) (lf 1745049)) (node (lf 3277077) (lf 828753600028393480) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 954848888547131420) (lf 18143619768341) (lf 18143619768341)) (node (lf 1116994424628740248) (lf 123151745286202) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15369789635) (lf 138001058529300) (lf 15369789635) (lf 15369789635)) (node (lf 3539287) (lf 7010510426915794632724) (lf 3539287) (lf 3539287))) (node (node (lf 4362346521) (lf 8855247897879028072492) (lf 4362346521) (lf 4362346521)) (node (lf 15369674949) (lf 1026937269984591936) (lf 15369674949) (lf 15369674949)) (node (lf 131957436235982) (lf 1130534359092019232) (lf 131957436235982) (lf 131957436235982)) (node (lf 1008892087498440732) (lf 7010501426313609642016) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 13221568645) (lf 774702705905336344) (lf 1071971072872398928) (lf 13221568645)) (node (lf 101166882275464) (lf 918833285130879028) (lf 101166882275464) (lf 101166882275464)) (node (lf 1728595) (lf 1080980466318524500) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 138001460822078) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 8486529178191163850776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 918834384642506806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832853205) (lf 1117024657037197418) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 5682263784414951669772) (lf 3162411) (lf 3162411))) (node (node (lf 10268893321) (lf 85769021030428) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 1026937269984591930) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 1103478675795738646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 936830093333495828) (lf 3506533) (lf 3506533))) (node (node (lf 2885984291) (lf 1080958476085575724) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 1035947767908483136) (lf 1613961) (lf 1613961)) (node (lf 132507192107185) (lf 134702523793446) (lf 132507192107185) (lf 132507192107185)) (node (lf 963870384875814966) (lf 936849888300892192) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 17716936713) (lf 7527091320773662916632) (lf 1071961172301643838) (lf 17716936713)) (node (lf 26941055131661) (lf 8855355988668131672116) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 8855464093750886432854) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 134703731245130) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516071190675) (lf 7895981168451274506268) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 954863183674900534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451415) (lf 1103489669972656136) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277117) (lf 828744804203675660) (lf 3277117) (lf 3277117))) (node (node (lf 14631002258) (lf 8412679153700431380508) (lf 14631002258) (lf 14631002258)) (node (lf 35738356162593) (lf 1080983764853276730) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1130491477735243802) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391859) (lf 747680006213517334) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275589) (lf 954857686116761644) (lf 55528894275589) (lf 55528894275589)) (node (lf 119860459299010) (lf 126450951569472) (lf 119860459299010) (lf 119860459299010)) (node (lf 811059) (lf 1103478677137915946) (lf 811059) (lf 811059)) (node (lf 123154362794048) (lf 8191210142822503530532) (lf 123154362794048) (lf 123154362794048)))) (node (node (node (lf 918820095555379332) (lf 981868287690801176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693858444) (lf 963869284760207412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856248672326) (lf 1035947769519194202) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3482023) (lf 7674512142180183867400) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957885309060) (lf 8855247889082935050268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 1103478675124649996) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 5903633724897170210836) (lf 3244363) (lf 3244363))) (node (node (lf 990879889489084564) (lf 9150620974244193681436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412128323) (lf 131948912394298) (lf 46734412128323) (lf 46734412128323)) (node (lf 1630361895557480490) (lf 1103473178908606496) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 936831191234428950) (lf 3408255) (lf 3408255))) (node (node (lf 15369281669) (lf 8855473077860397006892) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323533) (lf 981896877409255500) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 134701986136112) (lf 1859763) (lf 1859763)) (node (lf 1117010364392734806) (lf 909818389160575014) (lf 1117010364392734806) (lf 1117010364392734806)))))) (node (node (node (node (node (lf 548883) (lf 1035951068658057312) (lf 8191291208715307974694) (lf 548883)) (node (lf 8412526040113556504708) (lf 9150666019036560490540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132620) (lf 1035940071595622476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007253) (lf 1130517867491098672) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 1080947480969347096) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8412724202890844700724) (lf 11745452199) (lf 11745452199)) (node (lf 16577716439) (lf 1117012562812010586) (lf 16577716439) (lf 16577716439)) (node (lf 3211529) (lf 7010438362724686807048) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 7527091322972686172188) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8855473083357955145782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821409) (lf 1103496267310956556) (lf 17248821409) (lf 17248821409)) (node (lf 3342673) (lf 8191029990041315360788) (lf 3342673) (lf 3342673))) (node (node (lf 270359) (lf 9150666010240467468316) (lf 270359) (lf 270359)) (node (lf 55531042021381) (lf 136347898544186) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676909) (lf 134702523744288) (lf 15906676909) (lf 15906676909)) (node (lf 819738704125280280) (lf 8191291199919214952470) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1409359877) (lf 8412417942723020161048) (lf 104465953521726) (lf 1409359877)) (node (lf 12416589991) (lf 918833285130829876) (lf 12416589991) (lf 12416589991)) (node (lf 132505178595533) (lf 9150548947436481200212) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781975) (lf 134706147819630) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 8412679151501408124952) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 100059853570102) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1117018059967381604) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 882806691161735176) (lf 3522841) (lf 3522841))) (node (node (lf 1261021641035644936) (lf 85769020981276) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 532539) (lf 136347495432250) (lf 532539) (lf 532539)) (node (lf 1876069) (lf 1103503964429336596) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 855785094202769428) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293657) (lf 7822239236948668891180) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 116556688949312) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 134702523777060) (lf 131407076245678) (lf 131407076245678)) (node (lf 98965106671668) (lf 747685503771656224) (lf 98965106671668) (lf 98965106671668)))) (node (node (node (lf 13221666949) (lf 7527082313574408159256) (lf 7674728344649111994430) (lf 13221666949)) (node (lf 1342104577746755618) (lf 1026919677798383668) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6107619411) (lf 1117009264277127252) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 134703328591940) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122323) (lf 1035911484293300248) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1026920777310011446) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 1103463281693196296) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 6493920523659648335884) (lf 3211569) (lf 3211569))) (node (node (lf 10805780617) (lf 8412634117704157593628) (lf 10805780617) (lf 10805780617)) (node (lf 4228341815) (lf 116556688949306) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 1103489670912180246) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342697) (lf 693636810684973078) (lf 3342697) (lf 3342697))) (node (node (lf 11208532131) (lf 963864884029161516) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1026943867054456896) (lf 58829979623499) (lf 58829979623499)) (node (lf 141303419117745) (lf 134701315047462) (lf 141303419117745) (lf 141303419117745)) (node (lf 9060220986) (lf 7674701306558673305632) (lf 9060220986) (lf 9060220986)))) (node (node (node (lf 1155085) (lf 954846689523875864) (lf 1071978764487606342) (lf 1155085)) (node (lf 26941055082509) (lf 8486457135990288580660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 1035945570495938646) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303889133792) (lf 138002668781648) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 99516071190661) (lf 9150359765465805717532) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 8486466144289054965814) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269373646) (lf 1130525561388253192) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195205) (lf 765688909446594572) (lf 3195205) (lf 3195205))) (node (node (lf 2214830101) (lf 8486484144393913319452) (lf 2214830101) (lf 2214830101)) (node (lf 5033730115) (lf 1080987063388209210) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 138001058578458) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408249) (lf 882806692101259286) (lf 3408249) (lf 3408249))) (node (node (lf 11611185315) (lf 8486466138791496826924) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 136347495776320) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1130511270018580522) (lf 2007267) (lf 2007267)) (node (lf 136348502523968) (lf 855785095410728998) (lf 136348502523968) (lf 136348502523968))))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 855785095679164458) (lf 1204357)) (node (lf 161635054706722) (lf 819754092523339828) (lf 161635054706722) (lf 161635054706722)) (node (lf 14966989007) (lf 1080976068272013388) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 8412634115505134338072) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1008905281033994292) (lf 16040452263) (lf 16040452263)) (node (lf 14430150809) (lf 1026943868799320160) (lf 14430150809) (lf 14430150809)) (node (lf 3178765) (lf 6125039683181291503624) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 8412535038512355262492) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 1116992771199942710) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181475939) (lf 1130488178797658132) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 7010483405318030360596) (lf 3473749) (lf 3473749))) (node (node (lf 516123) (lf 810742494819418156) (lf 516123) (lf 516123)) (node (lf 14295802051) (lf 1026932871938015296) (lf 14295802051) (lf 14295802051)) (node (lf 62129856929895) (lf 134700912394272) (lf 62129856929895) (lf 62129856929895)) (node (lf 963853892201398296) (lf 8191102050933888303130) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 2483134469) (lf 9150287705672744402968) (lf 114361557975110) (lf 2483134469)) (node (lf 11879620745) (lf 1008905279020417076) (lf 11879620745) (lf 11879620745)) (node (lf 16174948557) (lf 8486529211176512684116) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 138001460543550) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 981868290106933272) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 981884780365168694) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350171) (lf 1117018060370149476) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260709) (lf 101164197412872) (lf 3260709) (lf 3260709))) (node (node (lf 84122774184073) (lf 918820090991345692) (lf 84122774184073) (lf 84122774184073)) (node (lf 532533) (lf 1026932871938015290) (lf 532533) (lf 532533)) (node (lf 13134550210374361710628) (lf 1103469879702585366) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440993) (lf 7231979442191768993812) (lf 3440993) (lf 3440993))) (node (node (lf 88521156264080) (lf 918828887084318764) (lf 88521156264080) (lf 88521156264080)) (node (lf 179226167271490) (lf 1035945568885194816) (lf 179226167271490) (lf 179226167271490)) (node (lf 62129856716849) (lf 134701180829732) (lf 62129856716849) (lf 62129856716849)) (node (lf 1008905281637974068) (lf 747685506053357600) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1237127) (lf 8486313005409049673752) (lf 999903577189695550) (lf 1237127)) (node (lf 95669055742114) (lf 1116991671687970868) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698586323) (lf 9150566962934502342742) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 134705073340486) (lf 2007277) (lf 2007277))) (node (node (lf 46730922074117) (lf 1116976278928293912) (lf 46730922074117) (lf 46730922074117)) (node (lf 3557072917) (lf 1116992771199598646) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 1103472077786349576) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 666609715362562060) (lf 3195187) (lf 3195187))) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 12819284142) (lf 117654858416186) (lf 12819284142) (lf 12819284142)) (node (lf 56631493189671) (lf 1103496267982045206) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162479) (lf 720658408449245206) (lf 3162479) (lf 3162479))) (node (node (lf 11476983971) (lf 94565114052652) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 1117015860944044096) (lf 113813212455107) (lf 113813212455107)) (node (lf 9445818464107209818288) (lf 1103496269055787046) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 126452897726522) (lf 7010510435711887654948) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 95118293082253) (lf 83569997725720) (lf 1071978764487688286) (lf 95118293082253)) (node (lf 95119232770189) (lf 954862085505450036) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295802005) (lf 8412724223781565628506) (lf 14295802005) (lf 14295802005)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 117110136348821) (lf 7527082315773431414812) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512780695877238806) (lf 963870384271835190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 1103464381473275916) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 909828289194442764) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1080989262411497530) (lf 13624713411) (lf 13624713411)) (node (lf 1621357445551800420) (lf 1130514567479771162) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506553) (lf 101165136936982) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565667) (lf 9150566939844758159404) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 136347898544192) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651)) (node (lf 1008922873824018516) (lf 936849888703545382) (lf 1008922873824018516) (lf 1008922873824018516))))) (node (node (node (node (lf 1335431) (lf 1117024658043895920) (lf 855785096081817648) (lf 1335431)) (node (lf 15503515811) (lf 8043600170231632674868) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 1080976069211586636) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 16443179078) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 8412670144302153367576) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 1026919679543509044) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761433) (lf 1117015860944126048) (lf 1761433) (lf 1761433)) (node (lf 3326221) (lf 7674566185375712411656) (lf 3326221) (lf 3326221))) (node (node (lf 963870386017198214) (lf 819740902544556060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622745) (lf 116553870213178) (lf 12416622745) (lf 12416622745)) (node (lf 6913024035) (lf 1130496974890811412) (lf 6913024035) (lf 6913024035)) (node (lf 3408215) (lf 720657311219318804) (lf 3408215) (lf 3408215))) (node (node (lf 778303) (lf 8043591158634331406380) (lf 778303) (lf 778303)) (node (lf 14295867589) (lf 112158642372672) (lf 14295867589) (lf 14295867589)) (node (lf 1648386740367253606) (lf 134700912672800) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 85770967138332) (lf 8191210137324945391642) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 9463472261) (lf 7822194189957278826520) (lf 936859785516154954) (lf 9463472261)) (node (lf 101166882275492) (lf 1080962874132086836) (lf 101166882275492) (lf 101166882275492)) (node (lf 15101206673) (lf 8855473099850629562452) (lf 15101206673) (lf 15101206673)) (node (lf 25233924200) (lf 1103503967247908926) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161207443) (lf 8855446045267516456984) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 100062672142390) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 9150666050922397696102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 8781505937789120135176) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349911) (lf 1008892084880932892) (lf 101715631349911) (lf 101715631349911)) (node (lf 434205) (lf 1117004865827602490) (lf 434205) (lf 434205)) (node (lf 1099008066820260036) (lf 1130494776001740822) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 855765300040679444) (lf 3391845) (lf 3391845))) (node (node (lf 123156108083344) (lf 1026915279751823404) (lf 123156108083344) (lf 123156108083344)) (node (lf 1468229559387742274) (lf 117656200593472) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1657386792661942320) (lf 1130496976098770982) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 100064618299446) (lf 855785095008075808) (lf 100064618299446) (lf 100064618299446)))) (node (node (node (lf 145137145552900) (lf 810731504266543128) (lf 936853183077679166) (lf 145137145552900)) (node (lf 1417261) (lf 8265060178308352278580) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 8855446079352376918102) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 138004682096710) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83418980732527781374738436) (lf 774704902110019612) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 9150503894947532996662) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 134702523547656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 666609717644263436) (lf 3424567) (lf 3424567))) (node (node (lf 119857237680274) (lf 9150539909450900865052) (lf 119857237680274) (lf 119857237680274)) (node (lf 12819284142) (lf 1008926169741606970) (lf 12819284142) (lf 12819284142)) (node (lf 131407143526567) (lf 137998776467478) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457393) (lf 828752501456273430) (lf 3457393) (lf 3457393))) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 1080989262411497536) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 134701315325990) (lf 974931) (lf 974931)) (node (lf 116557292929088) (lf 101166076461092) (lf 116557292929088) (lf 116557292929088)))) (node (node (node (lf 112711552835717) (lf 918817891968090136) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 8486466143189543338036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641470487) (lf 1026940570264436826) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 828743704423596040) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957885309074) (lf 8412526031313100505116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091735) (lf 1008906379203444790) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321425) (lf 1130494775330652172) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 8191210129628363997196) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682637) (lf 8855464061865049227292) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1080990361923141690) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 137999044902938) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 8191210135125922136086) (lf 3416479) (lf 3416479))) (node (node (lf 15369347237) (lf 9150611975841031946284) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 963882477557563468) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 1103486374122078256) (lf 2056403) (lf 2056403)) (node (lf 1008923973335646294) (lf 7231979452087373643814) (lf 1008923973335646294) (lf 1008923973335646294))))) (node (node (node (node (lf 1597603) (lf 702645108646051864) (lf 104465953243198) (lf 1597603)) (node (lf 8486322024707295297670) (lf 819754095341912116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184724396580940) (lf 8412679184486756958292) (lf 184724396580940) (lf 184724396580940)) (node (lf 7986667575) (lf 134704134553680) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 9150539907251877609496) (lf 14027071633) (lf 14027071633)) (node (lf 167133284139057) (lf 1035926878798266420) (lf 167133284139057) (lf 167133284139057)) (node (lf 2040033) (lf 8855473108646722584676) (lf 2040033) (lf 2040033)) (node (lf 3277079) (lf 747672309632122888) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 963856087936090140) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341803) (lf 125351036977210) (lf 4228341803) (lf 4228341803)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 7674593213570546450452) (lf 3359067) (lf 3359067))) (node (node (lf 6509830169) (lf 9150395803058917769260) (lf 6509830169) (lf 6509830169)) (node (lf 14295801989) (lf 1035944469373550656) (lf 14295801989) (lf 14295801989)) (node (lf 131957436235950) (lf 1103473179177041956) (lf 131957436235950) (lf 131957436235950)) (node (lf 1116978478555529244) (lf 738678304516898848) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 10000375941) (lf 9150359763266782461976) (lf 122058139566174) (lf 10000375941)) (node (lf 101166882259080) (lf 954862082686713908) (lf 101166882259080) (lf 101166882259080)) (node (lf 5839167571) (lf 1117009263874359380) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315284664) (lf 1103512763341062206) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 1026904285038542872) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 954863182198341686) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 131949851967594) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 5903624713299868942348) (lf 3195179) (lf 3195179))) (node (node (lf 12416393367) (lf 1080949679992602652) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244535) (lf 1035944469373550650) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820014244) (lf 1130500273559961622) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359079) (lf 8781587009179482718228) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 1116987273641410604) (lf 2886000675) (lf 2886000675)) (node (lf 1712265) (lf 119853881704512) (lf 1712265) (lf 1712265)) (node (lf 141303419363537) (lf 138001058676774) (lf 141303419363537) (lf 141303419363537)) (node (lf 1008906381149601846) (lf 999900283084193824) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 1122437) (lf 8264961083723387158552) (lf 111057654333510) (lf 1122437)) (node (lf 3020251173) (lf 9150503893848021368884) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 9150611998930776129622) (lf 1744981) (lf 1744981)) (node (lf 14093884494345342271550) (lf 138002266128458) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 99516339626131) (lf 8412490002516081475612) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 8855392018564662329398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195727) (lf 134699301781512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 675616914617319436) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 8486466129995403804700) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 119855223881786) (lf 4362477601) (lf 4362477601)) (node (lf 130857387704486) (lf 1130494776270176282) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424627) (lf 7674593214670058078230) (lf 3424627) (lf 3424627))) (node (node (lf 10773132750418740527108) (lf 9150539918246993887276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516738) (lf 1080990361923141696) (lf 119860593516738) (lf 119860593516738)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987)) (node (lf 125353386082368) (lf 855774096133701668) (lf 125353386082368) (lf 125353386082368)))) (node (node (node (lf 918828891648401540) (lf 1008889885857677336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 8265123228703135580212) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 1080983764853407834) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 8191020976244990836744) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 1026920777712959542) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305041) (lf 1130500272888872972) (lf 15101305041) (lf 15101305041)) (node (lf 3391821) (lf 6124994653782087483412) (lf 3391821) (lf 3391821))) (node (node (lf 990879889489084556) (lf 1035913684658733084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505150531) (lf 136347495776314) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177957) (lf 1103475377931894816) (lf 16175177957) (lf 16175177957)) (node (lf 3441023) (lf 999881586957139990) (lf 3441023) (lf 3441023))) (node (node (lf 99517413499013) (lf 9150620983040286703660) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 8412724216084984234060) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 138000521019440) (lf 1728691) (lf 1728691)) (node (lf 117656804900950) (lf 999890383050162214) (lf 117656804900950) (lf 117656804900950)))))) (node (node (node (node (node (lf 548899) (lf 1080987064931844192) (lf 999890383721447462) (lf 548899)) (node (lf 1368103) (lf 1080958477025542188) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 8855473095452583051340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007221) (lf 1103503966308384816) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 1116976278525181976) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 8486511179185817124916) (lf 12819226795) (lf 12819226795)) (node (lf 14967038103) (lf 8486529217773582450784) (lf 14967038103) (lf 14967038103)) (node (lf 3227913) (lf 7674521149379438624776) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044238889312274) (lf 7822239228152575868956) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9076653869361651826838) (lf 9150620988537844842550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9445746397716005126304) (lf 134699570495500) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375445) (lf 675621314945531924) (lf 3375445) (lf 3375445))) (node (node (lf 516129) (lf 1080949680932519964) (lf 516129) (lf 516129)) (node (lf 11953868503918561476612) (lf 954875276826345536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906480301) (lf 1103486373048336416) (lf 15906480301) (lf 15906480301)) (node (lf 83571943882776) (lf 936831192845123606) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 2483101701) (lf 8486204919017992585240) (lf 1071961177267748926) (lf 2483101701)) (node (lf 11879637129) (lf 954862082686664756) (lf 11879637129) (lf 11879637129)) (node (lf 15101206735) (lf 8265123246295321624660) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 138004682702958) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 9150548914451132366872) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 918834384642457654) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 125352782151780) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 101164197134344) (lf 3178789) (lf 3178789))) (node (node (lf 1261025489527685128) (lf 1080949679992553500) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 483381) (lf 8456241210) (lf 483381) (lf 483381)) (node (lf 57731139018789) (lf 134700107366420) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163))) (node (node (lf 88521223381137) (lf 819749697295401004) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182341) (lf 981902372551442496) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974385) (lf 1103486373316771876) (lf 1974385) (lf 1974385)) (node (lf 98965106720820) (lf 7453232291282698944544) (lf 98965106720820) (lf 98965106720820)))) (node (node (node (lf 13221798021) (lf 7822230218754297856024) (lf 8191237178713918963774) (lf 13221798021)) (node (lf 1342130966025822242) (lf 1035926877187342388) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5839151171) (lf 8412697199984778100822) (lf 5839151171) (lf 5839151171)) (node (lf 2105589) (lf 138002265882694) (lf 2105589) (lf 2105589))) (node (node (lf 29139004497941) (lf 8855473066865280729112) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1035927976698970166) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 1103464381204840456) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 828743704692031500) (lf 3244337) (lf 3244337))) (node (node (lf 12416458905) (lf 8486421093999130017820) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 981902372551442490) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 134700241305622) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 8191048005539336503318) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 1008900880973955116) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360156401730) (lf 1035951066443415616) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1153054011731837136) (lf 137999849930790) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 116557292929082) (lf 855771897110446112) (lf 116557292929082) (lf 116557292929082)))) (node (node (node (lf 1206988891270258692) (lf 1008889885857628184) (lf 130849266532422) (lf 1206988891270258692)) (node (lf 3288702989) (lf 954862084163272756) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 1117010363385987158) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 1130534362313244752) (lf 3162371) (lf 3162371))) (node (node (lf 117110136316053) (lf 6715425576528734748700) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437260579116744491030) (lf 963870382929657910) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269340878) (lf 134699302060040) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227973) (lf 792710507210866700) (lf 3227973) (lf 3227973))) (node (node (lf 2214830093) (lf 8412724189696705167388) (lf 2214830093) (lf 2214830093)) (node (lf 5570601027) (lf 123153758814266) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 1130507970409906202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424633) (lf 101165136658454) (lf 3424633) (lf 3424633))) (node (node (lf 12148056227) (lf 963864885371519020) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 8456585280) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 138000118366250) (lf 2007251) (lf 2007251)) (node (lf 9060728896) (lf 882806693175001126) (lf 9060728896) (lf 9060728896))))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 7231979454286396899370) (lf 1335429)) (node (lf 1324114369164140578) (lf 7527091336166825705524) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16040730831) (lf 1117004865827848268) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 134702926594110) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 8486421091800106762264) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8486529193584326639668) (lf 16040583343) (lf 16040583343)) (node (lf 1843415) (lf 8855473106447699329120) (lf 1843415) (lf 1843415)) (node (lf 3195149) (lf 828750301493461000) (lf 3195149) (lf 3195149))) (node (node (lf 819738705199775878) (lf 8486322014807327686684) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614297269) (lf 100064014712886) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778806339) (lf 1103469879568367636) (lf 6778806339) (lf 6778806339)) (node (lf 3490133) (lf 720657308937617428) (lf 3490133) (lf 3490133))) (node (node (lf 778267) (lf 810742495222071340) (lf 778267) (lf 778267)) (node (lf 15369543875) (lf 1035940071326974016) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 1103492970118201376) (lf 69826572574827) (lf 69826572574827)) (node (lf 1008889888475185176) (lf 936849887898239002) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 4630618117) (lf 702645113209454616) (lf 122058139484230) (lf 4630618117)) (node (lf 12416491657) (lf 1026919677798334516) (lf 12416491657) (lf 12416491657)) (node (lf 14027432081) (lf 8855464092651374805076) (lf 14027432081) (lf 14027432081)) (node (lf 206716307161192) (lf 1130514569895690302) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 8412724187497681911832) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1008906378532044854) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1080990361923174502) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 1071957875511640072) (lf 3309861) (lf 3309861))) (node (node (lf 101715094462613) (lf 954848888547180572) (lf 101715094462613) (lf 101715094462613)) (node (lf 532525) (lf 1035940071326974010) (lf 532525) (lf 532525)) (node (lf 1603336999258325028) (lf 1130491477466808342) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 855765297758978068) (lf 3490145) (lf 3490145))) (node (node (lf 1008894837687255184) (lf 954857684640153644) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 179227241013314) (lf 117654858416192) (lf 179227241013314) (lf 179227241013314)) (node (lf 62129454063665) (lf 1103496268921569316) (lf 62129454063665) (lf 62129454063665)) (node (lf 1035926879402246196) (lf 828755800662294560) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1368199) (lf 810731502924365848) (lf 104460584534078) (lf 1368199)) (node (lf 11678351531) (lf 98964502741044) (lf 11678351531) (lf 11678351531)) (node (lf 14295916739) (lf 8412724221582542372950) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 16442523718) (lf 2007261) (lf 2007261))) (node (node (lf 46732801155093) (lf 6641602571436743295004) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 100064014368822) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 1103473177297993736) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797))) (node (node (lf 6107389979) (lf 8486457122796149047324) (lf 6107389979) (lf 6107389979)) (node (lf 1564854) (lf 1080981565829988410) (lf 1564854) (lf 1564854)) (node (lf 61029808136231) (lf 1103503964563554326) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 7674566193072293806102) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 1080958476085624876) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 123153758814272) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011731607728) (lf 1130517866820010022) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 136348502523962) (lf 765702103586127908) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 112710479126669) (lf 1080947480969297944) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 8043744285419708792884) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 8486511200076538052698) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 134706147213416) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 7822230220953321111580) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 9150566945342316298294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193520556818512) (lf 1130488178260787212) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 936849886958714892) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230797) (lf 1008892086894460956) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311524) (lf 1130517866014703642) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3539321) (lf 1071957876451164182) (lf 3539321) (lf 3539321))) (node (node (lf 125906229436579) (lf 981879285223211052) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082829) (lf 7896161338824648720460) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 134701583761450) (lf 2023635) (lf 2023635)) (node (lf 1035944471588290644) (lf 999900283486847014) (lf 1035944471588290644) (lf 1035944471588290644))))) (node (node (node (node (lf 1597575) (lf 136348502573176) (lf 101166881767472) (lf 1597575)) (node (lf 12282355879) (lf 8264961099116549947444) (lf 12282355879) (lf 12282355879)) (node (lf 1071978771065200842) (lf 1117004866230616140) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800631) (lf 16845832262) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 8486457120597125791768) (lf 11879456905) (lf 11879456905)) (node (lf 167130062790700) (lf 1035926877456089140) (lf 167130062790700) (lf 167130062790700)) (node (lf 1843413) (lf 1080987064327864416) (lf 1843413) (lf 1843413)) (node (lf 3195157) (lf 8191075019440519381000) (lf 3195157) (lf 3195157))) (node (node (lf 963870385950048390) (lf 85766202408988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 117653516058682) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 1103478675661520916) (lf 7181459523) (lf 7181459523)) (node (lf 3424599) (lf 7674584206371291693076) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 8264952087519248678956) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 963886874261880896) (lf 15369609413) (lf 15369609413)) (node (lf 132507192058063) (lf 137999447556128) (lf 132507192058063) (lf 132507192058063)) (node (lf 85770967187484) (lf 6125057710773940551712) (lf 85770967187484) (lf 85770967187484)))) (node (node (node (lf 10000343173) (lf 8412490000317058220056) (lf 999913478834339920) (lf 10000343173)) (node (lf 96768164659336) (lf 1116991671687921716) (lf 96768164659336) (lf 96768164659336)) (node (lf 16174948497) (lf 9150621005030519259220) (lf 16174948497) (lf 16174948497)) (node (lf 17249018103) (lf 1130525565012131902) (lf 17249018103) (lf 17249018103))) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 1080963973643714614) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029609626) (lf 1080990362862747750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 74773770584072) (lf 3309863) (lf 3309863))) (node (node (lf 10805780631) (lf 1026906483658850332) (lf 10805780631) (lf 10805780631)) (node (lf 368669) (lf 112158642372666) (lf 368669) (lf 368669)) (node (lf 1099008066820260004) (lf 1103475377260806166) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424613) (lf 7674728321559367811092) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 1035922479140782124) (lf 1335331) (lf 1335331)) (node (lf 1712325) (lf 1008926169741606976) (lf 1712325) (lf 1712325)) (node (lf 1657386792259289136) (lf 1103478676869480486) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 100064618348598) (lf 882806692772347936) (lf 100064618348598) (lf 100064618348598)))) (node (node (node (lf 17716813828) (lf 819738698957897752) (lf 999903577860980798) (lf 17716813828)) (node (lf 26941055131685) (lf 8412634130898297126964) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 1103496271471706186) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 83418980840616371454885892) (lf 7527046286976412385308) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296319140) (lf 8412670160794827784246) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510338135) (lf 1103486371437723656) (lf 6510338135) (lf 6510338135)) (node (lf 3522871) (lf 8781316788803793485836) (lf 3522871) (lf 3522871))) (node (node (lf 14631010459) (lf 954848891365916700) (lf 14631010459) (lf 14631010459)) (node (lf 4362592305) (lf 1035947767908483130) (lf 4362592305) (lf 4362592305)) (node (lf 135805726941351) (lf 1103512760656707606) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 738672809240461334) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275619) (lf 7896161321232462676012) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263389532354) (lf 1117018059967332416) (lf 113263389532354) (lf 113263389532354)) (node (lf 974899) (lf 137999850209318) (lf 974899) (lf 974899)) (node (lf 117656804573248) (lf 7231979450987862016036) (lf 117656804573248) (lf 117656804573248)))) (node (node (node (lf 112711552966797) (lf 954846689523925016) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 8855401024664405458996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 47834326425623) (lf 1035947768177016922) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 7010429355525432049672) (lf 3318163) (lf 3318163))) (node (node (lf 7822230218758660702340) (lf 8486313007608072929308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 9150593966940080570422) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 1103475376589717516) (lf 17248821471) (lf 17248821471)) (node (lf 3162443) (lf 855760901994168332) (lf 3162443) (lf 3162443))) (node (node (lf 121506572181645) (lf 1035913683316555804) (lf 121506572181645) (lf 121506572181645)) (node (lf 1017928978064244931) (lf 1117019159478976570) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545429098570) (lf 1130534358689366042) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 855766399552307222) (lf 3359103) (lf 3359103))) (node (node (lf 12148056197) (lf 1026915281496997932) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 8855401037858544992332) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371)) (node (lf 1035945571099918422) (lf 855775195645329446) (lf 1035945571099918422) (lf 1035945571099918422))))) (node (node (node (node (lf 873787397950718084) (lf 702645109048705048) (lf 909831590682116158) (lf 873787397950718084)) (node (lf 11879637157) (lf 8855256909476329340980) (lf 11879637157) (lf 11879637157)) (node (lf 184725470322764) (lf 8486466160781729382484) (lf 184725470322764) (lf 184725470322764)) (node (lf 16712130791) (lf 134705074077790) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 954846692342661144) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 9150666023434607001652) (lf 11879702701) (lf 11879702701)) (node (lf 1843353) (lf 9150621013826612281444) (lf 1843353) (lf 1843353)) (node (lf 3408153) (lf 8191102041038283653128) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 981870486714007580) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959775259) (lf 126450682822714) (lf 3959775259) (lf 3959775259)) (node (lf 15504007363) (lf 1103489670777962516) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 8191102047635353419796) (lf 3391835) (lf 3391835))) (node (node (lf 35736342732825) (lf 810742499382820908) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 116555346772032) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317645164718) (lf 1103475378200330276) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 94567060209708) (lf 738678306798600224) (lf 94567060209708) (lf 94567060209708)))) (node (node (node (lf 11074117765) (lf 6715425574329711493144) (lf 1071978769453793374) (lf 11074117765)) (node (lf 1400875) (lf 963869282075672628) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 116556689129556) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 15944596496403) (lf 8855464059666025971736) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170915) (lf 963870381587300406) (lf 12148170915) (lf 12148170915)) (node (lf 14832853149) (lf 136347898544234) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 6051198665889813790732) (lf 3244331) (lf 3244331))) (node (node (lf 10805780629) (lf 1116978477548437532) (lf 10805780629) (lf 10805780629)) (node (lf 4362592315) (lf 116555346772026) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 134702523662358) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 6125012669280108625942) (lf 3457383) (lf 3457383))) (node (node (lf 3422871587) (lf 94566456180780) (lf 3422871587) (lf 3422871587)) (node (lf 13960249480) (lf 1080983764853276736) (lf 13960249480) (lf 13960249480)) (node (lf 141303419363505) (lf 1103486373450989606) (lf 141303419363505) (lf 141303419363505)) (node (lf 1035927978913873974) (lf 101165808025632) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 10268844169) (lf 8855256894083166552088) (lf 1071967769371164742) (lf 10268844169)) (node (lf 24741897609229) (lf 918833288486420532) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1026938371241181270) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018097) (lf 1130534361910591562) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 9150539923744552026166) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245099727) (lf 1130514566271811592) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506497) (lf 675616916899020812) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236557) (lf 963856089278496796) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 1026943867054456890) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135255434215590) (lf 1130496975293464602) (lf 135255434215590) (lf 135255434215590)) (node (lf 3506547) (lf 8191102048734865047574) (lf 3506547) (lf 3506547))) (node (node (lf 10773348927599370608674) (lf 8043744281021662281772) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1679437) (lf 1117019159478976576) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 134702523826218) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126452897726528) (lf 8781505953182282924068) (lf 126452897726528) (lf 126452897726528)))) (node (node (node (lf 1187975) (lf 1026904284635594776) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 8486484157588052852788) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 1117012562409242714) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 666607518621007880) (lf 3547567) (lf 3547567))) (node (node (lf 47830433718291) (lf 810733703289798684) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 8855464076158700388406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304993) (lf 134702523580428) (lf 15101304993) (lf 15101304993)) (node (lf 3178833) (lf 828744804740546580) (lf 3178833) (lf 3178833))) (node (node (lf 990878240020267148) (lf 1080949679992946716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021443) (lf 8456585274) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 1130496975696117792) (lf 16175177933) (lf 16175177933)) (node (lf 3473791) (lf 82470351978518) (lf 3473791) (lf 3473791))) (node (node (lf 125906229502117) (lf 1035922480751755308) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132676) (lf 8486529206778466173004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056518695862450) (lf 1103492971191943216) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1008926172358901850) (lf 91266445000742) (lf 1008926172358901850) (lf 1008926172358901850)))))))
set_option maxRecDepth 524288 in
private def p31410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2f585c90ab6375e6eb85ab16f60c9488c4e179a6a0a1c129801913df438c0c58d5c8cef441c6cd867713de0a1c1aa82f51c2e153c6de4d039b96153c72349ef8cee27bc6814dc78ee61a3a681d1071b36371c2a28dd693df366c88390e90cee44c4899912f1b36153c0de8e471a0644246cd863f0b1a164c7258cdf21f627bc0a789be9c97190c320863f0b9a320c0a78b829a07366c2a78cfd0c86190412d8d0319be173472585ad226a164c1208b82a26b18fc63e814f16f544c68748677220e366c89891339aba153c6b551319b3644bc33b8cfd0aea190c8988259063e44cc4dc8b7f0cd209d40f885910d8628cc14cc32d053144ce35d814f049144c632186410c7e32042c885c918f9442612386bd0cda1acc88450f18a56177c8788732a25f19dc6cd91071b6a153c6f3512d807e01e2895c2470d661dcc35e4dfd9bfa32ba893c58f18f539b66e590ab22453986020807c9bdb00d403c4de18b1e25f26e7cb790b1e2dca33bc67706a239b46f04cc3804644a402b820d0d06001c33486eb075d19de8748ded21f6441c2f585f30ac6366c67e863f1b9e398433b840b07b210b4661825b21df27e467ac9ff0b1e27ea661ccf51a06330c89491229bdb441c2f585f30ac643a467e8d9b224e37b46e7867719bf102c87746778c7e19dc6b5912b1c8d19de89691230d6e44a433b8cdf0de64452896c63f1aba372c895c57516e6053c63b51298d621adc33486770d061bcc88b4deda20e44ac2f585f30ac643a46cd8cfd1b6a379c6689129012637b404490ef1bd20da41d786eb0de619a433b86830d6e015c000820c9bdb43a46af804d011610340c78deca253190c32085cd225144ae143824f06aa09b417a8232a25318fc6af8deb0b5a31e40a78b74a22f445c02b5127a20e43a46cd8cfd1cc2449a377c7610ddd37861438de0a24f39b411a8de1050e09b41274e61877a373a6e9c6b70e4e1bca6e7c5eb0be6158c32186410b9a373c6e991230d6219a436191270b5a35bc0c78e60a24f32bc5ba82410535374e6ae818f1ba5373e31f8dcf0b5a32bc63c8b7504820a6c36186690d62448c0a78d5c9b9f18fc6e78e4b22461adc33b86f3075e0ecc1b484711cb210442745125836e094a891c1bd041944561b483aea1df18fc8774e0982e206b26fec24116e934f62fb85eb060a0d3a67eccfd220e36e46cd910d1bba0d440448d3d037a3824106854f1bf938268748d610d6e19dc379818f22463822702c01904a538061058e27036e37746c1c28704a534f669e91152206360a67eccfd069d34f60c181851ac243a469e4cfda20e366c67e8e011c09447e04e85030369380631f911f21d235840c781831c12424c6c14cfd9b7243ec8738ddd037a0b841058cfd223e43a46b0818f1c121adc33b86f30d6619b437c9123082238046fe857507c60da41e451238c7e13a42388dfd2243153c1d9511f8bee17ac1828d3d062206140c983511b063824040911d89f206d2500c9fb1402164c503511b8ee61b1288ccbeb17c6164c5ee46c98cee1b2288bc003075d44566b0818b1a79444e6af818b1a7144460e68252a21f0bcc1a7510d850e0d42885d0a9052d442671382e1069d441e1458350a1e743cc358510585160c12881c16b21e944063b886b0a1ff43dc87dc64304ee09ec14390faa1fb02041a850fb838e094a87cc7710dd543de1408350a1eb18fc0ab46718ce21a1c02d50f38ee21a0a34bc7730d2d43c63bc8758a1df0fbc1ec50ed8cee1ada875c77b0e8f1dd43a350e98c7e4392873c287049d39b617a834e9b37366c1a84e27837a082a6cdc63f0112439c73684e5069e389c6bb815b016235640c284f91b35389e0c58e271ab1439e31f8193031e35646bb90e58162056a3aac08106a919ee33d8754a0ff41fc31750e38c7e056a841c60b2105389e17a8e26a1c310ac2e346d7851e0d4233fc67f0dad437e23190dd8e1e18cc33ec67d0ed91a063408776a1b70684278410b82160c1286cc60b0cb51b3e3ba86cea1af181c86b46818d021d8c31950d7857a0b6286ac35121a7022427350cfa19e26d2868c6010cbe18f2867c3251391433685f84f0a197182c31950c98392007a863c1a509e143163858462a187185c32d46d18ef21b42860c4ef217f1c243ba872aa17b0414175475d8eba177a385c7690e151a8e33e86a2a1771c1c38ec7790e3919e633c86d505d542e638387138ef21c4a85bc5ff0a47006400d8522a16b1874082847ca1670a1412647518eee1de43a850b18ece1da439650af8c2e0d0c1744c13887a1182601cc03182615942b58c089827304c2b38c069807300c600856917fd42b65968b350ad62cca855c29b21531ac43b886c28d3b1d3c34e50a7810e007a0e4c1c9039617fa852c095026606b2851c5c70ba20a0c850c4150115427e2618408a13b01fc0d9509b8b0e194a84cc09b0559425e37587710dfd425630381f90a7942461b69090a12713ec20684e4a1230fac20583d4a11f080c0f7801ea11b132c329508b8512093a844c6310a56421e3b287358eea1cd2842c4c30ca510d621384350115420e31890818cb241fe3b1907d8ef21dda83dc60f0c6541e63088632a0ef41dc1928331124d41de49e832b164541d61988337139d238e49e832f11c541ce2278451003d41c60e68285043941be26784450951) (ReplayFast.packedGroup 6 0x9c02b4af18c7e2bc419e834316b92b0631f8ac117860d1c58c50fb8cda1b1a877c02300cd014e0118052a15700a402a4e6d86b60a72732c4ed08412bc631f8af106822ab272ec0250242014a728c2830b4909a60e382689c97013424381108dcf1d843734e09815227ba37ac6dd0de937f6135824e9bbb0a0c2e343219bba0c846fb426984d209426f8c06700aa37b633686909bd30cb4519c325146537963218dd784f609e413e82529b970c9c686c32d16411b663ba86d88d831c1436e86948d271b04393869294cf0244137912c92a307341428252909f25444278a67019223e24a8cd0d018e033c4a84d0d913203444144cbd8e4e19d2501c5c10b411d9e21f90de8cfb19f4387471fa16213c238cc60b0c611c263ba871e8d771da43b346b59ace43a46a142498e321cc43c040cb8eea1c22060cdd7197a36d406090e90196350c1248357830a3622124c0cb21d2350c6fb863f02b6055c8818019015605746808d1d0056019c347868d0ee61dc436286bb0492094c144829b1c7e16b47199093067f064c71b42499bc6091c0de81bb1b8236a41108e10819743a419f80cb0bee17ac32183090606085c888822104ea092219fc5f70bd6190c124835706120c0c10b91111b9503066da8d6701820cfc1abcdfd1bca2dfa19fcdb51ace032c060c0c1197a36d46b38dd705c2085c6ae833f05120d5c1e1c1871ab50d5e6b083c306ae0d245f343c39aee358431f86410c862dfc32a8d71212635bc2e685ad16f50cfe6af81b7837a44ac71340c19b6a32f46eb80c11ace44440db8249940626e20dbc64304ea08846b240cb9bfa2c82060cd5d197a36d46b38dd70c7e190c6f48d5b067e2dfc5ac89b916420d0c55a8ded1aca1adc35a830b06221c9c3b08a3310da19d435f82491abe094c00e81b7038e09ec04781ad02e201dc68683db1662032c0608d6d0786002219fcdb51aba32f46b08d671bae37f4170833f052e1b1c3b086b51bdb389c10591251abd37a66da81871acd372e1108274997b375c6da8dcb0bc617dc2f985eb0c8637a46b38df1054e37f46f68341197a3824180821f043635d429b8cb30aca329a704c5e30be6190c11583131aea14dc65f856b194d37b66e58de91ace37c46fe829f054e17dc2f58e0904360c046f68d749c13167488c8d769be337a46b38dcb1407280c1a089cc9bd3372c2fb85eb21d237a411283091be237f66fe833d068e2f9a6fecb0f06822b226f8cde91b9638ec1928ded8be6178c11586430a6e08942f589cd17a60a9c5f185650abe2f6a6f4d0e90bee17ac1818dcb1bd22b245f383471c2137a62fb85eb0606372c7088341067a2c3a6e5c5f70bd62dfc4dc82a7053e2dec59083511bd243a46f683031b9537b65bd8b7f0bc617dc2f985eb0c86089411583090a6e2ad45b583431c7615942af8b729bd32dfc2f185f30c86359c1a18ab51aca08ac1898d750a6e2df42b58b6a9baf0ca46eb4de586862ad26ebc32f1641372e55a83431c2136d66aa83509b67185426a865a9b4300648714d978052015a6bfc5672111056631f8023004a340468e80ab02da05626aac28f050219a23bbc7790eee436269ecd5f0aea35b269ac5d10b4134562f985eb140133f6207808a99f310542724cdf85ea0d52668c08d1bd928062af85a493df013417a810e8d0f1dc435d46778ec21ad2336c7610d0d19a6883863f0cee19a43368dcb1a6a0d4404483dd003627ba336c677220e34f433686690cee366c67e91070c8619042f985eb140217242ad8cd11cba16ac2a38351050e37a46fe8e6c99a308bc67c8cd121de43ec0f88cdf1a2a2dd41938a989a2b16b42d58e6499a333e48868cd10b56373c1208df099f3151c2a78e5099a3392c4638dfd19a2379c69c8185023a35fc68a8cc306a233e40408e08940319b43348cfd220e366c32186410be617ac2e4855b140236cc88685ab0a8e09d46d08dfd21dd28062f985e30c8614dc11b8d55221a09d450085ab0b1a37c412b90ee9403280412b82651bce33e46f8854f011a00d464e807d0a4e0fc46f24d558372340c72e8d55041a16ac8554d5584aa095c8738de89a1344a4106466da20e33f42f58d9b0be6158c33686430c8217246eb466da20e17ac2f98d9b19fa19a41a782e10cee34242b181bd1c4e1acc33686bd048e190c32085c9223244bc14a8e510a9e32ba684cd09221a37a2684c63f06a2022414383dd0036438c88946699b3619a42ba8d551b6a33f488381850316442412d8d970c8619042f985eb0b92156c88c8295195e151c68491031ae944665ed91190b222f9a884c1bd2211392e188834e9b2f190c32085f30bd617242ad912f1b2d19a66aa913321ce19a40c28d7e8d6306e410646699b3633f433b8db51c963554899866921ce441c32186410be617ac1a88081069e0c440d69113220605a467c8d1504ca368411785c90ab637c466885ab0a8e04744634669a1ce06148898d7f21ce438c0558d1521ea0574881834f19f20b8401580670d1a1a3c334866d0d621b14108829b0b1a164450151339aaa19dc87d910d030a444c8818d7e9aab36d46cd867719fa441c6aa910d1a7135562ba8d54a2631af488d829a9aab190c32085f30bd617242ad8d55225f16ac2a38cae9c97441c33b8d3c9c2f00940294db59b36441c67e86771c2e36d42ba86430c82)) (q (ReplayFast.packedGroup 6 0x2b06206808a802b006400a85f70bd608c4180813b021d19a62f985eb1582444c0c68e2f1b82378c71f85750ac638b4334854f029e2dca560cac11ace450c3754ac1a2864532501c9010686245a34dc2a301151a3e24781b4867f025c045431f999608c46b241598e9e1a6a060c0c11aaa0d44060c31f0c7e03046b386b502b6006c19f831f01821ad46b3863f02b602ac68e811d21ea05740ac8e170d0a1dcc3478193030a38dc6c4913f22063404500c3e300d120062d6841e818318fc060831f0dd610442748e1b140211c41b0836d21d235a46b580290c8b2e0c02b40c1818234d487481911a910306400831f018219144a88a0321d2330a322c8010c8a2b048748cef14012b062f585f30ac60c7c31f86410c8635dc6b08d5d0a9e061c3758d5b212617346b78dcf0b5a0d2465b4a01863e18fc0c881870dd634bc27c84e49003366c4004645863e030431f86451402359c35a8e3f02b6006c5608575067f38bc1ee8411067d2b065008ac104fa378a578c2a50115280650088018c7e443c4004a03863e444a500ca011002022418f80c10c7e103473384111ade39640ad85750032094c6f54a01863e28043758089063e030472a841114062bc269ac31f1ad528063228a0119df022431f815b0032094c874831f018220042088cc3832235646a585751a71280620c831f018235dc50089511abe34f42088d710caa0c7489b4a01863e35dc0608d5d0a9e280469e84111001280618f8dfd198633ba400c31f0dd5191618f86450c7e0a0c4008d6721ea056c00980ab14020c7c35a8d670c7e056c0558d1d023a056420984151c5e38dc71683691a69200637f8283063e191431f8d9b100235bc87a815b002602ac500cd51011520066cd831f0c8a18fc4008a011ad643d40ad914b01563542500cd9b140120066cd831f140220043754d9b863e10543754d518122026c0c04d3588f231de02a8b83875a2d6687c86828dff103c37f4ac1863e18fc6b38ac11bc52bc618f863f1ad6379c560ce0502b51bae0c881951aa243a46b846699b8238fc31f85f30bd6158c716854f18ed0c860ae81ac863f1bac18f86690dae0c7e18f832086ab2bc45604321831a060c89f914c863f1bac1908669063d0c8636b831fa29e1064375831f0c7e17cc2f586410c862d642e68321220e366c2b18b5d1a0636e42a7912718ed0c8620c86eb0c82190c5ac85cd06aa0c7c31f8d3512a20c840c6914d1c7e13a427285ad16ba11c42758b829a6b106437586410c862d642e6831f0be617ac2b1818d1c7e37dc5aec5ad1a052d661aa84190dd619043218b59051e34d25acc6eb08320d545ab863f031a453427484e508e213ac89d4b578c82190c8a4435588321bac18f863f0c82190c1aa895116ae441c2e68321031a453471f8de3082216b4717857518f90c8631f83211c1a2d645ae858f16b50d5620c86eb063e17cc2f586410c862d5c2e68563031a38fc68185ad06aa37da681c63f190631f42c98c7886ab36e41aa854f22512d5e0448415225d0d56044835505c238046dc4a038aea391a400c63f09d2139423884eb22791bae40086eb04fe0d42400c6eb031a089470846eba1ee1bac0c68e33013e0c7c0c78e37081a1bfc7168e3f1b8218fc2f985eb0a9e158c4008c7716ae31ec045858f04fa31e46f182a1048227aa37fc28314051bae0c68dc1229a0c7c31f910d09d21394500847109d638fc716863f0be617ac681854f0ac61bac63d8c770ee2163c37f8420a21b0c7c20a84111c5a38fc717854f06d2445488691538dda1be63b986f8a2a30aa4045514f831a38b2886d10d078e378c1f18dfd1a01397e020807a9a070eb41d9836106d2386c6818e5ea29b06340c78e36a27f18fc71990931b1144f61469096a277425c14782891bc637040de9133075a0d841b48e1b1c5d44ce37586f30ee21c9c37f86b7084208342d3853f0b3544b617d8354863f0c7c899863f221f13a424784e4a12f16842d285a7170714fc5c14e1b8c7e0f725c1c3b3212e108218fc089031a44fc044818d2266103418f83511c650c7e0c69133082244b418f8e2f221e386a18fc31f031a44cc20a8e3f1706103432086430aea2dfc89d8b730b22171c5bd513b8be617ac2ac431f863e2e0a896c18d22662e0c2088089029e44b489984150bd617cc2b1818d1c7e02242ba8b730a9e44f25c1c18d227644cc20a840d0c82190c8a685cd031a38fc2f985eb0ac6053c6e7854f170636e26e7cdcf16e945360c6913b031a44cc20a8e3f0822103404485f30bd6158c0a7912d229a453c6fe90f71bc5453e0c690f71a014536322864300ca0f8c2028b31166e164c597514b809e09fc0455149851a34d272ac4151ca9399e20684151ccd451e20684e8a28b0da41d65143882a28062f985eb050628028a0c09b01152e0e3208643083216b42e68b830b262dea6fec27d1bf944ce0c7818d1c6e44cc87b8668885f10bc045513f86a238b289ec3511b8144ee4a891071bc538fe6cd8e3ea26f190432185c7226d44e6011806a92fb16344be513796fe17cc2f58b830b1a15645bc513580ae19b435f5133831e44bc147818d1c6d44be0c7818d06a238da896c3511c5d44ae20785f30bd625441448a00a24b0a241295119808201e2889c0c11a7a35da886c5750795442634180568eb71dd43ad85de9787) (ReplayFast.packedGroup 6 0x147c8bfc6270bfd178e14b85e3048945f62a283aea2f716b414e41178162045a392c28706991c8e39287810e461cf42c785770ba6195a138c271012201f28bcc2410b1e404a8bbc4cb00ee06028bad16909aa45ce3839171a0fa195a8b7c32d14712fee20d8bfaa2db45b4192832b065207c446a516da2da245c19781f111a545b6198833703e226aa48dc91b06622c528b5c50b0a5545a621e84628e67154c3828732a2bf10f48af5167887a13548668462a1e3142c878516589aa36cc8b1c4f122c31cbc3c0515f9b66118c385877ca2bb038c16c515b83e20b5a8acc0e3062a0b628abc32d163d4556305876681f7114c25a40f581f6003407a51518b1e19628a7c3970a69453620a85a2a293024c21c513f8a521cc63988748a27b197c329513b8afa174289bc09300f944d606587350a5217642305133887a44c60658460a25f1134237512983fe0b72893c6290911446e3148302a227198c329510f8c0e194a886c0cb09aa442e39584eea20f10fc862d0c50e4143d63b28632a14b1cac39680cb0d76118c2ea8632a1430694279509781d611ba849c51d0a36007a838c46308c202f41bc81810812065c20c84f29f2b11342594f75854245427a3c1ab01153d0e07682dc9ccf07e416b4e59838e093272ac6bb0e910fa620d83e89c8f1aec3194e3b8a1a15ea71bc08f011538ce25e84b89c5f38cc0c58e2e9c6738cc7a181931f2938ce0c8818d032a3d1a717c18f031a3dd2716cdc70dd938461b48e0d875e38265ac80569c0302745604dfd898a06026fbc0291bd70ebc6f3cb5900a9378e01a807a8d7b02c435e44df89be114c2594dd38162054a6e7c587080d370605b81529b73121c08b4da9815605a40a94d9b805e0f9c035415782a6055c05c84b2848f095c0dd82469aef17041564d7585020ab26b8c6f5075935be26183fe80131abc0044d6d8a9201646a5d0f304191dd63ba90a4841f352c1074d6b857a0b5a6b4c4fb0369359e01183e71acb01546b0cded00d1357e34586e908413576026808a8b8b008c02a86851b8e098403345c38b8a170c3294d5b81e603ec05682d69ab30d8c1d649df809a277a6aac20d000e0eba17ec4151a850be617e82f90bfd354614790a09a97374c1d9469384be1a4a6a4c3e700d10fe6049817707f201ea6a1c28f0b45350600c82049a7b03740f3801e9a73056433941c98392081269ac05721e6389a697c6070c020c6a681c5490e8a448a677c363075d3396054810e91c7142c8444779886617423bac1b5098a05fa3b9c42d0ba1091e89882468ee30a3c1a94769803202cc16c82048d2700b40dd80670d26091a3b0c1dd066a019a3afc37106de17fa3aec02704ae06ec89a82468eb31cbc2774307860e04423abc0670e861a423a7d0ed0d12015a3a6c11900b50c1e314830085ff0bfc2f883068e9708443a2cdd3075d1d0e33680568e7f41d447147378ed21d7238bc7690e2d1b563b486d48d431da435047318ed21cda37ec7750df919be3b0866e8d571d8435546998ec21a62333c7710ccd1bde3b8874c8dc71dc437b46e18dc61b82352c6e30d491cbe398872e8e4b1cc4392470f8e621c3a39ec7570e951ce63ab873e8e4f1d5c39c46758ef219d2382c7790e791b7636e87448dd31b7438246e58dba1ba236dc7270e851abe39386ae86731d3c19c42bb8ee60aea335c7730cd51b363b986e48d531dcc35445df8ebe177a33ac7590bbd0ce636d833885771b3415d40098cea0022339c673001119be33780088cd719ac00446678cce002229bc6030a6d0b6e30382da85bb181c16e421d809e087225ac63f096912de31f84b6897318fc25c44b38c7e12ca087c04d021d04560268114822f013408b4113809a044a088c04d022114d630185348a7b180c29e45398c0614e229dc6030a7511be302846e85b3181c16c42df8c0e0b7a16bc60705ad18f6300863c99b304bc7044ccb809e41c2060c0c119c933260608cc8997b03046654b5d818233624efc28f19f91bae0268135021d1af60268133021d1ade2c382748d6b0d6c14b45e3a2361af2253c4d513bd0d5e21683fe829f389c120910a802b00541ab8e10802b00548748357029d0f0e132802d00cd0d5e00a90e90bc617dc2f583c3045208bc1848357012a050c87a816905ba06d424e831a86af053425383570d69129e0c884a68ac7082c0048cbd0d6d129e87481871a5d0f0e87480c119b20644664434980360ea20a7c1911a8100560608015029e332c1148d64829f063400a80c119b208a470840158c7e19043218015029e359c6b68d610786129c8498d6f0ac635dc2e685ad1aee35742f985eb0ab635d42a38cb70692373a2b1c63f212635bc6ae841509ca13a427584711ad60da484b83ad051244cc0de8d5e894f053c3758d668787053c1e18d66829f005431f86410c8606347178df719de065c68184a7212644fc2e68e3f1b8217cc2f585631c5a2d742a7814f1b9d129e2538d03832e37040608cd9229a44fc6818da9045e3842681c63f082a13a423884e509d606e4716836922660eb2677c18d19dd129e71b84a71c7e37dc2f985eb0c82190c2e4855b1c7616ac6814d0185121692677c1831b11330e0a1911c970716bc21046698a4e327218fc329122d005600a80c1063d00560c680150316350a00ac0c119b219a413e801504a5))) (q (q (ReplayFast.packedGroup 6 0x1f3a918c3cb0aa107060e081bf0ce948be31786750ec5477628c85368ac3181c846455d8ac217b42ae4f8580fe3e12866cf65023e3eda2e1c5c3047541b608e8f0ea0c7481c31a50098c16195a802c58700ee10227c2c14703693a5e38f86349d130da41e347eb8976194a3c5c72f09e10306249849901810b96189923481831e2c91887eb020a0b9408e811f00fe04640da80c10832012c009800b077e0de47448e9720c61ee274bc43d219a1192744c1190026002c83187bc8fd70b94918878b023a047c060841900961fd424c83bf0fd60de427890bf08d11e2e172807f246204640da80c10832012c7448e97024212641df878b06f248bc30e843d23ba119274bc087009a3a5a706c00700023832744c07f246204640da8087009a3a2474bc4e71ea13a2603f923285cb021c026804b05ca139c74442e580fe48c408c81b501821064027804b1d2e0b8408287d70fea48bc24c83bf1f0a3a647468e9306f240142a482e305ca41b48048e909d2f01fc9188119036a021c025924109ce3a5a920c07f246248ce08c81b50026002c919849920c7418c07b83131ef148c69189235010a0d4c043849309421e2427387930f0a0d0c811523f832e052a918c319246148f62be8534a4770e243668684a46f142c29451d7897a443a7bcc04d00963de287dce2d00d141b63df87ef0fee10f408290b8a0d716143295065819e11a2831c623061e489a6fbc3631bed418687d829aa0131dc42b0500786760c22802c0870c42139a7c2c07f009604640d281b51d2d3de677f8f791cea01340258f8382363a0a7bcc04d1dfe012c7474eff9ef2047c0908efe9ef33c2c08e8f4a9d0f3a1c08d8e7a9cfb047c7de43ed809a012c7448e7d1d2d030691b8119010e01fc249849909ce03047bc81b507d93de604384e70232004c0058f8301ee0c3c7bc4f83809a012c7c18e891cfb046c73e4f83809a41940908f049ef3021c273900902320214026801300160d4c9198f7920ca04848318f049ef301340258e8905c63aca1f6c04d00963a5c8328f508183030491b80870926139c804804f009648d491d83ed200a41842e0823a87db021c273804d07d9030691b80870926139c0269007018248d491d83ed8f7e475c3fb40c1810e124c2739237200e126402580c10232180403f804d0026002c31d906b1d123df47c283b708723de401481b51ea204847088f051f0603cc1f6908ca0d7021c24984e7246e1264832808709ce046403f804b0026002c0da8e970236418c73e5065823201fc009800b023a047c0da8f1320c70c5c07b5009823201fc027804d00963a7c7af811f036a3eaa803c087010a013c29f85a320c2401c7fe85452011418683090630a8e4192830c5490a9e41b2802c04f20d641842a49004a46f128491b5171a2e21ca291dc087010a013c30f863d0ac2197c2d052398eb2196a91bd231246a1e143c787930f120d0c86187598eb21e0291ac085009e01341a882fea4630c5c91852338f7a06943db5223a44642d2918c789065a1e0a781c11f02423c0a917c7f5034a1f5a916c4bf0ca51e2e3c587ed034a1f5285cc47d21721182915c1050f7d48a6026804b1ece3a9c08f8fb8a44f013c02682bd0609489628c855ea4471c4c3945221887a487c85c90b4a43f033c8b44743883a1d0c381512d851644b290ec0830102169290dc3f124330db41ea521788aa48561ba85fe825704ac08845cf808a11b41d445cb8b9619242e744df897a0f3c26f521392260cc4565509b8c0e426a908c48f2415483e209837507ad48367a391faa417183c5d88325169d48261e08576929b48249058825019e2532905c0c701a22252904c84b11ea032453152078eca1cd429452058a1a144c5ff52038c1a18ba900c6290bfd47fe2ed82cea3fb143429451fb898a141a8fcc30d21ad1c8e26887230bb217548fbc57721d6195a391c4d10e4647b28fac5d908be14ba8f9c65102fa05ec01e807ca3e3146429a513f8a1a44fc2bb51ef8582038416e51ed89a212a28f5c58d0a2615da8f4c58700ee09da8f3c38f073e007a1a4c00d0691479614985b2a3c73f847f585751fe547860f88272a3bf07c416f4d4b9a96015a8eec7070e2611f28edc0c922d1476630f863ca3af04147b551d58bbe474e3878460a3a31c3c2ef51cf8afa194a8e6c4cb0809472e2c58658a393184484451c7868e420a8e2c50d0a55470e2fd82dca38310fc23150bd8c3a42f28dfc3c50af546f6328817ca3771c9c294467f8c2246ea33cc6790ef90bae33f82eaa3770bac319867f8cfe1dba2e9c70f08c511ee387876d20f10f2e2e985d908f5073e0e781d10bfd0ed61b483b522a60f2a8dcc4f909cd46de04f8438a36b06e433351b386d2153c1da51b1837207728d7c0e505bd46b63098658a3572f4419789f2a3532fa41978a048eef1ddc3b151a78ad614c48d2d0870c61468e504832f17d927b64f68bc0a3430cbc5d1519f8a1a14ba4edcb9f065e276a4f6c32f13d946762d9919b8cf61daa8ccc7650196118a50eca1d232f0cb456451958a16144c57e5193865a20fa63bc36918ed175e04e808f1da10bbe70483b285cf0b9c2eb82eea323095c1224a01804628028c7c04301ed4636140834ca31713ac20e51899bda019a8c3c28701150fee1fd807d0b0210e28c2c66b0d09460e023801ea303) (ReplayFast.packedGroup 6 0x4e9e2c5855d044e172a668ccd108114e9626d8c4ea7471c7c31953a18a3a07a429b539f8c161834605539d8c4a17fa9cdc4130b954d8e19a8936a1d7164c9b190eb235946968d291fca7334d8c875938ea72f47f48e9d1d30e754e5621f936b887a3132467c8cf26b70cb419a936a919f4d6c4675393948e0cbc4cc539184ba49f29b4c65726d213ba9c5c32d27154e069c0899c932f265c521538f8b26184c32b50f585621d6c87a538d870244d29c5c33313a1265e1978996932b29041978994933f267c196833313a5267e4cf832f149d4e261968bc4a70f032442a53858bc217942ac533b9bba4cea9c1c58b0b954e061978a4c8db71b6c379534da69a1cea9bfc4d50cad4df611585d09aff142c3068d7ea6f70aac2e84ddd9bba1742728ce510ba14de63138304a6ef14649bac62726a94dce32f936ca6e31c4435281288d370aac34d5351a6a2293a9b7c42d0b8d4db631183130c794dae19988d4a6d310642c585c6919f233c19788eaa42b0dcc90a5367a3ba4d962ae821f0b954d8e28985930aed472e8e585c6a6c310cc2e3535b86624d6a9afc41301154d76198833526b70cdc4c75359807e01ea9abc29304e94d5610d855ea6a7004403d5339854e4ce29a8c593148d4d3e049807aa69b1c3c234534b847a4d266f1827aa68f42942795345865a24e2476c8ed066228ea2e6c40b082617329a1c40b07ad4d0615385d0a67f0e04609533d8c4a156299dc4130b494ce60fa82749b97372c51953378346067c457533581be007a999c4db09514cc61ee840b08114cbe0d281a310494aee95d89369053068c4144c4789aa311a1d1c4c70746425a885c70922154b6619392d8a65b006c00880f6a65701dc994d0710c694c9e1928a30a5af28b41928a42944f289c19392d6a64b0cb41938b1aa6470cb41938b18945728ac1928a40a6430cb45d0531f865a2f5a98ec32d17d14c6e15882cea6330e5c80253178c164c4298ac455003d4c4e1968b9aa623033c3b3530f854e09ea986c41920094c2e30b83430cb141c626587650eda032c3979070a6130de4802522f8a261834917530788ce1c3c39d41d183a2071c29b52938c1a4a4c8f5530591ee0cc452353038ad2480a980c39723e14bfe1bc8534a5fb16442b49082a5f7177423152f9a5e24ac297bc4130b414bb63b28634a5930de423351eda5da4b22883d10723d94bbe30985910cad4ab69778c3a91f34ab447c52f58c3e1562979cbe30b222f6a978c335065a24f2977c59118654bb619a832d12814bae2c785931869306626884d518314ba606880cf105d4b9e2c7859315314b9619a8940a3db10fc8f650bb887e47b485d846098a3136c62852e388ae04348934c9581a2033c40f4c7f992a134463f52e1866a240a96fc33111e54b4621e92d0a27b180489e52dd8cc6141a86fc43d21bd4b6e86e8468a5b30cb45924a339466292296bc32d1629289e513832514794b5627990b1a16218d261cc58d18711dde3bb8632a5a743748b447378e6e1d242bd52d181a2437a967c58f2105437e30790dea59b0e6420446818c161a046d952cb8662292a3bfc73d0efe1962964c8ff0662293a963c3a5040214ea962c42d072e0efa961c59123594b0619a832d1269208e06780d110454afe0fa853c8e631cc429552bd8eca18ba954d2af25514aee0d0887ea5733c9c78584ed1e514ade522833111e94ad64778335065a24ba477c8ef066228f247cc8f906622922959c1a510314ac651a832b11f54abe1968335064e245a956c32d066a24ea955c2890b414aa695388e986620c9447452a791d60cac5114d3d83ee34f23b4c0a90ed11cce2b28732a40f159c90351758c2a45d2952c40d09cd49ee307927aa547026c0da524d805a4932391c58f0e450fee04983faa363009c8d852a1850245023bcc6630ef11dce2bf8772a4b314147c250e380564962802c4cb2009430e2b2916a99930d0c8614cbd8026438c026804b1992062c65e51f981c647e21fcc03d07f14a7e11885caa53b153c684529b883613ba33ec67d20f54a6630790dd243d4a5e20c8051252b0de41df52939caa18ca948c627060a4a3e2fd855ea51b17f4182528b86c60ec2944c2570d694a1e20992858512167a684ce0d1a114a0e1938325108503e602180f89237246c192832b125d4a06192832b1261258e4b1832b16a549fe2b5856916d149f61c0919ea4f710f423f52798c32183c30a8cb8981330dc1c08c089be3008c6f84de3811a378a46bc8d711ba0e0446c5277889a12d293ac5ff0ebe49ce290801ea0ff182c83f8656a1670d941f083c6839b07348594cdf850e337a938c0330a4e0e22937c411096213924f7c0b113dd49062628663248116760e2821c8b37166c044859c8e67142c8b585910e65481e306850b240e18c2936c54f041949ae2658180a4d3179c2f08488a4cf05ac03d5265887e1182931c6810cad4986359820c82ab12c40aa525f8fae497619887988dbf0c443de45018e5e1b7a27ec50109fa194a355c2650372497434886ab0cee46c410582c705c20c6a92ec26500cd496e197829aa4b3058c0345257837a19aa92ac53524a717e42375251809e493e312855ea49b0994035524b8ed618d2924c1b90415491e02685f90bda1222922c591068646b2921c08506a51b1635486c4a48316043295233864e)) (q (ReplayFast.packedGroup 6 0xc22a67c1090609533615185990b950e962be83a5271501be0378404a997023403e54c98a360e4c29a54c782f2045c0a554c585fe087c29b94c38bf617b418154c18aae17fa42bc34110ad525e1d3949683db14740f6853683a3074412954ad8b32094aa3ac081036931ce0c0817d0156463a62bc04501ed306662b8c1918e549e6a568beca11f11541bb4f83a4f251d277fc27904f60a841294e8f8406423a4c6c325131939d677f8e8f1f0639d22e6c5cd002952fe2be8536a97b48742e541a781c6069c0c0539b884a4e6a900c63f240152ee1a1834113414806a4e9200a973038c0da54b7867a2882a3bc15128ed093e13e824ea403114c90054b5864a26fa6a4c02f1a91071e0e38250989b02c40874bf9989a2fe463354b386da007a70dce1b002952c60888304a95f136c5d953dfa7be12e2a52c28f0b492826a528a08a95b2e1419e8b10a6d70af49004307860e0bfa614c4bf08b6054461493f1097130a625f947b096a0f5c0a890a6984b30949b58c288b9b17341ec42eb8c160bac8654b2786520cbc593508fa11e527ca5654958c4e52742ff548ba9165252a56c0dd05b152ae593824117cd36e66dc814aa9531134a3d54a7860a02d42ff54a5997e09045c254a38a6e17ec28d851d05ba528606e801ea93f0afc160801ea92f0e4ca4b549d85860b1400f549b8b4a172a75bce8b08f23adaa4cc6d7002942063059080a4c7182c931549781da4d42a4acb25068e2b3260cc4d5189922ae60c88aaa9272c9c1938a4ea6a347bc16e82bf003d29269a88a48a9232df42c98b76a91f03b416f44578c52115c16285fe955b19645568656a22713148894aada6160d0455784d11559522603b91cc984f038c16f4c1b86820d0c55548ada616522432c4873867a21ca455cc1b09b6309a450c8a11156136c45148a9915a133c454548d962a0d1c55e548b868652261a08ab8a90f2f042688bcca90b1b543be5483815a02bc2ff545d8c1651728b3c0cf22cd520604181b4a8ff069c0454dcf8996373aa3ec64b02f551ee25f84b2a8f30d04961547788b612d2a3ac60d18c951ce5068347144551c62c68be0a8df2b244418105175d51b62b3856b153151ae11f83c10af550c62868576a00f18548034bf9878a2fe28e5c60b0ef6472aa11d431284551a61968aa0a8cf515416b546586f2481aa31c5890ca5518650281d9153d517e30a82490cad517630a861715d513a604184e8984b10fc2228c248e6315942c68730a8b718942ff92738a3e49ca1abc57f072a0d5a9f7c52127dd401e389907d088a136c23e865b01fa401aa2cc615020a3324124c24908f9515e2b3916a8eef182c3bb524ba49614aaa2ac1e703ee007aa29c6270436514628f855ea89f0d4c147828b0ab951362c5855c821718a4085544b87024d3493e518188aa4602a24c32d143127664ec8b9aa88f27d41978bd6a85f50bc16e54458d821072925c72724954726265816d08011d4e28691c88e631cc43a987350e8e471412ec25d285143d630890f4a8870aac21b85caa10f18bc84391c4a8831d94a1ac73501964714a1a8462a87f2b24a1ec32f134d50ee19789a4a8730f0471d54378c3a0ac42ef442f888a10bc25553bd819645a2999c3c52665265e9de8996a2c7458c32d4d41808635029d9c4cb276550d605e943383aa0b72398c50d0b6609641318731285150c6196899aa847508c52551718c2a163c8b884f09897134426a8c4aa85f02f48b4542d97b20cb454a44a789a2129aa15c6150c2e284a450c4d109aa22829e1c4d127851dfe3bf94298a1a15e2973d2e70b1a2a72a13c32d17a9509619694238666273a4ecc32f13b11c86007801901ed10be390847c8847108c2175397887a4e5aa10c0bd08d1507e26784f0a83b174411683bea83705ec0be9419807a03da9bec57d247a14dc1db937ca82f11e417754158106139aa09c41b14a5504620d90a0a1034204319540f975e0cbc4f3540d865e1f6aa05c41509c1502605a8112a447488c2775407813a06d29b4c72b0ef64da2a02c41107b1500e0fc8538a77f163c9df5401865e1e829ffc0e904060b729fec3bb04714da630a84d526d14fee26a92eea7f34f94020817ea16b111426790b4a7ef08842af53f5852a16ca9f9c39f0a714fc620883d6a77705349dd4d3985720adc69c80d2a7df08542af410b8622042a9f6c1bb0cde1afc12253eb8c4e157a9f4c57d23b94f9e2be853ca1bb184486e9264a7cb05ec0bf808f00f94f8e01d8236a2ff180c28c917ea71707ec29e4391872214ea9c0d38b27014f865d1832d14d54f7e20884e6a443135491053dd8ad248ba9edc60b0c22183458453d98a2616342bc53d78c22183c50953d5865e262a4c9c993065e28fa9e9c55f0ab208642d04a6f94de2a0c2678a7a94df13542688a6e9337266c1978a4aa7a3020c27053cf8c22183c55f53cd836a05f29e5c17b02fe023c0da5331a662101a9e4c27d04994f1e1b683d6a78b0f14391510b899e442c83753c389aa2e9a9e0c4db20114efe8ce8718a603160c98053bd86660cb44e35333888a4cca9ddc19702f54ee626a90daa76f0db41ed47218e2e1c829dac10f091126064c0833117c94ece2bf913ca7630cb45e84c4789a2311a9d7c3431b654eb6113855ca7572bbc5e0834319094ea631385210bfd315e26d84d118ad) (q (ReplayFast.packedGroup 6 0x1faa32dc4d12011092630a82490cb5544621e86151b66135412454cb806a532aa87c03f226d543670d836d0029542e2c78578aa131054a7f55078b0614f2a82c4c908dd48ee1858d6a9adf10c46b750698512536a82fd01d0a923f9282ec62527de514400f500397c22c7c1a38ac6a00300a41b283e52476015a7fdcffb200241742a790689ff7417c7fd85452005417e2a4854720bd1d160dc83630e89540e0de87448f1f1e3c2db54ff851e168290cc41109624862a7ec32703b953ee2a48d08a9eb102c9e345338a6648ca372c1bb04ae178a34ac6e50d2953bea7785491fb2149c82154f192d2209c0d28938a9df3f342938ff4a9db02c408854e5806e03daa2bc09503691ac62a386b10d721b742b6540da81a06940d18820a81b21e40d0893092df25bc5e78889034225024b7d40d12de067c45c540d834a068c4175261a4ae4982a00c58104e904be09793718152044a948c0cb243d49de07382de91c71834471524ba0c2015a33ec67d182548ce0238204a3af0c5c0fc82d70be217ec31e86490a6d466e18a919aa38f527c00f80db05b146d61a19080a33715f40fc93a1212a14dc16d8371008a036c00f514981da435a884c9c1064a26b2818d37108d13e1620883d49f0316442b491c69eff0f842d84f518a1a1c9c39e94f50a553c4e31f91d69e0f0fbc8a44f05a9de432a77ec54f0a8e40c2233c735019614c4166846682eb05d43294e7d897649da3d2c7a50f4d202e2c594e687db01341f6880b1e26047c782480b823a04847a846798c2a19e46d94809864a1f3a403c32d0f61188606287e5018218843f3880589aa1f5a3f6c8050fda1e9a402c32d0f4b0c943d248038fae0d0c3dd47ff9ed639f475547f5865a1fb619387c48f671f9c19687b28fb706e43a247bd8c5a128a369c75b0da60bb23d6c79309aa1e323d0c39b24791b7e3dd84d50f850b9691987b0818b53f406287f50f361ef417288090f5a201436f88070ad2183431887db0ec641f4922880a8f3718a43cd46df818a1fd436f87bd0c521e6ca7e46df8dbe03143fa804f009612543d0823703aa0b843d6880505ca202483c831b0eca07e439a945710051e86153940d0f411eb606287f505ca20249289247099a53923c7d19b0c610316062880529f61eb43e587bd101653b43c747cb8c4e1e6e18592268f1f013c06288050aba162c17288092102202a062d4fd0f9603143cd87bd020a1e3c1728809009e012c18a823903aa07e47f890311006153492547cb818a1e6c3de81050f1e0b94404804f0096159c40187cb0f5a07e418a82388f9703143cd87bd020a1e3c17288090ace200c3e584710ad2201c30782b10c661d943b180cb29e2142433a47cb887a126c3f6479ba9fe021403f804f009608ec11c87db0dbe0ab40f88f848dbf1f6c027804b04760a9ca004481809e01341b5c5fb0bda0c12062c2e51012183c02786330ec641f406288050aba162c1b587bd29d60cec36f436b809e0314402855d0b160b94404860f0c661e6c3b140c585ca11c41b584a31012183c31987630e261d9406580c51dfa013402585670ad2151c2a48803100e3e0423f8481258a53c421d8445099a483c3ff84bb09650dae0628efd05ca202430786330ec61c4c24d87ed24f61524402836b0f7a013c2ae858b0f3741f4405930b0fb51b7e32c880a86d7013c02683112521031677e82e51012183c026862f0ec61c4c3cd849b0fda10f493d80c50dbe3db2062d50509361fb417288090c5e1d8c0268f6d062a05040e087ad1e0e43d401280c506d646123cdc2e51012183c317876d0d463bf4238804d00961e3c25195030f9620141048f7f0756442415882b90f5a1f6c745804d230a0094091819f0f3603b478351098f9620147bf83ab1dfa1534a81820905ca2024307862f0eca1b3c39a875b089254140269109230a009401482cf0a5a1eb440181f91ead442601391b522115416026804b1d151f2ea8182e51012013c2ae858b1016471c3e55503809a1ef4a7f8f6caa030abc33a4f7f809a3dfaa7fc30b29f93bf6027804d1eb23bf418a94fd8fb63e1619687ac9dfb0134025804f1d020b94238878f09463d6477e81211f0a3d2277ec04f009a1e3c03f8efd29f61eb407687db036a1e6c0cf8f48a30b461402b42e5809e0134009800b29fa0b9425084990f1e1fb4a7f83170f5a03dc0678efca9ff0b94027804d29fa3d62172c2e529fe1ef2a7ed4fd05ca1ef2a7ed4fd29ff124c3fa810509421e3aa7ec04f009653ec3d68317047207c4027804b0476021403f804d1eda3d9c2a488050c3e539c31e85bf055953ee19687daa333466431754f9856a0cf417454f78e6a1d1c8b594f5a852075411f8274a9e701ec13d54f18fea48f41bc839b18261fb2a77d1330ec953b61a187daa9d7013c026862727d617ec18454e98c4e489aa73c04f0ab9494e2c292530a755396027855d0b16498c40554e3873647c2a3bc1cf04a51cce30987329b9f01dc6e74357898e0d5a963c587258d23a619688e8880712fca3b41ed8b0a07b2095c0a902551006201865108011d162a7874524d900e601c90c8a9c30a9c0f8823c956b2b241928ab4a9bf14d49d091e6a9bb0b0416c54db813a33f2488c3311221536648883311591535e0d184f09ca339442e354d58102020c2d054d3821a0c12a68c3030442) (ReplayFast.packedGroup 6 0x153c0c883b51d9215d41438ec2aa7f3b340598eb908e2563c76090e51da6061475e86b12a7e39c494e8ed6ab1f563c0598eb90516564e0c88ec8ab231ac49c3558f81663ae40c883511d9154fe20a91b8a75b1044a9f5387830a3af2872c0b31c0b064c75c4d038166062c75c4ceb9a063b02674cd971d95175e02b8001041506f69c38ec0816b0b8c10540b3816602040588ebb0026063c0c1818d1da63af47648d510d620a2c76b8e711d824a7476640b39d9a02d476b80b31d8202c475d81bd03063af20dec6b1253a39c205ac1bd016a3b24a52853f1d9a02cc76080b11d76060c75e86b1053b342473841bd9d9a02cc7608e051d8602c475d81bd053a3b5a0dec1bd01623aec936854f0d721bd40c783af1da60da42088ece853b10540c78ed2816b02c40c68eba816744847668ce919d602d40598019043a530476b80b11d76175c6818e71031e3b4c208840d1d9e3b449d6829c8baf33a467580b50166006410e94c11dae004c04585d71ce2439404c8ed08baf33a467580b50166006410e94c11dae02c475d80130116060c75e85d722820a729d6cecd043a087c29f93ad1d7e540c73854c18aaa530209cc19502720bd4764555985060cfaa97c6b922021bd434183af00060162a6dc137223d4e1e1128ec6a4b7026c6ae46db9d960d8c36d50e5844e1b0c76246b18d62340e1148ec68d633b341dd8ecb0d623b0476a8095009615241b183af0de61bbc876870322463b0c1448d031d723574a6d84131da23b3c92d8ec50b5e4e1a681cd0303263b4a358c3bb1daa3b0476b90e519be1ac2872ced50b564fc2358cebf2ab21ac2854c5ad05160a1c7608ec321ca3afc89190a905350bee75c82fb1d911af60c9818f03123ae475d8ebd0d7a54bc738558d99be3afa19fc04b067d43ce09e8ec6842343cc10854f5881e13d427351838ebe460a681c04b012a0eec76583bd1d9a3b441b18ed529ea10540458289051a3b0c6818ec0ab1704ec72555898a923b52a97c02700ae1a0c87c91012a5e3b040dc929d04163b5c170841508263b4c76791450326063c2388eb9022e3aeaa97cec5004e015c34190f92b1214fc14e8ed7082a104c7698ecf228a11c423c8eb9026e54bca7682fb1d7606347645589a22a3b3c20986c31dad540e0138e108adb15b41d754f587763b2c1b18ed70b2a16a4762822d0db54fc6762925b84623b1a8bdc54904190a6e12b829aa2430bdc76346db8a8a55648be856d8db615b2872d29d21c90fae1f594f4a1cb39c466fc22f1d8d1bde1a88ec9031a064475d8eb90d9712c487246c39daa16562ca917b0b2a16b492d45958a8a16b436386c30d961bbc37b86e922fa0ecc2ca880108420d841b484d507be3b3c9f88ed2853b4a74760829d0ee30884763429d9d8a16b475f802700ae1a24364829b065e0a7209cc1391d7a1bac09a80b1022a3aec0c68ec90eaa1a3a09cc183030e3aec76481391d820a2c1a64139822e337c7618ecd189a04e47388471023244843b88ed6a243540c89080031bcd4a2e2a7928aab0f01b40c055858afe47ca8b7d493064a45baac1c327162956061928bd093a3274419289bcaaff1604153954ca00755dc194832f14452c268018b79067a2c22580cb0117b20cf45b854bba9762b141a38b1ca9770d0c1a08ab0a917400c1a18341156526a64d489a313560d1c4e949a9a97626a419e89be90e7215c439888890c3210c19a881e8b3b167411e485790ae218293cd48b24f155f6698825f19d955ee19289ae913f431444f5579a93a446aabbc32d06660c9c4d5528389960ffa866d28310c60cb44204ea5a19a3a92abac36322f9327e6048c9eaae739bc727854f1ba955c602383a8aa6f0104301860506da54da9c3c3e1083d4ba697485470a92394a974cdd90a8a3712360c6c1083d23de413894f019e23da42bc85710b14316974938711fd12a621f90c509512b865708b45067a2e925a9cb5315da0cf45da556f843608eaab6c41b09e555ae18590d6aad307e49f45567854e0812ab2c64904f1558e15385c8a11b161c84655618be217ec2ac555f9f6a047c7b1555d823a3c92aadc2290abd4a3e2f8928ea53f0ee494f55599d7e149c76555578c4e086caaac55f0bf60c02aa9c1f1184d44f62c0913caaa309e4aa7c09100f555360f88274aa970e048fe51cb8e6a472aaa4c5af1b29551e45b841b11255506aa08a6a915318043028607153e22a462053558bca17849aa55458c8e19342e85543a8da2a3c2b48a90aa830e0452e553f89621382a9ed14b0ab5041e0518106aa771cd42985539854e1dca9c4d389150954de1f883a8aa6b0fdc72f50fba28a0f8c87d553394e20cb45d4553187c61d0a851c6470c9a10348514c378c0618043028c3092ab15a445f48fd92aa033c47e4c31986231042b28c36aa5f043c00c821caa57180c302952b2a5b15a42b58c2caa57180c3029529985e159c61a537b8c8e193421b937a91730a8c10b823a9153033c46548a1914222a445c55278c4e0c22a92cff11eda0b8c8124f7f8b1a3dfc8f55523887a50d29abc23f26ad21f61498f5090cf219c192887ca57b44d495e552183ea547e2c28536aa3b02540d7551b8afa171aa8cc235046e018c18d551793962f6c1208b1eaa2b180c0ba83fd0b0a3982a89c49707512a5e4cc8a3104822a5a3f5c6050c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c02ac7cb1d2aa70cc4491552b8be217a42fb85fd28ed073e2fd85f10bee17f40e78951224a156a576c6110c162bb2642d45d0c3a2c42309cc19190912de30984b6a6ff18549bf4c29803230a29f8c58727e13c4e2c38f129c0b1894702500384aa400a14dc09f053535be18a95528a6715fc6b741cb839614ca61bd52b186d56360118056826704cca2b54518c4a5142783c40b1e0d4aae20992aa9f0718b47c1536f8afe4dba7cac4bb1f293b5e0b88ed6ab1717ac2f995898abe166aa9ac0932a6900e60258038a94f0b14a534eff8b023bfa614c00d18511da60068768a6d7181c9b54f838c163e0a99cc58526714ea616193a8a6df197c9b7459d8b3a08ea933c08f24cd432602190c8a1df096c877558585123962946c5ef25194d9e214857d0b2e4d9a95ec0eb01be49ca414c8290342069449d48299052220a86dc381257942c685890daaac7183431952d586ba4b52aafc43d20e116de20d84f306ba16daaacc293083216da91cc4d524714cd619e94888747160c1d094c9247a17e428e950507464cd2a6bd16129ad54fe0828e70a68f03249a351cf8c06473aa52c10529491c7e38f907aa9bf187c8ee8221244952a621e860f0c664e8c3b18713030a11f2a52c347056a19e2a44c2b5217946768ce8630a7e710542d053f1872e4afa3a8c6590ea216d28ccc0c9233141ae301906a8e3711fc09386a50e3532ee06490de996b0a3411d4cb1996232d42c98cba9963163c2c88cb0a71732e4660858d197d4e1eaaf8ea29d5f3f047b7811f1d5d0c1e183810e8e97153c3a544b78a26164c2a9415782ae12da9afc43309450fe61fc910ea69f192c18b863d0be20b6298ac39724794c3e188830b01e94a2e7d08f59023e3a6a918c28b0439486e1878d6aa3ff142c75e51c383aa35fa8d9c2b50eb51a5601783870d2a01a2890c3c1295143f67e58fd305c63d52879c48729d943b698e8a9ea1cb173c1df50a9882a529284fc5bf0b76194a848c487022942162fd82c50586479c91e500b818e033c49748d58cbe558a469c3972a0d1c1630c87130e0a48c218fc31f11aa0c94469431f865e0c7a4dec337065626f27e8c00f003203ca7e7c08103593c1607480dd24e523de16a918e897b23dc25e80c901a2213225ec897018e29921eec409097a0f742004ee79c124512057c0af26293b9684981ff0a753b8601e934e9daf023c76ac03d00f53b4e60d8abe9da3104c90d4c9998323262767c06304793b362c09584984f0c54613478b8c2a4dfca2f91750f02046c3c54ecba12614e2764c7350d9e47fc2954ec78afe198c8424ec58b0207cc9874ec3a9be4e8484991e727153b06a4f82dc9d7f470c29c4ebd870214a275dc51927e50b6e15e830d01ca0b6a75cc21b0ab939c631a81230d461db2702c51f0ab135de15385810ef135c62ea84629abf07c491d4d558b0e09ea48fc331064a247a6a5cd4b0192033c47d4d4b92a6031c5344cfd809e0a349af4ceb8822022a17dc2fb1dce3b8412b8ee499d310ac84f4c839ed23c9c08e8ea898df2d3c1938a7698d3133c6344c49989213546374c7198e2312c6414cdf8bde17f41814ac185820374894453b8b0a14ea557c31529c121ce5af832517890bae1a382b5020a0baa42bca17064e2aba3b8c33b21011d361bc8f048db70edca8246c78a1a43d2361c1fd01de0b7233bc5872911175e2fd85ed060116562c281f523b915d6147808a87d7046407a8e74876b215c4398343068e218a17dc2fb2016097c7e842fb84ca096c7e7429d8c96060214dc2831aed04e602094b2816702cc87e8138816702ccac98eb8848f13e49d641bd84aa0732059cecd048e3b040de847101661a0c87c91012b12083400383b0816719dc73880b305361d34087429b848e3b040de847105c219dc73880570bae000c6b886b8848f02cc8799121021d06f605981bc827304e476641bda1e6044209cc1391d82562433b829c827304e41468ed7037a091c76886c31d99091e09c82851d860a3476b81bd0cee39c476a85ab0ee23afc123829b0aea1b1c767866d07d633a209cc2fb1da2013c09c8ac11da504e609c8ec685f7013c0de8ed501161b6c76685951dae0ed420a821d05f63b4a36dced51d9a14fc33b8e71037a16bc2ca8ed7082a104c7698ecf222a1bbc37a87030d162e0c732805b09d63af408c81b4827304e470241bd9d8a06f476a46b19abe015a0dec1bd0d62152476646bd8372009c6a546b1837a19dc7388d091d9919de9f886bd1da202643588ebd00963b3467586db1dae103c045828d05120a3c7608ec31d92448c33b86c72512563236dcecd0d7a3b4476a85ab19be0ee436d4ceb81323b5402585490a8a3b0476b828d19f91af66758ed52b223ae435e8ecd1a0715245c187030dde19dc6aa46f78826556235ec6b11d7a02cc276958b1da50ed61498ed7082a3b4c0e28ebf01121af417dc193032a0bea143c137022102ce0598eb9270e563c76080b31d721ac473882870de61bd4876868b0bae040402d42879d9a4394769953f050e451437b8ece850f54fcac78ec11d9a02cc75c83b51a063b5c2a781911d920a041438ec51d8642a48918ed10d721bd48d9928b1d9e42447654d038166340c75c43b581663ae41da8ed71a070a3cac943b59a063aec8728ed309623b3c252953f2b1e3b0476680b31d72) (ReplayFast.packedGroup 6 0x1b6402686df0232030407d8359018a128c0d28f4b0326013402587ff218e1214394922720fa1f04664881686b3030436c848f0ff61e240ea86df0fe23de405e80fb22d21c3438887270d4a1e5c1ac81f910190d6633188152186203c1ac94e924851e5e06086df0fe21b647bc80bd091e1fec8b4870d0e4e0464009800b01e613143c481d50c0e32f43cb88151d8e473c3f4881324fa20323cbc0c10dbe1fc436c8f79017a123c3fd91690e221a94383907d01f60d6419d87970f8253a440792c3102d1e5e07d80c10dbe1fc436c8f79017a45a438886a5020a066c09143599ef202f4026804b009e4a2c17f93870f820b8c1ac81228f131b6406080fb010a01340258d6b0f820d343e7833d270d1b6608c80c100fe06d43cb86d9091e1fea36cc0c10dbe1e5c3f8807f023206b43c480bd036a131407d804f009a1eb408287c105fe53a419d880f102e1b6438791688db332f43c092c3065e20543d186630db11eb60cb879f82464ef434f47978f1202f40cb80fb0f2e1e7c30886330eda1a8c09181050f4f0c943e4479f80fe0464347479780fe04640da848f0f1202f436f92352b3e1eec96987b88f1301fc08c81b501f6435c2478789064a1ed23c4c0fb010a0d340258789271604141a18b528f1301341928f6306861f4236fc11900fe1b7c24b81b48dbf03ec7bc848b092e03b402680c5034a3d2c0259229010e139c3ff847924b918862a790808b7f03b4a8285fd05b116ee1a19386818348d407d808500fe013c026804b06a6127424980c501821b7c25087ad036a0694945938705c63d2a191c4190f1d03ee19180fb010a01fc027804b0f1208ec15681f10fd90c8e3c481d506461f7c3c4804f0aba1f843f3862101f6012c3cb823b0f9607e42e085bb0b7e1edc3ee83bf0a1a0de43e2852f068e472a3cbc7a7009e03ec025823b054e0ccc3cf478981f6013c02582388db3160488743238db203ec027804b047208ec1538323009e26f2191c79f0646188236cc62101f6013c026804b0db20cec17f87b7047208ec153879f0f120c8e2b387dd03f20c8a3c4c33b0f111b6636c858b0c42420c3f346d981f61884027804b0ace08e411d87dd054e07e436c4789809e0134a9246218fca197c07d849d0c4218f207dc0fb0fcd1b663cf832386661e9a187c3150fd90c3618b87ec81f7013407d830d018a0c3c3eb84930fca0c8c26684d10fb2114c24491270c4a1edc3ef8f810f890c8e07d830d061e1f5c2498322861f031426a80c1100a1f92186c30d091e1f5a186c0fb093a1f9430586330ec641f418680fb093a1f9430586330ec641f436c87df061e202c32c430f867653ac18787b68db3169c0438085009a14fc2c885690b46419c23c8f8886471f9430586330ec641f4186d2ef0cae162ca7387de829b142c2b2852881f71f8c18680fb093a1f94305848f0fae12743f286330eca032c219804b093e125c3c487d5087a05343d380cf25920efa0a6c4c50cc632f43038ec7239e1f4c99f87dc81f70c343f1804d018a1e5c3f2860b100a1f5c31987650db24d1c26684d10fb212fc22980fb224e1f140a687ed0f6e0ad419483470f3e0c8c11f957ea68f1e5c3f280c50c161ddc0c393a2900b031426a8681030e1c7a3cbc0c509262014060430d8f2e0c343eb84930fca123c06295a10832125424587890faa06849a355a189261f94305804b092a122c31987890faa1d9406480cb252a11a2186c7e3061a1274219804b0fca125c1df874d0fa90c3618687b7018a135406087e50d020c3e1a387c4861b0c3c3b6872f0eca032c3cb87ed061a1e248ed87d5092e4ee4062430f8fda0c3c86587e4ab3f183c30887baa4ab160c1d084c724a916c62c68e550b61567600d80132ad634f491d559b87c644e29a6c95104e529f64a8827494df29bc9a68a7cab33056c0bc4fb39f7e16bc7d94aed8c1e2bb2abcd07308dd55763079086a90b18fc2ff845b88b6116400f53a58b0e33a2178d48505e135c60658d7092d718c43b28747233a095c2bc48e38c1a163466088e30dca4672476c8ed065a25aa9c5d55d1d45418602b958d004a02ca716c1cd21ce0c026cdcd591c5a366a495c1b922f524568308d9690a72454429892aa69b2a3426d8a70a2a74e946464e5587c215da660d3031caa4f624ded0411dfa3fc2068cd4b1056034442848e5937a24a419488e4940b32e46608565195927d64fe8a050aca27d2658ccb12715255e6ac80291bcd130e74491532289101633184c308621744202809112ad08062c2820103da479a998c5fd089e1144a2a8f42a2330e049a68ebca20b17c4535c5fb0ab5255e202911907fd227e03b8587266104d609a81b08e171c2c8e04201840214d2063d0c5113e255c0638a6c940717ec2fc810d0175080684982010a79250666f828b25192276a4e889c922b214c50148fd83ca07cc00f4853922a214c4a0489d8c524414abc4853868e240a416c82d11fa03240638a6a905b227441680d110a552de1a18341141542dea5b8a389ecb2d042b48b3c9eab3db47aa85271ec924561a0833d122937066e090b702a5565e54288f503462912a6bd4d7199156560d2819f1241564e5ea832516d92bc6114830892d70cd449648b3853e2bc2414c829179225ac0cf88b2916b22d444281a3105556460fa93e6a9770d043bb4b01a976)) (q (ReplayFast.packedGroup 6 0x13c0098017061a0dec08e84611f523c2447b8f97004e1d0c02b83df0d0643e41d58fa702064512230c04f09f23c7c0b4818b1f190dee027804b1d1a13e474f430d8326002a00bc04f1f4a13e40c98ffc801703ec0cd808501f60c3430686330eda1a8c027804d0096005c740835902ba0c3c03f800b1e92048c0da911f09f200942758f5d1ebe015c34287431b8e0f7c19780671db2063c9338f3e861b013c026804b002e3a047ad82e5061e01fc1bd830d1e921d943b681b509f2032c351848f092e3d7c09187f70fde11cc01280c31c1a46141b1846086f7066c07d430d85ca0214187807f009a004c005907b20f21fdc3df848b091e1e6c3f781b501ee1ebc0678efa802f005c17280fb064a1f3200bc0fb0336021407d860d0c661db4351835902ba0c3c03f804d0016048c0938025002e3d340da911f09f213ac7bd8f7d00ae1d0c34283df1b8e0cbc0338edd031e499c7a240178182021407d860d0c661db43518123024e00941ac815d061e32f403f804d0096005c0058549061a0dec0da911f24b213ac7c383bf00ae1d0c34283df1b8e0ea4a8a832f00ce3b7a1d5c087002e0f5a1bdc04d1ea50c36187807f009a125c0da8f52810b0b9418780c101f601fc027804d0d4a0c343c88085092e122c3f680c5036a1fec18581a50f8204141d54085861e030417286a5061a1e4407d808500fe013c02586210fe2033c3d8830b0f82066c1bd81b50a2a047474682e3069a3a4228ac04f009a0eae7a48f4d0a923d4a1bdc0c105ca1a94186830f0f2218843f880cd0186033c3d8830b0f82186c027804d0096123c3fd843d020a0dec7ad8e810756461428a82b70da50dee06082e50d4a0c3418787910fe2188406787b106161f0424787fb020a10f427580fb019a030c0cd861b009a082436f8f4d0e3611fc88f87151ef6032c3a1918506f6304a36fc0c105ca1a94186830f0f221fc431080cf0f620c2c3e08209020a10f407d80cd0186066c30d83ab0a9a19ac342805706161f04093869f23661f3a186c30d01811a96186880e8c4303041868621061e030407d804f0096004c0058791034a031424787fb0d4a047c08287c1061603dc7398e790a9239fa352c7f101f618841878791034a031424787fb087a1864027804d0d4a1064219881522d21c34383867b0e2611fc36f854f0a8a3d8236fc35d0b691a963f880fb0c420c3c3c881a5018a123c3fd843d0c320d6426281970d4a1c1c83e871308fa133496e8815102e51e43e746a5891e45a43fd4621861e1884062848f093a1e443f887fb0d4a1f04082879e8d4b188406280c1093a1b7c07d462181f613ac352830f0c420302388c32f236118863f6831709450d6607d8359064a1e52173c5fd08dd0b9606082e705ca0c3440942e581820c3417380c105ca013c2ae928f061e32f40438085101a18848bf831b2ad21682172c7110e521e0c173849d009e15742c582e50ef603ec3e587c12616205a3c1c711009e0b9c947830f00961cd40658783018a127424b87910ff61fc421e933f0fd210ac1df8379233e11940ea80bd019e0b743d847838e2213ac394c04f05ce4a3c07d8331065e0c3c3f680c1062e128c3d1879d0e4f07c47a1471185ce03ec352c49310110b9e17380fb061e013c2ae858b0d4a494492384cd24c61e4c245848f0fe603140d284f12746429430880bd0f6655ac3e146a5809e15742c587fd21020ceca75880285cf013c2ae858b01f60b9c19d94eb0d4a46d41a087b48d4b1a9407d42e7809e15742c5907b0ec61b4429f830f010a013402590810f261c441a987c3020a3a141738d091ee11c46060830b0fd91b7e18588068db318342c6919c8c4317e42f7804f0abd14b62ec852c8c1301dc6aa430f861e03020d9c70d0aca06ca280c50106bd11ee23d846886b30cc407d40c181820d642ddc62101f5030606080fb09360c943e3448188f21c7a0d9c50b2375030607d80c110120d6407d86210366127c06241b381f61fd41ac804d009606cc30481970346120424a814b0b7602f486f4481809a013c17f833b09024a3465e878326d61e3434087928c1306cc240804d009e4a3427587f508ba0d640608cbd0c121e0c9b584a28c1306cc27584950fda47e49138609274642747dc804d1e9611e492f41b381f606cc36c84950f4d1b6636c84eb06b201fc02681b50f0a3d2c308819327451b660d980fb0fea0d640cb81a30b761254310c3250f0d16ee026804b0f1a1eac3cc80e3029506ce275845d01820134025847120f610f43b280cb08c602f40d981970296128a0d9c43d20f61d940658463182600c405e876d0e5e11c427587f508ba0d64060807f009a012c31084f30b7642ac34284a30d2e052c0d9815d1ace034c05180a51db605ac7a04621ab3e4e8a2ddc04d00963a0c23c8ea686b30d643f64485865a1ea21acc0fb010a013c026804b0dbe1b64945922906b212143f986210f720d4c2dd4621809e013417f94e9067618843f744858db2012c02684850ffe0d64914804f251603ec0428711270e1ddc1a994e91022153c8548eae8e23013c026833b05fe1a94a5d83430f69121607d86d9009a012c91a9243270e1214352c7c3067a1f42242c359009a012c36c84851ef248d4acf86330eca032c05e9243270e45a440144858db203ec026848f018a06940c98f4a86b3) (ReplayFast.packedGroup 6 0x292a401c32d14ed1fb602383be8fc351a45f542db8fc2123c16d40e181c2007a3f0c7ed17aa1f8419889748fdb15a440187e112e20cd45478d5f0fd9200e3f082db093e200c40288078fd224da402c7e105b6127c401832d256d200e10d8627057a0c2c18281110152435a3fbc2c5299d1f863fb87e118b641ec3b280cb284e2a44ab5830b229202f48b48c2e8fc315a43f047fda626298a3fbc2db0fee1ff424b8b9a8ffb0b6c3fb84970ff70c9459d47f78ff611843fb8a4525322eaa3fbc4610fed1fee16d87fb093e21fa3fdc4610ff60cb442547fb893e0b6e16d959288c3189c8fc82bd2ad65674185923b04361184182945102211e46302863f089a4ea4a82839d072a0e34614801e85b70b6c3fc85692ad6357c91d846128a627cc194927e8a43086ca28862726aa4dd475c85f30bf614842eb950929fe103c97190a700ba08e43c883be8ff31f8c3fbc32d064a28ba3fac0df00051fce3f88b1c8fc71f8c58e47f1865227223f7c58b21011fb619b89f28fd30cc419a8a448fbf2f4c8a88bd885b71f7c4ba892312ce25cc2b4897128a6189c10d89370fd20af41858d5f060a237471682db048206c441281a51f5d1fa619388f48fc70c9c52242db80c60b6c3f147e78436189c15e830106a20a3c75c47e38fc6042400f47e5a94e52c23f1c21303ce08e216dc1f705b51f865e8832524fd1f7e195958e8fbb563c19392b68fb302bc9ce47d7834255b23ead30922691f4e3d795048fa30b0426281a91bfa4904763950f299636e496e47cf84821dfa33cc1050cf107f60ea81fc8f9b163c172473784821cda227c1051ed907f61bc91a683d711bc0268451089e07f40f5801e8f973b5413947c99ec63a8c8118f25203a0094a0b47c7810606b23e2c7c50f8e0f8c1f08eea8f8f40a41f38eec8f8b3bbc81a83e520551f0e0ad817e8f83556480247bfa9da4f2a3ddcc4d27951ee6076956a8f6f0a0c65a47b59fa20b72001c0032af11ece001948488b7000c22d47b1800643223d7c00326611eb600188fc8f57000c4594201800608023d4c00311391e9e00192bc8747000c1d1469b80061a6a3d2c0031d951e8e00190848f3f000c760479d80063b923cdc00319d502be00180ae8f33000c9064797800649ca3cac00328b51e4e0018f048273000c09c47918006460a2bac0030ae91e3600194948f13000c84947878006428a3c2c00320b91e0e00190688e5b000c8cd47298006471a38dc0031d851c46001947e8e0b000ca5146df800652ca36cc00324011b4e0018e8e8d77000ca4f46a58006525a322c00326a11886001949c8847000c21145bb800651522a6c00324e9152e00191e68a87000c8c3451580064502270c003254112160018f748903000c71b447b80063d1a239c0031c0111860018d3c886b000c6a8408b8006022a212c0030869007e001801e87fb000c83943ed878a50c21e7c1d523890eae17a8114870f08fc14991e886b315ac150430f8bb23af2186c379261a13ca173c58700ee09e2172c67b10fa16ca15dc58111a90a869c692ec841f0244156420b8006519a0f1c1690359070623c8d9a81f7000c07494a0818b000c03b860905420aa4265817f0116109433b83cf1dfe00640ad40c18cc64d82043c0a9022102161b1838680ff0ff4935404f887a46ca026c2e705b9012e0768f430bfa541200bc101032a19fa009c4bb225d002e2c693f48007000c18785ba8007030407d8003092e002c0098105002e1ee41858484802f0304172800b0006123c043807f01f6021400b804f0ec61d94009810521be033c08e843d01fe183c026804b064a070410586b305761d6c2a585430a9a3adc3824087810a004c86f80cf0f49004e001848f002501fe3fb830b2455013e319907b0c1a1fda001c017001603ec04282e5061e01fc06281b5034a000c20c804f0916021c05e84f30e5a429435d95630fdd021e10784f30e5a1aec31a90cb0a922042027c00301f603140d2830f00fe06d400580850c5a0d6404384a3061a1b6c009820f089a013a001c0fb018a0694187807f036a002c042862d06b2000c18681e3041f012c8368e9283c7021406280fb034a000c00984810015004e3d380fa8007078c07d80c5034a0c3c03f81b5002e002c172804b0916000c7498e990a921fbc81880cf0f5e1e6c08087be800703ec06281a5061e01fc0da800b023a1fd410786a70d5243e4342848b08e20c3c060801300ae000c01383ad1e1e23dc7ce420f80160474245847101f603140d2830f00fe06d400b83ab041e001c0008644841f005c062830f00fe06d407d81a503c6122c005811d0756030400983ed08c223dc10785491e29118610785491f3d083e2458471010a0b94107847b0fdd0fb600b871101f50eae18780c101f6004c78788f70e223e720f1c04b2529013e270847907d9005e00580850c5a0d6418780fb00fe013c0258017018a06d40d28fa51d1a047478481e31f4600a41b1864508e20c3625180ed0fd9078e187807f036a013c0258e8d1f4a021431680c1002611b462b8fad094623dc16384711f2e009c5e182ef0c8a1a142b380070d52078a00bc00b010a0b94187804f091e005c88f84f508660eac08f830d1f550eae027804b1d3a3a8474f84790fee15a43fc401781f6066c00b437b8ad21b6200bc00b06b2125c275830f0182))) (q (q (ReplayFast.packedGroup 6 0xe41cd83fd1156036606f950480730b6c2be93a100724afc15381f504ea03641dc91250b9503664a882368177018c188823c807318b405d84a30c5a0b6c01c857d0e3622ac06c80bb0616006c0068c2902a20edc97184a7017a139467c80832902546c03e829c894f400cabb916f132a45544c84151a7ce08bc1df842909ca4b8a06cc7a30afa1c6c086911b003600343d440bb91560b6c2be871b0f46018c188872d0212036445c849510260d4466f94c50176172c0a8858b094d22ae1ee862d05b600e42be88ab07474afc15381f504f654d41d148ab85b6233c204c1f924751006516834114850f769bb82da874b3e0c319876320fa28cc53792630eee4e3c524834114610e8e72f809129790e5e3198765019611a495a4079a196498c3b29131115500e61cb857d085a4c0446983a5257e4c5428d83dd00f20e8c45887a3094600e4962822f19690f762be840107ba1024209864b2a3522c603192c480f301e453394bc8073128c98a851b0bda17cc2fc8603021a00e496241a3a9e2067c0d188b08e5b0af43964ceba6b209da65ec53d0a6e0e9c3c44cb58c5253443d4c7a906a131b62678c928a47148ca4144058f2215fc636840490fb237443e44318cc61e442bf8431267610125dbccb5176e291a65ac32d2725272e4e58329163d31b62c5920898a7357c18f4c038662253a5dbc327163d2376198832f11b92de6198882496c30cac49b4b57978a0cc44b34b55864a2d2a5a4c32916391fc6198895a8e2f0c945b8424989aa10f4124915f22c602f407e923e8a8347e418f43cb8eb61c5c2a083ca85b70b6c3f84b4796e20c945ec47f18fe20cb41928a2f1abe0cbc4da47f1963a0c9c5228d5f0fe12ce65b08325178d27868a4831e85b727842b382db151b0cb49938d5f15070c9419789b693c3159c16d8b1f064e291c6af8329139526f61968a74932f0cc44ae4973866e272a4accbe1064a2de247eced504f520e643583291071228e8a98c6c90570cc448e481789b62eda409c429086e022a408d1330ef503be07785ca8fef0de460944a7933e400c4cb84a724c50c7e18f8331066e0cac4d5465b978a196c5dc47ed865e26ca077cb572a8a5302070c0ef01c11f9e7b4811f1d511e46331857f21c11dc6328864b0b9111863d8846e808f011c9f142db85b6118475c858b0f221dc4266926322dd1dc675c859904361484971878501161a6c02e84370fda08da230c2db08c235dc3c888cf05b611843c88d77086653344cf83510436148424f8433299a198c3cc847b099a498c2c591050182510ca9394ed1d9914862cb855c88c32d1c16d84610a421e443b88a428f23086c31382bd0616205c1804771843626f451f452188c22d1c527830b105511865a38627043614843b8879114e2228c62982bd08c20c2c6af81b112b20c0487389e11692067c1208fae8f232d1c3c887710fee1f9c96f47f7902211845428a611d72162c4b9477190222d1c3c885210fee1dc43f3833111e11dc675c88fd0b161dc23fbcb390f21148629082da8f232d1c3fb87910fce29ea3fbc7e715191e465a387f7102241ec3b6872f0f2247b43f3c30b0fcd1e46a29862708c229b442a860510260694a0f8a830c7e11343c887a70bfd1fdea2982db0c4e086c18887f700c655bc11c82a70b76267a5a3c32d1022298c5a38bab17522ebc5cb90cb066a1d9449887471d72162c9319431099a44849e14b4794c60cb44088b39178a2f245cc90cb0eca1d8c3a392c128a6086c3138eb91026162c803926328622edc26691209673086c4de4a63858e45ba4ded0cb0ec641f4a26937e92e7432c3b1907d0eca1d1c840926327820d042668b6316aa50c41e08f9491fb086c865876320fa514c44e8eb91026162ca93908124c6196ca768341099a39f45a3489d864a2ce243ec937066e2722415c7e7149d205e1a885991d712046316845d05b6128c290c31100c622e41a88520901f0c9c58b45218622555a16dc52105b615ac2b38bdd0ad6159c196946d1abe0cbc4fd4767871a007a290c80f0ece0b6c29088038ad6200c958452186161482401c56b25e11d9e16d85670ad6200c40b946d1abe27ec3b3833712f11d9e316880305b6205ca36830b057a15ac2b38c6120f61d940658811242255ac8a482d72b3a082c05e80e9186a079c3b3843d267e31e42328c0308b60f441bc842b239238ca40bc2db0ad6200c404c5671139200e16d856b1006202440b887d14ed205e408849711fa202440182db0ad621f440b4809866a200e16d856b101225845d8856b08c2200a404c81105b615ac47e8809105623ec6af873e905715ac4159299092e254a404c2db0ad611844b98809149525ce408897305b525d6196888492e7125c2b5832d110a4a645d048fd893e204616d856b0ace20444b9833511f925ce16d85670ad62044630897917ba0b6c2b5856720f61d94065832d28da55ac05e80ed22d230d247ed46d1abe0cdc4fd48d5866a25e2459c4150506022a44ec32d17b9204640882db0ad60cd4965887d9abe41d240bca691976214240ac4d52951204e26485fd0c420e7484b481190220b6c2b590cb0ec641f475c858b10262f2c9bf8bb090274204931834116ca13545a7481185b615ac4c3880f85b615ac2308804901b4c845344805900a202e1968809864a28d2402cb23064e) (ReplayFast.packedGroup 6 0xa4c865876f0dc21ddc29085671672093c0cb835f1395093e1278a8909da27c2544c24f05263ec41af951693e340447e281a52a2d20e601c89a0906f20e42b38869065220da2e2c31f0072263461381f70a42243c03183150d0226cc03e81c712e60d3c0ae81191d4640342e28ee893a70c5403180e3092a531a4d9c42d13e125ce01c8b010ace522a487d21d2885237e48788df065e24e2487c33112e516ee5638331121d14862908497136600e4290831f131a03b42458aed0c661d8c83e89d30f5e1b6ca82839d071a19149b285bb0b1630a48409263155a26a49e18a6786522c6a516c0ed0b7e0b644ffc39d071a1aea4e9c31f0a420e544c687d381da1f4a3ccd4ab13a511ee2cb847a8d032a040fb81e713fd114e22984032769148618f8681098a198c21985210c0615f49b393e9227603046ee8799043e450c329452180720c7c340898d1512123c5768433299a198c4d086330eca1d8c39a80cb0e8e41f44d98a67145a162c26685cb0f3214841128ae4945b43646648a2c95cb165cab0936505ad2a2621994cd0cc615fc3c887730ac2165c1a787992a1a450c11383be8d031a049f481f913191a064d9862d063e00e434089a10c2218cc3b186d10eca1d1c0658735131a299c2c589b5151245642514a898c220abc8828207215e0ba4516c7f313d628b44d44a8185ae0b7c07486ba936b18949f789b50aba08845184a67934242048da89a916020d1ca4689e516424e44a144a319c0a558407d82dc945b0d1c4f2933f162d27fe07d86bb05b126d6702956101f60b624d9cb27296a274a40ac55d0b9608644094681863e00e4980898d1342184431987650e6a1d1c40a832f064a26a44d989b9136a26fc34089ff1361205618f80391342184431987650e8e1cd498088151352271c4e489cd13a61a044ff89c4902b0c7c01c89a10c2218cc3b287470e6a4c0459383290fe627ac58d8b2113fe205458b49ff8c4a4fbc4ff837907160e648cf86bb01f650ca4ffc42d0afe4a0c1df83c1274e50c24d0c9ff065e0c944d049ff954a0ca44d149f187160efa4c6d577200626344c749eb93860ca458a49e586522c4a3dac2bf0f69273e1c08b949377268c0ec8ac4936f18949124737856a1cda4cdc57d132b07e438294bf0bf64ffa1d0c60f0c222b920a8c3a102a126465c78325165d0e8e2c083a2924f33ac13a48b98b2e022a0f7c1ef07f90fa603283c507d122ae0fc8c268cb74204804865b0686311c57947d1869e2c0431681b106363ed495795968f5331d42678c5e8f472b141928ab08e9b1d34192832f13751d364e7832916451cb65e5832516c91b1e1968a208ab710f4363451d862a181c8ac80e3184e17dc3e844a78c0e07c418a957f039e0b5a22bd0cf065e2d221eed44915890f6e1928a4486771e5c2ad42f38b0a09d216dc08305590a969a4823680bf0a9402f823c807f00fc0218180849308f4179823680730b6c124833b07360d0407093770a3a0b6c124839b01c200e419d8341133503860fc80e08677092416d833b0ad20e6c1a09377094d0546264858324aa541c06f8150867700e412482db07360d04a12424984920b6c19d856907b610249bb8a6487b70b6c204833b0ad209241ed82db07ba115a19dc24900720b6c19d840914d10cee16d840905b600e41ed8249154229dc19d899a88af29d454e939306771d341a04249867609242b483db00720b6c39684571eca15a41928b9c88af3e0c319876501960ccc832921f06f227941a0c585257d0cee12483db065a15a416d93771f0622041888e470efa129c2c281f50e3602ec08494c517b60cec8a88be0849300e416d82490e5a0d041998327065a115c5ee434180721cb46218c3b25d642045d0834116811cb616d85952aed092601c832d0e5a09245d0472d8072127c4424249865a00e41ed920b05b62faca1285852a420cb438d88850622018c08494c317962ec419d82488db3142497f43db891e0f6a22bc60d0c661d9406580cf20ca0b3c1bc81d50a7a16144dd43db85b600e49bb83db03f207d422b899b0a3b15a49c9445785b60f6c0fa803926ee50942b484a687b700e416d849526ee166c1ed84570ad2147491d88d30a3628cc5438a59153a163c20d93c514fe4e4c2c2853d0e3630a41db80f5097a3cf228ec2db26ee115c2b48495065a129c2c2853d06f222045ce90650e1e1db48658be0894f0ccc19389b688af48ec01c82db11a60f6c28d84570b0a14f438d8379094e29a45448aa10db22a0428e90ba8db330a497c44a785b6115c2c2871b0a7a0de401c88d307b6146c24a9377064e0cb419a86d9094e1834319876501962e849328bbe8db330a449344578072508a1edc2db11a64ddc30195210a720e7c1c7923b0db20f6c2b4845706662a1c5198a5914fe4f1454e4457a21227c44ff89eb278a27e21edc2db0c0614dc3218539073e0e3c22b854b0426234c36c83db247600e4a90849526ee166c2538ffb284a147652d8a33078a2a02253ca99186a32dc63c9317118d0b3e319876501961b3c97d82ce81c314e475f851b0a3a0382230c081011210e201cc0391aee0b6c20482db0afa00e43bc84330182198c6ee84610c06198c72884132932444c467446185564d9c04543b9801a0e9c65e8151a992180c29a85f90be617b4230403985b615f49d0871b001a)) (q (ReplayFast.packedGroup 6 0xfa60f882e717a62e3420d929b0b6a1334149845323c20fa45dc47678ad621ca393c727009647bc15f839d0ecd131e00184c720ee18442b5866b16ae18cc3b2876d01961a8c39789230ad60cc45cd887f257603242798129252e11a2263c00309162054263839520ee18442b58b570c661db43518851104a24dc4ad8105034a20e446e48518c2215ac319876d0d460cc419b887f17564aec4e481051073048c05e81ea902b000c30886330eda1cbc83b856b102a25141988b8c902b15ac5ab956d265e4aea335c32516c1145e4578bc5266a2d7a106c6d1020a0bb40dc820d0d6619ac28b84470ce91c4638889d29007163c8da47d98f9207e48ee82dd0c8607ec28c8603136e08543ec47ef83da2b042a5879c8e531ca400c820a8fd307e43e4831505ad080e6558567196d07be076804b2a0a080c0f747d18b2646d23e4c5fb057e0b042a594028ee30e6c07046db97aa159c5ee459798b6159c63041fb83f63aea127c5970ad20e6412785c58b2a233a2cbc0032562000c9784557817a004a2aac03915fe159c582442986622432200c58f1941093e001824e87334c1419a9344872f265c5d642a592ea2142127c8030fb9011e539832d1755007e20785a08007093c023801f0006036626480ed03d60e741c681f10c89000e01c824f008e000c00f82a72afe0a94216839706ad007e127801f054e18b401c80030b960f6c2c58400803f093c1538003008e160412a85a7007218b400f80d900f20e940f283fd0db6126c06f831b0f5a0e341de823b2462205480a901b122a3a8a00fc24f0072160400182a7085a10dc4938ccb003e0ef411d401f808e00e431685c48007011c127858129c600e41538d77000610b424584c7072a0d5c2e5849b15da40141e0858b0362007c0f8804d017a0d3c41b80510c661d943b687470d460e64840896f02523f0c7cd852711850e665808853076a50c40928129033e51ba00fc003085a093c153804706ae16041ca85cb0b160f04802803909162bb424d8d7729c618cc3b287470fa250c447c4003849e0a9c02386050b020e642e587ef000607c4abf8837039e1c9c6f14003849e0e6415385cb0fde165c2c085d10c961904a668d77008e00e431687e903e6079424d831b000601b404540038936122c1a7853f0c0a4d646f180030362505411d81150aaa155ca418e75076a1f22001c49b01e2007c1c680028733093c2148437054e0e622e2c49b06350e5e2e5939b1a01011e12788390ee20e5c023858100720a9c03c957f0b96171411f858b27b618cc3b2874712e62d1c2b39429196520e63b88397049e00e415381f12afe332c1de8236902b2c042b387a08ee3093c3b88397008e35dc6b780792afe53344a8825300321e143de4771872e093c1fcc581054e07c413d957f0c0e25440e7855d05ba44ac2de83f8872f093c0238581007218b415383db072e0204036827b04ee079412943db854e16042ca81f507490e5e12782a7072e172c2c583db080325cc2008a9d0ace2a521edc24f054e0e5c2e594cd11710e5e1cb840107b6159c32dd327148d0f6e1ed8a2e880310042b38599864e455a200c327065a2c721d2d519199609d21ccc08b0b3220521cbc4290116166410c855c86bf17842f2855e80f301c47624047808e093c154858100c24aa40f88836808f011c01c83a50112093c2c08429054e54e49cd85cb0c960ffc2cb838b073201e4153957f03e21e7c6658235062a3f4412940798852093c15385cb0b2e162c1d18990808f093c1d284290b02022401c862d054e35dc1d187710ba2172c1af80630c96162c2cb84150826087455793db077e546424a8379008e0ea41b781d50c6612cc1cb91ed0eca1d8c03c873520fa4ad48fa865a874b093c1d183a4854b0a9c2c082a52afd0e8e2ca93f107450e9612782a7074a1dc421685cb080255fc0f887b5224910061d28771085a093c15385cb0b1635dc8f680f5007218b418d81b12102498c42983b5099a0cd4200833125720324a4647e994fa54623b8c24f0fd20a9c2c08039124e1dc4152cccb03e20a923f4c24f054e16043b886072afe07c40e788fd05b91dc6127862d054e160401c831b269607548f6860b21961d9439a92b511da23e493e894d0fd20b3c47a43a5849e018c5578d770c5a0a9c2c08039092a20e44e5862b106e0d7c49381f31a0217243b886410c8e139c4ac91ed255e0e924e5c24f10720a9c2c0835f124e52b44a8855c9073093c0318aaf054e10b42e5858b107226468f6897392e642024acc45b1b8212d241cc42d299a022a41bca7d046d1fbe153858104f609dc0f294ac86bf003c0f294f281b708040ff835f01b60b723d0d48b16111dde51f876f864a28a2370ca8313950ee61928b9a874318341d040d98afa13243d0839b077217e406c8788849f093c18f857d132a26322e2c1f90e09148662484d118a10d7e2fd82bf0582152c91e424f8a4217141af8497049d0d7e290835f0b8b2d1c2b3895886bf0c7c12784330cc614844b985c5219642043bb87650ede162c26680cb0dc2172c8fd8293032e123c1af89eb0fe6159c4c8933f175917164b987ef0f21093e2e280390a424f6c1a78973107220dc86590810ec61db4368872f049e10644f887f32356151c2c994f916d527c62908567167213cc0d289ca849f115c840858b0b96) (q (ReplayFast.packedGroup 6 0xcc4192881c80eb246c38b85950a2e000c1ac87290b0e01d447e86350ed65134172424b891e0446001824b0221248619b88328fdf240c19b89a28aaf271419b89308497357c0f88595049614fc316855709451fae2868996861b0c940018b630ee221b41509135034a0c3459845578e4e000c576862f0ec61c4c3b287350a2e1c5c8fe91c50a1a0de401986270f4a24844318917216a1fac2ab87ee922f2a94195890290c7207c19588628fd718bc3b187652a7e06843f58916924324d41958b1a8f4b4a0458b462786620c944908901123a207485a9595123e155ca9f424b8006092c088c31f13221e9431382bd04360c2c86b830501ba04423d2c31f13422bb431787650ec6032c368804b08ae14640fc940306f21a9402787a506522c546098b168f4b1e9460989c4809f0cbc19287a5182626c2025caed0c5e1d8c368876513420c7c8d290870a1a0de40ea804b135e013c1948b15132e2c5a027c7a5138a013c4d549af863e2bb48d28379210e0754025850d0c5e1d8c368876513420cbc19287a51362265e21e9501286926464ba89cd06522c824bac32f064a26e24b9c32f0662236c46888d920f210f4a20496393860cdc49748d78a4a0cbc19888db11ae4e5c46c48e191c2273419b893a91c30cbc19888e0849735dc125492d864a2aaa448c72921b6246a40acb91064a2cc23b8cb3f064a2e7a394c97316260cac4964717924a0bae590832b1275092e4b18d5f03e2165424b82eb00ea0b9c49188fd001e00743cf842b04950bae57680030c5e1d8c83e82eb0e2e1ca43b890db16660c945c9477196820c945d047298e52436c4ba8325154e200c59b47298e522e943728abc8e530c945a2880315510bae0018aed0c5e1d8c36882eb0e52436c5b5881515f91c5e38b95928e5330fc3b88ada8e2f2c0439491510e2d0bae608889117ea2cc41758ad292c7357c57685950006145c4cb8497123635dc83b862f13221d943b5858700ea1f3447e8963251e548a4c8d0db1321265e492888317ce2c845d782eb159124961988325124926464b98975972a1b9455d497386620c9448c495984320a7c119432385260c8a4a9c3770bde157a4a7c21503a525163128a6a80eb161c0f891df22b60afc4918d5b00ea375a491c2e70c120a7c129424b928a092c491494584a63f4433b92f70ab90fe6abf83f9299a094a493c0450751248e892855c91fb07c44a882250d6d23d64b78fc6898f1464a01838f03f21f2416e84c701f523764f289c090f72b84439d48d06860c945544851806608321e7c3cf184d1dc63b88898907307dc02282de8fdf18445d38b1910f61fae15a91b30fbf112410647d786de0efa3d2c9c3135e275c99a88348dcb184431787650e8e421c28692cf277e542c1a386e48ee32cfc610834729111cfeaad83be8e532c043ef4441862a1aec39443cd879a4f4a127c6650fd50336230801e8007000c22088050882093c06680390ad21cfc24d8767176e07b4a9093f10682142428d83790a9630a43b8832d158e2e745dd8611056210fc8ea477194ca286c86e8a7e8ecf16544c6473f80721104316831b019a263436dc1f503da16541a08585074a0a7c10e93fc8883033400187c908821b6c9ff87ef0e991b6e22080cd03f21f2416e80bd0ee2000c3b3873f0c220d041bc92db12a60cc45d04441819a1f242b4844127fe1fbc37080cd0f9207e416e844101ba4ffc3d2854b0f121fbc263c21503a6422c2ae44418ad203340fc87c905ba02f446987e90ee200e422088df06820de42dd8611098e123c1cb907b0eca032c6098c03173919ae1988826898f15a431987650eda032c39784691856225c5f887d7129d11062ca831e819b000c2638805019a125c24780390006131cac980cd24221d340f8866b08822b2a335c003098e00e40669211064a2adc5bd8b41169e41e4286843d0eca1d6c06582af285d131e263866b019a1b6c6b7848f0ad600e43d1856b0072184431987630da220545b58b1d10062dc236dc56b08ad0336066803900061b6c5658325156d1d9e001803924251b6e01c856b0f46033606686db0ece000c3a68d6f10091d9e00190768db7131c066856b0cd635bc22b466b8ad6145e335958e819b033428b86db0ace000c5ba85670e5b0c945ee46db8006145c0668b6d064a1b6a28bc0cd24fe15a42b59580819b000c0668805019a131e2b587f88887014411c438d8432090e9f993b4819b000c26385170e9a0e3430895930e5a0334121844196462f8c5d88ba120f2143421e91b30ec9090e3169079064a1d943b68b4110de2d3c065872f034a304c99f84f306f24c3485640cd83e214fc3088003007218944da93ef0b1644941738767164622145f18b9317420ad483c850d07021d943b191b301961d1c3688443088211a4a1480cd04860c7493082e88ecf41e419287650eda2d044378b3301961cbc8638381099a49942298b5a871b03b43d79505073a0e3432281f10e99145e2638611007215ac22b81f10e4e18cc3b186d10ece145c30886330eda1cbc3b186d10eca032c40a8b1d167621a45a581a5182613ccab68379083240145964815864a0ad443f8bab160242f228bc517189d1d9e2b586110c5a00e426384570c661db4397876b0cf61d9437e80030c4a26d49f787670b1607c489282e707d20c9443494112159) (ReplayFast.packedGroup 6 0x210a1d8ca47076222023d2cbad175628fc19388e30b6e2ec2106c0e1092e004c4c8946f0992000c31680d90ba60c6c7b640e180260384106898d00060d3239dc3790fa5083624b8013099218b42e980d906360664001844f21990666196876e81c325d400980d91bd1004e009804d87360d04070898c8027029c1d08003009a066410687af0aae21f431787630e261d9439a91c523fa07541bc84970e76248431787630e261e94009473b8e76207a3d7c20d0332029c001862710f911fe198832f11b508364708199809a029c1d080030c5e1d8c38987650e6a083423f87cd23fa1ebc1bc87df092e2184009c73b066a066452180bd216a004c52047df947e1f7619a89308f9b000c053804d041a11fc3ee47af8c5a000c053804d041a11fc18d832d092e06c41b28fbe88ff11fc07287af126e21fc24b8bc509ae42c23d7c1f1074218bc3b2873523fa0de424b881d0f4b18bc3b187130e76066405e82dd00260abc917832b088a2c620ccc1992a7d1cee49a90b51266004c05e819d2a7d19ae8d988e288ff07c423f862716f247bc0898105092e06c41f48f528c4f0e8431787630e261d9439a91fd06f2125c31344c1833654fa23fc331064a2472106c8f9000607c48f78113124a51bc24b81b110523d4a026c0a70732013446f40bf8c5e1db435187630e26041423f812506c64612026c0a70742000c31787650e6a1d8c3d281f1072e013449c888117a247148fe8033098202f405f82dd055e0832260d53f0342125c5e3404d8006029c1d0862f0eca1d8c36887a5072e1c4c3b8804d09761304198873a809b07c439a91fd06f2013405e8497034654fc33547a592ee0cc45ed479d938a0ccc51f478793c6002c62d41ef83f207ba1c3ccc1070e0dea3b8c8bb18b24cd45b44753971e14cca8b94388e7725a44ae8827216a259237ec93d034a25b2361d1ef0f3a14ec2fd86c287d30fa499b92bb178914768fc851c8d4b183c64241cf8bd2073a0f7c6a503dd1b4e14090988d5b020c3c346ab813a35a2353c01b185119be01186aa8b8b00a477344758da62a02228c32d173e220c9488bae814f01d43b3807503b6029c081800308a22634316831b092e13242e98f6d07ba125c31a876d0e5e1d943a387350ec61dac28691fd238a16dc1bc81d507f20cb416493cf15862b2c55f8abb0cea11d494d445180ea076c05391970207000c24b86350eda1cbc51993d7141a284c41f8a17034a507c50a844d020654141bc839b234a2862081c0bd020639c2053c0750ece01d44c68451000601d4316831b0c6a1dac3b28735014e16dc3fc4451800601d4316831b03b6125c264845128de174c7b64451800601d4316831b03b618d43b28735065a28cc3bb834f204a0ed4580810523fa3db41bc937102261144a8245b7854e16048e28f5103aa162c11e8367877a172a053c0750c5a0c6c00184970c6a1d9439a81db099205742db832d0666174c3fc8f6d28de14348fe91c521ea00cc16681d706ce029c795866f0d22062c7c8816d00ce3bc22dbc0750c5a0c6c00184970c6a1db4397876b0cf61d943a3873503b61324519898d0ff214348fe91c506f207541fc85d31eda16dc51f8105108516de2e282a5108a16dc42445c5820a171453b45d3a6e21eea2e2ca53282229c2263c3251081129e19989a287f30b9ca358dce86b320ec4d389e7266a26e20edc0750c5a076c25183591aee233a1acc07503b618b418d80f500063cac42785c50c6a1d9439a862d063603d4795894d238a0b3431a876b0c5a0c6c07a8f2b119e4ac495a835911da161c3e690c487d324dc41281a512cd076e03a80030c5a0c6c24b81b11f7e14fc2e2882900060d9431a8763065a0cd49e78931126e240c40f955d0a1a076c1d8c2b10fbe43d21b2c36511d6210c0d08a4286cb0cc495988f2867323ac47d880311fd0c7654a8a191522200c522430d94b628ec507880314bd01160228d5a84bb4dc4a6e811281cb4a0441587a480eb01d400180e5063e264445591f9184e115c4d081d50ea5039603a83150c0e16540f88d6f094e477c8ad92771236145c83b80e50bfa17ec1ac87290b0e1104031849f0716073c1df83771e0e09e203ac07500060ce44c8834d0496097418584092476435c22b81d5017a4714843873b0baa174a12ec075067226440888003061a18949f789a10c2218bc3b2874702ba11c41639087234a07541d883650e8e097418e43b183aa18949f782c7065e0c9447e83658b1628c21a6c7b901da1ebc4d095050c220de48d2845703f21a9219cc075063d0c362638456849727ac197957a80eb01d41258d5f0b2a0444312830d06722f1456290790eca1dac3b686fd0cf61cbc4cb93ef0b1644941fc83e917a90ce6186886300ea05746af81f104aa04443128471058e000c4cb93ef0b16248c3b892ed063b14fc39a874723fa4714a18942900660d940dd81dd0d4e1ab487c910106720ec4891831d1ffe413c10c834c8ee3000c3b882a110290c3603a824b03e21654088862500060c9431a876d0e5e0c345af8869034a4fbc49183f9165a55b45b6430d80060c9431a876d0e5e1d943a3873510c601d4125825502220b1c18691fd238a265c2c588fc932f18949f781f1146123f60199429037607743538687048901d60f888630f6a01d41fc907690c7122c088481d90c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e341928b2a802f00240cc80d88013036483c876b0cf61d943a387350026000c0e18111002e02fc093843d20f21d940658009029f07e41a24009a0f21d943088009117614348d9886a80130b1c83c87650c22000c289922f23660ae415b886920f21dac33d86110006421c8d2837f070a0024437800b1061002612a800903b9049e44b889b0a26002c660837b106a08fc14981f10d6e553444585850b6247f444a40bfa0f21d940658003017e049c0a790790eca1d8c30887eb16f1049e83c87630eca184400181270fd6266c45d4127887a000c91782af0746000c21e861120f21d9428991b30ec61fac43440d78f92083205fc32510c9005e06b843d0386000c093815903f2005c15782b9056e0b7405e80be82b3000c06c811102b241e43b186d10ee1049e09380d7087a070c83c87650196000c917819b055e07e4a1740bf887a041483c876d0d461d94065861108ca049401480be802f184408290790ec61c4c00b847c83370364001819b2b26056630881db20f1049e83c80d703861d940658127029f1fdc09741278006004c83c876d0d46070c30881050ec61c4c06b843d08fa13340938cbb02221d940a787eb12e1053e308810501b241e43b1871301ae10f423e84cd0eda1a8c00980030c5a144c09384a320f21d943a38d77080a21f465d90790ec61b4499a8765271a2462093c5a70c5a128c9af8663024d035e06c90790ec61b4499a81c30222004c00180d71682066c59e40d78c5a000c00980d903860414100811109464d7c3318d7701ae15f49be85f307620cc419788d881af198c2d3810520f21db435187630e26184400180d708fa13340938c03000648bc157897313b1049e275810523f6065ca9f8127022a00943588f8681af41e43b186d10eca1d1c00185d90bba111485e8355029e035c46b89d881af41e43b186d10bba18442249335058e000c0ae8b3b210e46944288611020a41e43b186d10bba0bb410484470892421c8d28033098219cc0ac80d6840309747b641c38c5a0c6c06c81c3065a131a0e1c0030401066e08290790ec61b4499a876d0d461dac33d87390c22144c0058cc10b1a154c104824503361afca9f81270cda009402b414f8afe0ec4202412f8afa425206cd3cf000618bc3b280cb0026036455e8859157e04bc03a921f141904be06c8abf00262af421e93cf000618bc3b58739158e144c917812f159633042c6837b0386154c0a78428825f000c06c8abf00262af421e8ac7245e0abc42c93cf0c5e1d9406591db120604bc0ed8ac5074707e42be820da7fe1c120edc7630fd61d92097c0d9141a04061938aa481b34f3c001862f0eca1d1c065801301b201d40ed8101172e21e451f80cf0ece0ccc02384691d922714286938d06f207541fc8b888203004c06c80750ece040443b88430ab621fa080c62d00060c6c10040d9a79e000c317876b0e721d943a380d902022eb45d88513198216348f5837b0aa2451437986c904b20a5a080c10101b24f3c001862f0eca032c009820d03f204bc1a28b9c825f07e446993cf0c5e1dac33d87650e8e032c289812f10ee221443a81df8b62304a097c51303f2149416393cf0c5e1dac39c8765019604141d1858d06f6077c2a982931faa3d5c103812f046e0eec75f43a383f22e841a2c7c9285d0836001862f0eca08345ce8bd1087a14348d98b1e841b000c317876b0e721d9428983a3041a33042c6837b0aa608241a28b9b087a46cc214c2590bc50d1631787630da2238c1a29488841b000c3178765174210f48d98b228203036400180130c5a0c6c08a8f6d041a040443c420d820a08320efc513198216341bd81bb12d60a5c36281de8747144c0018877110a21fc21e866a841b21dc4218885087a0ac49ee888081b34f3c001862f0eca004c06c8d77041a0e8c0fc857d212a52fc1bc85f30762155c0658c1312c50ec63039112874703646bb820d0cc64f3c001862f0eca1d1c00983a30852144c1d88b9717564e348d28b8906f21dcc2bf8533080a1e4415182250ac2104c68a43b180264f3c10683b10853000c31787650e8e2e745e8938d234a0de43a943b1a79e000c31787650026144c1d88b9b087a46cc58e43b18006012a1d1c6630e8e388c12e8f6d076204145cb8bad17564e3428983a317110ec6331874710ee220443f938d0a2621d41d1c57f0ac21012106c62d0636000c10682010f39083642183331065080608281151ed9036600987bc814f0e8c026cac10401004e0268013041a0364488801301b22bf40538b03041a37a4a3287d281b3083400980d90852036410680a70006189a1a6c331064a2402081c331065e234206cc103000603641a641038206083400983a5865a0cc44734103841a0cb40098102841b004c05383a1000618bc3b2873510b22b1c5648abf158a46548fe820d074a125c56143a586f21f4c481800321621354567420d8c5e1d9439a8ac5238a07548fe876b0cf61d1c3168a0d13764b841bc8ac707f22aec2d88acb01c3160415383a48027004c070839b03de0d044c640e18026029c001849701c208341d8834d01c2083400180a70026125c4c683b189920e8431787650e6a1dac31685d301b20c6c3d287f90c5e1d8c368876b0eca1cd48e2850d23fa00cc1d887af05620c9c16688e30f9a16dc44247cda17a061ca9f47af889e) (ReplayFast.packedGroup 6 0x1db4397820106ba0c945b6956d16bd0806308832516da1e3c1bd841b190d053e00981f100ea0364093957f199608fc15390790ec641f43b28747046e053c2c58366829f4c2c2bc85131941004e06c8127002635dc83c876d0e5e0cb44258a85152a136486340d9824e41e43b5873900120954027861108e2000c28690db210e4694198832d029e01d41008111048a161c06c4245928e05644a44201829e0cb430891a5210e436c28690790eca1d1c12a847103b6077c1008c0b1006301a100d0790ed61ce430887d1182a0566019858d198215440dd81591ab1053e19690790eca0cc439a876b0c5a0c6c0a785b70671053e316831b065a184486d90790eca1d1c39a876b03b616dc1864127824e1fe403a8bd100061844317876320fa2f642c98b012359049e02786110006049c03a814f03be1174308862f0ed622442c390770dca51c4172414f824e01d4004804f08e2000c0f88611029e077e088862e829f1434308862f21b61d943b587350e8e1ce48fe837907f22e4c5c788e30b1a4a4c2a891b3087e130a093c04f0c22000c316831b0c5e1d9439a91fd024e117407a8f2b192a117c421919911d5049e00186110c5e1d9439a91c503aa47f41bc874721b614341fc8a3b064e2c4a027c00b0496002c48d8003009e01d4005814f0ff6000c03a90790c2204443b2874703b600242478126822304443b54127864a18448d2850d20f21db4397876b0cf61d943a38735024e077c5a085b11651077e61a8bf1282230aa0a7c1f10c222e6c5ce850d0c5e1d943b587350e8e19ec8fe837907f22e1c08885b1174104460f882a72afe16047a88ccb0b160d9c11b40d981b2200c4be82e481b3261c3e88978809f263400180090016013c3fe86110c5e1db439787650e8e1cd48fe832d108e4ad4286861103b6123c5288a61034a55b4279880d083239541539382809f184431787650e8e1cd4316831b173628f428691fd238a0cd41bc81d5125e0fe45c3848f0c2218bc3b287350eda1cbc3b58b990b6e2e84025d29b031255b2009c32d0639002e24580098016002455a400b8012013ca07804f0016012c00181110742002431787650196004c0a789da809f002c025800901b22ebc026804e81b3004c004800b0222000c1d0862f0ec61b4402580d90eca032c3fb83408337491461f404f8662257a025c0130012002c0888003074218bc3b186d1009e03640258003074218bc3b186d1065e0d62025c0030c5e012c3b240d99132066c5cf404f80260024005811100060e8431780d9009e0c945a6404f80260024005811100060e8431780d903be1d9421e804f118a22f428591b310d9013e0098009001604440f88003074218bc06c81df009e1d8c38986d120fa1d94065933523b6041493d862d094608044bb897f248a260a100c0030402161c03b82e719d2332c08a859b07763d847c4929d1d1508060018b6b271a2cc20efc003074218bc3b186d11132066e6109335167d03663b283a1173e012e5ed8baf17a6142c21e91b31641002e00180090c6a1d94519801308a1002606c80090336040c0cd824500160364001804b02220e84317876b0012077c2c3820d066216ec48982011219077e1d0862f0ed619ec3b2874701960cc42dd89091226241428981de833700244d0804b048a002c06c800302220e8431787650e8e00240f8804d03360b9c0ed823f15fe4f6457d419b87420b1c0cd862f0ec61d94192825c83370e84317876b0cf61ce43b2819b15c509763f58ab0848b004c004804f134108360fc88d28017036402581110012004c0058331120d002e56c851300060e84317876b0cf61d943a3820d15ba002c4d2804d070e2b5c56885b123490836a1d804f8c5a35dc251404b80120364025832d1425012e00480d90096013c106883f25a2206a106ccbb065a239a027c0d90012464c316831b0012036402786db04130cb49ea404f809610f4307800301b20024027898d0c6a1d943a380cb0b0e01dc99481db14322bcc06792c92749076e843850d234a02fe0ea837907f1013e31a876528924e341968a0e809703640048013065a284200bc27f0439002600480d920f21dac33d87650e8e1cd40098003002e044402780bf0096076c23f90790eca032c1a087c906f2508489441db82220b1c83c876b0cf61ce43b286110006076c10483970662258400588da8413161c198896112ba256c100c58d05c9076e001819b0fe1012e001801301b241e43b287350e8e1dac33d8009002e044402780bf009601340e1c32f064a26c206bc58501ad012e16390790ed619ec00181c30096316c62c83870f0d012e83c87650e8e184400190870a1a46940ea837907f2012a0e1d0790ed619ec39c87650c22000c0cd8c5b1006317a0cdc747210e14348d2938d070a2fdc5f9800b198216348f581bb0aa245140acc1dd0d5e1bca05fcc23183e144c0058cc106f6275c11f829303e21adcaa68bef0b0a16c48fe8c1c809f005c00480d90026227402780bf014e0c7a05fc01700260364004889d009e41e43b280030c5a02fc3f887470a1a128c6bb8404817f0cc44ad938d1285013e06c90790ec61b443b280cb002602fc053812f06f2013a05fc01301b200245aa90790eca1d1c30880030c5a46941bc80bf0afe10b426583ff078250c42c58791094502fe00190790eca)) (q (ReplayFast.packedGroup 6 0x39e00480e7062a477a12cc063155d002e00582590fd20022005c2590016002400180e50936145c30886310eca1d8c3f5891a84b3002c00480030552096415c825d26020b3c4758a3f147a292c523843d066e33041bd922f06560adc2f142cf85624ad41cc8335059e48ba12ec6110c621db43978765019623b446792b50b0a09744758a43147e292c8b481652ad90ae6004800b04b20e6c1a088ce84b3184400186310eca126c12c82b911d6290c51f816509ae1c7a154c00b0012000c172849b0c2218bc3b2857d04ba28fc51e867d06f25644467425d8c220ac4154825d0fb90b96005861100060914317876504b24a9c15cc2b926c5096606588070a1a096415883350eb64ad4167c43d12610ae639a82cd23890aa619a892e84bb032c21e8c130db21d6a070c1d501c1002e004849f0015036653389c68017002c12280d903df22ac00441db83fe2b0489485fb057e152c29d40d9800626340f780d9101e28fa06cc5850c2218bc3b280cb182610f41bc91f103b610f452380d9245d076e2c291f105620c9c9178b1e8017091400580030c2218bc3b28b9917522f1421e850d23662c6a005c611048a002c001862f0ec61d940ed898d08ae092c3f58b17065227120edc62f0eca1d1c0ed80770b0e2e6c5d5843d2651096651e9169147d002e00182450012002c12c8b9b175652a426a8bd884b3184431787650e6a0f3a005c0030ff21844317876501961cd48e2800b059a0c9c58a862f0eca032c86d91691711091624d800884132184198832d103108061968a6083df560c51e40d9856203620efd4050029067e21693188337067c37e4159929a3c2a0a7cc95201621da088c0eb01be1e22053c58101020aa4a9582748027298486d8a54801728fc51d933f147900260098009159224440098009014e2b24005807516060444026943c8223183458580030c6a1dac33d87650e6a2bf4861814d03aa0de43e98adb21b62b4ca1e80e18f821822053c01300122b243168111287a07d42ca80a701c10446009800915922bf4a1e801300122b2448882a700260024001800b00ea07c458186090c1a2b4c86d92070e762b6a005c013143a002600980090016040a004c003002604440a7807503e200242c28159001616ec198891319824d5c1bd4159958e2b2c981858d19821dac11f867b23ca09d2004c0130222053c03a800b0012000c163825508e205645628ac71596143430693030b1a46943b2876b05ca1d1c33d85870b622aea081c1030fdd056631a87650ed61cd439c83310b762434489860d0a2605340ac90c28223053c03a80130016000c053819b0c6a0cc4088890c833701d40538003158e2b140889202829f004c005804f874a4b84506400b802626840cd800b0026013c03a800303e201340a7832515622aa45598ab705420e1c553414f95962b1c3068cc1029e08fc173419b80262684009804f00ea000c05393db03be1e8a0a7cabd158a436c55d404f8026013c06bc209094e2832027c0030026013c31a87650c5a0c6c00586db0e8e1cd400194490a1a47f48e2837903aa0fe41968a111d7a283a027c0090026000c5068859009e123c0018acb0c6a1db439787650e8e032c561848b157a033c2348d71059e118c025837903aa17641fc8aba809f18b40278ac50c5a0c6c31a87650ed61cd42db4013802608044928201002625d40a7804d029e07c403a81ef0402004c06b80030c2218bc3b1907d0eca066c12c90db048a1824192829316f61e3c20c87d484b3328c64d9245194d09166068c05248a30420cdcc3b033630ca0f7c2010026053c03a81ef064a09120a7c14f0403004c17580131322035c0098be30c22080412c804d17a5096603a8bdb03e2000c31787650e6a05341bc87d3173e436c5c8860906464012100c0130c5a0c6c51982010db62f4a100c0131106000c308862f0eca1b3c004800b173e033c98890db26362ef45c881d509be1eac30440d78026264406b80130e2d035e06b82a700061844009862d009e080403a81f10c120c941228b3f16d6436c59842458fa60de45b5920716e5080606b814f802637a206bc0130e2e004c06b80751b95035e009862d009e2f4c15380030c2218bc3b2873517b6142c06b81f10c122e449c685290e762e7a06bc62d23860382009c01301ae0c7a009c2010026053c30880d70b0a548484a85fb06f244a405e92db12350806009814f03f21b0c1d3839308da1912068c0d11a96226a06bc01301ae053c02680750401035e06b8013029e01d4026874d0dc233041bd879904b23e044d5414f931a18b418d86db0025035e009857d132a18b4009898d009f07d42ca80d701c1004e009804f08ad036615a8a22809f004c027800908e2000c4c682c700ea143430886e10e9a18bc84391a50e621dac39c8158809f013c009831e809f004c06c8075009e1fcc19789f30fa227da027c04f0026036403a8611000618bc86d87650e6a1d1c8fe8379029e0806192832f0dc21f444df414f91ba15fc2169283078250c471d87990b26545a093c8dd064a0cbc4d640d9931a004e06c812700260c94aa94013829e004c03a80d9024e00242478201064a2db41c38b688403053c009807501b2049c83c876d0e5e1dac39c8611001211c40018201111a48145ff8c0117fa163494990c70aa2134c2614201a0f2) (ReplayFast.packedGroup 6 0xee61dc8b3a87bb002ca2343dbaa5231021ead39f1812186c56a43cd83ee46ba1cbc51f0799005e11e801704710aa65a8832913d1036e8d089dc808b207406d83db093a0c7c0f8804523be0aa401e93a500ba0ae48ad85fd069e002c93c848f26e24e1c3e3850309f213fc6d484b507aa0e5a1c9d015204a3f948108d032039094e3b481128407080c50241c3919221c4465883d22f22332081c5651195036e8b683db05be0b5c3da8045055217ec01e805d063e3b1411e8239053e08741299403047a0a4c251933d077e162c20c80db24f20e4c0e187510c2e040a06dc34f01b60f7421181b1210623d206dc1b110a62c0406d84238ad641da202c00b24f1100648f8bc087bb0d3c0d883e91f690f6e8b682d705be125c24c848b08d64dc418f83db046b0a9cabf895104690f6e0d8834f0bee199484d800b24f20f749c390251bc60f6c4a8822704e50f6e005928f0b360f6a1eec8cb116e229c46695470d4a48e21edc2e307b632e464884d518c50f6e65c8c91160e25eca6b8bde879f002c47243b1a4f232c481343a7910e0c944384253a2b60afc0f889590026094cab24245801609121d2d02506aa408a1d1c08905b50e660d188808407080c2b4856b19410d561aa80e0872f1f1459a832b12950e4e4c4832b17090e4665f8c17188a512c65643878b1a10021c2c3bb04750dfe5888adf15de441c57b437b80c208ea1b3d3df096902be05787850c4a0e3470243598716108c1df435586aa0d642b28c470f510d662908c7b099e31921aac3550aca228a1aac52119250d36312855d27e612221a2cc191932184c2678c6a86730ca44fe4323881e46da18ec5f10bfa1222187c0110bf617c42fe908f091249bc27284bf07a24f92186d38b1ec50bae31f85cc85cb17bc1bb42e385c6151c2a4903285c73fa42a28ff2859f408c7b582e31fdd0ae600d801101e50aa66ad82de84bb01ec0409476848b21c4194883c8167009401180b281cb11e481940e181c20392120c5fb06ed07fe30a881122a107be12089dc838726141958b8081cf16346f040e598aa325c26d8c7081c3312c6348c7081b73efc0b38ef0814f40cc7f985492081012e63f8cbe808b011416f40138c3e0c5c31e400b8096002ca6c800984ba002c4d080130096002c0538ad3001207fc06d40138016012c57a800901ca2b9c2468adb014e2b4c0098b0b15fa268400185870c6a4cac3b2876b0bb219ec07040e58016012c57a80030c1e18bc0538ad3001250fc2c380770936557c56d40a78016012c0098b0b15ea2b240048003014e2b9c2468adb0542091457e40a78836000c30782a88027012c005801315a60024458804b0016004c569842d0afe2bd400480a7091a2b6c0018afd01b6038c58787190eca1cd4a1f8077200a0314838837903aa14b2009c00b0096000c00480a7091a2b6c1508afd0026036e005804b1439029e025800b15ce002c0258009014e126c56d40a78c1e002c02580030c5e1d940658c1306f2029c2169005287d029e005804b159237a4005804b00062b4c1508afd00260022027c0a700f63bfa025c009093e013c025800b0012036c4d081c301c6040a06dc04f0096002c00480031342039c06d8ac3066235bc48540db81b6040c2c3932b0baa03943d140db957a0cc46b78906809f013c15c804a809f012c00580030c6a1d943a3873507ba263428691fd238a0de40ea83f9009d004e00989a08097002c081804b03de036a025c00b10ae000c005898d01b60b3c31a876d0e5e18b455d804b07b62b2a081c34d122d036e172800b00060bac06d810285d70bac1988905121a0a8448342eb95762b141508abc81b7039c06d42e5801626840048d6f01b7036c00582cf865a0c9450540db801600240018abb158a0a8424d8abc8017002c4c8800b01b61c5a122c32d115628ca06dc0091ade036c0058de8833f0c3c23340db8012125406d40e18e6a44d4070852a81b7002c5d780db04ba2f2206dc00b01b62f8c30880030c5e1db4397804b1722161c03b955f048a2e7a06dc009093e002c00482cf091a2e7c2c0861100062f2431787650e6a036c5c88077033e41c45e985d9087e2ef426f84850c12075429540db8c22002c316800300120b3c2468b9f21b62f4c06d83da859f002c0048baf093e002c0018bc917ce1844317876320fa0d2c6d941ff81c6070a0edc0631365070e0ff858705ba070c2fd8390838707fc16e879f0bf64b1a072c6310eca1d1c39a80be81c30de407040bf8a1a469405f91c481b3036419287ec8027038c0ed400b80161254004400b8012004c122800b0fd2000c28b86110c621d8c3b2891b0fd60392005c013001222ac004800b002609146b78611000618c43b187650496115c3f581c2856f4fb471d40138012127c15b801305734fc44c642b7931a004c15c82450c22002c00186310eca032c1a08379065a0b3c6098a7114a60adc53b42cf94c2294415b8a688573004c31683db13190ade20d82a880270974122800b0006002408c8013056e4adc308850d234a421c01986110c621d94065876306624ad415c88f080271fe412286110016000c3188765001204640ae832d0eee421c0ea91a500660de43a3850d0ec641f4065898d07f2004c9d78a6d057310f41bf91691a7219d215bc32d00150aa696a878e8017002c12ec49f0011))) (q (q (ReplayFast.packedGroup 6 0x9660f882458776005a06dd1a901b6511a120c01b003a076c2a58045145a0054ab0915b05b5076e02280d902f20b5c8ad8a2d05e1070628f82e50ab105e62fe824081b3011400e8015069e0dd41b683730b7e03648eb92f5092605e48ad81f123be0abc2f880bd0c7a192432581db0382375c0b68366841b080c122852720861f6c7fa4203a096149c7ef41dda0b6413c7ee87db1fed0706a0283a482f30db400a837501b24bd410691d7003a094400d849300c6044c03080450b7e0d3c1de817907a60704111822d0522022a0e0c34f01b2475c00e8251008a0db42df801506ea4bd42498607003608340318113077a05e431f8589040618dc90a82af03ba0f4ca6584570382412c8218ef3208a41248078fd70b52151412f89fa8383532c00e82510036044c1a7825909ce07042938fd284b30d8411390250a4e3f7c122cfcd1fb243f43a541dd960221ec3d081dd0a1610f430c85df0e1e4cfc093420d877e102c8db84610b39080e31f922c81b301141b685bf06ea0f04004801d002a0d3c30392792806013c65880d92096416c0f88c9f04063f7c87585271949013e1b685bf06ea013a06cc00924f232c471f8665069e09448d485892026194c50484bf01b2264439189ec83b72c0443d87a103ba142c21e861923a245a20bcc4e3069e532c0bc80bd03b608341aa904d20a6411c82c8ef50a8a16a41f38c06841b138c82b81931eed076e580887b0f42142c0ed85650e99076e88c812682f34d3c3e140e197d20c945c040db8aca1b82027d561267a012e8ae84a2802b0d3c02280e100960054027857f0ac216f406d9282809f0114340804501c2012c027859b0c3e004c324838b0b36132c1ff8681081e147c9e9404f8096166c027804501c2036e1c58680809f011402783cd22b9013e02285bf0d02147c84784a280970384022817900964ecc2f590d08097011434080e102f2076c02280e10d0200241b685bf07a2007489281792afe104c1e084cb041a10b41df83dd0946012c05e82d90f760c3a025c58b13da006c1a7837f009e16941468cf9021e0b3c025850d0aee092c3858748809f0dfca28820704460b5c15780db009e12a407e84cd0639013e93c834f009e28248064179808a1a041e8801b082616842cd94d5051a05e4122861f072d0916332958b0ac105e60ad84cb07ea46f4a5c87c281c3011412291d701c243442f8915b05ae0b640ea80bd01da0962070c245094209148eb834f02f200540228a2d06ee20e41d4834906de0dc407081f1067a0eec14d433d83e2181c30f855f0a9a0a3416985a129aa4fcca408e6128f65662070c2450926475c0228a2d02f20d3c1bb8349022620e41d4836f003a0de42c582df017a0eec00b8239047a14fc14682930b424fcca40947b01c24e1c4508eb320a24134a818fda81c30ed443d81dd0ffe11a4070870d0e0e032c33d907d0e5616d4214833d09da1102214c615085111060ee833d09e613c42678bfb01c110a68ba8aad102e195a19ecb67179e0cf457c4377879a0b5c16c81f701ba10a41bb85ef2b120a34111801f077d10a63cb859a8847020404185a2855352040ad91b928f50916022824522ba17ec6b78179001222ac2fe82af093612541ee80db05521a9421e837706f2475428689908803152464f43ed8a3e254a1e6c5fd0bf60dde1bb868084f30a0c156424582f20114340801d003609148ad81f10bfa17c42fd948f06ee128c1dd801712b25384121424582f2011413c8a2d0946115412283bb06ee04bc2fd82db85ae0b1c16c4245808a0d3c16d801b0012487493c810f048a06d49c34347817a096216dc2790022006c1a78179002a0114303851f001249e451684a308aa423c3ca87d906f20eec12280db07ba0b6c169938b021e3d8a16dc58b0c0e0b7c11e80bd213e11a425f870d1322049c4f6873d07d909e613c859a85371edc2d182db0b3909e600d8045145a128ca2884550c4a0e320bcc04502f245746b7868106da0044209806304f20d1c1df829b086e33f411d434786da104c2d18461077d09e60318d6f251e0efc10c91370e2105e60bc80450d020074892957f04f2456a0bcc0450d020db42df817905ae0bc616c81f9058f02f40ea825988ae092c4c8944b024d077612c8b5282f30114340801103ba49bc16383bd226e1aac14d823d05a605e2163c1dd24de0114340836d077e0184a659405097e4f3213cc413241e09e20eec5f1008a1a041b685bf0826483c0ee84a321a209e62cd85f127a50966769834718362c5a0e0c34f05f626a47bb9055209e412482b81c11ded07762f880450826114c1ec404f8c2e0bc402741cf988630e461f404f8cb2195c9d5948709a24c2c57b4045808a1284027849f0089055e5bb832517bd017e7748ea31fa6407480f802d1c210166aa88274809f0c7c0228259008a0f3418f804f0882456c15f85fb0bee17f40f88255069e046416386652136018c1c5800b00be49e4ab08cb11fbe412c75a803300b1017e2c3912504f20fcc1bb404f808a0c7c0f8915b057e09541a783cd02320b1c005804f24f2018c02f8cb10b363f7c75a802700b3016434286a903ba46c40dd8ff91996404a02fc045069e0c7c0f8800b22b60afc1e6804f24f2018c24a8ecf12b2017c11c81cf2a9e09e4328956127e633f40ab83451302100439483c520a1) (ReplayFast.packedGroup 6 0x3a43c9801b01b6143400f894f01f6116c05783c107a61eac139816d00da018404584cd04320a442c591f680375174005927901c201fc06d91510b1e1dec065874728622fe48b4801a81b72f941928b7c815f51ec25c84dd02da1eac8f0407f80162dbc1928bd680bf07c40e082e7085619dc10a92ab0ab9012e0048317003a004c0f883150e4e0054251401f847e2544a26877e803b002418b800b01c5005600981f10c4a4fbc00f82dd003a005200fc62500120c542fe82c1251e0e34ab04015802607c4247848b00120c5415c8015044a08a44a8934d0d6e00f41d48ee1077d005600483170cca18949f781f1062a157c2ae85f929aa44946728489069a33e414f8f130f95004e0058009062e0c5430383dd002a08bc1a79279024a2d7406d801f0026012c24b87d3099219941ca946280970c5c18a822f28ba2d740ea800b0c0e128c093804b0b1619643bd877d0e6a1b541df83790a5e467c2ed8b0d217a319a025c2210ab9007e06d8009062e002c93c8015045e0d3c5ae822103ee0b5418a848b28a21574a6a848f0cca06d400f83bf081e10e42b083fb24d5007e1d4807f0ac10056004831700160c541a7927901b6005410a822504520864057801f05ba012c07784a280970b7416085fd16ba181c26281272ac20efca6a8cfd27e651ec3e180411cc20d6435d401f801649e41a78b5d0c0e0b4407680fb26e2128c00f84c5024e0efc1c585890ca61414025805f01c216bc2d49018824f13f42158588815f002418a8625003a0b742fe82c10486558200ec009062a03a406e80af01f500560048317024a036c005927907ba0c5494782dd003a02f407480dd0f2608dc3c280510776004ca2e855d0b16422c32c81d3002a03ec1e083ec824b002c089cb85064a2fb200ac77b0efa1d1c3509431002a049206dc009062e0f3a009c01301b6517446640ef93fe1f4a071c0e3064a0cac49f40e392520cc4592405f9ee606147e2404b9f8e06147bb4045842a08da00dcba3064a2d0a00acb0d020a319a009c8c91196163c466401181c62742004c045002a181c00880090cc60d3c02580131d8e17ac868927916ba08b43b94013809607e40f88015008a004428e801b04a60d3c004849d145a49e4009805f05b21a041d3830d04460d3c93c830d077605e41e080ef2036327ca23824b08be0e042858c0f166a275456a83d50e6d03be7968f1b1e5e100479a405f8022012c0fb81f10026006c00a849d0c5607e40228a2d0c0e002493c843303ce07541a780bd05a6017c111822d0ef2172c321858b0d020e44a2e80ef242a11643d9947b0a12133432e877b0e6a0f74295852f20be327a077c39128ba49e4125939513da118c383907d0cba22b4a57405f88662d741df875f2a25004e02280150022002424e9279009607e40f8851d0036094c1a7801305b24a3c111830d074d004e0088015008a131402581f703ce0b4c009805f02d213e4030c45b0969017e21994cd03ee079c26292dd08b6137434d808b01de0dea009c0450c0e0054008834f009607c400d843301ba004ca6684c50012127493c805f045a2d7484f936480bf11ec2e54013898a004c96e81df2225012e0228015098a181c008851d0cc60b7c16b85fd0bee17c415f924122263b1c8e790d10036012c487801700c2017c089816909f212d2089c433098a4b748f983bb096205e202fc009069e49e402f83dc80c31a04022405fa6e20eec0bc836107b20224209821d041a0772025c4330c0e17dc92080dd098a533402592dd00261374045869b00c208f2025c433299a06ac45c95608027131496e84e902b647ca008c011002a01141a780090b3612741d84011808a1a04008915b008a0b5c025801b002a004c8ae8e6704a6002493c81c7069e13ac303805f04460ef41c940e386520cbc59240db919221c446088cd0f9e20f202fc4c516ba08ec10c801f03864e1c282835928c5007ea60801f0fad012e10f801d8aba535413c4011802a006c02284c50022038c0d4817b022e018c0a54011808a1a0400e91df00220b042fe8015008a1314ab0928f051a4fcc97b947b02f2056c1c593e4803b5584947828d25ee05e4022801500260b4c160801b02260eec0049279069e14fc1d3938702e2017a009c6610025006e2478015808a1a0400d801503e208d200ac01b0096011400a8a2d04820072025c38f025d0076022801500360074128825900960024a2180db07163984093834f20263be413089d081b7011400a801b001228b4a23834f04b20074128804b06c2036c21689b30b9608b411381dd040653bc19c81ee81b70d3ca2381272096404c06d81da809728b4702956100950966022801500360024516927923ae09069b790d10be20b6a093c1270dc107bea488b84824f26442c991a2809f52048dc401b802a006c022801d0382013c093834f01b2409a0edcc3d03de2d0a0e7c1cf25d64ab2093c0450036002493c91d7003a07040278126838307c4491412796021e844d4874d0e622642027c01b002a011428f838b03824bd402740db8702049a06cc74d13221634370401b803a076c1208259003600740ed854b008a005412080db09260dbc51680d909420eec00b81d505360d1c16c429b8be20b4c31e934f27f20aa40ad829d0966505473040db803600742a58009069e49e4658905b01b6)) (q (ReplayFast.packedGroup 6 0x69e0c48fa0822f1a146e381171fce026474d80931dc6008c04e8fa1030a3d6405881a707ca1b2c7f541a780d205740a9411784c202747d08093013e02646dd8dbd0312061c0c181851fde3f947c58f59228e045c87984ad095e0be40988dd3034e561c0e5823284c302747d08189030a3fbc2438f5884bb3e8474d928b0242339478c42599a52349c32942538f8e3f3c045419b833622d20d1c1a3073107ae0a381b081db132407681ea81cb40fc0728f6e84a313543ac937e8497217442d841b10bd09062588f848433103404541ff88da315a0e8c24b227502ee112822104a207441208313043200241298ccb04b2291c5478a99065e266450d8a470686299435b80bb146607fc2498a7484b3002412c8325101600242b28a2e84b329142b28a4a843309041898ccb0012089411082f31319074600482510432088424c8a9b1546052c54f88d3092e29742458a8b0836074453c4253953a2a842b28a9484a3088412082250626332ca00807e84970edc9f3414b82962a4a121ca47109a06945434241801208640cf42358012067a10cc00922de000c3058009040e18c43b587390016086425b8a32843300245468a46841b18b401c831a800f153ca97926d000e00046f5420b894a138a101c1a522cd07e600193be816702cc02a4059a47a146c02c41f78aca0e220f9cd6b18ad06060c0817d015653920d1c11929e2068c0d08bc683371bf40d0819b179507c6001800b04364fac2fc84c90f4e11bc1bc850920c507be21e84d526fe517c3c0872f030a13c20f3c4d5087a1e2a0f2c4230369077e951818083bb3c4474a811d1e9d076e0908fbc82df17bc0b741d389a243048e0405d928201720bbc62902ed067e0cf92d9146d03ee07d900483a31354277916125dd0726266840314dd070e52281a5109507062c88ca6825f0e548028dcf083204ba0d5d169217e4ee20cfc325064e29320bcc0870f7d044e10d80090226463ca72823882ef0b14a6940eb81d60e74a82416f8bf217f43f24125a9da04920a6d3070299044e16280a90225052e54f8565153504be1e0910a824f09bc11c4125897611341b3411384364de2038c043040901761a88cde809301c40f9805d073a03ac02440fb80ee132c8bb80fb02f901ce2658073259904462cc865a821b07940f987f50f5904266f6958c81f702ac62b40ef8152506a074ccd913de05ea071c3351269007e01c801e81bb215419a882e81b700240e440c18c2a48e2057c735015d02ee52c838114c902be1c0819e80f318fc226878c80eb002c9bb806d00fe01d41cd807880eb01fc1a0807f00da18b403a80c10cca1614005839f0176547c0f680af0f12375c0b7817701b502ee03f858500161c6c05d831102120a7c1a894c481b7280c25140c180fe4f9c2c2800b054e4ce441b81d101820a2494f407580fe0d04036807f0b0a01d42cd84c5073e547c05787890d4e4edc1db83bb09ee20dc20b87aa80eb01d403640d981120d42060c9512a3e07b46c185d6815f180c29b85f30ca501fe004898c80f3132429d811124a501d62be8603222617cca5f406d80124aa2030c653030206a433240138bfe074c1fe401180222bac30c8b068023186c30e8c628013004c0088009057a181c312830b04360c049bc8db5230204341054059a6860efa00ec4cb113d00460048011062e187c00982bd04364de486b80a9026252c2004c0110926004418b91d7001201640098d5f26e655ac90d80e903ce0184340936d0b36192403680d909c641041aa903e80230074008801280db116c1e88e3328f605b495291cc809b133c6454009809a002402c923b2ad6357c20487b9058d00466af801080c3188c330863c80bf088c17f4059809a314c004404d8616004a025cf031d0d007600e8d5f0015007600e84090015007603a800b00b218a4025804d057a0074303831f2ad6037416b820b0afe10b41c59283283a190490b4059801600744f0804b009a15fc21680590cc603042188e510ac2104ca4c405980b21ef2026c00b003a2784005804d03aa0d1cab540598a82002a026d23b0015012e03a800b057a007416b81d500724bb439a874d08ae430c370401f95fe15a457d401d8616002a009c009062e002c008801d03f2004ca5f85f3003d0076009804b1aee002418b801c8097004c0048317001649e406d80112afe08fc4a8804b064a2ae45b78b850c2e1dfc2c5855d03dd012e0098009062e002c008957f12a208fc0f880db062a0e9c93c8bd7159a2fb45928bcd0c2e0ad4195877f0cf224fc2c58593176601e45ef89450c4a0b7406e833a80374e3c2c994f70ef5004e005801300120c5c93c801b0b3632c471f801d003f07e446986070b0a01341a0952103da0e7c2fc85ed1bae097402c401b8026002418b800b0b2a0042009c009062e002c07080130016002418b8cb1069e49e42cd804b00be007c005801a80bf002c1928b6e80970c5c5ef8bd7003f159482d401d8016004200dc32516ed00563968b748027002418b800b0226002418b8015003a004c0f887270096017c03f800b24f2517400d85fd055e17c42fd928f2ac24f4c103858b29aa33f421384150cb21cfca3d877b0efa0de406587470daa036ca1882e917f2304c56f401b802a002418b945d003a004c0f887270096017c03f84c5001649e41a782dd017a) (q (ReplayFast.packedGroup 6 0x110c00480f8808704b47f380851fd607dc05480371d3604c47f8827901e600f402182511dc509e60968fe7010a07dc01b8e9b00523fac01d815d04de3b8c02983e51ac109be0fb80a902620214004941883ef07dc7ac42519f96149c80041f7825a3f9c0b5803b077a3a6c7f4895702d63fa42388479254a3fba096c3b702d5042601d802300a61a146e380691402060c1ef8278806f02a401b812d021105ae0b5813f1f4204c413741af9d3600ec338416b9fda02140b5829d1fce07dc74d80371fd200241b194e5053602a40d78f8a83ef07dc01d829d1fce3e840ae8d6704a23b8a14ecfa1030a0af47ac41f7810a09320b5cfed010605ac7f383bb035a3fb474d803b02ba05c40b48ee31f16008c02986851b8e01a450083df1fd60db42e78475057206be0c58f5882d702140b58e9b1fd23fc4004836301ea05740b88ee3005e0f9c6a482b505821a4467786e703ed05ae0d8803b02ba05c46b38ee2824b22344498567111d021622e81af1fda11b47f3848b053a0f7c0428e9b08d63fc47f4849b058233bc171803b09320aa415f835708263564092816a85830d8c37686ef0d9a1c0c9388fcb045a3f8c2d7841e857f040c4aa88c08553160c0a8834119a1040e2b38102810b00ec014808521550a760d78fed053a00ec24c849b1126000c7f8429d88da3f9c04183e71dc63b5c76a82919f4209460b68232835f06bc24d848b02d64a947ca4125824a3d6423c84e71fdd06be01d8ff10932122c24d83c1000622dc46488cd114e126420c84d504a24e642c5855d02ad05ae01d84e311423fba0aac00302ad02167f486850d9a021201dc03b1fda05547d081190106140c0d7815d02aa3e8401d8fed0a060a44771816b1d36008c6dd8dbd053a05cc1db8fe70b8656347f8823b1fd21a0c342836321f2371c8be80691fe60f7c191429d82aa3e840b58e9b1e3204747ac803b29b63fb2148c03b1fda05547d082c102e23c640b58e9b023a536c7ac416b852200ee16081551f42046404181b5007605547d0816b03c63e2a130c18b1f15078e27c818f1fdd05de7f4914507663fac76882e280d70eec7f3403b80d63f9c154803b02ee3d640aa8fa10232020c1dd8e9b023a3c648c68fe503c606347c54177a1ee0bfa01dc03b04c205dc74d4261823205547d094ed0256020c3ba417782aa3e8401d8ee302320aa408a80831fe200e40bb8feb058e0b8c2ae8157093a4a8a0bbc3e3053900ee01d82a9023231347c5918d04c100ee23882a900d63f9c77181551f4204643148177057e3c6401582c102ba3fc401c82c309c24a8c2488fe900764fbc87d81571fd6104c17142c39dc601ac7f382a9057e0b040ae8f19005605dc2388119060e0b0c01dcff101063fa487d8feb0dbe00ec74d82ef05c60b1e14184131ab90b060aa8fa10232020c0d642bf80d63f9c08c82bd80120ae605481fe856b1b0403442a980d60e147f3429d8046015c3428dc700d21d0c0ae84eb035d01ae771806b1d360f9c6cb86851b8e352419b913880d73fc414e8ee3045a3f2c1f3806b0dce49c41b18fe880d70f9c01786911a920cdc035429d9fe23b8c1f381551f4204640418fe30b5e107c3808dc7064235220aac15504dd0a6e05580f101ee05740b6845d1dc60a261f3869482ab3fc408c823302aa3a6c1448291877a3fb2144d4ed08e20eec8798fe91fce3fbc6ac84ed0dde1c0c5c18e65083a3f8c2d483e11fe61bdc7f54261831a3f9212ec27d0131093600480f483e71a1402b4167805238246ac415580a2065c12e81168213002407b409984d60932046c3e7288a3522041c10901323fb47f4808d1dc6020c04b80951fc63e840b38fe707ce00bc7f885af083e1c0c38086ef0df2371c6ac815508e2129427441678776020e0468ee31fd2042474d816703e6020c0408fa10a2a3f8c130958c84cf11c46ac42618d0a371c133913883e704240468ee301323fb41f38fe7010602047f481671f4214541c241679dc63a6c01180991fda065c0f9827304ba1a4437d870302ce3f9c130841d03060f7c1f182799f1648647f5426181323fb427593d1094a05541f18feb096208ca0aad0e300d23a240aa416782ce359a046c109011a023c74d825d00b602647f68109011e3e8413980830d161ba4130842109d6139a139c48704df06147ac426181223f8c04c82791fd909767d082611d3504261378fe90102020c04c8fed1fde13b47d084811dc60a247f5825d0102020c04c8fed09da3e842408ee301363f8c1398081010602647f684ed1f42120477180951d36042489c428981323fb42768fa101363f8c040808309023b8c04a8e9b06d20f8c144959b0d221a3437786e3228a133c1e34289810209ce12a826504b63f2c72c8fe084df3fbc1398ee303123e8404a828904de3faa144c0951d36008c04c8fed0e86097604c8fed01060f7c1f393c71fcd07ce02881971b7636f4377866d00a60464945812104ba3c64054808708e218a42418d59075a3f9c1b0846d0f6207ca139c2731fdd09e62d78ff084e7023c0d3426f9d36008c04c95311fd9055678c8feb02ba057c7c580ab02a9072e0c481851fde3d6424394f4822f06247f7409981323a6c0498ee3004602747d081cb1fde045c02a826182324a2c0908487010e3c6208bc1cb1fde02747d081170467060c7c541cb813a) (ReplayFast.packedGroup 6 0xac7f58fe9007631da002c0531fd200ac7f5800d1e3200ec8a286f50d16001470b8e9a800b01640ae80051dc600bc7d08055035200ac7f580531fd2451437686971fda123c1dd80351fe101560158feb00a63fa48a286f50d1600bc7d08055001a3c6401d8e1702663a6a02cc02f1f420154041813704a5014e238802f1f42015409b80531f16078c0178fa1010606d202acfe9005e3e840418f5900aa016423c8fef028a447202cc0591eb200ac7f58fe9228a003478c802b1fd60da401d80830dda1bc437c869d0792041c0c9819105c23fbc7f284350e4a478a02acfe900563fac0068f1900763a6c0128c771d3601647ac8fe908e211e47f7802f1f4213e40068f19004a00ac7f58fe906d200ec0328fed00aa1a0c34590f90dc61ba488a8e890792107c2c684a528163fca032c02f1f4213e49524059801a3c647ac8fe9005e3e8401d80591fda01947f383bd1d36064c7f784fb00d611c4952406b8062379c6ac40659eb201641db8fec80b30f7c0158feb005e3e841f183e11dc63f9c020926704c100be0c48fef00b20194139802e80cb003478c80591fce00c40158feb1fd20da401d84eb09ea127424f8fed07c2107438186ef0dce3fc467783890a7e14940818533024901660158feb1fd20da40068f190076020c1dd8e9b1fe2009402a868321f20ebc1718435030e3f92017cfe900763f9c01783bd1d363fc46fb81cb05c500be7f3802b1fd63fb41f08fe91fe200bc20f87030e021bbc37c8cef21660b8c252940a805f020c2d785a91fc622cc7f9402b80b23b8c0158fa1001a3c640b1802f000901660158fa104660164032802b1f420fd41f98dbb1b7a194c27b8273275901960158fa100ca104408b406580b200ac7d081831f1612c41ec40598056045c7d0402b801a3c640158fe70062020c6dd8dbd00b23b8c032840b07de140c21c8fe9077a3fc403d8ff300d655d203dc3ef081616f42dc817526a60f5a035ce9b0076379a032cfed00ca01ac7ac80531f16063c7f78411237101ae03281931fde13e49d68260806b020c01a800d1e323f9c018803b1ab20b041ef807b24ce01f40ae8f8b06820294452838101a901960158fe7007601ac34190ab00ca3a6a035c47100563f9c87c8d591fd1019623880591dc600ac7f380351fd23fc46ac82c107be499c7c5818b1eb2063c2438fee80b300ac7f3805908e201940a28fe9077a3fb400283e71ab20574377870323165472032c05900ca3a6c238802b1fce003401d8fe901661a0c87c8d5880b3003478c80591f16058400283bd011900ae0068f1900563b8c09683b7000a058c0b08fa11f1601660298f590326091c7f7405381620a1a015c36d001a3c6401d808301e60fc4020807b02ba0eec74d802500aa1a1434b802b0752117424d80d5014602947ac94ed1f1500ae04183f11cc207b409c802b0082020c1f8807b0822100c9db402b87e24f1a002c06b047601ac04282551d3600140068f1900b202947c580531fda00ac01d8d6507be0f8c7f5836d04823fbc07c8fa10da60422042ce9b007637c202cc06b1d36003478c802b00ca00ec05980591be101ae1dd80059fda3f9c6a486910d321bbc01d8d671d36003478c802b000a117c04280d31fd2352434886e70dde1a341f3806b06c6356467783890cce18640eb8565056643c2042c00d1e32028c0528f591f1604eca7682671fd100166a486910d3200ac144800501a9014e2d38fed001a3c6401580531fce01ae1f382b480a70eec2d38fed001a3c64015803b1d36359c7f380531aca1a2c1f186e91fd604b421084eb00d63fbc9d68f8b030602147d0406b884239940c98fa11eb20a1c058806a81e701041f880831cbe39841b68471001a3c6401d83bb076e122c74d8fed1fe20ea401281ed00aa06bc09c86830e0643e407981771eb2121c201412d86da11c401d808307760edc7f48e9b1fda3fc402981af0d061c0c87c83b305c603cc2098f59090e04b47f740f9801a3c640b180f8825b15d4084c1951fc903ce041818b0322064c7c58fe51fde1e6c120843505020f7c7f988011fc502367c58e9b0076014c042c6851b8e003478c81610106063c0c68fef1fca10442a184e1010901ae0068f191f160584052802b007613ac0998e9b1be2015402cc6850d2e0ccc06940438cbe4762017c0f31fd200bc34190f9076e3f9c7f8957503963fca017c00d1cba3c62006c00d092e00bc24f824c805f00bc02c8ee2805f05740178fe700863a6c0358fa1011a3fb407cc109022d023601783b71fcd02167f090ef1fc501ae00681691f16062c7ac848f0255010e035802f82ba0034275802f1eb2010c1de808d1fd9010e0ae803b1d36359c7f68503030a3e82017c00d02ba00ec05481311c963fbc0178e9b1ace3fb428181a6805f125c01b400d807605ac0968fe7008600340ae808507be0fbc771802f1aca03ce1de8e9a810b3fc40b580430816020c21c826f1dc600340ae812d1fce00ec7f48363077a3a6c0298df10d06095487c917d1fe617047f1826504b63f2c0e38fe080b305c4148400d808605ac041800d07de3b52006c085001a3a6c031824c801b3b8c028816b0086102c0968085010603cc00c800d01563e2c2218009047603d407c843900b2559a07cc03b00a61a146e3812d1fce00bc1ef806902be04fc7d040f3810a))))) (q (q (q (ReplayFast.packedGroup 6 0x460e7860100221ab420a938502ae01347378e4f0a9e039c6ea404d8c0618043038035014a4c7a008c02d00c6073c24f80890c9e17942f086010bce12cc10783bf06f200442af8345021d0046300802d0c0e004415393808023180c300815704e618146128607048e004402680a5246e474c9f040a58c02042c0ab40118c02055c30186071cd2029401a8c3700224754876832d059605345eb420f805a180440986ff270a0d146588e6a839f1eac303898c821f089470f40a58622387a026c6030c02013462e4097821e34fa048c11f0462339a016c1cf00160a2410780a50a7e11c42f28239055a025c048924f044a087c66a8cff1b4a385401682ee847317942f080890019083e0e7820f053e0d4a107c20f014a1794112924e841f073c0fece0f03f3180420241cfa6aa02920e0c5e10bd218041408283060249e46588e3c836f18042cd8cb11cdd043e66a811f1b09042e303856521d9029630080a50c0e067a058ce21053608c405840e7844a3882057c60710090296302810f0c06181c001859b1cde073c052826904fa36c405780e700160b840e38e210eca1cd43a391ff036e28cc0ec82250462375467392490d66371c89c810b1a0d06de285823f0c9e193430385930b1a15ec8fe8aa1182a0f041bc81d9080e09ac50340e78382164c2c68caa815f000c2cd8e6f0c0602bc0738c9a815f000c13e823f0c0a166c73781cf0526193c326800b038e1d9439a8747015e47f4aa58e3b06f206dc1e08407021709ac10740af8c0e28cc1968bda814b043c30280030b3639bc0e782930c06181c6f7810b014a28cc64d8cb3195e0ccc30587190f1e27e43b28419015e0cd4602897705ce07f480240a58c060294073c3871939029630281cf0006181c00581c70eca1dac39a867b2a9606dc0fc80e7014a20120fcc0030ae6002c0e387650e6a14ac0ea91fd06f21d1c1fc8cf506662a5a0dbcc0b03f2301a073c8d5066a039a085c0030c0a193c30185e90c8e193430381b70b26144c2c68cab1542002c71081c70eca1cd43a3833323fa552c8b58a0706f230540ea83f9044a042c98790c504b106de0018def0c06181c51981c10016071c3b28735015e0cd40db82a104fe137c11c427f981a164460841b78016000c3038a3306660b846f7827f036e3752150c08b0542024468342a181160cfc04f8ce70d26398c01190c3056908e630181c1047210fc15041c18382328a150c60714661834001800b0a16071c3b186750592422211ccc810b2231f2087c239021e18041188e210523385400281558a92055211cc10f0c02125414881570542075411c8d2f0556179c34d86ad1cd2449c17a81951c710aae08786010522055c15082ab199e009c2388dc525d23b9c6e484130d350aae24a810f0c020a440ab82a103aa08e4697854905560bd434d86ad1c56065472642ab8c020a440ab85470a92043c24a82ab0542075411c8d2f0bc217a41848e53086a49a2150c29b054208ac154cd9d0a9236b2150c005053b152470a42918522000c14dcdb104563882148c495021e075411c8d2f0072375417080b18162339a144c2a7043b181c3009380821f1254112822704fe193c32386050c9a181c66a8289043a003c00c80f70262043c69f811d00d50a2611282270c02335410f8da5004e388415584710072055c70a85451c4a33f47738e18835703240d5427980121fe20b5c00902d505de01c8a27054205ae0b5817684e7142c2898ca4836706cc609426f8b06453a130cbad001226f2053c0a700fd097e53d832d1769094e20a84e684a32f644e78ba4849b476432491dc848f4c8c0048a2a846b120ca0442338466097c1328dda8467367c12d8da28403506c07a41f785c203c20f7c8f705aa35020f1c15d00d90776001857083af04f462641d1a07a152481741cb860a0a2c18141c7807218d20d7c0cf005d06a658b8327001228fa0d3c009144d05de51d8325144905d61968aba82d70c9c1968b1282d3002451141618012400a0afcd231a2e16b4695414b8b22079a0a2c3511c35012e02581dc827f3edc7df85271f3104e699292d6826f39d4035405f845e017a098cd191a36194a070c59103dd007e00f80e0824b4c7c01a40e1801200d498f81570aca038200fc117001200d40678125026215542b5801e826304c40048035026e15a49d84137891604c400480350562045c0968039074232740788039022a18cc3b186d105da15247b34131801200d42b58808825b04c42b5812d0aa904c6098801f020a3162098c5670ad2007c096c1050b2d04961ed952d1861045e15f88c7117615ac0ab41098cbe16049a04107865a4b5a081ca330006471207cc1bb232103ce34783aa81e3002418d40d58e1e50da008c3a10021034e88190ff0bee43a43218da11bae17aca6840798c0a01e2059c6790bba5162058c0270e9e492203ac1f527e201d2053c1f50cbe0a9c0e840a5a5ce16ca051c3111c41020e0058156810300e401a80810106055a046d18920c1021641e899d019e2772041c0cf057d020601c8c3080fb126411a407b893601ae00490cc80cb21d4196884480b304c415c40558ef60f2c3be405389aa45c201ec009142500ee01e80ab02da03c201ad543029500be5cc8009040100ae0028efd014d003604082832a79001600283bd1d36003478c802500a6) (ReplayFast.packedGroup 6 0x166c71240838c061804303808317ad025e00682211be6088471080030b5e181c30090ec811b02341108cd4811b004467380030c02180c0068cd3000e33842d78ca90c0e193411e8ccd28c209d4665824905ee335c0c88cc680230044673800d000e0234008853f0c9a393c1df8e210442025a04cc0270b5a098c925408d801a001c04c8215011a004429f86030c0e393c9c283bf0b160de49198e0d1b62009c02b86830d0a43e435491151cb654dc0e68def05f61d7489f81e081330044673409784f636c4a9b802700ae396c5ac9114811b00440068e0a802300340468cd3000e14fc3268dfb077e025c1108e0d1b462f0c01386851c22371c3548dff2a6e33ec13d81cd00221d8204bc00d1be6023629f808d015e16bc0038e49077e024c0138bc31c221a1472b8dc72a6e34140f183c2812736bc1108e1c811b181c0038ce1009b16bc40240338a4e35e2008c00d046633ec679825719ed001e0198011000e0034326804d050a09d4046404d809a0236300860700064e02026c00d0c9a444413a4033800e0232008c007076e00447228ce71c9e015c34190f904ce339c00383b7002200347058db100ae1a0c87c8e4f00661804302809709ea53d42518e6f253a375414584730432024c02682651a0d025e72783b71c8a0d8c30086051cd20ebc1d684791aa6025c1478425094604f47104097a25a0082019c0331c7206547344091801a37e46fd8da30e8a36da046c00d046d01c612b81bb29fa03e2019c40d099a001c0068071002239146738e0b1b6238e4019809d09f610e41ef80570d061a1487c86e31b8e49346838f071cb6393c2e291151d1206440c68619085d00ce0068ce7000e36c403880111b2a015c34486c9046e00347058e3925121ad40de8dee8023004466d80331999020e0ec8a4c80e3001c0068ce71c1636c471c8027005211cc27d846100ae0f7c1fb86851a0e371c9264029830e3652003c3b7000d00869749572800f00a40108007027a051c0464007804208840148021027a00a400380710232370c6678d331b7e016c34190f906be37140c995751ba20bf46ec407180e200a400385e50bc2020c2af8cc7004a04643008d470a9235b40ab802d037e19fa041c5e50bc2157c0148007004218041888147010615240c28d8c811b061c0c88d2c80e300a4010807102823312038c0290042001c11081411a4253ec6894029804217942f093f70042001c03886010c0a0884046803902ae019c47b80a900510236697802080e3180c3008071003d019e69085491a2500a601c85e50bc217a430082210abe0c240ab92e9081e350a003c0210c9e191c3268ce71c8a393c014836300ce09640038d53027a08840f98e4f0c9e18143038dd5253a39bc0468def1a6a495c17080a10dd63134a0d806c811b1e0c6ca8089824201aa033c6030c0a181c110814103de03d46ea88f704aa057402b80a10d0a495c6e38def00ce09b468340079c9e01c400382211ba9001e08e81931cd2001c0c88e6f05fa38e2038c5e50bc24fda010c021076e384a016c21100ad00860108cd51c4a38846cb868321f255d470a4021801a08ec207828d004201c4016859e80e33c1c247849f0a06026a010c1c5001a180c3038089040a561403880211be6335467f8ddf04b64d740464089801a19348928276805b14fc66a8e151c3200a470840118052009c6d5400f82424332006c06d011208c4112800f199e003400880a5012217942f0855f0c02181c66e8549041a055a007c011001a022411880a5012208ac112802d0c9e1814303800f1af235ec04c8097283605f400c80270c0203c41708d3504ba35f204bc02d0c02181425180971a5a181c99680270372057432786470c9a02ac0b681ff19e233a46c5958d0a4e400434186851b1e44046e38241016a019c2838d8704aa027c2198d748133193c687817b023a53b4696400f80220034052802d0c9e047c090800f02f653b4685400f8022003404480a5023e05741158225005a181430380971a62009c5e186851b8e0264055816d01ee33b4007806704aa55f49e48d36813334cc32785e10bd218043028607283605f400c80f105c20c2469a8281013234da04bc64f0c0a181ca7680ee812300b432786470c0a19343038d9519ce02440908d5304b253b404b40a58c0e4332051c0391a5d025e0548200811318040088e21001a00b404b80a30112089c14840a3802201aa04bc00d002200b404b809b811201aa04bc5e50bc2089c2af40899b0a193c323864d19aa025c0908087026100362f285e10136028c7108003001a022429f8e150abe4e1410f82270826369466a95031c31022604d80a3002218047108003001a02240ab829d000a087c1138da519aa029440981b51c3a13ac05840a5805a193c30186470c02193400f81311b5204ac6b1818b1a7d00362f285e10d36022c8a5800d0381028e00892a3044a17942f0855f0c02028c0ab822509d608c411580a50a06039c15480b1199e152466e40b197861a2c37480b081cf37342a48e48816318040ab86030c0e10842d385650249029614d8ce7036e009c2d382a310261ac473140a38022089430080f105c200e40588dd4809b046432786470c9a339c6ca8d071c4237c40a0816304b10046008800b0006028a008c1cf0c8e193400884130816171c9c2804d036d)) (q (ReplayFast.packedGroup 6 0xd40198d45030a362a01ac0111aae06146cc4033800e00340198df3045208bc04840338c02180c08b85ab006206146a38545033a323a018c0071b1a36141b18545045e00cc2b640299aa606146ca4025800e0ef40128d4703263932012d269000e180430280290946052401240298c8e193c283802500224e1493480070c0208a4010815704c23e0c319876d0d4601346a984791cd1009669f81931c3d00460038011045e001c00686470c9a0ef42e883bb0022052401480250c9e180c2f285e10c021814303873f003e382c6d88031010a026c943826507fe532c6834031800e0034323864d077a174401486030c0200440a485e50776178439f801f045237547278e4506c600c401288a91cc636c43028607105a09d48029287011a0f8472d4029802200d400380510c0a00dc0144051800e004411480250c9e17942f086470c02193412c83bd07761cfc0338156806b052400340258022001c01281430146001c0088025012a050c02880350c0e39a40ca8e391c9e03cc9348d5308f2097a028c58b24c60654840404d800e0eec0038143032e014400686030bca178432386010c9a0ef42e8873f003e04a408b40358022001c012809519850096302858b0c9e181c01284cd006a02f4026907f001e031c0bd90f30051013600880070072018c69740358022001c3028607029200d4a7280a9005100d6323864d0c9e181c10682588053004400385e10bd21b5c5788d2e804b004400386010c0a00940148149094649a401b8d0f03123492014c06d0c9e00943028011000e003430185e50bc2191c300864d077a0eec0a484a30ba249a439f80e9003e00a471c402d805e208c96b4025800e193c32383bd0a0d0046003800d0c0e37cc71083bd2a8a013470e400f80c6001e0078011000e0034323864d2a8a4dec20685750b91003e2f285e1004a157c300800f1c5636fc0aa8e38801f17a400785e1004a0044243830903f1003e0088007001e10cc00686470c9a094c2e44025804a003c0168007001e10dc008840d001a191c32684950b9215d469781fc805b001c21992a500210096003800f086e00442068217011500460128011001e001c2d3800d0c8e1804302864d086e0edc2e4802d1c86365c34486c9006a49a46a7935f028e06146c94035801a381c4ef8e351cda536c6c9402d801a193432385c9076e10dc2d386010c0a00b49af847124d2277c01a8df902ce37ea01ac035032a059c71440359c82058448a402d827a051c0c981891a5900960078007004a00b46c28437001a191c32685c913be061c707402d801e536c012d2691c3e34fc01284791c290096003800f0022009408c83b71c2a255c70940258c0218149af401199c600440c98cc68023338c006800f000e191c32684370b92277c0ca8cd6801f001c0069544800f024c00781470126003c0038311023202bc04180690016009410e825506ba0042012d5491b21004602d86890d920a5a007c0af000e020c03480250022181c01685af001e3652016c0891b21004601280af000e020c03486050c0e00440168d911a46463c0548d4d023e01aa016c64f0c8e181432686070b5e365412c918f015206146a94011801a004411b40258126020c0348011000e18043028607005a37340128d2301ea02040ae81711b5e19bc6824025804a001c01686030c02007c7314025800e00440168dcd0126020c29f80350102009469140818c06181430380f503de05740b88255011e3412016c0110bca17842af8080804b180401281f70059020603480af0b5a16bc04980830022193c32386050c9a181c6ea8e6f012e1a0cac680571a0e00940408258812f025c7348195031e38e46b9819313de354a04bd101082a34bc1708e27250a37ba049c00d002208ea047c0230ead020e04180ae811b06e430186010c0a181c1668a5114ae4334aa08a590186158c52f834b25f9020e034800719c216bc673408182e203d2034c00d000e380c6698069001a37cc09e8d3b028e06146c0406980d602043428dc7001a193c08c8df300d2345c090811d1b0234ec041808d011e03cc6fa81951c0e06b427c93ca811b193c0bf806c810700344f790f31bea065470340698232003430186050c0e4cb407a815d010633ec0118d4900d237e41ef892681070464302860701ea0034a0c81710152360408f8d3a8103003430186050c0e365c6fc8bc32b1a015c02d8da319f6009408c8d171be607bc99680f500ee249a01ac011000e33846e686bd1b5d00460088007001a180c30086070106380c73180350006024c04081d919520a545eb4081801a001c04680110c0618040418e63012e024c5e186890d92088470186050c9a181c04e827b04ea332c1248311010238c469186b501ea05c46c84097800e3874041c011012e026412a81cd001a180c3008607013600d400180831b4616bc98e408380060cbc041409b801a382c6d882571bdd026604d8097001a023400886030c02181432686070132332c124831105ee027c01a8003013a020408b827b014a16bc0508be91a22369c1ad930f02e235e2052c00d0c0a345c69d930f02e2047c6c040a197861a2436485af0531027e71c81911aa5026600680110c9a025c13a809d0132023204ec6030c02000c4fa4099801a382c6d880990b3639ba04dc0110c0e20140068df30b5a) (ReplayFast.packedGroup 6 0x127400f800300460c4c18c81150006008c118831901264a8c02540019e763ce473d800129f63c72000cf3b1e72000401182211e2e009c02b86830d0a1a1c35480910a7e08540ee85ab1e7a01c48928f208123000c01182211e2e0c4c05d8ccb064e03e4790400180461d0436e91010d16015c000802722f63c5c1108f1c811f000c30f8225244900ee0018023062600ec00480888077000c04b80950076002404780231e623dcc04884eb0232047408d8eb128ae3f1204bc097012a002404780990112008c829813d2121026601184d10092015204bc003011e13ac011813506320024477803b011e025c8664095812a000a04bc09711d606840648f10812f0024474403b800600ec04ac02306260d3a01dc00300460c4c0048093023203d405e808f00460254024808900aa3dcc04b8da900763f140c0811f1d61025e00480890046024c08c80f5011e02f404a804900aa3dcc0c58f92812b074c0d3409380060024011809186324332047c009011b021496b4089a96e51ca02ac00306260c640eb909100a9021e03190cc8047018c011806a80c7128400140238012021c75483bf00463eec09087e700b23c9a011c003205a40e4031854520761524002828d0a7e127424c8089023252040f280a72936008c92d8f6880c7000c24e80870932022481690391d52018c29280110e821b7487c868b222d022600480871d5204640d880f51f76048479340638006021c1df8009093a124c754811900463da402c8f2702423eeca40947523720454143925b206e002cab780628047000c0ae808709320024754811901fa047c6418fbb02e24cb48728eef07be008c6b08056810f021c7dd8089030a3da2044c003092604640438fbb29da060c7c740878006127408c9456810b127400140838626000a03ec0d100f901b62c8806c80eb01d40ed8eaa810306bc96b407d801206c40cd80f51e1501ee53b8a4b1542018450f4079985e316c5ea8a91040632aa03bc4cf09a229ea03acf29010e1ffa036c61522e645a2034d0bf218d018e13084db18d9015611a8054808b07a4022406189aa0d0c059405b894a056a02ac4b5048d012625f8246807318fc12340338c32015200fc4930005006e24c800280270424001c0090006067a008c0030add002e2018246800701fc03a827900da002c0e3876d0e5e1d943848735007200cc001844d048e112c21d807f0992006c0ea8011000617f401981d51e86372a008c00b038e1d943a380330006113412385fd0bf217d42f7801100fe14348df823f0092004a00dd1c50a620de407681031d920cb405e84970035004e1fe82130025006e0d48bc9099e007a001c00b006601b4075803300da0184a8280bd01be01ec24b848b0006071c3b180091b96143400d805b05920cb40d4860f0cea111412381110f2e514c03c405b80664b5c02d81f1148d016e0e3876d0d4600e40d28e970326048a00dc039038e1d9439a800900b600cc03f84971b9647f403d876d0e5e1dac33d8747002214fc7bf801b25ae20142c082a728023d4411f8a491c760f84850401b838e1d943a380390ed619ec0088735001200cc03f848b0006125c6e591fd1efe0e0c1be825505920c9c196922f0352112409c8805056e160415383e122de006c0ca80c080c300e40e387650e6a0de400491fd1b95016e005801103aa01fc019806d099235fc24580090072071c3b2876d0e6a1a8c29585310a22143c1bc8383021a541424d9453092e01ec05e82611d92090c738812901fe4612001c0090066000c00581c70eca1cd429891c502060de4764832d017a0cd4a82893a806700cc0054011802205aa019c00902ee004603080630016071c3b2803900fe161c31684cb00ee00448bb817f00b607540698033085a40141bc953a80b7132c03b817f0b0e03140198da11bc90046008805b0016071c3b28063019602f424a832d035245a40d34067819e069a031c00b038e1d943a3803900fe018402d83270e6a018c30580bf1a19018e02d800b038e1d9403f8061064e01ac00887470e6a00e45a280cf1ae202fc5bf4061a55e016e004800b038e1d9439a810303aa1d1c519807f0a1a00e48fe837907f24aa201ac5f5006901462598246809b001ca724037865a053a003c0070a4500d6003816e8067001c0304013800e004a018c00701b500a6003908c804b001ca414021800e17fa00fc4ab277613c2008c011001601f2008c009255200441ca842d200a01fa008c151092e004400ec0090271004624b8011093200741278246803b01f424581c70eda1cbc3b287470e6a00e41ca8009094a2634802801d025e1064a29807b04c242843068baf017e2eaa008c0090b0e2632007c6230c79003621e80d5243d001e008800d0c8e19342e4800f000e007c1178020803f004400393850276193c30186470c0218143268e21003e00dc0984021800e0eec0088021004a39ba010c011000e4e141dd83bd0276003430186010c0a007c11480370042057c68886691a3d00960038e4f1c8a36c411487451ba9003e0128011000e003430186470c0219342e49385077a0eec007803309d6123c27c8029022e00d402885ab009a00c46c54051801a180c3008d3b1bf604b42a28156809b001c0c28d3f1a8e35341148d031a6500ce003800f0776515c0089385001a193432385c90052))) (q (q (ReplayFast.packedGroup 6 0x1940d384f30e56032c004916f00760cb40d4921f0169003e00180110052000c0a3948128ea012c2f983511c36157c9e982291365002e0018147009614642ca808504de07ec0f5809d280e190c328800b28ae000c04780450a960efa005c02500424f92003c08300050016042801b005d000e042800b000a086c001956f21ee002c02b955480070014003800b00c6007c00d80030c96044c10d93750f7e0daa003c0050086002c004806326ee007c00d83bd077606c403e80f50046001c007836512de4b0401b8f2b0b520102007cfb3045a04fa003c00901ea06c400b4005803e018c0278047006600140038f55030a04fa003c0470016015c04c8027000e0ef402f82230046435406c8d430056098400a80e50b5202ba003c02703aa002c04a864b0c82015c02780470132006c0028525001208ec103800f18e604dc0039418801f002407a807d07d6003c39980dc804f002c04a864b0c82013c00d80050a4a087c1168035005a002c02b8009007e31cc0138030809f00cc88f9457077d011e019804729da00b4005801b0012025432580ef28f9011ea6d8133077d010619681a922ea069a016c00b00ae026400d8005001203d403e800f0aca3cac00d800b00ae0264004807d000a03d400785650362031c7df8009005a069c070940c8067002c02b80990036001400483790776000c325803300b21efc0d8807d001e15947df8ead1e56059495a812103662082007c1b1001212f400740338016017400583bb001200cca3a8041058a07fc09b40418016015c0e540338016000c32483bb076e006c002852500ae011c028804f06da010403986210065010600580030c960ea4ab8804103be08f2028c3bb003600240d883eb0411013e023800b0006192c1dd93cb009e520409b404f8036002c001864b0c920edc002852509ce022c028806f0692016a023c00b00ae006c0048c57015a00ce1a88302800b00740198005014200240238015054a028400d80090fc2013c0d38be30b26079a027c4d500120c940d284f10e56032c5a0921f1469011e00d801d006600140508009008e01ac02781a500a628cc196804f834e079c2c792f2808f0024866800b000a000c324801d014200245318a4f153a06942cd8a330b1a3f040d8804f207e072438d4033816206a2002c009008e001400d800b00ae026403a8009099a013c053942d001201b401993fb0b221dec7e080cb038601a4070889480d3487c0d34005801200145a384d52711001600d8009000a230c6468bd907722a54034921e80db00bc457808100da3222019c079117d00160058075205e186402b80990006074481e864b000a151481f8657051a168c0f28fbd07d205e47b5847700660abc06c830280eb00241308a8f190e2f4465088bb0406006c616400b803e018c0054027824e08ea005c1150015006630a843d09aa42e200bc3e902b1002e005801703ea01fa00bc00b013e01d423880a1010a0024031801b11a6026c3248585004e17b429c839f077608f400b834f074609c400c872109ce02ac0a98e2e8137002c04f93a1048a14f203ac075001602cc04d86490a3214d404280a10012007c98083b7004631bc196941325ad02ce00f800b00120cb44c9834103ea07b4122400b80c6002a044c9930662024c02488f0810f0124049400b803e002a007c1a31e15002e042801b001e002c004806b010e02240d481a701665294910816881674b5c5e38bc50a160032044c009010a041c007808700c202c2043c0850036003c0058009010e022408380850016003c00d8089125a00241968a1b1422052c03d408983522b2c5638ac30296069a043c01b001e0214004808703522b0c0d38a0d03ce0ccc2c580971345021e007808500120cb496b8a13034a02248b2400f801e002404380a9864a28e2043c32d001f003c03ac01f0351003e00780631111003e567800b00122f845278bd90a16003400d81a68017002400594930016002403a801f016602a436381a5010a018c0828f4b014a3d8c1968009001d002e03a801b003e02cc0058087016300240cc4087834a4594439800904060222005c0750016006c00f80b3008600240d3808703522b2c910807a810f006c0d3801f0352079c21e84d50356163c043841924462b22043c0090036018c00f8085004616a4058903d1206035c02780fa80eb0024043400b8012021402180b3003e018c00d80650046513ca0392a5077a0edc035938700ea3a9400580b7001d002e73a800907d619542688eaf00161bfc8c7823c816f0cb412840b5835221fc43a83810169019605b841b00ca02ee20d80b901760cb45ca40bb82ea0cb40d49221034d02e65298a5f141e018451d40b7816e01ec86640b78fc202dc5658ae90496080c56e40b7865a06a40d39221110902d68868c128167021400e40b1803e113c0d440af8b5a405a055c65103bd02a6004832d14f5029e869914c814b1d540da4021817202dc01040a38112003e85b8a4e8007003c00140a1814e000a04fc24d0005010e0218002813b537c001409ba3b2000a04cd0d10005025e15d8002812b4db40014093a27a000a048d36f000501c631c800280af188c001404b8c3e000a013c63d0005004631d800280033cec79c80271e4600040118229045e3c7478b854912561ae436e80110a4e0eec79b40278006) (ReplayFast.packedGroup 4 0x69c527800d03510016042800700090036a88811b22c9001696b8a21141a06948b2801f14250006042801300020024001c007014500060008007069d000600d80010026002400e92d7000e004408c800b001a007c03d8003000a06946c48fc70052003c05d8fc9019a3f12007c5ab0b52003a002c017149d000e00d932d000a51d4a408173028a41ac014804d280e4392000cd1d0026002400e92d7000e004408c800b0052007c03d80b90042106c02480010006501c1de8f011e1a047c73b4021a5ae01dc1058f32803b006c96b811901ea06c478681a5034223aa00bc01b034e021496b801f0352079c2c78a32802b00240038a0d020a06a2008c009003e004c008800701ae004c4c9899f002601840464013865a004c00381008027006c19681a7003e06a4082861d087a4a4434f87150246062423e4011931e0ca40b4400f834a1404850400380aa000a006c0710005002e0088002800b000c0a38005010a06c2002c085001226340018147003e002c0028003001e132c005800d0026051c004801b003e020c0cb8014801b000c0a3911e800b000c0418009000a219c96b953327120cb45e48ac30a1a0032007c00300fe003c0088083028e029400b858101260a9c17540178006007c0a3808300fe003c004800b0036065ca03801d002b)) (q (ReplayFast.packedGroup 3 0xc006801b003e06a40d38c130e0e032c38e800f17162f3c9998bc8801f002c9b4906f172a0f145f3400d8036002c00f81a90fc602140d38007070209445c5936900c6032c90f8874800f0034000801f010a02a40068063219a4b5c0d280072856003c01e834322c6134401c8088801f006c0068063219a4b5c00380611422079c197858b012e262a006c08d003600145228063219a069c006838114760004048801f0b16293c0f381a8801b018c8668a4f003e006c0d381a9002a0062002c0a10001000e01c80868003018c03580090036000c03380008007000c00f80050002021496b800d0ede0184054400d8036) (q (ReplayFast.packedGroup 1 0x14003832d0002000c4c6800b2a71000e000800700064d6c0018085000e160400680e30036002c00f81a9034e304c065936925c9000e042898d0b02) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31410 : (runProg 6 (evenMask 217) (s31410,get4 s31410 0) p31410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31410 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4630,(R Z7621 u116 116),(R u1 Z6 1)⟩,⟨Z909,(R Z5307 u117 117),Z909,Z909⟩,⟨Z1972,Z5740,Z1972,Z1972⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6512,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4833 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5394,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2214 u44 44),(R (R Z5834 u117 117) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3341,Z6751,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z499 15),(R Z4952 u93 93),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1389,(R Z5498 u127 127),Z1389,Z1389⟩,⟨(R u108 Z2497 108),Z6068,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3690,Z7044,Z3690,Z3690⟩⟩,⟨⟨(R Z704 u94 94),(R Z5052 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,(R Z5584 u93 93),Z1729,Z1729⟩,⟨(R u126 Z2813 126),Z6306,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3885,(R Z7277 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,Z4742,(R Z7736 u28 28),Z35⟩,⟨(R u84 Z998 84),(R Z5326 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z5757 u117 117),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨(R u121 Z3047 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,Z4868,Z387,Z387⟩,⟨Z1212,(R Z5416 u127 127),Z1212,Z1212⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5856 u127 127),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3434,(R Z6816 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z557,(R Z4972 u93 93),Z557,Z557⟩,⟨Z1461,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z6142 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z7113,Z3737,Z3737⟩⟩,⟨⟨Z771,(R Z5208 u93 93),Z771,Z771⟩,⟨Z1755,(R Z5614 u96 96),Z1755,Z1755⟩,⟨(R (R Z2875 u117 117) u127 127),Z6356,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4226,(R Z7413 u28 28),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4785 u93 93),(R (R Z7768 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z1032,(R Z5344 u96 96),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z5786,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3195 126),(R Z6602 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z443,Z4892,Z443,Z443⟩,⟨(R u121 Z1271 121),(R Z5435 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),(R Z5872 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4990 u96 96) u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1557,(R Z5548 u93 93),Z1557,Z1557⟩,⟨Z2616,(R Z6196 u28 28),Z2616,Z2616⟩,⟨Z3793,(R Z7178 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R u1 Z827 1),(R Z5236 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z5630 u96 96),Z1871,Z1871⟩,⟨Z2914,Z6416,Z2914,Z2914⟩,⟨Z4362,(R Z7452 u28 28),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4812 u127 127),(R Z7824 u99 99),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u30 Z1084 30),Z5375,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5808,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z6680,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z476,(R Z4933 u117 117),Z476,Z476⟩,⟨Z1341,(R Z5472 u127 127),Z1341,Z1341⟩,⟨(R Z2449 u79 79),Z6010,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3619,(R Z6957 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z657,Z5026,Z657,Z657⟩,⟨Z1659,(R Z5567 u93 93),Z1659,Z1659⟩,⟨(R (R Z2664 u99 99) u116 116),Z6252,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3854,(R Z7225 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z887 u20 20),Z5278,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,(R (R Z5646 u96 96) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R Z6456 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4454 u96 96) u117 117),(R Z7568 u28 28),(R (R Z4454 u96 96) u117 117),(R (R Z4454 u96 96) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4666,Z7631,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z932,(R Z5312 u127 127),Z932,Z932⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4837 u96 96) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5400,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2241 u99 99),Z5840,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3357,Z6761,Z3357,Z3357⟩⟩,⟨⟨Z522,Z4957,Z522,Z522⟩,⟨Z1393,(R Z5502 u127 127),Z1393,Z1393⟩,⟨Z2507,(R Z6096 u116 116),Z2507,Z2507⟩,⟨Z3708,Z7069,Z3708,Z3708⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5056 u127 127),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R Z1735 u36 36),(R Z5599 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2821 u117 117),Z6316,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z3998 u96 96),(R Z7292 u116 116),(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4747 u117 117),(R Z7742 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z5331 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z2062 100),Z5766,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z3060 121),Z6570,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4875 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5421 u93 93),Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),Z5860,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,(R Z6843 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4977 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5532 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6164 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3758,(R Z7134 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z797,(R Z5221 u127 127),Z797,Z797⟩,⟨Z1763,(R Z5618 u96 96),Z1763,Z1763⟩,⟨Z2884,Z6368,Z2884,Z2884⟩,⟨Z4274,Z7418,Z4274,Z4274⟩⟩⟩,⟨⟨⟨Z87,Z4792,(R Z7774 u116 116),Z87⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R Z5348 u96 96) u117 117),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u57 Z2099 57),Z5791,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3201 126),(R Z6634 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z453,(R Z4899 u117 117),Z453,Z453⟩,⟨(R u30 Z1293 30),(R (R Z5439 u96 96) u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2393 126),Z5964,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨(R u108 Z592 108),Z5009,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u15 Z1569 15),(R Z5552 u93 93),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2623,(R Z6208 u99 99),Z2623,Z2623⟩,⟨Z3805,Z7189,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),(R Z5241 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5634 u96 96) u117 117),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R Z2926 u116 116),Z6426,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4386 u93 93),Z7460,(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4820 u93 93),(R Z7842 u116 116),(R (R Z269 u5 5) u8 8)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5815 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R Z6702 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z483,(R Z4938 u93 93),Z483,Z483⟩,⟨(R Z1363 u28 28),Z5478,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6030,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3641,(R Z6992 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z679,Z5037,Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5572 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6264,Z2671,Z2671⟩,⟨Z3861,(R Z7252 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u84 Z894 84),Z5283,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5650 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6472,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4546,(R (R Z7590 u28 28) u99 99),Z4546,Z4546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4706 u127 127),Z7655,(R u65 Z23 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5317,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2018 71),(R (R Z5749 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z6536 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4855 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,Z5405,Z1177,Z1177⟩,⟨(R u108 Z2274 108),Z5845,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3375,Z6784,Z3375,Z3375⟩⟩,⟨⟨(R Z541 u79 79),(R Z4962 u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u84 Z1428 84),(R Z5508 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2516 57),Z6114,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3715,Z7077,Z3715,Z3715⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5198,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1744,(R (R Z5604 u96 96) u117 117),Z1744,Z1744⟩,⟨Z2830,Z6330,Z2830,Z2830⟩,⟨Z4042,(R (R Z7360 u28 28) u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4770 u93 93),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),(R Z5335 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2070,Z5777,Z2070,Z2070⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6582,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5425 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z5864 u117 117),Z2336,Z2336⟩,⟨Z3498,Z6851,Z3498,Z3498⟩⟩,⟨⟨(R u108 Z576 108),(R Z4982 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5538 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6178,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3763,Z7140,Z3763,Z3763⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5226 u93 93),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5622 u96 96),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6394 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4306,Z7425,Z4306,Z4306⟩⟩⟩,⟨⟨⟨Z141,Z4796,Z7784,Z141⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5363,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5797,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R (R Z6648 u99 99) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨Z1317,Z5454,Z1317,Z1317⟩,⟨Z2404,Z5984,Z2404,Z2404⟩,⟨Z3572,Z6896,Z3572,Z3572⟩⟩,⟨⟨Z632,(R Z5017 u117 117),Z632,Z632⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5557 u93 93),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2634,Z6224,Z2634,Z2634⟩,⟨Z3826,Z7199,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z856 65),(R Z5245 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R Z5638 u96 96),Z1902,Z1902⟩,⟨(R Z2930 u116 116),Z6438,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R (R Z4418 u93 93) u127 127),(R Z7520 u116 116),(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨Z290,(R Z4824 u93 93),Z290,Z290⟩,⟨Z1118,Z5383,Z1118,Z1118⟩,⟨Z2189,Z5820,Z2189,Z2189⟩,⟨Z3322,Z6713,Z3322,Z3322⟩⟩,⟨⟨Z487,Z4943,Z487,Z487⟩,⟨Z1367,(R Z5487 u127 127),Z1367,Z1367⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6042,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3647,(R (R Z6999 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨(R u65 Z1695 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6284,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3866,(R Z7258 u99 99),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z901 84),Z5293,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R Z6488 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4582,(R (R Z7595 u28 28) u116 116),Z4582,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4735,Z7704,(R u65 Z31 65)⟩,⟨(R u84 Z950 84),Z5321,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,Z5753,Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R Z6546 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4864 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5409,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5852 u127 127),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3415,(R Z6791 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z546,(R Z4968 u93 93),Z546,Z546⟩,⟨(R u84 Z1440 84),(R (R Z5513 u93 93) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2535 121),(R Z6130 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R Z7097 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z759 15),Z5203,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1751 100),(R Z5610 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2858,Z6346,Z2858,Z2858⟩,⟨Z4086,(R Z7401 u28 28),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4779,(R (R Z7761 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5339 u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2080,(R Z5782 u127 127),Z2080,Z2080⟩,⟨(R u108 Z3107 108),(R Z6594 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4888 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R Z5429 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2346,(R Z5868 u127 127),Z2346,Z2346⟩,⟨Z3506,Z6884,Z3506,Z3506⟩⟩,⟨⟨Z580,(R Z4986 u96 96),Z580,Z580⟩,⟨(R u30 Z1521 30),(R Z5542 u93 93),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2610 u116 116),Z6188,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3780,(R Z7153 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5231 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),(R Z5626 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2907,Z6408,Z2907,Z2907⟩,⟨Z4330,(R (R Z7446 u28 28) u99 99),Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R Z4800 u96 96),Z7795,(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u30 Z1078 30),Z5368,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6656,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z467,Z4927,Z467,Z467⟩,⟨(R Z1337 u94 94),Z5468,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u15 Z2411 15),Z5996,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3591,Z6904,Z3591,Z3591⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5022,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u30 Z1609 30),(R (R Z5562 u93 93) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6232,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3833,(R Z7217 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z882,Z5271,Z882,Z882⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5642 u96 96) u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z2945 57),Z6446,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4438 u96 96),(R Z7532 u99 99),(R Z4438 u96 96),(R Z4438 u96 96)⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4829 u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1127 u94 94),Z5388,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z5829,Z2207,Z2207⟩,⟨Z3333,(R Z6741 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z491,(R Z4948 u117 117),Z491,Z491⟩,⟨Z1379,(R Z5493 u127 127),Z1379,Z1379⟩,⟨(R u108 Z2487 108),Z6056,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3663,Z7008,Z3663,Z3663⟩⟩,⟨⟨(R Z699 u94 94),Z5048,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,(R (R Z5580 u93 93) u127 127),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z6294,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,Z7269,Z3881,Z3881⟩⟩,⟨⟨(R u84 Z905 84),(R Z5303 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1965,Z5723,Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4610,Z7604,Z4610,Z4610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4650,Z7622,(R u1 Z7 1)⟩,⟨Z910,(R (R Z5309 u117 117) u127 127),Z910,Z910⟩,⟨Z1973,Z5741,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6514,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4834 u96 96) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5396 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2219 108),(R Z5836 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3351,(R Z6754 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z500 15),(R Z4953 u96 96),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1390,(R Z5499 u117 117),Z1390,Z1390⟩,⟨(R u108 Z2498 108),(R Z6076 u99 99),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3691,Z7048,Z3691,Z3691⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5053 u117 117) u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1731,(R (R Z5585 u93 93) u127 127),Z1731,Z1731⟩,⟨(R u126 Z2815 126),Z6308,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3986,Z7280,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4744,(R Z7738 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R (R Z5327 u93 93) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z2057 100),Z5758,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3048 121),(R (R Z6564 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4869,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R Z5417 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2291 108),(R Z5857 u117 117),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3437,(R Z6839 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4973 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1473 u61 61),(R (R Z5518 u93 93) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2556 u117 117),Z6150,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,Z7123,Z3738,Z3738⟩⟩,⟨⟨Z774,(R Z5209 u96 96),Z774,Z774⟩,⟨Z1756,(R Z5615 u96 96),Z1756,Z1756⟩,⟨(R Z2876 u127 127),Z6358,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4246,Z7415,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4786 u96 96),(R Z7769 u99 99),(R u65 Z69 65)⟩,⟨Z1041,(R Z5345 u96 96),Z1041,Z1041⟩,⟨(R u57 Z2093 57),(R Z5787 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3197 126),Z6618,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z444,(R Z4893 u127 127),Z444,Z444⟩,⟨(R u121 Z1276 121),(R Z5436 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),Z5956,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,Z6889,Z3545,Z3545⟩⟩,⟨⟨Z589,Z5003,Z589,Z589⟩,⟨Z1560,(R Z5549 u93 93),Z1560,Z1560⟩,⟨Z2617,Z6200,Z2617,Z2617⟩,⟨Z3799,Z7179,Z3799,Z3799⟩⟩,⟨⟨(R u1 Z828 1),(R Z5237 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,(R (R Z5631 u96 96) u127 127),Z1876,Z1876⟩,⟨Z2920,Z6418,Z2920,Z2920⟩,⟨(R Z4366 u127 127),Z7453,(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4813 u93 93) u96 96),(R (R Z7830 u99 99) u116 116),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u30 Z1087 30),Z5376,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5809,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3304 126),(R Z6682 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z478,Z4934,Z478,Z478⟩,⟨Z1358,Z5475,Z1358,Z1358⟩,⟨(R (R Z2450 u79 79) u127 127),Z6018,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3620,(R Z6961 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z663,(R Z5028 u127 127),Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),(R Z6254 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3858,(R Z7248 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z888 u20 20),Z5279,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1928,(R (R Z5647 u96 96) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4458 u96 96),(R Z7578 u28 28),(R Z4458 u96 96),(R Z4458 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4670 u127 127),(R Z7641 u116 116),(R u65 Z19 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5313 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2007 71),(R Z5746 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z6526 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4849,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5841,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3359,(R Z6762 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z529,Z4959,Z529,Z529⟩,⟨(R u84 Z1422 84),(R Z5503 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z6102,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R Z7072 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5193,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u100 Z1739 100),(R Z5601 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2825,Z6318,Z2825,Z2825⟩,⟨Z4010,(R Z7322 u28 28),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4748,(R Z7743 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R Z5332 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z2067 100),Z5769,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z3069 u127 127),(R Z6574 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4876,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z5422 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5861 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,(R Z6845 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z573,(R (R Z4978 u93 93) u127 127),Z573,Z573⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5533 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6166,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3759,(R (R Z7135 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z799,(R (R Z5222 u93 93) u96 96),Z799,Z799⟩,⟨Z1779,(R Z5619 u96 96),Z1779,Z1779⟩,⟨Z2885,Z6370,Z2885,Z2885⟩,⟨Z4278,Z7420,Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4793,Z7775,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1050,(R Z5349 u96 96),Z1050,Z1050⟩,⟨(R u121 Z2112 121),Z5793,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3202 126),(R Z6636 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z454,Z4901,Z454,Z454⟩,⟨(R u30 Z1294 30),(R Z5440 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u126 Z2394 126),Z5968,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,Z6893,Z3551,Z3551⟩⟩,⟨⟨Z593,Z5010,Z593,Z593⟩,⟨(R u15 Z1572 15),(R Z5553 u93 93),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2626,Z6212,Z2626,Z2626⟩,⟨Z3806,(R Z7192 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),(R Z5242 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5635 u96 96),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R Z2927 u116 116),Z6428,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R Z4394 u93 93),(R Z7491 u28 28),(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4821 u93 93),(R Z7846 u116 116),(R (R Z270 u5 5) u8 8)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u108 Z2175 108),(R Z5816 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3319,Z6706,Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z4939 u96 96),Z484,Z484⟩,⟨(R Z1364 u28 28),Z5479,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3642,(R Z6993 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z680,(R Z5038 u117 117),Z680,Z680⟩,⟨(R u1 Z1675 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2677,(R Z6268 u99 99),Z2677,Z2677⟩,⟨Z3862,(R Z7254 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z895,Z5287,Z895,Z895⟩,⟨Z1951,(R (R Z5651 u96 96) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2954 121),Z6476,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4554,(R Z7591 u28 28),Z4554,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4714 u117 117),Z7659,(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5318,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),Z5750,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z6538 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4857,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5406,Z1182,Z1182⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5846 u127 127),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3378,(R Z6786 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z543,Z4963,Z543,Z543⟩,⟨(R u84 Z1429 84),(R (R Z5510 u93 93) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),Z6118,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z7079,Z3716,Z3716⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5199,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1746,(R Z5605 u96 96),Z1746,Z1746⟩,⟨Z2836,Z6338,Z2836,Z2836⟩,⟨(R Z4046 u127 127),Z7365,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4771 u96 96),(R (R Z7753 u28 28) u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2073 100),(R Z5779 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6584,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4885 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5426 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2342,(R (R Z5865 u117 117) u127 127),Z2342,Z2342⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩,⟨⟨Z577,(R Z4983 u96 96),Z577,Z577⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5539 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2596,Z6182,Z2596,Z2596⟩,⟨Z3775,Z7142,Z3775,Z3775⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5228 u93 93),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z5623 u96 96),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6396 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4310 u127 127),(R Z7434 u28 28),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4797,Z7788,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5364,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R Z5798 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6650 u99 99),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z461,(R Z4923 u93 93),Z461,Z461⟩,⟨Z1322,(R Z5460 u117 117),Z1322,Z1322⟩,⟨(R u15 Z2405 15),Z5986,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3574,Z6898,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5018,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5558 u93 93) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2635,(R Z6226 u116 116),Z2635,Z2635⟩,⟨Z3827,(R Z7200 u116 116),Z3827,Z3827⟩⟩,⟨⟨Z859,(R (R Z5246 u96 96) u127 127),Z859,Z859⟩,⟨Z1908,(R (R Z5639 u96 96) u117 117),Z1908,Z1908⟩,⟨(R u57 Z2939 57),Z6440,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4426 u96 96),(R Z7522 u28 28),(R Z4426 u96 96),(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4825 u93 93) u127 127),Z291,Z291⟩,⟨(R Z1123 u94 94),Z5384,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2200,Z5821,Z2200,Z2200⟩,⟨Z3323,Z6735,Z3323,Z3323⟩⟩,⟨⟨Z488,Z4945,Z488,Z488⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6046,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3649,Z7001,Z3649,Z3649⟩⟩,⟨⟨Z691,(R Z5043 u117 117),Z691,Z691⟩,⟨(R u65 Z1703 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2732,(R Z6286 u116 116),Z2732,Z2732⟩,⟨Z3868,Z7260,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z902 84),Z5298,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R u121 Z2958 121),(R Z6494 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4586 u127 127),(R Z7596 u28 28),(R Z4586 u127 127),(R Z4586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4736,(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5322,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R Z6548 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4865,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5410,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5853 u117 117),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3417,(R Z6808 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z547,(R Z4969 u93 93),Z547,Z547⟩,⟨(R Z1443 u96 96),(R (R Z5514 u93 93) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2541 121),(R Z6132 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3724,Z7098,Z3724,Z3724⟩⟩,⟨⟨(R u15 Z764 15),Z5205,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1752 100),(R Z5611 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6348,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4094,Z7402,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4780 u117 117),(R Z7762 u28 28),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5341 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2083,(R Z5783 u117 117),Z2083,Z2083⟩,⟨(R u108 Z3116 108),(R Z6596 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z436,Z4889,Z436,Z436⟩,⟨Z1256,(R Z5432 u96 96),Z1256,Z1256⟩,⟨(R u126 Z2380 126),(R Z5869 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z6885,Z3517,Z3517⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4987 u96 96) u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1553,(R Z5545 u93 93),Z1553,Z1553⟩,⟨Z2611,Z6190,Z2611,Z2611⟩,⟨Z3782,(R Z7165 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z817 1),(R Z5232 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5627 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2908,(R Z6410 u28 28),Z2908,Z2908⟩,⟨Z4334,(R Z7448 u28 28),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),Z4802,(R Z7796 u116 116),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1079,Z5370,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z5804,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6666 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z469,Z4928,Z469,Z469⟩,⟨Z1338,(R Z5469 u117 117),Z1338,Z1338⟩,⟨Z2413,Z5998,Z2413,Z2413⟩,⟨Z3602,(R Z6907 u28 28),Z3602,Z3602⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5023,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1614,(R Z5563 u93 93),Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6236,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3835,(R Z7220 u99 99),Z3835,Z3835⟩⟩,⟨⟨Z884,(R Z5273 u117 117),Z884,Z884⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5643 u96 96) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2946 57),Z6450,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4442 u96 96),Z7536,(R Z4442 u96 96),(R Z4442 u96 96)⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4830 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1128 u94 94),(R Z5389 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2210 u44 44),(R Z5831 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3335,Z6743,Z3335,Z3335⟩⟩,⟨⟨Z492,Z4949,Z492,Z492⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2489,Z6058,Z2489,Z2489⟩,⟨Z3665,Z7038,Z3665,Z3665⟩⟩,⟨⟨(R Z701 u94 94),Z5049,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1717,(R (R Z5581 u93 93) u117 117),Z1717,Z1717⟩,⟨(R (R Z2744 u54 54) u61 61),Z6298,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,(R Z7273 u99 99),Z3882,Z3882⟩⟩,⟨⟨(R u84 Z906 84),Z5304,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1966,(R Z5731 u127 127),Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R Z6506 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4614,(R Z7612 u99 99),Z4614,Z4614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4654,Z7624,(R u1 Z16 1)⟩,⟨Z915,Z5310,Z915,Z915⟩,⟨Z1974,(R Z5743 u117 117),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6516,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4835 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5397,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2221 108),(R Z5837 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3352,Z6755,Z3352,Z3352⟩⟩,⟨⟨Z503,Z4955,Z503,Z503⟩,⟨Z1391,Z5500,Z1391,Z1391⟩,⟨(R u108 Z2499 108),Z6082,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3696,Z7050,Z3696,Z3696⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5054,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1732,(R (R Z5586 u93 93) u127 127),Z1732,Z1732⟩,⟨(R u126 Z2816 126),(R Z6310 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3990,Z7284,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4745,(R (R Z7739 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z5329 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2059,Z5759,Z2059,Z2059⟩,⟨(R u121 Z3058 121),(R Z6566 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4870,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R (R Z5418 u93 93) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,(R Z5858 u117 117),Z2295,Z2295⟩,⟨Z3439,(R Z6840 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4975 u93 93) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5519 u93 93) u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2560,Z6158,Z2560,Z2560⟩,⟨Z3739,(R Z7128 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z777,Z5212,Z777,Z777⟩,⟨Z1757,(R (R Z5616 u96 96) u127 127),Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6362 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4258 u93 93),(R Z7416 u99 99),(R Z4258 u93 93),(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4788,Z7771,(R u65 Z70 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5346 u96 96),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2095 57),(R Z5788 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),(R Z6622 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z450,(R Z4894 u117 117),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5437 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),Z5958,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,Z6890,Z3546,Z3546⟩⟩,⟨⟨(R u108 Z590 108),Z5006,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u15 Z1565 15),(R (R Z5550 u93 93) u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2619,Z6202,Z2619,Z2619⟩,⟨Z3800,(R Z7181 u99 99),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z840 65),(R Z5238 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5632 u96 96),Z1879,Z1879⟩,⟨Z2924,(R Z6422 u99 99),Z2924,Z2924⟩,⟨(R (R Z4370 u93 93) u96 96),Z7456,(R (R Z4370 u93 93) u96 96),(R (R Z4370 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨Z247,(R Z4816 u93 93),(R Z7831 u99 99),Z247⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5810 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z6684 u116 116),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z480,Z4935,Z480,Z480⟩,⟨Z1361,Z5476,Z1361,Z1361⟩,⟨(R (R Z2451 u79 79) u127 127),Z6020,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3633,(R Z6980 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u30 Z664 30),Z5031,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1666 1),(R Z5569 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,(R Z6256 u28 28),Z2667,Z2667⟩,⟨Z3859,(R Z7249 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z891 84),Z5280,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,(R (R Z5648 u96 96) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z6464,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4462 u96 96),(R Z7588 u28 28),(R Z4462 u96 96),(R Z4462 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R Z7643 u28 28),(R u65 Z21 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5314 u96 96),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2012 71),(R Z5747 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4853,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5402 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2272 108),(R Z5842 u127 127),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3372,Z6780,Z3372,Z3372⟩⟩,⟨⟨Z535,Z4960,Z535,Z535⟩,⟨Z1423,(R Z5504 u117 117),Z1423,Z1423⟩,⟨(R u57 Z2512 57),Z6108,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z7073,Z3712,Z3712⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5194 u93 93),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u100 Z1740 100),(R Z5602 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2826,(R Z6322 u99 99),Z2826,Z2826⟩,⟨Z4014,Z7329,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4749,(R (R Z7749 u28 28) u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),(R Z5333 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z2068 100),Z5774,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3071,(R Z6576 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4882 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R Z5423 u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2325,(R Z5862 u127 127),Z2325,Z2325⟩,⟨Z3493,(R (R Z6846 u28 28) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z574,(R Z4980 u96 96),Z574,Z574⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5536 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2584 u58 58),Z6174,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3760,Z7137,Z3760,Z3760⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5224 u93 93),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R Z5620 u96 96),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨Z2888,(R Z6374 u99 99),Z2888,Z2888⟩,⟨Z4286,(R Z7421 u116 116),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4794,(R Z7779 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5350 u96 96),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),Z5794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),(R Z6642 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z455,(R Z4903 u127 127),Z455,Z455⟩,⟨(R u30 Z1305 30),(R Z5441 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,Z5974,Z2401,Z2401⟩,⟨Z3555,(R Z6894 u99 99),Z3555,Z3555⟩⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R Z5555 u93 93) u117 117),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2629,Z6214,Z2629,Z2629⟩,⟨Z3818,(R Z7195 u99 99),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5243 u96 96) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R Z5636 u96 96),Z1898,Z1898⟩,⟨Z2928,Z6430,Z2928,Z2928⟩,⟨(R Z4402 u93 93),Z7492,(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4822 u93 93) u117 117),(R Z7852 u116 116),Z287⟩,⟨Z1108,(R Z5381 u127 127),Z1108,Z1108⟩,⟨(R u108 Z2177 108),Z5817,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨Z485,Z4941,Z485,Z485⟩,⟨(R Z1365 u28 28),(R Z5480 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,Z6034,Z2463,Z2463⟩,⟨Z3644,(R Z6995 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z683,Z5039,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5574 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6272,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3863,(R (R Z7255 u28 28) u116 116),Z3863,Z3863⟩⟩,⟨⟨Z897,Z5290,Z897,Z897⟩,⟨Z1953,(R (R Z5652 u96 96) u127 127),Z1953,Z1953⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4562,(R Z7592 u28 28),Z4562,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4722,(R Z7688 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z5319,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2023 71),(R Z5751 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),(R (R Z6542 u28 28) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4862,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,(R Z5407 u127 127),Z1197,Z1197⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5848 u117 117),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3380,Z6788,Z3380,Z3380⟩⟩,⟨⟨(R Z544 u79 79),(R Z4965 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1434 84),(R (R Z5511 u93 93) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2522 57),Z6124,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3718,(R Z7080 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5200,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u100 Z1749 100),(R (R Z5607 u96 96) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2850 u23 23) u39 39),(R Z6342 u116 116),(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,⟨(R Z4066 u93 93),Z7367,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4774,(R Z7754 u28 28),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5337 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u100 Z2074 100),Z5780,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6590,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,Z5866,Z2344,Z2344⟩,⟨Z3501,Z6855,Z3501,Z3501⟩⟩,⟨⟨Z578,(R Z4984 u96 96),Z578,Z578⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5540 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2607 u116 116),Z6184,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3776,(R Z7143 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5229 u93 93),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5624 u96 96) u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6404,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4314 u93 93),(R Z7444 u28 28),(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R Z4798 u127 127),(R Z7789 u116 116),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨Z1076,Z5366,Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z5799,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z6652 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z462,(R Z4924 u96 96),Z462,Z462⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨Z2407,(R Z5990 u28 28),Z2407,Z2407⟩,⟨Z3575,(R Z6899 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5019,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5559 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2652,(R Z6228 u116 116),Z2652,Z2652⟩,⟨Z3829,(R Z7205 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨(R Z1919 u69 69),(R Z5640 u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2940 57),(R Z6442 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4430 u96 96),(R (R Z7529 u28 28) u116 116),(R Z4430 u96 96),(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨Z292,(R Z4827 u96 96),Z292,Z292⟩,⟨(R Z1124 u94 94),Z5385,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2202,(R Z5827 u127 127),Z2202,Z2202⟩,⟨Z3325,(R Z6738 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z489,Z4946,Z489,Z489⟩,⟨Z1373,(R Z5490 u117 117),Z1373,Z1373⟩,⟨(R u108 Z2485 108),Z6052,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3651,Z7006,Z3651,Z3651⟩⟩,⟨⟨Z693,Z5044,Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z5578 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6288 u116 116),Z2735,Z2735⟩,⟨Z3875,Z7262,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z903 84),Z5301,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1960,(R Z5721 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2959 121),Z6498,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4594,Z7597,Z4594,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4737 u93 93),(R (R Z7734 u28 28) u99 99),(R u65 Z33 65)⟩,⟨Z969,(R Z5323 u117 117),Z969,Z969⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z5755,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z3034 57),(R Z6550 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4866,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5411 u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5854,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3427,(R Z6811 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z4970 u93 93),Z548,Z548⟩,⟨(R u30 Z1449 30),(R (R Z5515 u93 93) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z7102,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z765 15),Z5206,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1753 100),(R Z5612 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6350,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4114,(R Z7404 u99 99),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4782,(R (R Z7766 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5342 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2086 57),(R Z5784 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u116 116),Z6598,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z440,(R Z4890 u117 117),Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5433 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),(R (R Z5870 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z6886,Z3519,Z3519⟩⟩,⟨⟨(R u108 Z582 108),(R Z4988 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1554,(R Z5546 u93 93),Z1554,Z1554⟩,⟨(R Z2612 u116 116),Z6192,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3784,Z7166,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),(R Z5233 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5628 u96 96) u117 117),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2912,(R Z6412 u28 28),Z2912,Z2912⟩,⟨Z4342,(R Z7450 u28 28),Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4806,(R (R Z7821 u99 99) u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u30 Z1081 30),Z5371,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2136,Z5805,Z2136,Z2136⟩,⟨(R Z3237 u61 61),(R Z6668 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z472,Z4931,Z472,Z472⟩,⟨(R Z1339 u94 94),Z5470,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2429,(R Z6002 u99 99),Z2429,Z2429⟩,⟨Z3613,(R Z6910 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z652,Z5024,Z652,Z652⟩,⟨(R u30 Z1620 30),(R (R Z5565 u93 93) u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6244,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3837,Z7222,Z3837,Z3837⟩⟩,⟨⟨(R Z885 u20 20),Z5275,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5644 u96 96),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4446 u96 96),(R Z7537 u116 116),(R Z4446 u96 96),(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4831 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),Z5390,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),(R Z5832 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z6745,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨Z1386,(R Z5495 u117 117),Z1386,Z1386⟩,⟨(R u108 Z2491 108),Z6060,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3672,Z7040,Z3672,Z3672⟩⟩,⟨⟨(R Z702 u94 94),(R Z5050 u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1718,(R (R Z5582 u93 93) u117 117),Z1718,Z1718⟩,⟨(R u126 Z2809 126),Z6302,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3883,(R Z7275 u99 99),Z3883,Z3883⟩⟩,⟨⟨Z907,Z5305,Z907,Z907⟩,⟨Z1969,Z5732,Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z6508 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4618 u127 127),(R Z7615 u99 99),(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4662,(R Z7630 u116 116),(R u1 Z17 1)⟩,⟨Z917,(R Z5311 u127 127),Z917,Z917⟩,⟨Z1975,Z5744,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6522,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4836 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5398,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2222 108),Z5838,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3353,Z6759,Z3353,Z3353⟩⟩,⟨⟨(R Z517 u3 3),Z4956,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨Z2504,(R Z6094 u116 116),Z2504,Z2504⟩,⟨Z3707,(R Z7051 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5055 u127 127),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R Z1734 u36 36),(R Z5598 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2818 126),Z6314,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3994 u93 93),(R Z7285 u116 116),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4746,(R Z7740 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z5330 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z2061 100),Z5761,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3059 121),(R Z6568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4874,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z5420 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,(R (R Z5859 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3488,(R (R Z6841 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4976 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2576,(R Z6162 u116 116),Z2576,Z2576⟩,⟨Z3756,(R Z7132 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z795,(R Z5218 u117 117),Z795,Z795⟩,⟨Z1758,(R Z5617 u96 96),Z1758,Z1758⟩,⟨Z2878,Z6366,Z2878,Z2878⟩,⟨(R Z4262 u96 96),Z7417,(R Z4262 u96 96),(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4789,Z7773,(R u65 Z71 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5347 u96 96),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u57 Z2097 57),Z5790,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3200 126),(R Z6632 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z452,Z4895,Z452,Z452⟩,⟨Z1288,(R Z5438 u96 96),Z1288,Z1288⟩,⟨(R u126 Z2391 126),Z5962,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,(R Z6891 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u108 Z591 108),Z5007,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1566,(R Z5551 u93 93),Z1566,Z1566⟩,⟨Z2620,(R Z6206 u99 99),Z2620,Z2620⟩,⟨Z3803,Z7185,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),(R Z5240 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5633 u96 96),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R Z2925 u116 116),(R Z6424 u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4382 u93 93),(R Z7459 u116 116),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4819 u93 93),(R (R Z7832 u99 99) u116 116),(R (R Z268 u5 5) u8 8)⟩,⟨(R u30 Z1090 30),(R Z5378 u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5812 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z6688,Z3317,Z3317⟩⟩,⟨⟨Z482,Z4937,Z482,Z482⟩,⟨(R Z1362 u28 28),(R Z5477 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6022 u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3635,(R Z6990 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u30 Z666 30),Z5036,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1668 1),(R (R Z5571 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z6260,Z2668,Z2668⟩,⟨Z3860,(R (R Z7250 u28 28) u99 99),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z892 84),(R Z5281 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1937,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z6468 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4466 u96 96) u127 127),(R Z7589 u28 28),(R (R Z4466 u96 96) u127 127),(R (R Z4466 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,Z7652,(R u65 Z22 65)⟩,⟨(R (R Z941 u3 3) u20 20),Z5316,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2013 71),(R Z5748 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R Z6534 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4854,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5403,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5844,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3373,(R Z6783 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z540 u79 79),Z4961,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1424,(R (R Z5505 u117 117) u127 127),Z1424,Z1424⟩,⟨(R u57 Z2515 57),Z6110,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3713,(R Z7075 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5195 u96 96),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u100 Z1741 100),(R Z5603 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2827,Z6326,Z2827,Z2827⟩,⟨Z4022,(R Z7357 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4750 u127 127),(R (R Z7751 u28 28) u99 99),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R Z5334 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z2069 100),Z5776,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6580,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5424 u93 93),Z1235,Z1235⟩,⟨Z2334,(R Z5863 u117 117),Z2334,Z2334⟩,⟨Z3495,(R Z6847 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z575,(R Z4981 u96 96),Z575,Z575⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5537 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6176,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3762,(R Z7138 u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z806 u79 79),(R Z5225 u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R Z5621 u96 96) u117 117),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨Z2897,Z6382,Z2897,Z2897⟩,⟨Z4294,(R Z7424 u28 28),Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4795 u117 117),(R (R Z7780 u99 99) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5351 u96 96) u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5796,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R (R Z6646 u99 99) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z456,Z4921,Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5442 u96 96) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,Z5978,Z2402,Z2402⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z615 15),Z5016,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5556 u93 93),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2632,Z6222,Z2632,Z2632⟩,⟨Z3823,Z7197,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z5244 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R (R Z5637 u96 96) u127 127),Z1899,Z1899⟩,⟨(R Z2929 u116 116),Z6432,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R Z4414 u93 93),(R Z7510 u116 116),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨Z288,(R Z4823 u93 93),Z288,Z288⟩,⟨Z1114,Z5382,Z1114,Z1114⟩,⟨Z2187,Z5818,Z2187,Z2187⟩,⟨Z3321,(R Z6710 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z486,Z4942,Z486,Z486⟩,⟨(R Z1366 u28 28),Z5486,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6040,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3645,(R Z6996 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z687,(R Z5041 u127 127),Z687,Z687⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6276,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3864,(R Z7256 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z899,(R Z5291 u127 127),Z899,Z899⟩,⟨Z1954,Z5708,Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z6486 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4570,(R Z7594 u28 28),Z4570,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4730 u127 127),(R (R Z7695 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),Z5320,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2024 u99 99),(R Z5752 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3031 57),(R (R Z6544 u28 28) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4863,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5408 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5851 u127 127),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3413,Z6790,Z3413,Z3413⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4966 u93 93) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1435 84),(R (R Z5512 u93 93) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),Z6126,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3719,Z7090,Z3719,Z3719⟩⟩,⟨⟨Z758,Z5201,Z758,Z758⟩,⟨(R u100 Z1750 100),(R Z5608 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2857,(R Z6344 u116 116),Z2857,Z2857⟩,⟨(R Z4070 u96 96),Z7398,(R Z4070 u96 96),(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4778,(R Z7760 u28 28),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5338 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u100 Z2075 100),Z5781,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u108 Z3103 108),Z6592,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4887,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5428 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2345,(R Z5867 u127 127),Z2345,Z2345⟩,⟨Z3505,(R (R Z6867 u99 99) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u108 Z579 108),(R Z4985 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5541 u93 93) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2608 u116 116),Z6186,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3778,Z7147,Z3778,Z3778⟩⟩,⟨⟨Z811,(R Z5230 u93 93),Z811,Z811⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5625 u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6406,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4318 u96 96),(R Z7445 u28 28),(R Z4318 u96 96),(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R Z4799 u93 93),(R Z7794 u116 116),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z1077,Z5367,Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5800,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6654,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z465,Z4926,Z465,Z465⟩,⟨(R Z1336 u94 94),Z5467,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u15 Z2408 15),Z5994,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3579,Z6900,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5020 u127 127),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u30 Z1608 30),(R Z5561 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2657,Z6230,Z2657,Z2657⟩,⟨Z3830,(R Z7213 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z873,Z5268,Z873,Z873⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5641 u96 96),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z2941 57),(R Z6444 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4434 u96 96),Z7531,(R Z4434 u96 96),(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨Z293,(R Z4828 u96 96),Z293,Z293⟩,⟨(R Z1126 u94 94),Z5387,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2204,(R Z5828 u117 117),Z2204,Z2204⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩,⟨⟨Z490,Z4947,Z490,Z490⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨(R u108 Z2486 108),Z6054,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3661,(R Z7007 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z696,(R Z5047 u117 117),Z696,Z696⟩,⟨(R Z1706 u99 99),(R Z5579 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6292,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,(R Z7263 u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z904 84),(R Z5302 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1963,Z5722,Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4602,(R Z7603 u116 116),Z4602,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4738 u96 96),(R Z7735 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z997 84),Z5324,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),Z5756,(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨(R u121 Z3046 121),(R Z6558 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4867 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z5415,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5855,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3433,Z6815,Z3433,Z3433⟩⟩,⟨⟨Z551,(R Z4971 u93 93),Z551,Z551⟩,⟨(R u30 Z1455 30),(R (R Z5516 u93 93) u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2547 121),Z6138,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z7104,Z3735,Z3735⟩⟩,⟨⟨Z770,(R Z5207 u127 127),Z770,Z770⟩,⟨(R u100 Z1754 100),(R (R Z5613 u96 96) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2874 u117 117),Z6354,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4202 u96 96),(R Z7409 u116 116),(R Z4202 u96 96),(R Z4202 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4784,(R Z7767 u28 28),(R u65 Z67 65)⟩,⟨Z1023,(R Z5343 u96 96),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z441,Z4891,Z441,Z441⟩,⟨(R u121 Z1270 121),(R Z5434 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2384 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,Z6887,Z3521,Z3521⟩⟩,⟨⟨(R u108 Z585 108),(R Z4989 u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u15 Z1556 15),(R (R Z5547 u93 93) u117 117),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2613,(R Z6194 u28 28),Z2613,Z2613⟩,⟨Z3789,Z7175,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5234 u93 93) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),(R Z5629 u96 96),(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨Z2913,Z6414,Z2913,Z2913⟩,⟨Z4350,(R (R Z7451 u28 28) u116 116),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4810,(R Z7822 u99 99),(R u84 Z184 84)⟩,⟨Z1082,(R Z5372 u127 127),Z1082,Z1082⟩,⟨Z2145,(R Z5806 u127 127),Z2145,Z2145⟩,⟨(R u126 Z3301 126),Z6672,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨(R Z1340 u94 94),Z5471,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2438,Z6008,Z2438,Z2438⟩,⟨Z3618,(R Z6915 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z654,(R Z5025 u117 117),Z654,Z654⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5566 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6248,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3840,Z7224,Z3840,Z3840⟩⟩,⟨⟨(R Z886 u20 20),Z5277,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1924,(R Z5645 u96 96),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6454 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4450 u96 96),Z7538,(R Z4450 u96 96),(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4832 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5392,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),(R Z5833 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,(R Z6746 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z497,(R Z4951 u127 127),Z497,Z497⟩,⟨Z1388,Z5496,Z1388,Z1388⟩,⟨(R u108 Z2493 108),(R Z6062 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3689,(R Z7043 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z703 u94 94),(R Z5051 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1720,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1720,Z1720⟩,⟨(R u126 Z2812 126),Z6304,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3884,(R (R Z7276 u99 99) u116 116),Z3884,Z3884⟩⟩,⟨⟨Z908,(R Z5306 u127 127),Z908,Z908⟩,⟨Z1971,Z5738,Z1971,Z1971⟩,⟨(R u121 Z2964 121),Z6510,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4622,(R (R Z7616 u99 99) u116 116),Z4622,Z4622⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31410 ok31410)
