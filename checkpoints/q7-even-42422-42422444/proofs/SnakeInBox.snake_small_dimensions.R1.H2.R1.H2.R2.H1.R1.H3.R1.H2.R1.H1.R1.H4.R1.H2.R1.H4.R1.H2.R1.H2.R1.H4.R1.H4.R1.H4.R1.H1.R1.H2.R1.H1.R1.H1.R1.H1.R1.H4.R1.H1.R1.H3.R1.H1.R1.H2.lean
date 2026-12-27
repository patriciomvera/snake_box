import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618414134) (lf 90117) (lf 90117)) (node (lf 3020234789) (lf 1053944574500208698) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 666609718046916620) (lf 1630279) (lf 1630279)) (lf 62129856716849)) (node (node (lf 1663115) (lf 1035947767908483083) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 116554004594760) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 7674728330355460833316) (lf 5436465223) (lf 5436465223)) (lf 3326217)) (node (node (lf 10403111059) (lf 7527109343968265453608) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 1080987063388209238) (lf 132504104607913) (lf 132504104607913)) (lf 53332287348821) (lf 3309887)) (node (node (lf 86322065875085) (lf 8043618185729653817398) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 7674512142180183867400) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622460577) (lf 3457387))) (node (node (node (lf 1204359) (lf 100064618807350) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 102262635266106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 7305604288900155785236) (lf 48933703852103) (lf 48933703852103)) (lf 811091)) (node (node (lf 253969) (lf 131950724448368) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1053962166686400584) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 8191246172719034187814) (lf 53331750412361) (lf 53331750412361)) (lf 3277083)) (node (node (lf 14295408773) (lf 981877083783888936) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 1035951067651424352) (lf 12550824099) (lf 12550824099)) (lf 12765696389844702937114) (lf 3260747)) (node (node (lf 10805829783) (lf 918834384642572342) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 7231844327605877866504) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3506547))) (node (node (node (lf 11074084997) (lf 105561169854471) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 918839883811356736) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385855918090) (lf 7674611229068567592982) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986798647)) (node (node (lf 1695883) (lf 954848888547246108) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 954875276960628812) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 7969930296323065118788) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3309863)) (node (node (lf 14563860617) (lf 819749696892747820) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322663) (lf 936836691678330912) (lf 135802505322663) (lf 135802505322663)) (lf 1843357) (lf 3359063)) (node (node (lf 10805829789) (lf 8265096208204882935862) (lf 10805829789) (lf 10805829789)) (node (lf 106115624206496) (lf 7674638242969750470664) (lf 106115624206496) (lf 106115624206496)) (lf 1108013067185733798) (lf 3539325))) (node (node (node (lf 9740061023700435124228) (lf 116557561380948) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289445) (lf 981890279936835648) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388921869) (lf 1044946174559731738) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 9731940489) (lf 1053928082765594652) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 116554944135252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 46734814781461) (lf 3375413)) (node (node (lf 102814874558611) (lf 8043699245025388494892) (lf 102814874558611) (lf 102814874558611)) (node (lf 991273) (lf 127557308473424) (lf 991273) (lf 991273)) (lf 1008928926708908190) (lf 3440993)) (node (node (lf 2617548835) (lf 1080963973644058678) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1044953869933281288) (lf 15235342531) (lf 15235342531)) (lf 129207851638955) (lf 92368037134376)))) (node (node (node (node (lf 155659) (lf 954863185889493046) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 8043699252721969889338) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 6272586616372495335436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506789224625)) (node (node (lf 80999653353768227677749252) (lf 1035951066443415563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 1035944469373550664) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 1044949473765752868) (lf 6375989323) (lf 6375989323)) (lf 3211535)) (node (node (lf 14161240211) (lf 837761896379007016) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320616) (lf 126451891093590) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 66526963769431) (lf 3547567)) (node (node (lf 1302559) (lf 837769594302578742) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 6124994647185017716744) (lf 34638576148527) (lf 34638576148527)) (lf 7181475939) (lf 3285391))) (node (node (node (lf 1335435) (lf 1035930175722176523) (lf 1335435) (lf 1335435)) (node (lf 127004935774371) (lf 918839882200711232) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535120437257) (lf 7305793440084505690132) (lf 44535120437257) (lf 44535120437257)) (lf 2023651)) (node (node (lf 385035) (lf 6863008536317934354460) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 1053965465221333064) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192781) (lf 7674728333653995716650) (lf 62128917192781) (lf 62128917192781)) (lf 3473693)) (node (node (lf 10256632915856606773254) (lf 918826691014000680) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 417813) (lf 128650914381924) (lf 417813) (lf 417813)) (lf 14698504347) (lf 3457357)) (node (node (lf 12819095707) (lf 1008906378532159542) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 6125057697579801018376) (lf 12819325103) (lf 12819325103)) (lf 13208400242012121219110) (lf 3424633))) (node (node (node (lf 11074183301) (lf 112155286896647) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 8265096213702441074752) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 7674737329858134196246) (lf 129206375243971) (lf 129206375243971)) (lf 16577781943)) (node (node (lf 1695903) (lf 85769960620060) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1008918473160179788) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 7969930297422576746566) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3244331)) (node (node (lf 14563942537) (lf 837764096744439852) (lf 14563942537) (lf 14563942537)) (node (lf 1107989974220161190) (lf 972868787232243750) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1008926177527169180) (lf 3359067)) (node (node (lf 10805813393) (lf 981884780365398070) (lf 10805813393) (lf 10805813393)) (node (lf 12953452704) (lf 7674728314962298044424) (lf 12953452704) (lf 12953452704)) (lf 131957033582760) (lf 819740903416971292))) (node (node (node (lf 9740205152083120300038) (lf 1035944469373550603) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1044931881915957412) (lf 1035933474257403968) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495239061920104460) (lf 7674728328156437577760) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260675)) (node (node (lf 10805715081) (lf 8633850937998068514856) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 981901273710936148) (lf 106114751783085) (lf 106114751783085)) (lf 1531272257522401300) (lf 3506485)) (node (node (lf 8043492070650799079562) (lf 8265096202707324796972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 5460866824533992112136) (lf 32439015923739) (lf 32439015923739)) (lf 53332689952801) (lf 3391845)) (node (node (lf 11476967587) (lf 1080963974181027894) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 6051198665889813790732) (lf 55530236715075) (lf 55530236715075)) (lf 129207784521898) (lf 92368037412904)))) (node (node (node (node (lf 548883) (lf 981884783653765174) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 102262635151418) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 113263053914246) (lf 7305631306099873546252) (lf 113263053914246) (lf 113263053914246)) (lf 132506722107568)) (node (node (lf 95118293049477) (lf 123154631426144) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 119852807929928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 7231889380094826070054) (lf 7449862223) (lf 7449862223)) (lf 3326223)) (node (node (lf 5704425491) (lf 7822284270745919422504) (lf 5704425491) (lf 5704425491)) (node (lf 8855301943827363070096) (lf 1008926171352268890) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 66526426865737) (lf 3260743)) (node (node (lf 6375612447) (lf 864791189785149494) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893935505438) (lf 7674521149379438624776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15504007331) (lf 3408241))) (node (node (node (lf 1597603) (lf 105562176553024) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1008911876090298432) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039095304) (lf 1044949472692011028) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 8264961085922410414108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 128649974808648) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 7674728336952530599984) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 981877085797302312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 1080992561483350122) (lf 4228309031) (lf 4228309031)) (lf 120410684874907) (lf 3244369)) (node (node (lf 14966841503) (lf 100063611781174) (lf 14966841503) (lf 14966841503)) (node (lf 7084410014100092207262) (lf 7231871349203642138632) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 135805324288199) (lf 3187075))) (node (node (node (lf 319495) (lf 126450682888203) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 954868682172563520) (lf 3288670217) (lf 3288670217)) (node (lf 129207314768067) (lf 936831193247776790) (lf 129207314768067) (lf 129207314768067)) (lf 1007675)) (node (node (lf 2214731789) (lf 954848890963263516) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1008918473428697164) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1044953874765119568) (lf 6107603027) (lf 6107603027)) (lf 3440941)) (node (node (lf 118757994446984) (lf 8265006130714777223212) (lf 118757994446984) (lf 118757994446984)) (node (lf 9076653868811560468630) (lf 127555160989744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12913153249393756454942) (lf 3490139)) (node (node (lf 123705863938193) (lf 1053942375477067830) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 7674737322161552801800) (lf 5033746499) (lf 5033746499)) (lf 16108036264) (lf 85770967646236))) (node (node (node (lf 1138699) (lf 116557561659476) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1053947873974894656) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 1044953871543894048) (lf 14027432139) (lf 14027432139)) (lf 3482023)) (node (node (lf 14027071633) (lf 7527091329569755938856) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607919) (lf 1008922872817385556) (lf 132504104607919) (lf 132504104607919)) (lf 52232775720983) (lf 3391803)) (node (node (lf 18143888236565) (lf 1008900882584829996) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104749883086422042) (lf 7231754255613330292744) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1585320401457250336) (lf 3539301)) (node (node (lf 12013854883) (lf 8633941019886220738618) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715013) (lf 7010429357724455305228) (lf 55530236715013) (lf 55530236715013)) (lf 62129856929839) (lf 954857688062918700)))) (node (node (node (node (lf 1138821) (lf 100064887078966) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 981886981401952314) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 7969876222341210996748) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974899)) (node (node (lf 7527046280383705464964) (lf 126451891093515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 128649974693960) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 7674728331454972461094) (lf 13893198023) (lf 13893198023)) (lf 3277079)) (node (node (lf 10537312403) (lf 8633941009990616088616) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 1035947769116541018) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 3424585)) (node (node (lf 4228112407) (lf 8486367065097252634678) (lf 4228112407) (lf 4228112407)) (node (lf 12953575611) (lf 6125012661583527231496) (lf 12953575611) (lf 12953575611)) (lf 195719848542276) (lf 3359091))) (node (node (node (lf 2483101701) (lf 1008911876090232839) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447494) (lf 105561169920064) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 50032947060803) (lf 7305649325995941199894) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495)) (node (node (lf 1433745) (lf 837755300651417628) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1080990361923141704) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 7969885260326791331908) (lf 132506252353741) (lf 132506252353741)) (lf 3162407)) (node (node (lf 819742003734659206) (lf 1053934679835361320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 127552745070604) (lf 105015642841255) (lf 105015642841255)) (lf 1794253) (lf 3424597)) (node (node (lf 10625612834976808796176) (lf 918834386253217846) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 1044926382142177288) (lf 35738356162593) (lf 35738356162593)) (lf 135805189808295) (lf 3416479))) (node (node (node (lf 1368199) (lf 1035940071326973963) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 1035933474257289280) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058123378647646346) (lf 1044942876024799258) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2015422)) (node (node (lf 5435957257) (lf 1008892086491807772) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 1053954471044661324) (lf 62125695672361) (lf 62125695672361)) (lf 14295916691) (lf 3211569)) (node (node (lf 50031738740763) (lf 1053936877918814252) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705079) (lf 972886379418288198) (lf 8120705079) (lf 8120705079)) (lf 15101321423) (lf 3318163)) (node (node (lf 15101075617) (lf 1008906378800791606) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 7674755336560062316552) (lf 14161584323) (lf 14161584323)) (lf 13355992209000575549514) (lf 864783491727163403))) (node (node (node (lf 614411) (lf 9060679766) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 981896874993221704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758931085) (lf 1044926384021225508) (lf 13758931085) (lf 13758931085)) (lf 3211529)) (node (node (lf 1543675923) (lf 819747497869492264) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1053958869091172436) (lf 106114751766673) (lf 106114751766673)) (lf 103367511432038939215151126) (lf 3522875)) (node (node (lf 1279039888305635348) (lf 1080958476622889004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454634) (lf 630578722004631560) (lf 104466155454634) (lf 104466155454634)) (lf 123710025179297) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 102260353335354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163408068740) (lf 7674512144379207122956) (lf 112163408068740) (lf 112163408068740)) (lf 13503521126143666798638) (lf 837769595577647158))))) (node (node (node (node (node (lf 155653) (lf 100064886849590) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1080966172667084858) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 5682272791614206427148) (lf 56630151028807) (lf 56630151028807)) (lf 202317723713616)) (node (node (lf 1155085) (lf 119855828107354) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 981901273039798344) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 7969885242734605287460) (lf 6376005711) (lf 6376005711)) (lf 3195149)) (node (node (lf 12013723795) (lf 7822257249148155150376) (lf 12013723795) (lf 12013723795)) (node (lf 132503030800529) (lf 123153356161110) (lf 132503030800529) (lf 132503030800529)) (lf 48934106603593) (lf 3326271)) (node (node (lf 10805813389) (lf 8264979114614571089974) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 5682272789415183171592) (lf 1564735) (lf 1564735)) (lf 1013431976446263456) (lf 3162479))) (node (node (node (lf 1335431) (lf 100063611633675) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 1035930176930496570) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 7231844334202947633172) (lf 44535120453641) (lf 44535120453641)) (lf 811059)) (node (node (lf 385041) (lf 6862945485923151052828) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 119854821228616) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1044943976341749798) (lf 62128917192783) (lf 62128917192783)) (lf 3326235)) (node (node (lf 954848892909928580) (lf 92365688209448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 1053965466160939104) (lf 12550824083) (lf 12550824083)) (lf 12765696388194831515674) (lf 3342667)) (node (node (lf 12819112095) (lf 954863182198407222) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 7305631303900850290696) (lf 12953575583) (lf 12953575583)) (lf 61029808365607) (lf 3252619))) (node (node (node (lf 13221568645) (lf 105562176946240) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8633995066380284166208) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233316286277107722) (lf 7305793441184017317910) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7986667575)) (node (node (lf 1302663) (lf 85768618442780) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8265096220299510841420) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 1044949475913236548) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326247)) (node (node (lf 10805747849) (lf 819749698234925100) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322647) (lf 936838890701586468) (lf 135802505322647) (lf 135802505322647)) (lf 1745101) (lf 3408215)) (node (node (lf 106113677910173) (lf 954863183272247350) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953567408) (lf 1044931879700398088) (lf 12953567408) (lf 12953567408)) (lf 1108012517094375590) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 1008922873824018516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 1008911876358930496) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 1044949473094664218) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 10805715085) (lf 1080949680529866780) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 1053958868151484500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1531272257522516036) (lf 3391797)) (node (node (lf 120407060603027) (lf 8486421102795223040044) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732671016) (lf 999917872787210328) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1843297) (lf 3490145)) (node (node (lf 2885984291) (lf 100063612010550) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 5534689831825006821388) (lf 14161633475) (lf 14161633475)) (lf 15772434634) (lf 1035920282600914984)))) (node (node (node (node (lf 286731) (lf 100064618528822) (lf 286731) (lf 286731)) (node (lf 95119098552453) (lf 918836586618650682) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768226848774) (lf 7231817308207136849932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175136976)) (node (node (lf 81000833945388945089052676) (lf 123153356161031) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1053958868151468104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1044953871812329508) (lf 7449731147) (lf 7449731147)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 837761897721184296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 128650914381910) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 66526426882121) (lf 3162439)) (node (node (lf 2214846491) (lf 864791188845625398) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 7231799291609604079624) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7181492323) (lf 3309935))) (node (node (node (lf 1597579) (lf 102263642062906) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 954868679756546112) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 7674728321559367811092) (lf 48933166948361) (lf 48933166948361)) (lf 2023635)) (node (node (lf 385055) (lf 819740898920677404) (lf 385055) (lf 385055)) (node (lf 96768634470540) (lf 1080987063388209224) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192777) (lf 882798992835510314) (lf 62128917192777) (lf 62128917192777)) (lf 3490077)) (node (node (lf 10256777031044682629126) (lf 954855488033030184) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 303125) (lf 131949449314404) (lf 303125) (lf 303125)) (lf 122610245066955) (lf 3490125)) (node (node (lf 14966579355) (lf 100062269603894) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 7305649318299359805448) (lf 12819325087) (lf 12819325087)) (lf 13208400238163494748198) (lf 3449251))) (node (node (node (lf 13221798021) (lf 9060401224) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 954868680830386240) (lf 3288670245) (lf 3288670245)) (node (lf 129207314784459) (lf 8191246163922941165590) (lf 129207314784459) (lf 129207314784459)) (lf 206716307161176)) (node (node (lf 1695919) (lf 918820093944234012) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 112156897624140) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898653840) (lf 1044949476047454278) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260715)) (node (node (lf 87970997764232) (lf 7527136367765052981292) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220161174) (lf 127554489901094) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1826911) (lf 3391835)) (node (node (lf 12953329821) (lf 1008906378532274230) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 7969876220142187741192) (lf 1597507) (lf 1597507)) (lf 131957033582760) (lf 864776899422322716))) (node (node (node (lf 11342520453) (lf 116556286296071) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 1080969471202197568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495237412451287052) (lf 7674737335355692335136) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3318163)) (node (node (lf 11879456905) (lf 774711502937882664) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 981901275053113428) (lf 132503030849709) (lf 132503030849709)) (lf 14564368581) (lf 3522869)) (node (node (lf 8043618172539944263818) (lf 954857687056285740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751532957909034) (lf 5534653800828964536328) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 53332287299617) (lf 3424613)) (node (node (lf 12013838499) (lf 864793387868880954) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 6124985642184786214924) (lf 46734412161093) (lf 46734412161093)) (lf 129207784521898) (lf 92368305848360)))) (node (node (node (node (lf 548899) (lf 1008906381149601846) (lf 548899) (lf 548899)) (node (lf 92370051022980) (lf 8265123232001670463546) (lf 92370051022980) (lf 92370051022980)) (node (lf 1035941177349128326) (lf 6125057699778824273932) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1007735)) (node (node (lf 112711552835717) (lf 9060679780) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 123151745466440) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7674638259462424887334) (lf 14027448523) (lf 14027448523)) (lf 3162391)) (node (node (lf 46731190509573) (lf 864783493203755048) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 1053962166686482522) (lf 1466419) (lf 1466419)) (lf 66526963769417) (lf 3293511)) (node (node (lf 2080595991) (lf 8043645207327418089526) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 1044917586049024008) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15772442819) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 105559827742784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1044953870738587668) (lf 1663051) (lf 1663051)) (lf 1728691)) (node (node (lf 1187979) (lf 819740900799725596) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 131948912345160) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 7674737344151785357360) (lf 123709085573325) (lf 123709085573325)) (lf 3244321)) (node (node (lf 12282159251) (lf 1008898683561574440) (lf 12282159251) (lf 12282159251)) (node (lf 4228309015) (lf 666609718919331852) (lf 4228309015) (lf 4228309015)) (lf 999919527894007962) (lf 3342673)) (node (node (lf 1318945) (lf 7822338321638029361206) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 7305658325498614562824) (lf 1581121) (lf 1581121)) (lf 135805324288167) (lf 3219847))) (node (node (node (lf 581639) (lf 128652189450312) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 981890277923536960) (lf 97318121824421) (lf 97318121824421)) (node (lf 8043708269824413548682) (lf 1044953870872805398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3113082)) (node (node (lf 3288473613) (lf 1008892084881113116) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1008918474770874444) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1044957173300052048) (lf 6107619411) (lf 6107619411)) (lf 3457325)) (node (node (lf 118757994430600) (lf 864785694508711980) (lf 118757994430600) (lf 118757994430600)) (node (lf 532535) (lf 891820486613844036) (lf 532535) (lf 532535)) (lf 12913153249393488019486) (lf 3539291)) (node (node (lf 123708011454621) (lf 100063611895862) (lf 123708011454621) (lf 123708011454621)) (node (lf 6644392003) (lf 7969885227341442498568) (lf 6644392003) (lf 6644392003)) (lf 1925227) (lf 85769960259595))) (node (node (node (lf 106507) (lf 123154362794070) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 1080969471739166784) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 7231871364596804927524) (lf 13758980293) (lf 13758980293)) (lf 3514795)) (node (node (lf 14027202705) (lf 7822239234749645635624) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766697) (lf 1035944469373681748) (lf 106114751766697) (lf 106114751766697)) (lf 48934106488855) (lf 3440955)) (node (node (lf 18143888236557) (lf 94566053871660) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 7453115184498247565320) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401054597152) (lf 3359079)) (node (node (lf 15235080355) (lf 864793391090106426) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 7231790286609372577804) (lf 55531042086981) (lf 55531042086981)) (lf 62129856897071) (lf 94567060668460)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1008908577824047162) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 7674737324360576057356) (lf 44535120453701) (lf 44535120453701)) (lf 1007715)) (node (node (lf 7527046286980976582794) (lf 126453166309478) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 8053768264) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 7969876236634862157862) (lf 14966972619) (lf 14966972619)) (lf 3293463)) (node (node (lf 14295408787) (lf 864783495485456424) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 1053962167626055770) (lf 12550856883) (lf 12550856883)) (lf 52232909840411) (lf 3490121)) (node (node (lf 6375596055) (lf 8633941017687197483062) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 7453178234893030866952) (lf 106115691372719) (lf 106115691372719)) (lf 195719848542244) (lf 3391859))) (node (node (node (lf 4630585349) (lf 1008911878707740736) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7822338327135587500096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 7674584207470803320854) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479)) (node (node (lf 1695889) (lf 864776895194464284) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 126451891093576) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1044943978355015748) (lf 123709085556881) (lf 123709085556881)) (lf 3211559)) (node (node (lf 10134659209) (lf 1080956277599633448) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 972858891627593748) (lf 105015642841239) (lf 105015642841239)) (lf 1794205) (lf 3473749)) (node (node (lf 10625756967207516225564) (lf 8486421108292781178934) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362477601) (lf 7453250292487068925960) (lf 4362477601) (lf 4362477601)) (lf 1108013067185963206) (lf 3441021))) (node (node (node (lf 1630343) (lf 112159246712908) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 1053947873035206720) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478159274122) (lf 7453376403172240179226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16510599358)) (node (node (lf 3288604689) (lf 1035913683048103964) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1080976068808933452) (lf 62126769446957) (lf 62126769446957)) (lf 14698569875) (lf 3244337)) (node (node (lf 50031738707987) (lf 94566053642284) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120623145) (lf 127556637384774) (lf 8120623145) (lf 8120623145)) (lf 15101321375) (lf 3342687)) (node (node (lf 123708011454609) (lf 8634085132875273601078) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 7969930263337716285448) (lf 15235326147) (lf 15235326147)) (lf 13355992209000575549482) (lf 864783496760524840))) (node (node (node (lf 1155211) (lf 8053768203) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 112156897542216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 7231889378995314442276) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227913)) (node (node (lf 1812111379) (lf 8855256902879259574312) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 1080980466855444564) (lf 132504104607917) (lf 132504104607917)) (lf 103367511405016791359471638) (lf 3162431)) (node (node (lf 1279039888305635340) (lf 837769591081353270) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155454618) (lf 6124985639985762959368) (lf 104466155454618) (lf 104466155454618)) (lf 123710025113761) (lf 3359083)) (node (node (lf 1351717) (lf 981886979388538938) (lf 1351717) (lf 1351717)) (node (lf 116561454579844) (lf 7969660049559096819724) (lf 116561454579844) (lf 116561454579844)) (lf 13503521126143398363182) (lf 864791193073483830))))) (node (node (node (node (node (lf 286725) (lf 918834388870463542) (lf 286725) (lf 286725)) (node (lf 6778331173) (lf 102262635036730) (lf 6778331173) (lf 6778331173)) (node (lf 56630687899719) (lf 7305586270103599759372) (lf 56630687899719) (lf 56630687899719)) (lf 202317723713584)) (node (node (lf 42334217707533) (lf 119854821228555) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 1008922871206674504) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 1044943976207532068) (lf 7449747535) (lf 7449747535)) (lf 3293453)) (node (node (lf 14161207443) (lf 8043618178033072422952) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 126450683117654) (lf 132504104607889) (lf 132504104607889)) (lf 66526426882133) (lf 3350935)) (node (node (lf 10537312397) (lf 837769592960401462) (lf 10537312397) (lf 10537312397)) (node (lf 35738356244535) (lf 5903633718300100444168) (lf 35738356244535) (lf 35738356244535)) (lf 1859683) (lf 3244399))) (node (node (node (lf 1597575) (lf 100064887242806) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1053944575440011322) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 7305631310497920057364) (lf 48933166964745) (lf 48933166964745)) (lf 679987)) (node (node (lf 647185) (lf 756690507358601244) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 123152013983816) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1044949473899970598) (lf 53331750395977) (lf 53331750395977)) (lf 3375389)) (node (node (lf 1237015) (lf 1053934678895558696) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 1080987063925211232) (lf 837769598262853778) (lf 837769598262853778)) (lf 14967070923) (lf 3375437)) (node (node (lf 14966595743) (lf 100061330079798) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 7674566185375712411656) (lf 105015911309471) (lf 105015911309471)) (lf 61029808136231) (lf 3375481))) (node (node (node (lf 10000375941) (lf 105561169854475) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 918839885153534016) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385788735498) (lf 7674728322658879438870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023655)) (node (node (lf 1695879) (lf 1035913683047874588) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8634031101774372962380) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118928) (lf 1044953873959813188) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162411)) (node (node (lf 14563942549) (lf 7527109346167288709164) (lf 14563942549) (lf 14563942549)) (node (lf 135801968320663) (lf 127554355683364) (lf 135801968320663) (lf 135801968320663)) (lf 1745053) (lf 3424599)) (node (node (lf 12953329823) (lf 8486457137089800208438) (lf 12953329823) (lf 12953329823)) (node (lf 12953567392) (lf 7305793433487435923464) (lf 12953567392) (lf 12953567392)) (lf 132506789404841) (lf 100064886702087))) (node (node (node (lf 79791760605864921497911300) (lf 1008922874092453972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 8634085138372831739968) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 1044953871141240858) (lf 44535388872717) (lf 44535388872717)) (lf 3227907)) (node (node (lf 11879456909) (lf 6715389554328785485864) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1080980466318360660) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1531272257522515988) (lf 3424565)) (node (node (lf 120409073885339) (lf 8633995055385167888428) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 127557845344344) (lf 1531963) (lf 1531963)) (lf 53332690018385) (lf 3514795)) (node (node (lf 2886000675) (lf 1035927977907241014) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 5682263784414951669772) (lf 15235375299) (lf 15235375299)) (lf 15772434602) (lf 1053934681110429736)))) (node (node (node (node (lf 548875) (lf 100064886964278) (lf 548875) (lf 548875)) (node (lf 774711505958748292) (lf 8043735281518988918842) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768159698950) (lf 7305604284502109274124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175136944)) (node (node (lf 95118293082253) (lf 123154362990688) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 1080980466318344264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 972867686848200740) (lf 6375989319) (lf 6375989319)) (lf 3260687)) (node (node (lf 1220629) (lf 864783492264230952) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 131949449314390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332287332425) (lf 3211591)) (node (node (lf 2214846487) (lf 7527136373262611120182) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893935570990) (lf 7305586267904576503816) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15772475619) (lf 3342703))) (node (node (node (lf 1335443) (lf 102262634921995) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 105558888218688) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 7674737328758622568468) (lf 48933703852041) (lf 48933703852041)) (lf 2023603)) (node (node (lf 647199) (lf 7822239228152575868956) (lf 647199) (lf 647199)) (node (lf 95119165653132) (lf 123153356161096) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553310987325458780586000) (lf 1044953872214982698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3522845)) (node (node (lf 10256777044238822162438) (lf 92367030501416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 169328146415636) (lf 1053968764695822438) (lf 169328146415636) (lf 169328146415636)) (lf 122610245066907) (lf 3178833)) (node (node (lf 12819095703) (lf 1035927976699035702) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 7674584199774221926408) (lf 12819292335) (lf 12819292335)) (lf 128108608643271) (lf 3473785))) (node (node (node (lf 73735) (lf 119856096297032) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 8486457142587358347328) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461699) (lf 1044943975268007958) (lf 129206509461699) (lf 129206509461699)) (lf 1007723)) (node (node (lf 7600842271574581133446) (lf 954848888681562140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 112158239801420) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1044953874094030918) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 118757994446996) (lf 7822284272944942678060) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107986125593821334) (lf 936842189236469802) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690034775) (lf 3440987)) (node (node (lf 15100813469) (lf 100062269718582) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 1044942874816839688) (lf 4765294659) (lf 4765294659)) (lf 15638249640) (lf 1035913683047514123))) (node (node (node (lf 11342585993) (lf 116557293224020) (lf 11342585993) (lf 11342585993)) (node (lf 1044931881915957384) (lf 105561170149440) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1495239061920055308) (lf 1044943975939096608) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3350935)) (node (node (lf 14026940553) (lf 7084369471799921393704) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783081) (lf 1008922871475208276) (lf 106114751783081) (lf 106114751783081)) (lf 972894631594852500) (lf 3277113)) (node (node (lf 8043618172539877081226) (lf 94566053756972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11585104751532957909018) (lf 5682227753418909384712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457315920) (lf 3457381)) (node (node (lf 15235063971) (lf 7527136375461634375738) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 6272559594774731063308) (lf 55530505183301) (lf 55530505183301)) (lf 62129856929895) (lf 819749699509993516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381418037302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 981886980059775034) (lf 94569074278532) (lf 94569074278532)) (node (lf 126457193447558) (lf 1044925282898968588) (lf 126457193447558) (lf 126457193447558)) (lf 974947)) (node (node (lf 6346382602072256233604) (lf 9329115236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 6711590984) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1044931881713664038) (lf 14027448519) (lf 14027448519)) (lf 3211543)) (node (node (lf 5704491029) (lf 8265006128515753967656) (lf 5704491029) (lf 5704491029)) (node (lf 450611) (lf 1080983764853358682) (lf 450611) (lf 450611)) (lf 15101272277) (lf 3342663)) (node (node (lf 4228112411) (lf 8265006136212335362102) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 675614718278418440) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772442787) (lf 3457393))) (node (node (node (lf 1089541) (lf 105562176667712) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1035933474257174592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 7305604289999667413014) (lf 50033081294923) (lf 50033081294923)) (lf 135255098540210)) (node (node (lf 1187975) (lf 819740902141902876) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 8053882952) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 1044953873557159998) (lf 132505178595533) (lf 132505178595533)) (lf 3277089)) (node (node (lf 12282224791) (lf 92367030616104) (lf 12282224791) (lf 12282224791)) (node (lf 3691307031) (lf 936825696562053132) (lf 3691307031) (lf 3691307031)) (lf 1843419) (lf 3375445)) (node (node (lf 53328528777233) (lf 918834385313693750) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362592305) (lf 7674593206973476683784) (lf 4362592305) (lf 4362592305)) (lf 128108608413863) (lf 3375485))) (node (node (node (lf 1122439) (lf 9060679752) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 1008911876090413120) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 7231844337501482516506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577716415)) (node (node (lf 2214731785) (lf 85769960734748) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 112158239916108) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 127557308366928) (lf 5839151123) (lf 5839151123)) (lf 3522861)) (node (node (lf 1269787) (lf 954857684640268332) (lf 1269787) (lf 1269787)) (node (lf 450601) (lf 972885279906660420) (lf 450601) (lf 450601)) (lf 12913148743045081579550) (lf 3211615)) (node (node (lf 12953329809) (lf 981884781036519478) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 1044943974328483848) (lf 13356277955) (lf 13356277955)) (lf 61030076604459) (lf 85771236081692))) (node (node (node (lf 221195) (lf 123154631229526) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 954875276826345544) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027432133) (lf 7305658340891777351716) (lf 14027432133) (lf 14027432133)) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 819747496929968168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390276241) (lf 116556286427220) (lf 97318390276241) (lf 97318390276241)) (lf 52232641372183) (lf 3473723)) (node (node (lf 15944730714125) (lf 1035922480349102124) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 7674476113383164837896) (lf 105015911276699) (lf 105015911276699)) (lf 15101321425) (lf 3408231)) (node (node (lf 12013887651) (lf 918836583665827898) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366530) (lf 7305577262904345001996) (lf 116561924366530) (lf 116561924366530)) (lf 13503521126143666995278) (lf 94567329103916)))) (node (node (node (node (lf 1335429) (lf 1035927976698888203) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1008908579166224442) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 7674521155976508391444) (lf 48933166964805) (lf 48933166964805)) (lf 1007699)) (node (node (lf 7527046286980775231620) (lf 128652189565034) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 119853479051336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 7674737338654227218470) (lf 14966972615) (lf 14966972615)) (lf 3326231)) (node (node (lf 10537312389) (lf 918826688061177896) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 1080983765390327898) (lf 12282388643) (lf 12282388643)) (lf 12765696389844703002698) (lf 3162443)) (node (node (lf 6375858207) (lf 8855301946572114755638) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 7674539163777948139528) (lf 106115691372703) (lf 106115691372703)) (lf 1603336999258325028) (lf 3424627))) (node (node (node (lf 2483134469) (lf 105562445217856) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 918839882871832640) (lf 1384489) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 7674593214670058078230) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147447)) (node (node (lf 1302667) (lf 864776897073512476) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 128650914381896) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 891820485741428804) (lf 132505178579089) (lf 132505178579089)) (lf 3227943)) (node (node (lf 10805764233) (lf 7084369473998944649260) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 972859991139221526) (lf 100617327796375) (lf 100617327796375)) (lf 1843413) (lf 3490133)) (node (node (lf 10625756967207516225552) (lf 918834387595395126) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1441187619047604256) (lf 7231916385199915925512) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1108013067185963174) (lf 3473789))) (node (node (node (lf 1122313) (lf 112159515148364) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 105561170034752) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1044943975536443418) (lf 1679437) (lf 1679437)) (lf 1818814)) (node (node (lf 5436088337) (lf 85769960849436) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446953) (lf 981901273039814740) (lf 62126769446953) (lf 62126769446953)) (lf 981901281160872082) (lf 3260721)) (node (node (lf 85232590831888008332066826) (lf 7822338316140471222316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532521) (lf 972888578441543754) (lf 532521) (lf 532521)) (lf 14967070927) (lf 3375457)) (node (node (lf 8265006124671624773776) (lf 1008906380142968886) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 1044949471886704648) (lf 13624729795) (lf 13624729795)) (lf 13355992209000575352874) (lf 92368305455144))) (node (node (node (lf 1269899) (lf 9329115222) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1035940071326974024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 7969759141945038684196) (lf 1695823) (lf 1695823)) (lf 3260681)) (node (node (lf 1812127763) (lf 819747499211669544) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 119854821228630) (lf 132503030833297) (lf 132503030833297)) (lf 103367511432038939215052822) (lf 3244351)) (node (node (lf 1279038238836817932) (lf 7822257256844736544822) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155389082) (lf 7231790284410349322248) (lf 104466155389082) (lf 104466155389082)) (lf 15101272225) (lf 3391851)) (node (node (lf 2751766563) (lf 102261292859450) (lf 2751766563) (lf 2751766563)) (node (lf 954875284410613892) (lf 8191020978444014092300) (lf 954875284410613892) (lf 954875284410613892)) (lf 13503516619794991923246) (lf 864791188308672523))))) (node (node (node (node (node (lf 548869) (lf 954863185621057590) (lf 548869) (lf 548869)) (node (lf 6778363941) (lf 7822338323837052616762) (lf 6778363941) (lf 6778363941)) (node (lf 98530627489893313900199942) (lf 6125012663782550487052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 202317723467824)) (node (node (lf 42334217805837) (lf 119856096542810) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361715875) (lf 116554944118856) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 7969903257133114802212) (lf 5302214727) (lf 5302214727)) (lf 3162383)) (node (node (lf 12013756563) (lf 8264979106917989695528) (lf 12013756563) (lf 12013756563)) (node (lf 7084346957107568115856) (lf 8053882966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53332287348809) (lf 3522881)) (node (node (lf 720662262378037388) (lf 8633913996089433210934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244511) (lf 6051207670890045292552) (lf 35738356244511) (lf 35738356244511)) (lf 6913040483) (lf 3260783))) (node (node (node (lf 1204363) (lf 864793392096739386) (lf 1204363) (lf 1204363)) (node (lf 100616656707747) (lf 1080966173204283450) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852101) (lf 7674593213570546450452) (lf 48933703852101) (lf 48933703852101)) (lf 13651140118577370775602)) (node (node (lf 253963) (lf 774704905868115996) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 1035951066443415624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 7305793452179133595690) (lf 62127843418185) (lf 62127843418185)) (lf 3440925)) (node (node (lf 47830836371475) (lf 92367030386728) (lf 47830836371475) (lf 47830836371475)) (node (lf 417829) (lf 126451891093604) (lf 417829) (lf 417829)) (lf 14967070875) (lf 3391821)) (node (node (lf 10671579287) (lf 981884780365283382) (lf 10671579287) (lf 10671579287)) (node (lf 12819325111) (lf 1044923083607244808) (lf 12819325111) (lf 12819325111)) (lf 13208400242012121219142) (lf 3408249))) (node (node (node (lf 11074117765) (lf 105562445381696) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 954868679890862144) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 1044942875756363798) (lf 129206509478091) (lf 129206509478091)) (lf 2023607)) (node (node (lf 1433759) (lf 1080949679992668188) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 954875279242330188) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 972885279034245188) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195179)) (node (node (lf 14563844233) (lf 8043618180232095678508) (lf 14563844233) (lf 14563844233)) (node (lf 855784546461073558) (lf 936839990213214246) (lf 855784546461073558) (lf 855784546461073558)) (lf 1679517) (lf 3490135)) (node (node (lf 123708011454623) (lf 954863184614424630) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 7453367386077380771848) (lf 106115624206496) (lf 106115624206496)) (lf 16108036326) (lf 819740903148535836))) (node (node (node (lf 9740205152082650513412) (lf 116557293060180) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 792726454291169416) (lf 1008911877701107776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495239061920104516) (lf 7305793446681575456800) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3252619)) (node (node (lf 14026940557) (lf 774711499716657192) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 116556286312532) (lf 97318524526761) (lf 97318524526761)) (lf 1531270608053633044) (lf 3473717)) (node (node (lf 6862900449933387776138) (lf 918828890037256236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 118755511091288) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018337) (lf 3375461)) (node (node (lf 11208532131) (lf 1053942376416755766) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 5903624713299868942348) (lf 1613893) (lf 1613893)) (lf 15772237994) (lf 1080956277062172683)))) (node (node (node (node (lf 286739) (lf 981884783385329718) (lf 286739) (lf 286739)) (node (lf 94569275629730) (lf 954865383637680186) (lf 94569275629730) (lf 94569275629730)) (node (lf 127007486173379) (lf 7231844329804901122060) (lf 127007486173379) (lf 127007486173379)) (lf 16174940336)) (node (node (lf 112711552868493) (lf 123153356161035) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 116556286296136) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 1044957170347261988) (lf 7449731143) (lf 7449731143)) (lf 3293455)) (node (node (lf 46731190509587) (lf 7527136365566029725736) (lf 46731190509587) (lf 46731190509587)) (node (lf 8855301943827497287824) (lf 8855446081551400173658) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 66526963769429) (lf 3227975)) (node (node (lf 4228128799) (lf 7822284278442500816950) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935570974) (lf 7453160220494521352200) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15504007363) (lf 3375473))) (node (node (node (lf 1597587) (lf 102263910498362) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 981890277923422272) (lf 127005338427555) (lf 127005338427555)) (node (lf 12101460473106039095364) (lf 7674755343157132083220) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1859795)) (node (node (lf 647215) (lf 819740899860201500) (lf 647215) (lf 647215)) (node (lf 96768634421388) (lf 126450683117640) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901283135817486237712) (lf 7305793455477668479024) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178785)) (node (node (lf 10256777044239291965446) (lf 8486484150990983086120) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 1080990362460094566) (lf 1499191) (lf 1499191)) (lf 122610245001371) (lf 3211601)) (node (node (lf 14966579351) (lf 1053942375476953142) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 1044925282630533128) (lf 12819292319) (lf 12819292319)) (lf 128108608643239) (lf 3506553))) (node (node (node (lf 188423) (lf 9328951368) (lf 188423) (lf 188423)) (node (lf 2751766537) (lf 8634031095177303195712) (lf 2751766537) (lf 2751766537)) (node (lf 129207314800843) (lf 1044949472826228758) (lf 129207314800843) (lf 129207314800843)) (lf 1007707)) (node (node (lf 1187857) (lf 8265096193911231774748) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 981896877006602316) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 972886378545872966) (lf 5839167571) (lf 5839167571)) (lf 3326251)) (node (node (lf 118757323341960) (lf 8043645201829859950636) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220062870) (lf 936845487771353136) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690001951) (lf 3473755)) (node (node (lf 106113677893777) (lf 1035927976699150390) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 7453376393276635529224) (lf 5033730115) (lf 5033730115)) (lf 131957033582760) (lf 85769960259591))) (node (node (node (lf 756683911430455428) (lf 116556286296075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915941000) (lf 1035933475465379904) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082885) (lf 1044949473497317408) (lf 114912724082885) (lf 114912724082885)) (lf 3416479)) (node (node (lf 11879587985) (lf 819747495990444072) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 8855446078252865290324) (lf 132503030849705) (lf 132503030849705)) (lf 52232775721031) (lf 3359035)) (node (node (lf 1286173) (lf 981879284820557868) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957843482) (lf 6124949611188743929864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401457315872) (lf 3506533)) (node (node (lf 11476983971) (lf 864793389747929146) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 6493920523659648335884) (lf 55531042054213) (lf 55531042054213)) (lf 62129856929871) (lf 918828891312324652)))) (node (node (node (node (lf 1106053) (lf 100062269456395) (lf 1106053) (lf 1106053)) (node (lf 94569275629700) (lf 8634058113476532584506) (lf 94569275629700) (lf 94569275629700)) (node (lf 126457663250566) (lf 7674728317161321299980) (lf 126457663250566) (lf 126457663250566)) (lf 974931)) (node (node (lf 7526974222789667537028) (lf 126452897874022) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 126450683002952) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7305793449980110340134) (lf 14966989007) (lf 14966989007)) (lf 3227927)) (node (node (lf 5704425477) (lf 864783494143279144) (lf 5704425477) (lf 5704425477)) (node (lf 483379) (lf 119854821310554) (lf 483379) (lf 483379)) (lf 15034163412) (lf 3408201)) (node (node (lf 6375596059) (lf 864791190724673590) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 5903651732698609958920) (lf 106115691405495) (lf 106115691405495)) (lf 1053968771877191842) (lf 3482023))) (node (node (node (lf 872488965) (lf 981890280943468608) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1053947873035092032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829174317131) (lf 7231862349700968775702) (lf 58829174317131) (lf 58829174317131)) (lf 2023543)) (node (node (lf 1302673) (lf 837755297430192156) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1053968763756265544) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 7674737355146901635140) (lf 132506252353743) (lf 132506252353743)) (lf 3293473)) (node (node (lf 100615985488019) (lf 1035920281325846568) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 972854493581082636) (lf 34638307581975) (lf 34638307581975)) (lf 1794261) (lf 3391829)) (node (node (lf 53330676293661) (lf 8265060179407863906358) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592289) (lf 7969741112153366380552) (lf 4362592289) (lf 4362592289)) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 1237127) (lf 9329115208) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 105559827857472) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226456714) (lf 7305631313796454940698) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2015454)) (node (node (lf 3288473609) (lf 981870488727535644) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 1035940072535146572) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 1044957173836922968) (lf 14295916739) (lf 14295916739)) (lf 3178801)) (node (node (lf 50031738724379) (lf 1008900880974020652) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 127556503167044) (lf 991287) (lf 991287)) (lf 15101321435) (lf 3277151)) (node (node (lf 15100813457) (lf 981884782378696758) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 891787500392595464) (lf 13624713411) (lf 13624713411)) (lf 58830516477995) (lf 837761898996252712))) (node (node (node (lf 352267) (lf 126450683002891) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 112155958018120) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432077) (lf 7674593222366639472676) (lf 14027432077) (lf 14027432077)) (lf 3178761)) (node (node (lf 1204243) (lf 8264961092519480180776) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1035944470581657684) (lf 132503030833321) (lf 132503030833321)) (lf 103367511432038939215151174) (lf 3506491)) (node (node (lf 18143888187405) (lf 1053936878858616876) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1044912088490803208) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179345) (lf 3424615)) (node (node (lf 15235113123) (lf 954865381221662778) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 7453151215494289850380) (lf 954875284410613892) (lf 954875284410613892)) (lf 110620845065368920025317422) (lf 837769595309211702)))) (node (node (node (node (lf 1597573) (lf 1053942377423388726) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1053944574500438074) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 7231817312605183361044) (lf 40136939708425) (lf 40136939708425)) (lf 1007667)) (node (node (lf 139275) (lf 131950456012912) (lf 139275) (lf 139275)) (node (lf 1351106279510409228) (lf 1035947767908483144) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 7969885243834116915238) (lf 1712209) (lf 1712209)) (lf 3195163)) (node (node (lf 14295474325) (lf 954855485617012776) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 123153356193888) (lf 12282388627) (lf 12282388627)) (lf 12765696389844703002650) (lf 3195211)) (node (node (lf 10805829787) (lf 864791192066850870) (lf 10805829787) (lf 10805829787)) (node (lf 12953575607) (lf 6125039683181291503624) (lf 12953575607) (lf 12953575607)) (lf 195719848296484) (lf 3473779))) (node (node (node (lf 9463472261) (lf 1035933474257109003) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 8043699256020504772672) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 7453250300183650320406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798679)) (node (node (lf 1433739) (lf 864776898415689756) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 131949449314376) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 7674755369545411149892) (lf 132506252353681) (lf 132506252353681)) (lf 3260711)) (node (node (lf 14563942551) (lf 8264961094718503436332) (lf 14563942551) (lf 14563942551)) (node (lf 105015642742935) (lf 972862190162477082) (lf 105015642742935) (lf 105015642742935)) (lf 1843405) (lf 3539285)) (node (node (lf 10625756967207516209168) (lf 954863182332723254) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691323553) (lf 7305703361494888349704) (lf 106115691323553) (lf 106115691323553)) (lf 1044962122311188646) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 116557292945492) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121808009) (lf 981890278594658368) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 7674755346455666966554) (lf 44535388921925) (lf 44535388921925)) (lf 16510599358)) (node (node (lf 5436219409) (lf 1035913684256079900) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1008922871206690900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1744981) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 918828887755554860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991297) (lf 972891876976427088) (lf 991297) (lf 991297)) (lf 14967070879) (lf 3408225)) (node (node (lf 1335331) (lf 1035927976699265078) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 936823496666382344) (lf 14161600707) (lf 14161600707)) (lf 13355992207350703931434) (lf 954855489039663144))) (node (node (node (lf 1400971) (lf 119855827943514) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 112158239719496) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 1044931881579446308) (lf 5436465227) (lf 5436465227)) (lf 3293449)) (node (node (lf 10134659219) (lf 7084387486198430908456) (lf 10134659219) (lf 10134659219)) (node (lf 106114751733905) (lf 123152013983830) (lf 106114751733905) (lf 106114751733905)) (lf 1777753) (lf 3277119)) (node (node (lf 1279039888305586188) (lf 837769592020877366) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102816283967642) (lf 7305577260705321746440) (lf 102816283967642) (lf 102816283967642)) (lf 15101206689) (lf 3441003)) (node (node (lf 6778298403) (lf 1035930175722291258) (lf 6778298403) (lf 6778298403)) (node (lf 116561924366468) (lf 1044916486805815308) (lf 116561924366468) (lf 116561924366468)) (lf 1974385) (lf 864791193341919286))))))
set_option maxRecDepth 524288 in
private def p28798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10468c4e29862e33ea4a7c96f06be253a1fec03107f9389e0f382109c4b1824075825905920f141874e238ac606f2710c03f0d1b171403740b18d1a02c270fc0eb0046007434b4e1d81e612540664e1b81e6363e24b80cc8d2f0994037468b8c12172a343c04d01620134343868b0f621e8c33b86971b1e018270cc601095d385e38586768cd7013403c866b1bed385634f870c9b9701646e54dcd9b9a06f26f8c3d11bd91c3e058868b0f461c3c34387b10cee108c6f88df89c2701347094069809a01a2709c67700d136666cc80b09adb0aec6b64e1181e63832707c70d0e3f1ecc38f4e0d80fe0b1c06644578102115a705c2fd0199381e0268e069b3702c46cd812a9c1302c4343868b0f621e8c33b870f1c0f018c003840688b7020422d4d159a2a12c2702c05905920332701c1d9078d37ee0ca80751bf538060268df09bff0ecc1c94dfd866e1b026fdc0fd066e36fa6fbc47f009a0f446fb4df9809a37de21184089be737cc0584df58e5a12ba6f9c68b0cf601926f8c00700c51a4634880b09bdf01340954ded8baa1112689c5691a25199e02686669bd70a5416f4de986d233ea6f3c687016135be6b7821e8f371ee43cd86269bcb035c3604de38c120c3a6f0c04d048600e40304ddf8cf61b6a6eec3b905c935f60c480b7018e17ec1c985ff07660c3a360c04d1b4a1d64360821d001e00146be4da5809a19fc34d8da49b33366411146ff8f121bfa6edc609061535fe0588d7f0379376614983069b0b00540588d850cc51b363ac86cc9b0f01fc6c347158e0a1c52106c1e904191a2634480b09a2702c42588d130d0d375e6e081b89bab03f4094427986ce09e26e9c4d30a9a147a3cac0590f29374603b82788de31ee43784dcf809a03540c681b9025237366cf86b29b9716d420b4dc983660f12696c2c9046519ce339873c8f2b0b243ca474b8f721d2a3d4c7ab0f511a3e34780b08e6f1ee439b46c58d8a34b416f46ef86da19d633a86ee9b8f1ec43624dc583ca16941124dc38f461af26e0c6b30cf71e8c33d4dbf809e02c46cd81309b7b1b5c1724dbb8f861bba6dcc6c70db20b82341c7b30d0536de6b482e099f7189c3298cfb0f3136d62cd8d778c4e35dc3b34db383da166a3ddc7bb0ca536ae3d986c69b33366435e4d9583a60f2235cc0511b5519b61f68d248cd71c54058866d0d21198635c86c10cc219ac33b87131b2936c634580b08ccf02c4343868b0cc2199c33b870f1b2b36540324daf8f461c3a6d6c6c10eb21c4a6d5c1e5043d36a61e884f50819365e0278d969b4f013c06b825101621a1c34586610cce19dc34b8da580c2000c0944d178082345a36cc7b30db1368e0408493019936866cd80b09b2f365c0584d9f8f461a5a6cec0db077635aa6cdc6971b331e8c3454d978d1a349c09446df8cd61b7a6cac00708111a4e3d886929b27013c01c80d51acf01840588d670ced1a863c486a09b23072c1e44d8f847a08cc19781289af335e435c4d8d832604a26c5c3bb05bd36263d886b88d3f1ecc34f4d8783d20a42385c7b10e1536163d986889b0706e46c0c0b11aff359c357416b80fa05aa34cc6990f121afa6bec12900c235ee3498d798f6219da6bbc7c30f31085e03f82169a4302046904d75809e04a26b9c66b0d811df63dc877c9ae303740dc4d6f8d8202c4335868e842f0b3c147420f841e007410b416d80fa05b26b6c1e5043905b6080816c9ad70b7c6b4c0b10dae359e3d886869acb0164168879583ce08ca338c6710f29341e0218d069ac701f40b64d6183b20f2269cc513095634e20f9c1f103e618d2339c6730f5d357e31c864a9abb055c0bc4d5b8c9619bc3d346e38f721b8a33ac6750f6b1ed43294d519aae15b23dbc63f080a13da2b8c6530ae235443db4d598ade355e3af866f8cde1edc3294d558e7213926a9c56d0e6e35463dc875e9a9f141c2028cce8f3b1e743134d4d897a183a353c6a70e731eac39c47498e921f0c3524d4b81e20f226a4c7510eca1bda6a3c7351a8b1f0c3a44d438e921f0c3d24d4189ee1cd43a0c7c30e811b963d586e49a7f0c1417880cc9a7b0b3c1454d3b859a0a3269cc64b0ada132e3d487ab0ec1130626080bb099534de2818d35899e138a699c39906f5343e1ee8d0e9a63020424c83dd08b534be35c8d2d8f621b5a37dc7b10df534ae2108bd49a531c44693c7890d3116c620985ad0b6218d2692c59f03db194c3b587ab0f7507ae0f581ed0c69348e02d84990821348624d845a9a3f06942b04d1d8af6346e24b84c89a330154075825f00dd345e02a826300dd34563858d138f621cb2688c6450b8d343e040849908a5341604083d71a09343624a8d0b80b60f542094d09892a1322683c05501da01ba682c46f0926114a681c49508213406327843b19ff147467ec6530e9233ee3e187b499f307bc14545dd8c9e10ec2ee4cf78f4e1da63dc876899eb0a6c679c6530da61e5c3de4cf18c9e10ec2914b01821205a2572cae515de14145804ae58a12143c57244d989ae13640194cef85b6181a676c65106320e141b54ceb83de0b3411d4ce98c9e1534269851c99cf141c2528cd899cb3394284850b14613396516851314a9272e67189a50a26272a671c5090a1626a2670c8f70a1223d266fca5d14ce141c51c4cdd85b60a6a66dc4a709562b4a66cc405085d) (q (ReplayFast.packedGroup 6 0x3ac423543f587ea007c1ff4ec389563b063cf86710c0d3afe39e87a09d7b1cdc3b48ebb8b3218842714eb98602183214eccf305393ade3cf87810bbd3ad6142837e9d67074c1e24eb18ef61c9274fc75f0ad9382e6aa874c91130c041e448698d5a194a1b7c36f10d2193c67e488185d6382a434c86906df0dbc440481d822a05f21b7c81d06de222443bc5570cad21a603a80790a46134c43b485985f60f22428c2fb078d20fe6dd86a490530a142f247cd8f6a0c5c6dd83708d530a141bc436f80ea01e4039836f0f9a151429d854710d2220442c8e990e9e1ca4414436f86de20fc74f86a90d5a1ca442888810c9e194a428c07900e614e442c882988d21294428436f903a0dbc4148eaf87321962756c7290e9d19d617d860e86df194440e807500ee19d41b78eab87061962754c31706e13a9e103829c9d4b1ea43bf4ea385e60f0a750c4a908d13a7e03a8073036e05ea6e4c54d1ba61d2c3af88999b9215ba40ec8990c8e0d5c40e4e9d892e12fc0664e9b8b12177a74cc4d10a453a5e02887131b5e35cc6d8800b043d3a5603c848b0ec93a4e03d80e30199393e0dc8e4f01110e561b383949c2f1024580ce1700c9074624e819f160214b40e885609d2306940788d8e9d1f013c27a87b11a5204c2746c2b707720e2a745c58d0bc53a2615b83b90d1e1c041c54e878076107c2048e859c2e018a741c03f012d2c062968b009bb709846ed4e81866635d273ac0eb008639d273fc199066e35d26dcc29503c636e236cc5950db139f6323865687c30f841ef86349cf709246b64e79892a106273bc7830e9a147273ac26500dd39ce268851c9ce307846f08d790439378e0798de29cdf0c643774e6d893a1062735c057035a0332734c6810e6612c2733c32b053d399619a8d749cc700640374e618e020e4a72fc23d00dd397606584c29cb706c41d84e59859606c470d4e578b1a17a272ac56b0959394e38286c281ff03fc09c4e5180960fda727c6830d613936020806e9c9719d41b54e49893a38e2723c49d082d391619a8d8d0d32088a721c6010bf1390624e84109c7f0cd46c64e3d862e0daa71dc5ff0b95005669380149c730f542084e3780620fe2718c42d00d1388627a81309beb1d946fa46c583ca01dc1dd86c49c3b19ec0324dfb879a10226dcc2b31b7209ea6fcc1ed0b391d1e3a386269be3351428e4def86ca0ecc1d84ded8a8e02621edc077052a078c36243d987b60f6431a4de780c235ec6c64ddd8d6a06e26e2cd730cfe01826d6c0f1098536a639587a0869f091410e4347868e18b41a74d999b5a1022343c0590d0d35f62488d7c8d8b0acc3624d93803e38c26b7c0511add34ae0288d988b63016c2d8466b890e19aa330c0530cc1337e0c68d9284f301dc13c47c3856e37723e0c0791bd91efe03c8df08f7b12442aa47b9858237ea3d9c0531b891ec62448da88f57339466f4129831a04a23d1c0551c411a3602a868c8d2f016c34b479d80b638723cbc18d1bdd1e362408df88f1710b46954065809a0192030c04d00c1019e026806680c7013403145df8c9a177a2edc64d0bb5176632685d88a43193c290451d8c9e147210ec051043909ee03b827a82bb01d40ae415f80ea057a204c053081102260398088887f01e421f440780a6101a206c0530819102e029840a84430144110422580a2089210fc051043d088e02882228263013c098412b809e04aa096c04f025904be027812e887b01e421e444180f21102221c0790885022e039808a8f1312a4233427d80ee09f2222c07908890dae328836a8a47193c291451f8c9e147a1b8c65106e10dbe328836e86db19441b647838f561e723bbc7ab0eed1d163d587448e331eac38c476b8f561daa393c7b90e4d19963d186648ecb1ec46f3471d8f621e0a384c7b10e391c1e38487068df31c2437c46eb8e121baa36ac7090da91ab638486ac8ec71d943b147518eca1d423a3c7650e8d1cf63b2873c8e571d94395471b8eca1c6a355c7650d551e063cb87808ef31e5c3bc47298f2e1ca23b6c7970ed919a63e186688ef71f0c3bd47738f861dca382c7050f191d6e382875a8e671c1439947598eb21e2a3abc7890ead1bb63c486ec8d6b1e2435a46638f66198a329c7c10ca51e863df86528f3f1ef432946278f42189a3ccc79f0c4d19a63cc8626802b19a400a46658cca0052331c6630029375e06a804d1bad38d61cc82909adb01446b64d8d81fa013c6c64dcb892a372a696c0591a59374e3278dd29a7701fc69d4d3d80fe34f2681c05b1a0534260768d089a3b03c468e44538102114a04ec07b0139026603d80988467016411944558102115222cc08108b108ee02c823a846f016411b423580b208d211cc05904710a4603f8290851701fc145428d80fe0a32147c07f051d33e603f8cf88273015c09c409780f6025a04ac07b0129026e03d809a960301f4580416980fa05a20b3c07d02cd105602d8414882f016c20b441180b61042691c3dd1a4538ce0768d1699d7016467546c58d8a09ea6ebcdd700c11b662c980328da71e5c36946c78db21b1a6eac19500a20cdc6ea4e3180620852209c021005e104a717c5810991106602d84189bcb091c6f247018eb21c02716c1930dfb0cd436046bd8d7a1e8c37e47238e0a1c8a094c0f9025138ae03e81ab1c3501be02a806e9a33) (ReplayFast.packedGroup 6 0x30360bb817118193e563498d749f27112c2f14f7f8c8a3dfa782c1931e093e4606180210a8e05a27c7c2070b3d3e3600980051c2d3e2e0d9814a9f13161c2cc4f87899e1eda7c2c42308523e0c64b4b7f80b62dfc614c423085230a25bfc05b00aa2df65bf841b16f93e0e012801707f53a1e1e68e869f03089434c81309943031405a85390985312e02d805900ae312c19a8ca09eff016c02c85c09efb0e641e3435180b2015c1d3831b06a13a7e17d821098e731cc74f47478c7e1d1c3db4f7b80b2015c1cf83469ef300741194e078cfa1c442118e069d1b063c7464f77856a35ba330c661043d3dd618d837a9ee70f3420e84069ee307847b7c2c3043d387670e873089db007c012802b006213642764f6d8b6a3c3a7b5c58d0b753da61eb84529b07063c1db8d829ecf191c32c4f658a5a358a7b1c1f304653d8628d815e9ebf064c07e81309ebb013c0cd868e9eaf0f9431a4f438a5e343a6a4c2bb044918662c686190c2e3a2c2f2843304e214746a4836a9e531e7c3c085d89e371bdc3a8851e8e9f1e043a74eb180b208d401480cc8e931e9c3b4859882f71d240bd4cab8c8a195a654c3ef194f16242cc4c918c8e0e7c32d4c8187da166263dc1a31dc531ce2868c4187de3af2270c62109c2167261fc5870b32119c604c72b0edd301e0438c038f3e1ca423648158b123ac42ec47899b521e22408c5ed0b1617623fcc08100fe395a3c9c76b0f251f5e0f68ec8852f00543fc807b00fe0a5c15382f30fad0a5e14b80148faf0d543eb429780f6006403f802904260bcc15541138c9a16246d94015802a3c6a087c07b00fa072c0c34015821e150408980150fea1f5429f8f29017e020403d807f005201f442e8087052e09dc44e8535110e055c6038e5704750a5e03d807f00fa30240ab8535110d043e0898319002a3ca4040807f0fea043c29b88870a862174797889d04ee30fa087c0150fea044c18c86511e5221c414b8c03021e204444e88a11122030405984c900fe20542558856986f19042c58cfa9023020403f85e90b0a163467d86411135043e00a81131e5202fc014810f1d7208cc4084c178c8a1962408c7eb10ae21c43fa802b003200a444a83fb04220fbc4084c0389a214e4443410f8fea02fc040807f0052179c44e8277021e3d5c119410f90ae21c4060802b003201fc08785c51136106444a83fb07de32ac65385a51921043e3f5885710e21fd4015801900fe00a444a83fb021d0a5e00a87f502263ca414b48118406204240ac31904ee392c1998c40852f21744388891018202fc059807b0056006403f802910ae0fdc26184a507d620546548c1704660a5c14c8cb104a6320240ac4a507d6326419a8c44902330dc19a8c729007043427247ed8a96195a3e2c58719f510e62548d5082530fac7904113802a2092087c21107de080c63d407199fa374a00acf290fda200c7a183570f9220547ae80150a6a204200ac8090f8a194403d807100fe01f40ab86530f6a1ab46a28e990a7e201404384391812300c0be817b04ea044c087801502513d7632886530dd60c5c28a81d9029a043440c820706593d6e1808d609eab07641e24c3f88763d5461f4f5987e61662603cc03066a301a7abc5c504753d561998e4a9e8715041ab88149e4b189c406c73d09c5200e40183570ac6194403d807d0f92151479288090f421cf40e581870a7604347a148038ca2200c1ab88090f6a14dc6a2881102ae374c4064f518ac21972401c50f1ea21cf47aa86170c7a138c40c83ef10053d562878f538ca2356a7a8c6510f411fb61ab87ec9e9f1db43734f4d80f601fc17d82aa9e973a546de4f498ca61ab40be4f47887614727a2c4d109c93d0e27284d110213d062c482771e7f10ec2ef4f3d8dd61cfa79dc79f0ce2180a79cc07b003201fc01482ab055a0bcc1094f378f021bd279ac79f0eda1662799c2031d913cc62c4859a9c9719447254e6f8ca239ba797c08100fe179a796c3830cb53cae3d3864a9e53009c05e81389e4f072c1e24f259012143c40a47ff86ae0d7c3ff4f238ce613926aacd550f753c8675f84e29e3f192c3d38f1d8ed219bc30d859a9e371fe41ab882e9e330b340f782349e2f35ec6ba4f158592079c12982349e27185431084f69c9709dc72541f583ea07dc31a4f1180ee0acc3474f0f83ce095c11a4f0d890e0f442068e0f08893c2e07984c69e13122c1e885a508193c1e2d2840a9e0b03f46cd4f0380f212243b24f018aca154a77fc1a906ee059a77ec0ef0346033277dc0ef1df306940664ef7858e178c1464ef5858e0a840f4828a9de7068c16583bf07612f0e7798bc304923252779c24504a22ee2778c5890b393bbe77180cd00fa0dfa776c46108be2fca65fc3ed087632fa742ce85080d3bae07880e317f12c0624084231602102a774c7050d9d3b9e16583b09dcb17542fc4ee380fe0b3c0664ee181f203f45f24edf820e358a6cdc04f1b353b7602580329db7163c32486348d7b1af41c946c785660b7c3638dd09db30acc0f1829504f53b5e06580bb1dab08d4769c01d00dd3b4630082e49d9f069c08081389d8b12647624da1831a36840974ecd83520ddc16783b086230ddc69e4309862202e41844ecb872e0c6c1bc4ec98b0e166a763c4cf0a0213926dac5871b693b161ee84189d6316643b5877e87ff))) (q (q (ReplayFast.packedGroup 6 0x2c1a86ec6e50c47188c196409d813a0de286dc5910c69424e8498a66a0cf419c53048f986ae0d8447c50d9894a15b286bccf70c9543563188378a1a7142c57f49b786ae26da868c3531285433e198877f0eee16a2866c80d194d432e1f78ca9101b20343b750c9899e2bf26a3c3f31a8d431e82a8b16a18b16ec2e185c50465430e1f98f20a18314341f784e2a17f134479050bd87e63af284bc22d212d0ca61948cfaa17729841ae8930a0730fcc81c50b982d200b414650b78a1e276285ac35f122d423e847876ea167007469650b186ae24f2857c35f116942b618a86410cd142ae18083c2a15319241a650a7810605fa852c3010c1d428e69f83c8a1430c0c17780cc813b34ec1a44047808e027245ec35f1179427e26784e49eaf0f8c7ab509d8a0a143c57f509b840e044a84cc5890c9a3cd26fec76b1bf9425e3248348853b021c14e5095808e025a4c7c98f20d629427a7cf4f065942463b787710dd61cf4848832ca1270d4c4ee491586c22452834c35f20d1424631284e6a11f1cf4274508d8a1a2aea845ca4506a626f248cc35f123142261378e83055d421e1ae8928921f0d8448750859a96130a841c4930c1d42061028ec8a0ff129461f507d8dd21bac39e86530c3a139a83dcb2720f30d7c5344a4186be290283bc5050a222a6275fcebf09d141d62679020a0e7133c6aa5071963e1404583506f894a355a836c3f31a693b6e18d8edaa0d70d4c4e3506986ba24ca833c35313ad41962698cfa91a71414469506386ba2292830c379035205a2794c64d0b123ca2353c6a71d8d23ee1ab836111f5417e800901ea05b40b453844cb8ade132c32549db93b6299282ec35713c1409e813905b90860d5c3fd5059858e0a4282bc01f0425263e1af8357131d40061af900093270d5c4c9505586be297a829c35f133507060e080cca0a31854325504d874e4132827c8810c1d4136323865ea097139c824c73d0edd411e32285c2a08b0d2c0d3810102d129361af8a4ca08703c4264504186be29aa752cea5102140fe0db817ea07b21a40bf503b8b0e3cd281ccebf09cd40de2558d56a06b1df43c886029d6f162c75b4fdb8b123f6a819c0f3061d40c616086fca05f14242898a809a8f134474c8d4709c540b61ae835f1271350e6a1864aa05712d43074fcf9f9e0542814c2f9055d409e1af902586a620822d3c4050b4d408e1f78d369f63140408a81b71f623b1a4edc35313b5292e1af8a4aa04304546aa501f94da0d4c4f14fef86be3fba80ec35f14ad296e1af8a5aa0370d7c595501991c6045457d501795e20d7c524501596460d7c5325013963e40461af8a62a01f0d5c4ec4da1809e368275bc64d1d6d40360db8d569d4b3a946af500b8c2619ba804c50d0a1e2ad248cc3611231401e286850f157940162558606a00706dc0bc500186ae265a7ffc2fb07853ff60f782cd05213fee286850f0a022a6a7fcc19f03b93fde08a886d06ae201a7fac383078d3fce32685891d6d1f3632887cc9fe304547a44fef86ae266a7d2c1af027138b61248e2c9c0f036470346fd84921bf261fc3ed187d3b4606f8ed09e03120c7804b0181b22c026c5c0db1b153a3e0cd8e8e872b0af41ca4de5856a3792335c0d90cd52e8e24f8ba29f473e8c7d24f61832e3d82783c48f1e0d3bf61658efc9bb703cc6ed4e8183323a0213cc2bd04f11f0e06d87c28f83122c3e047bf890e1efa3dec19d0f791ece15f87b28f63014c3d8420d809608327e0c47f1f813eb60d58fac8f4703843d1469781d61a5a7b2c1ab1ec93ede2d78fb699f30b3467c4fed80960fe27f5c5a50cc13fa603a80771d513f9e254856c9fcb19443cf4fe3873219727f0c6591fbf18b46994fdd8c8a3aba1a4c31b06913f6e102859a9fb30b4c1e44fd7873e3d9a7eac2c9047138267048001001a3a127e9c1e7046d3e367c682209b8b37141114fd19af6018a3cac2530f293f3e07f81529f9b039c04d46619f1a19827d0c1e1048208726a4c1e51a9137f61f98ef09747108c5d1478b9bfa2f743c58be09bfb3e846fe4fcb95ee0fcc56b4f6582123d927e4c1e105820872741c0e11d05083613082a104193f1e2c880329f8b0f546814fc38a1e3c7a7e0c3cf08be10f269dc1ef1a753efe16083311a5514c608485311ac539f606a806087cb39f41d841f38102015c1a2833d03e618d41f280329f7b3ef4524850514cd3ef6280850914a13eee0f3823a9f730a141544fb78c5218bc12d81f310e70b2411a4863803e104242fc87310c6142442f48738a1e14144394fb5862a33ea7b7c5a51edd025605a80171bda02527d9c4d109c53ec639b875f0ae53e660f08f989aaf355c2b94faf8aee14642b04fad8a5e05a27cec32f1d99393e0688e4e9a5334a42064ba589ea04aa5d1ccbb0852332a012c025002e14f47ce4ba197422e9420d8ba29f57106c5c84fa98042005c28a81228ce719cc3254fa781ae091c15a87651b3619dc00180609f4b32ec2158ccc9f47107c2128cc49f4310942118cd09f3f07946b746b985761ae2738c2431ce13e7629f83f69f3700442064f99847e3dda7cbcbd908c62dd27bac1651ee90d46323835098d33c4c2d34c6798ce108c6344dfd999610b46664c578e2236bc6938db1001204aa608c71f0d7517061608dfc8b7f170431485be981b303462b81751821) (ReplayFast.packedGroup 6 0x9c415451a185f618328cfc097055d467629285e2a1ab20a414290d490bf217c43685011119381e2408e069da30ae47684395832a0e526f2c3351bc930de3268c369afb0b146be4e89831e3a2262bc04f18ad466e1988fc89b3316946cc8f6ea33310a401d80629d0b1afc33e8061000a087a3cbce070846349c3cb801100063a12782c0751e09414e17c82e901993d4e8c883c693a326bc4f389d10a1618ec829919921fe3d4c4c351999fde279a8cbc1db2321414e4f381d920a54656328866ea32719648c8c3a3074203328c7c1db078d40a617683c0811b0234814518d8bca33e42e14fa39f462f828c5c13306994626315862d0215461e070809894bb29745284227844e07e2881d103030d443e26884e6935326a48875185816a03142614a5d9472140c52e518386be0d844865181894a2aea14dc2770535311662285050a2228b28bfc07d00fe0dfa8b9c08122e545f6163828ea2ef032c8bb517b858e0a2a8bcc27706d544be05b912ea2ef02ec18351758352358a8b9c3d700651c0e3828702825704ac004876481f303e4095517185f60aba8b7c2cf052145b62ea827aa20f0f8c22949a9a20e144c4d44cb389ea3c12658cbc11962107c65950c999fa43245754457a106115a4d4c9a31352143c4d8516b8c920c7431a51699f4a052a8b3c3171c954596496835d14b9244e1af83611225458e0828634a2bf255c2878954863b0c748af516192b625c4286896aa2bf0c7c019515d892e130a632ccad196a0d9c6324fa780a23e9a8acc4a50ae545360e48a50a29744ec1af8353221f443c4e3513ba21628e4528850d14cd442e88585110a1e28c2834c1cd0b0538260298e0883930d7449541c18392070248ad069122a299a894c4a507d6143466050fb811a0aaa879c3ef157d294e1af8a52a0ef0e9c7b34ae3a0ee2a2c2858ae2988b28ac2858a4695bb2b74288850515212b7656e850b1505310e1f79098971731145c58423188543461aa8930991b081c4ba4c87840e08144754c7d98fa321c2ea8c8ca19b0f5420a50b1896e12fc777506b874e305a80fc63b1ab53ed61f98fb48b4f17b42d35017a2521ed2401c73710053f1e8a5829e9f871624103831522b13ed61f78a7e9d970fcc1f78a789b93156432b41d383a643fa67ec4d109a62b9a678c3a90cb112ce25d84b301991d3e3a78cf099ef0d5c4e64b1386ae2752574c50915c1265e32690f282cb163c7e340718a8a01c204ec49d0ac101c60388cf702ca02741ab8ecb13b1059667b8071013a3f840aa8165132e2ba4765809c95d3143c1cc835713aa37244e6499780e202747f081651626055457487a10ea2374c570409d99ee01c41af8357013a265a67bc071163e2ca43268cf71fc205540b28b1719fa374c5834cf79652193458f87a10ea233dc58b901f21da44ec5834cf782ca43b480f4a659aee3b2252ad14d19b9264e1af8992949f43444a9499b9956183472c860a80e3445c038901713360d7c5918b03149e02744ee4a4f899e162432686431f69266e533895114ca33dc52a407193360d7c4cd80710a76027483384d106a6151c87d499b80e2293c04e899b216137f63268dfc9f7b133c866499b840e3f0c84d863d1335293e0388a5d14e23ef4267864d1e420fcc2a38a4480e3293c1af8ae715f21934835815502ca01c4575506ba1da41aa527ca51148e25345278cf79f7a18ec103864b19ee3cc28adc7410f49189e32183150c4d3ab675684669be337c43b351598cd21d9c79851578ed63b228aac3150c861e0a639c50d18e5454e38d876ea2a314048364d578952355a8a7c5890bb54536798914b8daa1dc28a4c50d07de3eca8a3c7930c0d45161f790be9627193c3268b1298e712ac63945a98b1619042f6821b0b51450e24d8560a2831d3c2ec513f89ce4124653513d840e3b2289dc1551ba544e621d84669bfb37f43dd51379a8a1d9a89ac3e1083144ce1f98fb3226341242cf50cd87e64332897c0c9098544b60658f50a25733f488a51299a8a147a6a9c3eb094a14346a98fb2a24f0b6c302478f8ee61e3a7f0c3991fc1449624d8454a24718ec3398d36a2430fac69b511f86a62972444c1cb111144763168658a20314748808522a2370d7c4c551198a9632aa88bc3991e4d4456268851ea127134467843fd803a0ff2765cecb1a76191c84951138c2e3c824e2c63d0c722712888c3571345443e4ee850d136144361b0835711e523de1ab88f6a21729242898a2aa20f270428889a8a1f323b487c835306aa246a476c35f06c20d5c476491186be0d844884adf95be40be7fd902f220d4426190837895bf2b7c885910895bf2b7c578850b1509442e28285111525442655685031605441e5738507151d44060aa9100a20b162c2f685daa2073b3c0a551018a963f7a1bec07d00fe0df287ac0bb0ac10c86190832300653f7e7ef90f4a1ff0e641e250fd8c9e193458d50fb93ae274c4de89e70a9a340287cc8fd06ba267a87bc0cb0ac143d61cc865aa1e71ed46a28cf0a1e30f5c22a50ef894a144c2b65093872e0d224cad09306ae0d7c4ca50ed86360e9c1bd50eb86360e9c1bc50e9840e349285fc64f217d027618d83a70c8e0272873c4a9010e11a2677cf8f0f2633ba872c4f70e8a1d32871c64f1ab5187e30f832c953314242898a98a1c3134c28e50df99d2)) (q (ReplayFast.packedGroup 6 0x103292fc48501b209443008e6900d149760668657092e183a5edc3a70cb12f2e5ed8bcb084633025edc41b083e2f6a50bc64d142d496692c8238a4b703540dc52599f7609ba50bc64f0ca2285a617d257185e118c5fc525788ca117c5fb4e1d81b238748dd52558b9a182a929c01f1a0549460f38212a49f12042b584210961493628b8152a49712443b24e019c021e32924c0450245491e22f91bb0baa1cbc38f843ea48b092403451bb88be46ea921c49d0cad4906021806ea47f3c6478a82aca47b124466f4ee5857e3b9263ccc79049e2ee249fc93f040e276291dc0e708ee457291cc1fb1f71382e2688e0b0a3948de211841b179948ce00e803107f521d60db8d5c869b48cc1a6922a90cb020403f85e890c32184282850f10e92186430850910c948d6267850509c948ce03d807f05590d3600c8029069a084a81cc4d12071450621d91410a3948c631686310b7548be116826ca45b021c236522b80f601fc1555227a456489a610d227039648ac1e44c0d981a3082915c39905e60052914c0bf017a00541d84e638166398a8bfc31b22fd48461be9210a44f0df47518014a44b36ec8d94f6b8c8a3daa192c031005e0c9286dc64521b5488e1428fb924430ab40728096a43f170c69185e29b8337040df521d84b6170a90dc569032206f290cca51022a22fa90bc32b1e3d485622385e2a4270e641cf92119e9a0052907c353136145964899164a41b14bc68f520b88da30242cf52098c121742903c67500e135de6bb8598a40b170c2e35203951e0d7c5155201865634928ffc67700c147f604782aea3f72a3c08a88c8a3f30d7c62251f791b204545785071a0e22bd28f9c51123e547d65529009150d47ce2898aec9ad3037c6b451f1862e0dc613b83709fbf06940cf8fdea06b0b4c81a4f638b863d8c19c863494ab09dc52a4f6385a23d8a8f7c3e30a56116a8f6c39f1d4547ae1cc83c2a12f0e9c84b51e987060daa8f3cebd1e5538de00e8e36a28f451c2cf51e589363a2a8c3c04d009e014c5c64b858326062c5c24ddfa3a209346ef403f807e461a6f8c4d10b120fcc2cc843b1be1435e654851121ad350669a84cf1a813d1e2698f46a3c716342f2502986620b041114feb891e3faa64ac495082d315662a82410496325262acc7f048a31e2607d1910cb5302e605817502e2303a605cc0b02ee3152610cc2117e930961cf83c4984703b4681802b003e0334037839b2051307e60f8173184530866128173184136665f98beb17ea123c0f083cd083a36628f0c895040e1fd28efc5d510a5474601c91d0a3bb00e4031440380a6100c3b251db80560fe28ecc1f50515475e24d8f68a3ab1b7c16f51d383ea34f26efcddf05bd37066e08060a3a3093403051cf8c7626928e6c0b7019213128e5c105027143c624990f0a3930c641b64d69857235a476846c783c60a5436343db97de2fa41ed8bec9b9b06346e68d749ad701dc15982951ad5471e01e808aa38b07bc1668232a38703ac164830ea3833a5c20491bf801a004c6b74e55884239528dec4910bf926361ab835f131946ee23f84aea373012c10a4f1f9e3e18543098db2a36f126c22947938c061e4c2cc51b587de14448d7d0d70b3d46b60e283c0a35709c471e5083a106178a8d1c1c5073a0f0281ac5890eda1e048d1859aa04b40d42ec4fd9809645ca7c5cfd91d8139ee4f2835314dd386606f8e189be701346f94e218b6a342a6c7c25503ce08ca625c3351cf503e60cd84f101f122662468f7290bf03b402a81b11b1d1fee03f82cd0199101e24383d1080d0a3e147828b03ee178a383c1011f5919ce0cd8e2089f703b42bb915c862713ec06280c3062646ac32b43bd895215c21a6c2f704290c4e27d881300b2015c02a8021002e2b7c28b8151029e06cc08681230396409c1a3834d07060c4c3fd83bd108620cc31d86731d8d0ef602c805506be0d7443687e91d8e1cfc38386eb077a217c19647fb8ff621e240fc63f1e49206e39b8716900f163441447fb86be20d227dc4fb0ff6210c32390248ff713ec1af83570c8e1fea3fbc48f03c236622ebc4330bc513ee2eb8655102613ec3228647235e206c3d78763100e22622ebc4fb102646bc4038fe30bae14ec2eb86450c8e206c3d7876300ae015401080170a6e15bc0918f8a8e97055c6e945d78c8a191c40d87a7235a0e0c62583570c9e1d2c37886370c52202c3fb84d319d20c5c71e879b0866175c13885eb103d46b63228647235946be32388130a1246ba8d6c81b0f5e1d8c44c480f836643fa403c81309f6191432391b50a12153440d87a70e6e0d5c40791ad0a6e201a8dac647235d46ce18b836c9037357c40d51af86ae202a8d6c05700aa3b1c08681150296072c3e34c4b86ae203a42fc1fb05a6099a27dd1af1896191c410887910be21b431b88132366133c8d68ec70e6a1d0419a84faa36746bc625887910be016c02c8517193d46b602b8055235946c606a81b91b82018a8d7c8790c8a225c2028854a35b043408a87d10396052a8d4c41f1985312e40980c501861914323887910aa225c41084052352312c8d5c5370ac146a62a685371105206e1ab881aa34f048c0a7488d8396054241dc11509d1204e44691a71076204a8d3c3571119469602c80570c6218a41a6483b86be3dec41d4f239e46192a8d1d14f03f6) (ReplayFast.packedGroup 6 0xb1460040a980ea02a40008be5071646c494cc365252f05bc0b352518096494294ac0cf016a01a48ee806304922fa401a8beb03ce45ca02ec05d01de052c7e280f317f2033c05d92931c722fd46fb84230e2a1a0403491dd00c608f41248be9006a49445f5529381e62fe40778be7019e02ec05b8bf31dda466421486770d021c243998fc1095a14642b185690ac22ff2948c18f056e1d927bbcbef04a206cc02e80f502a6033c73e91d1006a00145f481eb1eee2fac0f3825704254a2e03b82bd1b613f16948834316d20294057847d1dba37161978e39192a10445f985a10c920f8401d833d17d609246e2434382820d0a708c2b505762fbc7088bec868704f49458bf91f8a2fc419d83431dba0f846815291a5162fe2947cd2317ed4a36775928b890a30027e2c15317ce04d402b847d17f60edc2768edd97ea39562478c0098473eb45f244ed9846340c7e284ed14bb311452e4e2787b23b72203c05923a201845f4803503ce00ec01983d917e50b8e029847f00f20374203841b08422fcc5fd80431cea2fbc94385f10eca1abc36b928509560eec17282e3048a092c1498beb1c4e2fa22f8c18d02822f8a203c0dd00a611fc03c85f117de4a1c20387311b6206345f18d69249e4a026b4c601180117c606e83d108fe39d477685f1031e06340c58bf117c62f940a08bfb1caa30043988daf081216947678873867e2faa2f8ce751dda2fcc06e83d100a611fc03c887308121c346d7871f0e6236c421f91bb0be23002439c49f086639d423d8eed01d609942d08d1700de24745f4801d048221cc5f544079b5e101c6b49283a5062ff26b4c47f07a236bc2048d69031e06340c58bf117c62f94767833f25132fac7cdc5a5180135a6943847f07a236bc20485a101ba014c03c87650d121abc36b871f1ad22fa468b9285017202dc05d856307763e6c2b08beb0a32091421e84a905c935a6029807908fe0eec1258d6918014a1e15c8c00a50b0eec0de528389ea13bc5f1928182822fea93fc4ef17c649f609f8bfaa4f72fbc12680df05723e943008f1905c20a545f6446b88d612c293cc13917c53b4e76980bb0062106492bc5b517fd3e6e0f38255046937d62468df517f93dce5f883b5072538667b98bf31a0e1e1612e8bfe825b1e1409e8be324f22fbc7cd8beb04ba1e1409e8be324f22fbc7cd8beb02922fec24780e924822fcc20e8f730e2236bc6938731025a0cbc1998bf105a23de2096c055025a04bc77081890332066c03e8bf117fa0b4442f80cd17f2126c92b8e189f370ae424792690b4a0cd411186bf0d86349c38a8f9b025949e63c2848f1cea2fcc0a48bfb083a3dcc38887131b5e349c6b9873124f22fac16185a5066a0894007812ca4f339d45f9826501d249e41978ee8a4f303a47af812f17ca06240508199033601f47028bf117fa0efc24d849723862fdc5fc85ff237549de5f592651b311e166f284f30f0949d606c8064a167108c2108b690f0b05245fd423f852a08fc170446b8846123c3c68df7081611ac5fb854f0f0a2ff2367c5d51db21b3c3828ee49ef33de40374ee984b242cc03745f5857e09ec77485f6874b3c648e28059067e0e9493a8be2874b1a6c3ac91c51e32168416680b7074a06c41878ffd17fa17fc2e98c01092217d293ac649065e49d40d49266a4eb38348f286568a630cbc1ce83bf072e2f9c298818d1dc235d2939cffd06ee499e6c68be49cd70f3c9208bf28a5b3e7c5f6807f0a5a2da41d983bb17de0b2c075926717ca01d46958d6f066a07845f18be91cd6097c1509176a4cf03ac1658f9f17da015403e81a9019a3b3419786471a5601e45fb849b0cad3e7e03b8f9e8a5b0144939927524de01dc03a83b3065e2fb47668be483d7012c0c48191031e06340c58bfd17e22f8c5f284970aee015c03e81010ac23b3c32a852d067607ac93352759d0a1ad437e81b917c605bc937833117e249cc03b807517da2f940808efea4e71d946b78677000a39f2938c07700f22fb45fb84931dc549be1118d2b1b1200048ff526d9c662ffa934c23f048e2ffc5f48b6923ae38cc5fc51d7848a180416185a5091e475c934926b8b4a123c6d78dc30812004c7b751d797fe44945b482c30b4a108468b8bfb01d205045f38be307760cd47688d2f0445449606f82c3048e43c62118fea9ca711bc8784df5890e12045fb8bf90102217a6f2c13d17c536a60ce819517fa14bc5f24d3b9bca2f8a3c2c4811b521e1438e8daf0e5a102470c83cb00260f3422e8d3b17e536a615c8601090217ea69dc49b01020ae4300848123ae449429785d317ca3fb40ca818b03262fa45f88be717c634ec5f585a5047e17dc729821e9a77015c0c48bff0c02037c168833f019a03a45b482511a7636e48e28bec88d7003415c860101be12040298df507a20f345998da908d549a63c285fa9c4f09547134fa597de2ffc69dc2b901be08f42118feb17d61804240825717d200e403286770cfe1c7436f82e105260a545f68d3b0ba617e2201c075035a015c7d28b69028204f45fd8be7084210740c58bf917e62ffc0768e331a0e125c73a8ee317d208f412e8bef17da0a545f582b501b6362c35c84030dad3e960d68425083e108c5fd8bf317f2125c2bb8fa50ac2006c017853907f1499e1ec8032a4cb3464931c24117d149862d283cd091e)))) (q (q (q (ReplayFast.packedGroup 6 0x37c5f3827917f238cc5f48531027a2fc213cc48f079a037420d92c308122fc438881a90362349c770867317f9017e11e80b7018e3b52008c0c716d22ffc0088f0f1eb900465ff8b69009a062405b80c70b4216d42d98c0117ea123c0088be3035a069c0d08bf117ca2f9c162807501aa3a1c344868f17e636ac3ac85fb0bfe017c11991c503be2fb413c829305b20c2c5f7405f818602f4118824f067a04dc7138be880232ffc60085b517ea123c5b4805f00222ff40d292c680bf2da4063823303ce3d72008cbf509ea30042d08189019202dc197812f0d3a349c38a8e070f6238942068bf917ee017c20f83cb001a00446cb8bf3058a0ae415f846f17e22fbc5f68455073a0e92964c1af034a2f8c963d2a517cd226627788990aa64b163ab87109afb35f45f74e2589ea102a04fc23d013e068c7128be6813f1e145f8823d16d24b140008009013e0184740c6770d263a02962cb6917e20b149528be7033e06945f28bfd09224b1401c8be904a6486c06b8beea58b06945fe8491058a08f402781891ace4a9e06b8bef23df096c5ff4e2583522f9403a878516d247fc8f78e25254d47be0d88bfd092206a45f280751dc2062406480c716d203548ff8cb323de2fd2961c189058a123c6d084f517fa06ac5f28ee1258301d46cb4da198ae368403b800d17da10342d08f18a56f0a8418552a783ce2fa2952c1b3247b04940a5521b81fa01d40c483331b2d47fe06480b701860afc1628bed17e231ec0d6814aa3df01d4343803b238738e45f950db9ade1d9400291fe9c4b068c0d88be7247a2ff2093c1ef17da01dc0f38be904522f8c71282d109ea2ff40d881df0b42300424791c321b62fdc0938bf91dd603cc5f38bef049a337a86dc0bb03de07c42c890db0bca47ba8e1cbe917c613d45fe81df0052008c00e80cd092e126c5fc8bf7024e19ae0378b68824f0f4402980391bee19ac38681270cc538960f792b717d9387e0d6813886c70cfc06f83631c4a2fe21b1ce7517e6037c5f3833f17e20edc95c832f1c3e16d41b1841b17e9387e12c82c91c3e08d21b1c5a10b6a2fd46008481079a0b1420483630e2146c678a8f5d849e2fa26fac13f17cd369606c921a9b3b11fc1e7843e9ad705f45f884810a5a2fac16885a11ad62ffc12e8ed49ad716842968beb01be2f9c06e818d00a603ac5f783bb1ad62fb40368f188a5b3e6c0f080df17ce03740c682210d7e36742968d2985863002298c2d101da037c5f3818d1cc6341c037885f17e600745fe83cd046a13d42d085308d7b05f45f880df17ce063411e82410496398c5ff8beb17de39d416880eb1dd201bc5f98df5065e00741e682350b420e3c5fc885f17fa13d4298cd29025d0e3e7db8341067218d473a8bf3079a0cbc1688df501d6037c5f38e63031a0154171841b17ee10243888d27025e35d429884f51dc2470c1838bfd0356126c440417d8d7a2fe402980df17ce063424080dd06660edc6ce8f5d0d36367c38086b3251606e40be80751b4905f60be86a51b763aa41c74f5d81be2f9c0c680531aea00246d2d1b10161367606f8be701ba06345998d270d6a36347a481b899c70ccc0f082410582087448bc6bf1b86349c6d886ed801235d235ec33301be2f9c1db818d027a2fac0f0824105821af410e43638dfe0e4a09ec0df17ce0edc1c1818d17fe09747128bef07820adc5f7824b0fb2014c48b82071caa3672096c33317c5037e5ff812d01d2037c5f5825d2542007c03740df980203a468b8be91eba08f406f8bf12336370c36d86bf0dda349c1328bef076a0cc410c8ed117f204f45f18da517f62fc40928199068e0d8c09784f119c615ec5fe4f5d81be2fc410c80e9029249040378bfb17e604f400f92a517c60d1c19b88ef084e340c5fc4de59f422fa206fc0df1bc939867628bf69b4b066415b83b502922da406b82511cc236926f2cde5025b2fd40968c009bcb01540748c7b17da345c5f48f5d04ca2fbc15d81e1047a08646f2821d0d7636ac76c8c010baa4a3a7aec0e91a2e2fa410c8149248201bc5fd801f048230042088d9881bf037c5f5825d0b6a3b5a06fc49917ee12545fc849d08fa300406f8bef0d2e39d413292a5254d037e16180e91a2e2fdc03c8bfd17f2091406f8be903c2086409e8de517c608746b98f5c9bcb2fac19a8de49f03066402783371a5e36c46df8dc3001e0892697c00900163e0211fc60101be0ac416882cf17d62fb48eb926917d21ae4697823ea57f0ac416482cb17d62fc40f283371ebf089434c8f5ea57b0a9c14a824d11cd4aee2ff860109922fe295cc18d031e4ad65f1833f17e1458e19f81390206458a957c0f317f24acc06780eb16d203bc5f392af17d601dc05d80b925722fd495a8235047608f466f82bd17e20ce41a09134a57303bc5f380eb16d2063403b804d01e62fe4067842323ba19dc3b292b7857e300295ac03101761062959c47f09024ac65fb8ec517e94abe0c682bb0df937be15982951bbe37bc6e852ad89ea49e2955c12f17c5344e2418d12a553174c14852a782922fcc23d8eed17f62476213891ca4c708f40768e4d24c54a96020926282571cc43968d9f02554a8e11e8d1700de2fa400f92a104822faa950c5b51dae106294fc05501d6033294ec32f067e36345f147078a821c1a94dc423084a2fe42bb8bfaa363) (ReplayFast.packedGroup 6 0x2da406f8be70ad2120c06c801117d601440c4819f17c606b40d38bf117ca0b0403a80b10d6a14c20cfc05f17f2120c1c58b69033e2fd406486d703522fc43dc82788daf00445f5838b16d21b5c15a8bef1a322fa40f08be5033e2fd406483351c7e090434d8d7304421ee62d084168daf2f9403a8ee100be2fe424180d900222fac0c483351b2d0e2e09b805f17f2067c5fa80c90852470a09bc05f17f204dc23f8bf7033e07066918bf483430edc6e6413780be2fe406c81c1026e2f9c0d08b6907162fc40d68be303622ff42b481a91dc22f940088beb066a38fc6e6869b077635cc5f78d1917d2078412082208717017c5fc80d9038206845b4838b026e2f9c0088beb00a2062416080b10d6a09e45f181af17fa15a4298c3b7037909e60088beb00be2fe406c838b03120b040cf8bf5066e34ac11e82788717067c5fa80c900f22fdc1ee84108343017c5fc80d900222fac0d08075000200245f281a703522f8c5f88fd11cfd0686600805f17f203640cf8bf500222fac028818901920b0c6d8867b2332470a09bc05f17f203640088beb0312037c0d081a316d22f8c8188bf081b3036406e8136838316840cf8bf50192105a0cfc01117d6067c5f181ad17e20b0402f8bf903422f9c06e81c116d2108c240838b0a5b0924330438b80be2fe40cf8be303422f9c06e8481034e2f9403a818900222fac02881ad17e20b043b2872d035e2ff42b481c116d2108c256845d1a2617fc0588757019216845ff85510b9e146428d823d17ee37cc7b4803b17e507060cf8be30282017c5fc819f17c606845f381af17fa15a45fd8583084206962778a92833f017c5fc848100222fac0c4819f17ce03740d284f517fa06c40d58bf117ca3b8416083372581069602f8bf9033e2f9c06e8481034a2fc40d48be51e0a00445f582b517de06945f8805f17f2067c5f3848101ba1e5c5b4801117d634645f48241066a14b20d2c05f17f2067c5f3848101ba1e5c5b480b717fe345c0be8be8833f017c5fc848100222fac06f819f034a068c5b48be517fa2fc406c84f50f71017e5ff805f16d2037c5f3801117d60e2c5f782b501b607021c5c0c9016e1824264853f239907060088beb0f862ff40e0853100ea00245f281a703522f8c5f8838b066e1b5a3e1c7c3035e2f8a3e1c1ab17ca06c45f8801117d60cdc6ea86d78d3200445f5805f16d238cc6f2453180be2da47198be900222fac028818901621a3c6938d730dae14c45f146d780222fac0d68bf106623e82298c05f16d238cc5f4801117d601440c4838b1dc206a46718bf0871700445f581891cc9017e0088beb00be2fc40d681a917c62f941c58d271c7d0e2e5ff805f17e206c45fe81a903462f9c06a81c117ca01d40088beb00a2062433e8de117d202c40088beb018e0aec15a853080bf2ffc0088beb0312032405b82c107162f8c0d381af03422f945fe8be700ea035402f8bef0c120edc36b86af037a158c26446d780222fac028818903821d9202fc38b17c606845f380d5034e2f9403a81af17fa00445f58189019202dc12383b900be06f42b184c900222fac1608051031217fc3e18c0124961b5a02fc38b17c606845f380d5034e2f9403a81af17fa00445f582c100a2062435786b50eca3a1424685a100be2fd21c5c01117d60cdc160818911460e2c5f380d50df9228e0088beb0d3635cc124801117d60cdc5ff8189018e17047e48d6d01ae2fa4298cbed17de0f2e1508dda813f07d4148405f89123982008c05f031235f4349801117de09645b4809f259201341e58bf117fa19ec2988be701aa4a945f181a717ca01d460091ff092236c2298c1a1025a0e2a008c011027b036c06b813797ce037c5b4409f80be06b404f401180220eec1da8be703462fc2008c0110db619ec451401185a604f402f80110a6204dc5fa83a517d209bc2da8ceb17da0acc6f541378a6235f4349805f00222e945f882b705be0e9414982b716d235f438e86fb027a06240638be9026e0a541998bed17c607bc675828d035e16842e98bfd237a30025d2c189035a06a40d88be31dc22e945fe4d7d8cee228e1e5853116d1218e15982951b1514c63c2805e8797017c5ff825b04ae2fbc5f480d723a10e9612b8bfe871706840cf926717c504de06b83b5056e377c1c58293052a04da09ec05f026a027e5f1809f180104de5f6836519f1030e20b8bf480bf04f40618b69026a017a061c0c3027a06845f380d5009a06bc5fe81ad17e200440c480610cf604dc8e28bed251607062488c00826f04d409e40c3827a031c06180bd007200ec5f48bf303ce08d41198649067a04dc713413d83822ffc02f8c0117c602dc06383a517ea04f42d08ed4874b031c769839d8b6a08d20e0cbe316d207049528be283832f9c0d18bf1034a2ff40cf8be5018e070411a82330b420cbc6008d8d09220b1434d921b0e021d6406b8d7c83832f9c0d18bf1033e2f9400880c9018e030c05e8b3303e207bc5f6838106ce070481e88a284f3032405b886300dd017e05b80c71ef100460c480b7018e08f402f8be3035e06845fe8be7002209e411c814117f6159c6008bff092249042da8bf311322fd213cc05f026a2f8a02fc23d04f2017c0084279847a031c119801d016e01bc008405f80be168411e8bff0b6a30045fa813d891e02dc9208bf3065e)) (q (ReplayFast.packedGroup 6 0x2fec05287870e4246f43df85d315262fb2052c0d917f2125c5fe849317ee146c05286a10eae05742a881b51be91b2e78492c50f790e5660086cb02022f9403a80a3032a16e45f580511a2a1a3c3ac802f1a422ff41ca85a5082a2fd21cac0a3237a174c1ca4d218b722fac028810117ca01d405181951a2a1a3c6b9802f1cda2fd42d283311f7e3e84934824917d22fbc68c8b689a2b123c24592b08d971914365439582022f941c185b917d6040c0168a9317da0cc41ca46cb980204045f28195070616e45f5805100ea041408180a301ee00bc01686350b1a2a4c5f681e506ce1b2c13e85d517ee345405886a102be1464690865e9a2b00bc689c485091e2fe46818bf48d9701d405180f70d9636ac350868902be123c245851917ea34c45fb4a9386f60a421cacd490d7e1bfc1ca45b9826616e2473c78516d2218e8f78fa48b730414081802d0476218c5fa85b78b6e16e431a4863805a3004119810117ca028c431878516d24a9c549819717fa125c5fc88e71f49341e1b292a895271e145b48c01091e014c11e80751525218e016823310c61e145b44863804e008400880cd019e00b4600848f00a608cc11e810117ca01d405188631527359c01c8bff1147095c5f44863804e008400880cd032e062c5fe8be71dd63bec7d240a381463002057cf0f17fd028e4518863056200b415c8bef01463a2c055d1ef0469028e15c8bef1526228c43182b1005a028c11d823304b63daa051c8a3057e2fb42f082b917de0b145f88a9317ea218c05780ab01460ac407b802d065e0c7c19f83410c6a2f8c26d810917ca341c2d0822d0b76344c5b483cb071e2fe2689ce871aea2fcc6938d05041a19f45fc8be908464772683c2351e2a08f412c8be916d200e46f34a9395262fdc24c8ba5805e1042549c8a310c610cc60082b917de178c7db8bfe9147218c158802d18020ae45f788a311cf47bc11948a390c6300415f8bed1ffa0b141d38bf090e73a3c5f148639a522faa424c6570c52178a3fbc03108291f0e2ea8bec8f730b0c27a85a51ebd1e76027805110e62f8a397c485091e122c5fc8bf517ee02043ce472d8332013c06c872f07b219dc33d86931aea002439643d981b246645f983d900c6108c5fa8bff0b6a1052397c199009e036400080031aea367c396cc010e1f12141628db08ddb014406c8249066235b46e1928b031e06645f38be3027e38c45fd46d78b4a1022364c0ef061617c61508f5c88172fac0f08bf51ede1b0c6e18d730e2a102c9418beb17ea07847b786bf1a4e370c24782c300a2037c5f381a117f203643648bfb028217c45f18db1066a1bb2364c0d917d62fd40f08f6f0d861ccc06f8be71b32493c3008bef1cea2ffa205c48f0586169402880df17ce4984206840b17e6003402186c917fa06845fc80d908421a3c2f88bfa8d93037c5f381911b62033c06d806f17de09945ff43cb84ca4822033c0df16d22fac12484010b7e2fac2d080df16d21094247806720523dc435c8bf117d22fb416583ca80cf1b0c6c487150cee102400380668d2f099412c85be8a63108c06c848f00a60afc03b8531033a066c0c88bf117c62f9c16584fb0d2e168436446978596108c06c848f0d2e1b26364823d1fd647bc5f546c981de0364187813f0bfe2fec27785651a2a102a34bc5a517fe2fac12d833f1fa914c621180d9091e014c15f80770eca19dc29886970b4a2fac78a8be9007246c4032469780ee0afc247805301b21c3a298c05301b21a4438a87650cee108c2d08e0089f70ecc06c83bf17ce06446c08da484f70b2412d830b0902126c13d8bf71bee1c4c3ac84fb17da0afc2ea85fc89f7126c5fb8df70e2a1a0421180d9054247745f444a197da077c1efc2bf22d909ee06c80110b420f745b484231f362fac164825b1e2a3c64758823506162fa45f6849b03be0a4c01c8c0117ee0afc2ea827b0d9219ec127806487bb004406f826517ce398c1718bf709363814944427984f20e2e1258be884f3345c05c8f0f048a2faa0d0c19f17ea037c5f3849701da06845fd85f10aee13245ff8e330c122fa45f7824b01be2f9c3048bef01b6300415c848f1c662fa42ff80ed00a60154008827917d61fec5f68077052a36da13cc60917de300415c8e3317d203b413c41a197fe03b424b819f17ea00447198be903422fbc1328e751cc62fcc70283cd083a2fac60092630fed06867198be901da125c0cf8bf5250e0684683823d04ba2fac600827981be2f9c1dd81e101b601540088f6f0d7e370c35a86db10c60b945f692bb1dc6158c5f8818f037906860cf8bf517e610741698e3317d203b424b80550022092c0d087fb04ba2fb4153829511cd06866cc8c00833f037c5f3805500221274720802f003e2ffc34b8bef0342067c0a68bfb077613b409c41a1803e1a5c5f7928701be2f9c06d83dd17ee01e41ea8bf307be00bc0088bf908f630bc23f81a117f615ac21384ad10921cbc396871f0eca4a447e0818d03162fc428c8be317ca391c09c8edb22e9068694380df17ce036c72385f10b6a30045f5860100a21d941dd82451b79067e24e857709f6062629c8560826f495c5f5405f9ae63522008c18900222fac02f8bf901b204dc1c58b6901be2f9c0cf8bfd035e06c40d58be317e22f9477082c1066e01d46cb84a10341067e02f8bf90716) (ReplayFast.packedGroup 6 0x4afc1b383370f7213cc3d9838117fa2fec35d80d90d3e2fe47d7815e826f035c5fa810517d616940098be3026e0cd4085413780262f8c0828beb066a0e02085c0d717ea004c5f180f70042009c00880cf01b203345fc849709262ff47478bf6820b00b4082810b027a2fbc16480aa821709540098be302160b4409b8bf08217300403a801317c6064c051804f02aa041412a80b11a4e035c5fa80f7005a004411d8235065e0c7c4738dbf0ce6042c5fc84f317fa136c5fd84970aee158212ac0d71db904160aa80d717ea00b420182d108260414119832f1caa0952082c45517de055420182d10826004c5f1819300ea035c5fa804f014630040828785091e095c5b4876517d219dc8e84455805a11548f78d2c88ab01d40098be30326028c0aa840305a2104c06b8bf508aa2fe424080f7065e365a22ac15508060b44209807501ae2fd40098be301460084013801101e639640668bfd08fa32ca209c5a101ae2fd40098be301ee0084013802d0022033c06c813d019a2fe45f78105092e124c12d8d2d17fa2fdc1978e8e8807004c0aa9189005a2ffc201813d17de096c696831f0695100e5f88c0100a20e0606b8bf5091e09560098be300ea064c07b80a31b2d04de0c98075009e028c07b80b11a4e01446ba4105a31248c42dd862f0215035e08280d7026d0656009833517c5057616582cf17de2fb409e82471f3d035e0098be3066a035a099c01317c600840138011026504160178105083104ce72c80f317e2381419b8bea825b00ec06c8e1d095e2fdc22e8f42820b035c197801317c600b4065823b02030cd45f540d7974a12745fe801317c611f40cd849517f2036407b80a309322fdc03c8d96814b1a646a44051825a004e600801300a22fbc16582c705922fc45f68beb014a1aec06b85a10662352206bc0a50d76004c0288bef05922fac1658bf1058e2fb406b8bf506621eca06bc0130196104a052c10117ca004c0288bef05962fc41638bed06ce0b245f581e5014a032c05180f7005e36ac34f827d02be174c2ea851908b62fda028c01301960414081802f00a22fac06b8bf50b6e106206bc10117ca004c0288beb05a22fc41668bed06ce029409e80750146035c5b4804d091e02c437f83b50721035e0808be5002601445f582d117e20b345f6836702060e0405c801b1cbe2fc406f8be7077204f416986c717d209541e088fe80a3004c05c801b00a208f4123866a80cf04f42d28f9917d2475c9368bf880a300bc6898051027a0294009810117ca01d40828103014600bc3478d7300ce2fc4052810117ca01d400980cb005e10445fa85a51f7d019e06582cf17da07947b7806717e9029600980cb02022f940828103014600bc01080270142062c0ca8be717e2037c77e82d118022da45f78beb048e019c5fa8feb084a49f2033c5b117fd004e017801300ce10445fa4067814a2fdc6008067004e00840088013019a033c2dc8beb00a204045f28075014600bc2d2848f08062f9c0c5868f0eb205742e985fc814b300403380270042004400980cd019e02945f885b917d601440808be500ea028c07b802d091604cc5fa85a508062f9c0c580b10d1e035c7cf86a10eb22ff45f68f611a0e17f2201c0cf01be3bac1cad0b31fd62da2099c0131749035e02880751a561a3c8e0832f1ae6100a033c013020a040c0178bff00ce16c45fa4067804e004400985b917d630049348bef253e06d2009c5b917d6035c0098bf502663002009c0d7047a16e45f5806700262fb423e80bb00a204045f280750146127424c8bfd17ee30040cb851b0d221c8c3e08e6b036b09245b440d78b722fac033801317da11f4028810117ca01d405180d717ea127424c8bfd17ee30040cb851b0baa1a4439181b481af035c5fc85b917d6019c0098bed1802079423e810117ca028c7b785a50d863e7c38a8197072a2ff41e8825f89362fda06bc06700262fb423e85b917d604045f280a3092a125c5fa8c0117fa16940cb8f9e80cf16e45f5810117ca041406c8bf91802125424b849317ea2ff42998bf70b4a146c099825f16d2035c06a8bef17ce04fc5fd842500ce2a7a12fcbe501b22fe42498bf7092e2ff428d84951802037c5f380db17de097c1e585be84bf037c5f380db17de2fac06c8bf9092a2fd42d2892f04be102c5f44133a4d22fbc124926516d1004e23e85b917d604045f280a30026065c0c58bfd17ce127424b80df18022fd45fc8b690b4a42cc296401388fa02ec0528bf10b722fac028810117ca01d405180b10d1e36c43508d730eb236bc60081330932126c2498bf517fa2fe42d2839500260f347b78bf3047a49a45f784550ba617dc5ff85ff1cea0c3c27d8b6888ab03dc017802d05220d940af851908e611621cac47d08121e34210928116d104ce0808be500ea028c23e85b917d6014405886a1180236c46d7868f1ae602945f880f7005a2fdc1ca829106ca3d845fe849d17ea16941e884090266100a1cacbf7180211f403a80a300a21a443918db11b5e1a3c3ac85d3036a146c5fe849d092e2fd45fc85a507a217dc20484a7087d06d623e802f0036111422083cf08ba0fe45f9415d88b614e422a40a582022f940ca83830b722fac08180a301ee0084013802d002230041ca80cf01b203345fc8495092e124c5fa8bfd17ee169428d86cb09de))) (q (q (ReplayFast.packedGroup 6 0x78460091251ede2da46e180df0db609565f3823f87763b420cad1d71801058e0cd819d256902960528bfe82bb036416882cd17e22fb4600819900ee1c3a09bc3651d1904ce09991ef1fa904ce78a8be9007203bc5f380f317f2013406792b9049e2ffc030825b0cf63c649598bed25164abc95a413180720ae409e8feb00ca2fac33b80591b8e004415c8ed91fd62fb43fd8bea82172fb477f8be4820f34ec5b44105898a14fc26440f7865e035c5f582490445035e197860904b60cfc8198dff17e102ae277927c80cf0b240338bf5046a16840088c010e5e3a1c06c80d517f22f9c1df8de317fd019e164839d17fd017e6e382d100ce2fb42ea805f17ea16d47b68be91db22fbc052c25b0fee08d2033c693091610cc0338bef04b6471478c832f067e3a2c9398be280cf07bc03f82d100f20b4c09e80671e1e33ac19f879d17c61d940c98be501470abc188406785a201643858079002216842da85af0b662fd402983d10eca10248b18be30f6206345fe8be721663a445fc405f85a21c746e3848b0baa017c76c8be900ce3c3a02fc48b0e1217543df85190e3a2fbc02f80678b4217f202fc25b0baa0b443498dc7001a00447ea823503be09f41b28d63253a2f92028cd6317c9004e164860904b608cc819832f1bfd003606b8bf51caa30040068bfd00be0144055806717ca035c5fa801317c6028c07b8021004e00440838bef1c562fe40528be7031a1e5c5b4929f09362fdc03c8d9a814b041411e805f001a2ff4010806717ca041c5f78e2b17f202ac0098be3014a2fac02880a301ae2fd42d28f8117e2009c06f8efb077e03bc8598b69093645dc1878f0704862fdc2ff871317d21d6415087c30bed041602f800d17fa00840338be5020e2fbc7158bf901ae2fd40528beb0b4a0144055801317c6028c082818d17ce037c1ca410781ae2fd40528beb0b4a00345fe805f00a202ac0098be3014600840139269020a06345f380df1d222da48928bf880bf02ac0528beb01ae2fd40098be30146041c02f8c010b4a3e045f882cb059e2fbc5f69269047e1ae45fc86c30e2a3c249308bf71a0a2fca02fc0cb015602945f5800d17fa035c5fa801317c603dc05080d9027a2fe45f78133058e04c46008bed0d36169402f41079802041c0338be5001a2ff42978bf70a3202ac0528beb01ae2fd40098be3014616947c08f0d17e217541678bec820f032c055800d17fa004c5f180f70142036409e8bf917de04cc163813118022fb434a871f020d02ae0528beb001a2ff406b8bf500262f8c00884f317f602ac06c813d00a22fe45f780cb0aee04cc163856118022fb42d28d491822041a055c0d717ea004c5f184f317f602945f5800d17fa019c5f280a30042009c055818d03322f9c5f880df16d230040858e9117f242cc1248fea821715e405c80cb1a3e0e840b18ff88157004c5f180a517d60cd4600801317c6028c07b8d9701ae2fd40528beb0b4a00345fe806717ca00bc03b807906de2fb45fb849b0a5e116c2f09046814b00345fe80a5059a2fb4600807701460b245f7813d00262f8c02782d117e206643488723020e1d9435780cb002202ac5f383b90332388c2b0410780ce2f9406b8bf50a3214bc3df8bf6815702941668bed00ee028c1648bef027a004c5f1804f05a22fc40cc86910e463004065800d17fa019c5f280d717ea02ac2798bfb0af2057468f8bf70a321efa055c0a505922fbc09e801317c60b445f88199059a2fb403b80aa814b02945b4806717ca0424017801b0042009c0168785046608d40ca916a814b035c5fa801317c602940068bfd00a2028c07b802d026e042c0cc8bf1180200345fe80a500ce2f94084810701ae2fd401686550c6a06544318234832b16bc5ff415d8936483209bc0d717ea108c0068bfd00ce2f94017801100f200045fb8063093614bc22986810ac2117439985630959042e0278d970d221a1c1978715000e08ec2d0878c814b00345fe805100ce2f9406b8bf500262f8c02780a301ee00bc0108027005a00445fc8e91092e2f9c066818d01da2da405284f317f615dc2b085190a5e2fdc03c83d10d121a1c38f803b007210f45f98be908ba3fb2052c00d17fa019c5f280d717ea004c5f180a301ee366c7048079083e2fdc5f9852f1a09014601080270022033c06c80cd092e2fe2006c54b00a20034197802d014a2fac1688cab047502ae05180f71b3500360528beb00a20b440098be30336035c5fa84f500ce2f940848107014603dc01686730d3a1c540558dbf00ee01e40068bed17ee10341bb85a11ffa08ec2f083410c6902ae016813d021602ac5f74051814a2fac0168bf100a204dc09e8bef0592042c055c5a1015504de5f880d717ea03dc0098be300a219cc34e87151b3e02945f5819b09ea019c5f28107009e028c0168dbf251600345f6840d059a168411d8647069502960ca813717de035c5fa8c010b4a02940098be3033613d405180f7021634bc6df40a581ae2fd40098be301ee0b1c1658bed17e20cdc0528672826f300409e801317c6066c06b8bf509ea028c2d29269020b3a5c8df840c80cf30040828beb00262f8c0c9807501ae2fd405185a5091e04dc12a8bef027a019c1c08b69066e05745f84255826e032c06b8bf5020a2fac2d2801317c6064c07b8011058e0b2c5f68bf103ca) (ReplayFast.packedGroup 6 0x2fc415f85d50bfa1c0c00941b9a38a1e5415641b5803e2da406a8e8717e611d4260853d07e902ae0ca8bff003e2da413d8bfd0a6217c45f6405397fe30042d9819505f60a4c0588141003e2da40298bf904f632aa029c47d0196031406080111c36124c5fe8bf700a602aa0cac0b1028211f40658bff003e2da418585ff0c122fe406c8423032a083c5f480391602037c33b86810e161ccc6fb84b117ee126c5fe856909ea49fc5f34195803e06545b441a1803e06d20cac24f041e2fa206bc5f517fa175412f40ab815619dc6e386fb0e1606543d880d717c502ae1e880ab081a1c343888dab1a4e1bfc0ca832f02c6035c95541959a5a471425040d782c6035c19f82c517e102ae00f8b6909ea2f8c0558e7d17cd050606580c501822ffc00f8b69002208f4130825b17d22fac01c8c011ee21b0c6c487150cee39f45f380df17f2386c2498bfd17ee1ec493f8f0881bf108c93a40b181be2fac0ca8bff0b4202c45fc86090b8d02c600f8b6917fe02c41308be9007208f42d081a108fa12645fb8c010282069624f8429185e38741e792750bda19dc384843e8343007c5b48bff016209845f4803901be2fac11e85a10022342c5f9842924ea19dc6c4919b17e20b2c09541959f362fd2058c0df17d62ffc60085a517ea02c45fc860902bb125408240b18162300406f8beb0b4a2fd42d08ec517ee122c03c805b0586007c5b4804d002203640ae82c71c1a0c1c187849d054217fc5fe8be9048600e40ca8bfb1ace067e0c8819b17ce04fc5f14195885a1594734927482bb03645ff8c0101be2fac2d28bf50b423b145fb801f16d22fb409b8141a19a2fca09bc48b08520f3c71d92468163037c5f585a117fe04dc2ff860905e20bec6008bf9058616945fa80d900221cbc1d9801f16d201340958ec5093a2fdc5fe807909f62fc40ce80b10d221bfc38283910bf23b941b285d322fa2fb209bc5a10b962ffa095c05b019a00ac20c40df8b422ffc12d80df0d162fe206fc5a117fe096c78c8bed002230041648eb101be2fd400f8b691f6e108c2988bfd093617a45fb85d5003e2da478a8be904b6093c49240df85920292029c01f16d20034001803b00722fcc5f4879503ce389c197833d10e5007e00f8bfe809f458c5f84043852a0b82020c13702cd007e06f8be700822f8c027818d00862fe406c801f047a099412e826317de2fac5f4928707760cd47d086bf1b8635cc69386b50db635d40ae82e50012128c347401f9802007c5f7928700862fe406c80df17ce01045f1818d009e1214300814117ea014c5fd924f09e604aa029cbf500862fe40298beb24d206520a0c04317f2121400f8bef250e036406f8be700822f8c0c6804f0776067c5fe856902ba1adc35786df0eca3b4403b8009048a2fb46e68beb065e471200fc0df17ce010c5fc80d900822f8c0c6804f01d630042428d1900de2fa400f814d02822fd49508beb066a0b0c48b8fa08283010c5fc804117c6100402986bd0815010e0f98c0100822f8c06f8be701da06845fe84911c662fa40c6804f00aa004409e92870086050412e8beb066a3e846718dc317e249c46d8414181da494c0374043a50e04f4600804117c6037c5f381a117fa12440c68bf5028213d400e804318ae2fcc93083cd17d6103412e85a11b420cbc11b415d827a4a120a0cc011c662fa4076806f047a0974205404181be05045fd81b9037a2fd45fc815d084201045fe8583034901060068011027206f45fc80df03722fd45f382e317ee08fc0208bef06c62fac73a8bf301d6020406c834307ba126c0be9265253e0ac474b423f97ce00440c8818b17fa2f9424d87070a5e15820dec1b917ea00340088139068605045fd80df17ce38cc5f48c0103422ff40c8856709de08fc5f7813d0776092c0de840b0d6636bc70c423f980238cc5f48e7506c649da0dcc00d002204e40a08bfb01be2f9c02a819f1a462ff40c881b917f2125427683bb03e70f2c5f741b997ee127c0208bef04ca39d40758bf308f63bb4951891c8083057494382d301be2f9c06c849f001a00440208bf5077605040cf81bd17fa160c3578d2302722fdc781879d078220e2020c04108424a02020c04102bb037c5f3856b2501010606f8be707760b8c5fb800d02ba2fcc02a804322e6077c94380110372370c09c832f028201041a78bea8373036435981bc82bb050420d80df17ce03645fd856b077605740de8beb0d6609149358c0082bb037c5f382e317ee106c020c0df17ce0eec169825d01020154006815d04962fa40f38d17008200cc05c83e31b1e07cc0a6415d87922432029c78501be2f9c1718bf7080205045f180531b5e05745f781b917e605f42d08ed704f208fa0dcc055001a010c92091730176079c1c5823e82fb120420d8dfa82bb120473a80eb1a323ba45f98be9065e106c1e686bd1ad61022029c14117c61e1406f8be705c62fdc0408053002205740dc8bef253e03ac68c8ee91dae2fa42d0817d071e2fc20dcc6b301be2f9c0a08be3031a120402980d9001a0ae41dd92851b6206e42b4807502de308c5fe423f97ea037c5f3825517d6475c2d28be91ee2370c36d823e84ab2ffc06f8be705c62fdc040860105720154240805301b200443c282550dbe05045f1818d07761a3c3f390a30fb1095606f8254832b2fd45f5819517d2)) (q (ReplayFast.packedGroup 6 0x1c5f581e500be004c15a801f16d2091c00686b90d761b0c6d5871f0e0a09f42fb83650bfe131422e84410a32056402840ad80ca2fdc03c80ab0026001c5f582b5027a01945fb8079003e2da4026805f00a62fd412385a11a1a2fcc01d8d668157017c009800717d60ad400f8b69048e04f402690da814b2fc40ce8bfd182e391a032c0530381017e0298bf51802122c9474053801a004402980ad00be3f1409c4053801a0044029832f24f2014c003810080a7001c5f5805317f23e6c00f8b690026091c15a82230d861c14032813d1802198420f8bf3084a2fec7388be903d62f9c09f8be303362ff468e85ff0bf501960038beb1f36004c15a801f16d2091c09e800d0022017c09c832f24dd017e009800717d6007c08340538026001c5f5801f16d200d68928c00800f007c5b48013027a001c1588c01059a2fb41688bf1006a2fe402f8bf50846014c5f482d31f4a49445f9803b04a2007c0328b6880bf00d45fc800705a22fc41668bed18020ac40658013027a007c5b48bff1c4216d45f98ec5007610a45fb805f026d019606f867f076a1b7c768405380ee013401c824d052a078c03286770cfe371c36f8ed91ba2010c16f83870bde1d9201acbff006a372c5fa4035800e0b345f6807705a22fc460082b1002604f400f8b69009a123c029803517ee394c1eb846f1a0a174c1fc8da900961a3c5f486cd1db100d600382d117e20b345f68c01002604f416985d5006a08f412b83b507b500d600382cd17da30042ea8053091e0b445f880cb002604f4169801f16d200d49288be907b61b3c09883b90bfe03dc5f34053800e0b445f882cd17da0ac4009801f16d22fcc01d841f00a6017e09e801f16d208f412b806517d219fc1da829523a9014e00f8b6917e6107c0298007059a2fb400982d300be3f4c95e8be880bf007c5b48bf3083e001c1688bf1002609441da8fd71219014e0038c01091e0b34009813d003e2da42d085af045608bc0298bf700be2fcc01d83cd083e00d470b405fa3c6394a029cc0117da0b4c00f8b69086617542f58035124a107c5f9805317d20a9c14a88e880a7012c1094035803e09445b4400780b2004c00f8b690022001c5fc8da317ee014c5fa82510069014e0038bf900b2004424a80cd00562ffc2da8e78806b001c5fc805900260044219803517fa125c3fd80cd17da30042ea805318022ffc24b8013003e2da4264929b0262228c3ee405397fe2fb409e85ff1b72179c5f482570fc900d6009801f16d200d42128bff17f630040cf82b907a2121c03c813d003e2da4026800d002236c43478daf0e02014c3d8840d17c64ab419f832f1ee5014e15c813d003e2da40268e950cee168478791d117d100d62438079002604f400f8b6917fe300415c80350cce37cc2d080391e1e2fa201ac01f16d206745f8805f1c25001e5ff801305a6007c5b4805317ea02942d08c011f4a0ae430080ab04a204f400f8b6901be00d400380390f1a2fa438981e70dbe084414982e081571804240801f16d2108c09e86770d021c2c399846a814b014c5fa801305a63c3c5f4801f16d2093401c80df0cfe1b7c93d8c0080870acc0214053802604f400f8b69009a16d47b68e4717d22ff401c824d090630043fb82b90476058c7628bf700f2359a009cbef17fe004c0298beb059216d40524053803e2da4124805317f22fbc009805b0162007c5b4801101b22fa40558bed0d721aec6c48dab0cee05740a08bf7010203341658c0117e21214376414181b22fa40558bed17de02c435c86bb1b56362433b815d0282014c5fc801300b62ffc00f8b69002210cc23f86ed17e20b2c06687e30b5a17ac60085d50fc905760f282bb00ee05040298bf917de004c00f8b69009a032c23e849d09321bb45fe8bf718022fc41ef84fb1bb102ae0a0805317f22fbc009805b17fe007c5b480111c1a02ac10684990bfe2fcc5fb803b0852387206cc05317f22fbc05880d88283014c5fc8bef01622ffc11e826104b62fa45f580d981b219dc6c48f711801036600f8b6901b23782029cbef17fe18240ae801397fe004c0298609020903de00f8b69084a13242c08bfa80a7004c5fa80b100222fe40298bf701ee2fb403f8e0517d6007c5b48df70e2a1a0421180d9248903de138805317ee2fd400f8b6917f2108c0098bff002203dc5f58fb71c0a17ac8ef8c0081ef02c400f8b691bee1c4c6b982490d71035e9458dc31a9102ae16392b680a7004c00880811c0a2fac5fc80f717e9004e5fa80b117fe032c23e8141032a004c6f1830f18022fe42ff805317d648fc0558bf7093632aa055c01f16d2108c06c80111bee36bc39884b1237612bc2b18bf308ba0fd4275854517f607749278be680a70a4c23e801f16d20b0c029824317d20a845f6853103ca035a009c0b100262fac0558bf901ef300400f8b690586092402940ab803e2da40558be701aa11f406580c501822ffc026800d0022386c2498d2918022ff45fb819100f236c43478daf1b861c0478487b1255a03dc5f140ab8766032c06280c1003e2da400883bf17e20924160833120521afc37f8c0100a62fe470d8bfd033a0e4a029c01f16d203648784013832a0bec058814108fa032c06280c117fe007c5b48011247e300402980ab17f2386c2498bfd17ee06e40b18231036a2f9c36483bf17da) (ReplayFast.packedGroup 6 0x16006801100ee01e403a8bed17ee2f941bb85291ac500060058be3034200145f481e1000219dc6c4833504390016004800b17c6001c067801f16d2013459980350766000433b867d00821ad45f3818d24b61d9403a8f488003068400380cf003e2da4030805100020012020cd890d26002c5f18007003e2da400681cf189638fc085403580822fbc0d0800900162f8c003801f16d2013c002818d17ce3bac02886770d023624399804b006a2fd2025c00700162f8c0c68be71dd6066c5fe819317ca068405d80b50166007c5b4800d00a6012c5f98d690259012e02583d50066077c10f85a11a15014e003800b17c606345f38eeb03362ff400f8b69085239245f94051800e002c5f1818d17ce3bac0cd8bfd019e007c5b4919900d22fcc8598e4917e900160208bef0342002c5f18007019e02ec00f8b69009a1d946d88d671f4e19dc6e1800500d2087c20285a10185013e0058be3000e033c00f8b6900ee01d40538bed17ca3e74360404180162f8c00380cf003e2da40778be7031a1bf201dc00b17c6001c0778be7031a03cc5fc80cf0176007c5b4804d0eca359c33b803b00d22fcc2118e3917e900260058be3000e033c05d801f16d201345f88199009e2fbc0798bf900122fac19b8e7117fe01445f4400980162f8c00f8b69000e013c5f780ef17ce01045f880cf0f2a2fa401c805319be01840048e8080a7007c5b4879517d200e4003813300162f8c0798bf90332033c026823d1a5a47145ff81f117da16cc945867b07b1013e020801f16d2013c126824700be2fa40f38bea809f001c067801f16d2002c5f18bf10332013c2e08bea809f010400f8b69009e00e45f4801383ce001c05c8012809f002c5f18bf10332007c5b4804d000e033c6b3804117e2002c5f18077000200245f6804f17d207a402f8e8100a5017e00380b9003e2da411e824704662faa029c007019e007c0308b68809f2fc400f8b690012002c5f18199000e033c199806280832fc40278beb00a601045f9800d00ee2fb40f7807917ee001c05a8fd917d20024197800b17c60664067801f16d2017c5f780639aea35ec8e8405f8016001c00f80ef02950106029800900020cbc0058be30332001c067801f16d201045f780f317f210a478b80628083014c03a8be500120cbc0058be30332001c00f8b69001a004402f8eeb17ce0ee46ba8dcf0d3605bc380804080bf0cbc0058be31f2a007c5b4867704a20292029c32f00162f8c0cc8007019e007c5b4804d0eca36c43578d9f00a6002c5f18199000e033c00f8b69009a00340088bf91dd603cc5f38bef1b1a0ee47448be52532496a029c00b17c6066400f8b69065e014c6d38bee80bb079c7134053800e033c00f8b69009a002c5f181991b62367c197800d002203bc0998be70c9236343968be506364a5c6c1405180a21d946d88d970cee370c001800f2332018c1128bf3084616846858bf480a3001c0798bf900162f8c067801f16d201dc0048bed1aea08346938bf30cfa4662027c00b04320d1a009c3a50465002e00380cf017202d4059801f16d2003400881391f8a002c5fa801317de013c5f5833f068a0cf45f882b7076a094420386770cfe1bec36f82df00a22fa40f38e2717e63a1c2d080ae80a30a4c1da82b7065e001c05c829517da07bc14583650719013e0058bf51f36004c5f782b5003e2da4123800b17ea003400881391f8a0cbc00380cf1d0e1984111926f17e6108c6c480a717fe3bac33b8f7717cd004e0058bf5001a004409c8fc5065e001c067801f16d203cc5fc842300262fc419f8beb049201a433b8d891f363e32009c00b17ea003400881391f8a0cbc0098beb1f36001c067801f16d20b047388be901de2f9c0c7804d1d0e2fcc5ff820d01ae2fb2009c00701de2f9c0c7800b17ea007c5b480f317f2108c006801102723f1419780cf009a04cc2d083b71d0e01745f98bf7252a19dc33d8c010df602a4387400b801a004409c8fc5000e02ec00f8b69001604fc71c801301ea4a4c9474013801a004409c8007019e02ec05a801f16d203cc6e28bef1a06325470882b70b1e19240278bea8017001c00f800b1dd6054a005cc0117f6004c5f782b90015004e00f800701de054a005c01f16d210b4006801102723f1400380cf0176180412880690cee19fc38e86df1da2191c1da85fb17e2168419d9134800f007c5b4801300a62fd40288bf90016001c24e8bfd180206440cd8be717c604fc5fd842d0aca497a003c05317ea007c5b4800717d6002c02f8be303322fc4008805b1dc62fb405586771b12312a02fc05117f2017c0298bf50026001c5f582b5003e2da4123800d002204e419780ab0cee362410e8223000a16847628d0b17ee2fcc0d28c00815701445fc805317ea007c5b48013000e2fac12380a52385002e0288bf900be014c5fa805b0026001c5f582b5003e2da4123813d002202b45f680ab17e600ec21480a51be619dc03c800b1b122fdc10e84991dc60cc45f840ab80a62fd41ea805317ea10440298bf509322fdc03c84150b4202aa056c05117f2017c0298bf50026001c5f582b5003e2da4123813d009a3e7c78885a10eb23b145fb8c010baa390a052c03b085249d2028c05317ea01442d08c9480cb06345f3405180ca2fdc600805317ea1254008805b015a02947718bed0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x84c034425188b20c4a0dfc7ed1fcd06ee205864a814306fc05081ba848b016402a8251048911ae20f8c6a88b7053c02c8055002e008c5e18e9f00d106f61f785870379116628a8455829e015c02a81d902a111067bd814e86a3146422941cd8c9e1eea0a7c45500ae016481383470706110402a835f029e054408681b306a20c4c41581cd0a6a1f444418d5d02ae48943524455a04e110422a835f062621e428a886d099e191c8d284ff00b6016402b8055208e195c44b854b0af21edc0a588030e8511561af8854888320c402c805700aa210c82d834707060c4c41a863b0a16192c3d386f10e6e0d4441391b30a6a20dc0ab87cb039a15140a58833021a3d12122c245176910fe02c8057184e0cd460e40c5818a02d4717443d899e3c92212c58d208d104e1ab88aa881b1d9c3b88dbb0daa1bac00f440b8c7618f440543cb8a9a0f2a204c087094a0fb4236440785fe101a200c40117ba46a4665440783aa0f2212bc2572409027e167809e88070fb48d74401974648dc5ea43e383f63c7a1a4cf1906910f861af88ba87bf055c3e643dd86ae26aa1edc5350a7a13721ecc6d505350f5e0c380711ac50f466628ccd083633421e5c4d303690ee641d811504850b76295849b220d0b5e16b82dd12f10ede1f98c02874b00bc7d6439da10e29121cac93b11d60b6c48d4393849e39f21c8c58b0bda45021c7c64f20750e3628281de87170b4c91c40f580da075c07a4387897e183a1c0cae5164a2c342808afa86df33ac1334367970a2e5c0c68b828507165414185e486c70a14155434f87320de21a5c5110a1e255a076c60f0cae03b48ae43458c5217921a1c1870a7645d21a0c0f309910cf61e18337a32e0f22198c86920050c3e31686310b790b968f2856085c7140c69b881b085d037e06f875d0ad90b8683188be85bf161c64042278506165411342d58c8e155c32d42d1875a305a166c0d70b850b1628384d30a9a1d1a160c58707de3c9215dcf3d1e8905e637986f70e721aac3a88f4502f2159c88a42b78b8a183215ac4a90c0d0ace2e28222856300648ed42a18956403214ac07b054d09f600b802100aa469a13dc15709a23c6c8e44279915204544be425f8412082c019425d86ae446a0bbc66f0ebe0fac252850d1d7e15cc0bb8c0284ab24d41ae8a6c849b0d7c487424b931a422a123c6eb0281090e79e832c847f406c5354237946608d61af8ab4813f18b4319809e8207040c70f42318c76134c2a6864b22b613da01dc54d094a00ea117c11b024200ca111c223182d087e063821e8457117c6ce42258aea48ea0d3c2fb055105b60d3816c84473dfc4cd421f874244b210ec99320cd012e297804a8093012410a404380862f2c2128421083a2f22021c043043a10ac2138bd0843b32dc2168bc48087010c65c421985a208e20e8c5870a0a0742106ccab0186305a0f9c3f30a1e479a0f8c7bb1ab61dac30a8c8083df144c86c875f0ec21da43d49051190107b63b48c810c3619ba0f5c2d50be618120f2d15319cd078e33784ab0ebe1fb42b641df8c72356a0e8c1a11a6907066ad864b0c361d220dec1a1204506e632390ed06360e9c82241b582ae405a0d2c58703da32020d0d0490b31010e0218cc882f304540bc419f923240b20ccc199133a0d7c4f4419986a60d5c53941958abe21220bec0cd0aba21220b1c55d0cad05760438cf3053d054e2c685910521050618b832c827f10ec3a785d8827b0e7c32c41378b0e3d62099c65106321e6a098c2070ed21b8c311859a825b14341f78eba824f133c31d8f22821706346eb41078a0e15346a841018c9a3b0a07bc6451b91037e31f87410ee631a206ccbc908c22f1a06bc3e10821030e1688e5a8163038c04d40af8c8a196a056c49308a502ae13b910481531eec30d8598814f076442c40a58bb63cdc1b54045808a025a051c08304e20aaa03bd20f147101a663c824904822eba033c6450b99019622585e680c7143c6ad40619f8e166a02fc1b1182d017614282ac80a7185c3098d5480a318ec31e89c90c6e19641cf8a52809f25e44b884a912cd0136040849b1df1012e0d5914280872f2c2148bd28083161c3c9403b88763ab47a3403581e6346a00fc317040e47c413b8ea702ea0cb2009c5ed0c050046282906c801b07ec778400b85e60f22004cded030d001e14285e8800b193c895400180162f8c00f923d0002001c077928717dd00060038001251a002c5f1801f258d000600380b50166007c5b4800d001200045f58005047a004419c834104a2093c5f78be903ce01740338bf2802308f40058be3000e033c05c801f16d208cc11c8d6517d209345f78bff01e603bc2da8bf917ce2fd40938796800b002c5f1801300ca004c028867f0dbe19dc385800b17c6064c5f2800900022fac002803b17de001c775801106720d0401a8bf500822fa40218bed03de028a021c007019e35a40214041800e3bac05c80b50166007c5b4800d03ce01745f9817d0b4208d47d28c00806b001c0058be303362ff40c98be51c8e07442db4011800e004c02886771b8e002c5f1819317ca00240008beb000a00ec5f780cf0172007c5b4800d002201045f6803517d20e946b240419dfe073c766403583c637ba009c00900022fac002800b17c6001c067801f16d201346b380030072365c5f4832f0025) (q (ReplayFast.packedGroup 6 0x4fc0cd816c84231fb46f8419b89a20fcc02d879f1e421db41f98ca715c62af20b6ca9d1562134488c8d00827f05b409f83f30422426455b413f953a2ac455a8ab3155e134421d85ed1d4a162c1c8813f204a13fc804854b02ae127c5529069118505b650089fd13f6280c4ff843b07e617b440a40f987060db2046c08d01f2163432286570cb206c47b28edf0c69053e88c912a81f303e453f8a7514fa18e40c940f9829e03e45438a8f151218e4541805b062e1f1407ec4d3150103e604685c707ea03f40b683f3188e0fcc02d80f9153e2aec268825681f30fcc0aa8f8901f209f455140f98ede1cf43b38d4509a23a647d9851f09ce10d4278819b01f21a743ad85531e02158c2608cc2833b03ec55a414f93fa27dc4fd83f3029d0236046819d066e3a2a1e6c9f7071f14144fc438d9ed6343c745433d8bc60cde31582dd0cad095e12b8f2086272aec12bc505152d08963208d7681870e0c8d5408d802e0674322858d0ff23a2c65586350cb21794687849b036248c47b18ee3059e474c8238257045a096c1d880c3011a15220cec05b033a29e453f89f514ea29ec53e84d103bf18e418b87c4833b171c02d8225150627dc5468a87151e2a241af8a2b066e10cc68781df20761ed46a28dbb06261524460856302ae148c2908c5d0c4a123444c819d06d90cde5468a8f06be28ac541805b20760c4c2a488c102ae318422f8c630aea2122189c05b0a822a1425481cb1f1508962e383f500b603f41f98c59066e0cf41f9822502ae084418940fd80b603f219eca03157e2ae40ab8639118e07cc2a08aaa866f40ec54f4313918a15042608aa70952330a07dc05b01f5064e02d81928187005c3228cab01ee196419b80c285132a0c5518a9f1d9609f60e88a90849f2a3c1af8a2b04933f5c888422b802e464c17f833c844b0fcc50289ff03a227e2108c05b2075064e6ad850514ed057e3cf876d2279053e1c789fe81fb2ad455780fb871a2a5206cc58720c902d61f9903a80b7193402d80b5146e1934108405b8492036402d864d0ca2193c12780fb029e157c28b8adf0a72149c29283f521da2cfc5ae8b5501fe0f3c59e80fd0326057c35187230456110c5af8463044a2cda0cbca8f1f6a2ad207dc24f0492036402d864d0c9e14e41fa80fb0a4e149428b8adf21da2d745aa83cf1d16179c5b38e4719d6122c5ac8b49088a383c36b40fb849e092456f805b209a32ac12480d90a720fd412786510c9e195c42485170c523b142948b3b16aa2d8c5b385e516b22cfc2488ceb079a03ec0cb8b490dae38540af42518a2e2d92127c53501b1092629b80d8848b084c31a414f829e1972109c0170db108461af8abc829f016c1d380b5029e262c1ab8a3883773d64824906c82eb0fcc515414f80b60e9c05a8056828b113c0be41318096178a06cc64f01b22a8a093c593236d036632780b5018b0d7c51740b580b6193432780b5018a155c2ac80d91541031602d864f018a2a8c757864706ae269a062c0b500b6157406280d9802e0e641be8eaf23d643fc3168efb05120d3a062c0b50a96016c326861315522af454c880f099502d67f1805b80b619447b380b480b7194402d89eb073e02d64bd865106ae281204bc35712f601a61cf8f2680b719441af8a0480b3193c67f405786be01da02ac0d916e1009620f8c988047162c2d340178626005c22a84ff00ae1e9c012814f00460bcc034810d08b201543f8813110cd01563d38737246a13a47a2884b07de015202bc14f1ef606ea02ac53510fd008e011801700d2043422a84ff08b21f8409387de8043184c30e8f22802f09444368879099e015402b814f002e072c0a5810d00b613fc87f80951055005e3e8805b004a053c02c805700aa008400b886d024604540a58069077e204c1a38821004a053c01187e90602227c42a80c5095610fa04ac6511aa9016e22a8312804b00940a7805b012a0764189409580ae01540a58fa90625016e0a781cb0792053a012c14f00ae01544468095004a115402d409580ae09f202dc543230900961288025029e008400b8d910245009602d802508820d5c4004025829e015402b814b03963e0c012805b029e3dec1ab8ff70f8d01a60a7805700aa07640a5405b829e016c6c887d080b721b402d805510aa3e0c021814f00d205141e44069822a009602d805516fe30b4615841f1701008e0a7805b00aa0d8442a80251026008c1e48069012e129442d85430a8e21b47c187d10086051408a8b7e80d30d840a78023079206cc012881310aa127c8c28ca10a86220c43684d10a1a15cc3af87372182224a011c23d00d2008c304845a80470094409836110aa016c02c80b5094a216c2a1802304923e12011c02510260d8442a80b5094a216c2a1886d0a1a151c3e885391f22053c03482fb012a016402a8023176e2e645b7817502e62dec0a28b9e80470d8402b80550482008c5c3833508822082011c14f00d20bec11e80170046084205ac14f00d20bec11e805900aa005c01180b5176a09041088bac816b08f402c80170046093c124821118ed025e122805900aa324c1248bc0804b01a41b085410fa221540a780b500b6015400b85350a7a009429f888310da216c04b82130fe621642be857f0085084e1f5864f00aa021c60390bf085a2dc2034c23d00b2015400b80230ba2) (ReplayFast.packedGroup 6 0x19600b8f2f089601940a28211032a09fc4408d4d02f9084622580651f260a3c314827c812f018c04b8535151e016c5408adf203d025e189809704222b7c1c6824914fe2a6c7de8abc8493016c3dd82490f520e7c60b8368871b016c55a901f1529025e1c6821107ea025c0318f2f1fae051429a8adf0a2e0e3c1c883cd049229fc0cb895b1192021c60c43cd9f9a026c072860e8723005c7978675225e36b4851438f9fae0f7455a438d8a76018a1b4cd5f14fa06745534145802e032c05d80c902890d6e2c3863f14c9025e0318539012d08d63238876827b016c78f8d5b0c2e0cac6aa4097846a04f4547831315be016c6ad863d012d04f61fa8313098204f453f8abf032e2ab425483598a2e2b7c660413d862604f456f805b1ab61eec30a863b0ed63d6453b43138a6a018a124c05b0f76356c3b586150c7a3d644d0419b87e6066c0624235a406084609e8211046a016c3dd873906be29fc5569151153508d65148a3922760674518421180c604f4108855700b60d7c51483f3207632ac51a421180c6155c02d8197207632ac55d413d846a28cc09e8a86833b0fcc0f9819b8c2a185c4068598818b42f47954063818a018c0cd40979fae268a031c063012e14fc56f414f897a0c143074097818a053c02d8097109a2a8c3dd87a91abe2a7c11185c51fae24841ad89a6812f08440628313012e067406280970422134419b835704910cde7eb84128493016c33781b50f4e152c6af8248833b2ad44ad91fb040e067204bc05b13f6281404b88b709a24082189c063029e0a4406241df802e3d3417d860f097a12d4238919103be178a148c0171e9a0bec7ff885903aa40ac8c840c5818a480a124ccab0cae191c4d642118a8e018a062c24900c6031456f821085130a4413ec2cf0cb10846268805b0a8e408410840598a960162124c53f00c508461f088c884070d7c519419d857605020b6cd232319049e0938f30829f053c0b6819b84922a3a0b6c06302da066c551805b0a8e14fc4648aad02ae44ac2a68a9a8337053c7eb8357239e016c0ce416d940a05b431d89f882db016c1c78d5a827b2ad40b6863d0279064e1ab813c829f480c0a780c5818a2a8a0a7c063029e064c11b8203157e2af402d879f2136256c1088abd09a2066c2f68abb15be016c655854b036a1504464421180b613441088d548407064c0a7823709a2016c1af8a370b121eec18b878303a318ec516419b8ce240d43024193940a0d7c4f5414f829e2a8c028805b15ba356a0a7c4d100c6053c0cd805b03a2191c32986f90406064c55d858d1d161794219827100b2152c32f8225870638f20c9c35f0a7e44ec02d84d10325080e02d819b09a2080c18b87c50c7e2a6a108c54723f5080e2c384d100b618e471441d189a2016c0e8866f0ca61e9c37c8203042228e431e8c450c950846676827106b2478c55d4203935a3a2c219911900b10746268805b0b0e074418c864119f5074602d89b10c7206766ad85051349066e02d89fb140a13441e68193a42e35520a7ca9d13fa0674557805b029e055c2a388c2827b3f5c4d5412787b21dc207ec0171b923a7482740fb859e0a3c19b91d2811b179c09385e480c7018c53a8a7f032618ec53b4063811a04f407d8063033619146558c171fae0e8409f80fd15422a0c5518ecb134e162418c863d00b635dc2678a9081fb32ac2a58fd700b607445458a8f134610ec2c483190c7a03f473b41d183a2005c60b83a107463f5c65586450422214c4d7863d03e62aa407b8e9d15c634fc33a8611226625642e28203124904fe2c68e8b23ca343c09f84528337018c144806303360c4c5458a8f151218e47eb89a3063203f42c4843b00b61e0c3cc877f0eda177c7a08ec904e225540fd81a683a32af42c484d107e6016c65382110ece18dc3238669063226c20cdc19b01fa3f5c4d18319151e2a242c389c500b604cc3cc87a70eda3b246af822503a22b7a112c5cd123e4684101895483a3005c0ec8f2f060242941c384b71ea5066e7eb805b07e613440cd8abb1362161c18c822483373f5c26883f300b6066c4d683190c7a35dc0f98585154e178c2198a970a0a351c0ab85411189066e1f9805b0b0e18e40e88d770632269209fc0312189018e55a8fd7135618f4543805b027e018c552413f9fae26ac55a813f06b6248a09fc017109e0c048528387096e464432e857b078d03ee02d80fb153a2a0c55187bb0e7209f207dc0fb027e066c901431389a20fcc02d8313087616246f88ca70a961d9c3b686571a8a1dec31b90930bbe0da43cc431380b640ec55b413fa406023409f86450b1a3a2c60b838d1a1e0cdc2e28f62827f04fc07d4257802e182c3068f2f1092178c72c81df8c52196209fc3f300b61eec85f876b1f120c4a07dc13d00b62a1c55a84d101f62ac421d89971a02152c6558aaf0c72162c6f48eb681f72ad4268813f01f62abc6558e8b182e152c21983830a3a18646a1413f827e2ad20b6c05b0cde1e9c325813f8a0a2a5209ec9fd140a27ec4fb83f3079a42fa046c05b011a29e453f89f514ea29ec268835f1452077c53e8645032618f409e89a0811b023402d813f15062a2c543843b02da2a2432287b51a8a195c2a590e1150105b654685ed1e5104fe046813f02da0fcc12b8aa31542329c3b7873d04fb00445484257811a))) (q (q (ReplayFast.packedGroup 6 0x9aa335c3eb07de2b52311c3ed07de2b1a0caccdb0c45014e0ca860a8043008402946678c9e194450c466195de382c587465f8c9e194450a45e990c221c4448850110f9112622485e88c670fb41f7895c857f0afc71643fb80560fec03d808101660304082847a8617032c05d830a8c5731bc2118c6c883f30a4615841f185918962148423195d10b65be8b8088571894216842b084e2f72216cbcd085a330a312ccc519a210a45f04623957e29fc2548aac8c4317348d045f3866a2e2c2f98fab171918661fa86158086015a304ccdb15b62bec8948b2487b30f644dc46058bca179c04082128c0303446bf441b8742116a012c025083517ee2b28d5a8bf333145f08fa30852325466845f78802015a0d6c1ad0789106e5da8bb108362eca012c0250852108c64b4025804a32722facbbd08362efa2f9c429083e31222f8c3ef211e32a22f7c4a515b5062624e81888bc3129c1f5922c8bbf0fbc89890228bb71e7c3b683ef0bb316643108f208bab1fb463942e387d60b8a16ac3a705a9172e31c863b14b1014e0298d5a8967191c1168cab0b8a12ca2e0c6511d8101de7f783570c9a19bc3d3852d0c76192c28580768b7f42dc4e145b98f4e1ea43b480a88b6f16642dac62109cd05d61f68174813f18b404f86588b672b0c2848ac08a57134c85644b78a5612da2d8c50b00ad16be239860e8b5b0ab482c82ae8b4f12ac009450f89562b42164c2c9047512362a5865c87270e64246419d8a1e0672118c50904610cee01c8392813f0dcc04f41038676040a0dac6510369041e32781068b1f03546e045838c9a3f0a2c0c5691cf50d2e1a5916088ab0df422a40238c7e008a1a5d15f0696144c4b444f189e2143c28488cc827b18ac09e41d7819a01b40eb8fce87b30fbc4d943a987de0fb4503422987560ea41ec41f9845207e204cc547013115f632689d08503194432689868133072c8818407013106b67e781ad02a107e614081f88af30e640574577822a48d22bac63b0c7a27322b8c63d0c72277a2b5c01d0412467a276c4ed034d104e92c826c839f073c20944dba13a136a2b2c6390ac915a61ab835f1331159e0d883c48acb18ec31e89ce8aaf13b415440e381c60aaa2a9c0e7212915461ab88ee8a631874271452d86be2642295c50b0a222b82294c3c3078a07141b440c7818e43da022c0e50089146e222918e89f7194432689f0875b0eb47b344f78172032c26344f59e16352c26344f38a1e141456444f191a6233a277c1b722b113b684a82aa89d712f425a80cc8917191c1d7848a895b194425644dd80620a2a147c28f0bcd0c4e189863489b72ba457644d9859e054a09ac135068d13261d680cc898b0e3430544b7952a141454344b38b7a16fc2c78e40896306c4066431f863e462a257c3a71ee912b63268a1e8487133c08a824309c9128e1ab89a8894312a4603449988a2178a248c2f31ac103ee07d865886f70d5449341318cb21974316862902620dea231c5890de61bd43b586d30f02167475384630bbd05b6322858d02da3a2a19bc6590cae14dc2a180fa85cb127406b424f9956017c172417b82f6148a07dc0fb011907460ab897a83270bfc17680cc80c71914243405780ae07440c9805b0f3e1db43da8dbb049e0cdc4648fd71362215c0318ec906aa2aec4938645080e3abc32c8017140a0e0c8e4865702ae1574551406380c608144938ea307060e6450291c902ae124219bc35700ae074412783371fae016c3da8dbb00b614f424c86590c6e272c6ad449987060e644bd91b302ae14dc4d3449387220a9a0c9cab50326074612781d100ae01dc0dcc5370371074624989eb147212648ca87a70f56074224cc53d00ad124e127805700b60d7c50288c90a7a2ab43d087510a6e2a8c3a58a9a892314dc551448f84ee3a6a173c2e705ea033203bc25d00ed11961df865880ab01547cb845f08ca2dca246c39f2452110a245c55b0cb5121e07b822a8907142480f447f8a9a15c2186c54d087107461af81d10c950b3618682cb0cbd093e2a2805683a70c9406b413d8c5e18cc1664063840e256a02bc24f00c6015c09e81d30732305c85585cd06660e641be860d05f60da432c865d0c5a18a42ae849b06f234cc0b4802d1ded0cce7ef90fe83a70e6460b81d306660bec18080710b9a196412b865d0c5a012c69943338a760e641e381c31d5e3d4432e8629092e420c903413d88fe2b7c0318057222e016c09e8a9b099e47ec6aa413d88fe145c0318057073219647eb862d1a2234cc65a8ecf18a60ccc09e89aa8903191c757447f80c6015c23ac3991ea90516072809a80af015c0318a3920ee051200bc0172325097e00b825e845f005c1174473802e4282026c0170099059600b816488df005c6d1445b802e497222cc017181d115600b9108888b005c8294443802e4642220c017096510fe00b90b0863b005c18e4413802e428a190c0170641102e00b8c7a87c3005c70643dd802e3b8a1ecc0171ddd0f3600b88808723005c749438f802e3a421c6c0171cb10dfe00b8e2a86d3005c69f40cd802e0332019c01700650c4e00b84d882fb0a140be405780ae018a124c829050a18c431485e706fe012c32b4057a0ee015a108c77d0ee90656130860e82fb023432b40c58a0a18ec062414586ae262a04bc2131051018e0318539012d) (ReplayFast.packedGroup 6 0xdbc0df85c909ea0d7c52b8a630906194483b89ee8b930d7c27a81bf06de295c31d85c91ab6193c3288a5f05aa27ba2e4ca570a1628ca19ec62f067913d61b781bf20010dbe1af81bf09ea0dbc2c286d9147a18ec32587a71ab63c7c8ca864d040e27b452186df12950dbe0df84f506de015c1af8235147a28fc31d850b21c516161af8a3b147a0f645144327864e36ca2b7cadf0af913d627a81bf0db215f2296c405197113d629e81bf09e913de24586470cae3d9c2ac84c889eb47e42be44778c8e08b423b40fd8c8e122c79783ad01fa195a13fc80704fd09764ca823904b90dbe0df824b0482015c0e0c50b038109061ab852c83a30fb43b487271902119c2c285d6837f3f5c0df81d111f108e628981c083a33f5c0df848d03a21b2c11c8cab0a9607bc02b42399fae0dbc0df81d10d96123431085c911f612a42b78b4516c213dc27a82390d722d2c1cc82410d4515be2418ec105a60f0c10c8c550d9912361b0835711e10dbe7eb81bf03a20d841ab88e5040e1b2478f41bf9fae1b8c2b7864506de0744309848d20161d7c246863d037d15be7eb836f03a21b1c2b746e386de0744363c0570d83144c807456f86de15c40e8848d8c96356c3d786510ec6403c2de839921fe06cc246856e8c7347ac2b88d5b0ca216f61ab898486df3f5c1b781d10d81102e2c382070ca236ca1b7c63905e607442de836f0d3a101c75183c923d60e8c0d9840b1956152c2ae8617142e35622dec63923da07442be89b686df18e42de863923da0bcc0d3836f22e118e636386390c8a3abc78f82070afa2514328848312bd18e678f82070afa258c3f78d5f0c721e9c6ad91950c9e19344a2896112ca47ac87f840705da0714066844f8aba113c42446c783a23f5c78f8357127d16f62e385bc83e3081c78f41c183e20fb40e046138b8a3ae22dec2f32111008608a80208b73081c0ae457d8db616e402b864b0c2607c20e8c1d103b230921ecc3ef0a210e5626981b483a314f40e8822b86c20d5c478839511e5074629e835703a2270c1ca89b883a30d5c237822b13a2015c0e8857d213207c41ec4593a0fa187c6924493a1223e3a115c64501ee1fe4115440b8816124a1cac39500ad146e1038087182913b61f98587022a40ec30e859088df14f423786c700ad11be0ec85650a6a43fc02b864b1ab61e9c32786510cbe3104506420985fe0bb491380cc83f308240fc444d8b261132224c5930891118e3279016873b02cc28d42c58c9e0b121bfc2fb09d90c16103846285e3194481d424d849a0e720bcc11502f1095e12b860d05f60bc4182860b08de0e8c32c865d0c5a0dfc2af8d330b791a8e3278651120a14dc35146df850a488c00d8537105218c48308eb4872f0e5c7ff46db87da015a192c3251ead14462889122872b14441f58394830f00fc0c344fb86be13ea36cc35f19c91b5e1af83610fb50d2632383a7069243aa1cac3950f4e192c3099112872b1cdc1ca45cb86be172a367c64f0ca22602099c5850265086e10d8c128d9b0d5c47a46cb86c223da364c36106ae3382098c3990261074629a81d106ae26cc28889a083a31b1c02d83570f6a27444d389a31156351421d84d1132e44040e846c78a22142c1ab89be8d87005403146c186ae272a298c55b01990e56298866e85af0b5c1ca42a5854a023c22d42e599560b9482343078d7a158418380c108b519d633a85e68d7b02dc87a46b9892e1972025c04b1fc51ade32284778b1a487a16bc2d714e60b5c23b434595aa2c5c21d8b2882fb0a141a2817c800b153400246a5943a283c2808a108d47240c4848907033a24021b8c31906e11a867558e4a837f27844ec81bf13711a7e2e6860c83eb07d4144469d8742305a108c43b042111de16c895285d702e417582cf0aae0aac23b860e8c2f19147458cab0cb2126c1d185608b53320402b44e58f76356c39c86170c7618f427289be8423204410885a88d271a4c569469b8cb21974314919c8d331a644e9863f13c91a66320864316111a564b68087159909f62f385e30c5209f2349c501159919fe3278651128d189646c88d10a02235213fd1e31956305c13f867e8beb17d41dd84288beb32c431285f48d23412476345af9e5e13ac2d7468f87de015a13ec27d067d143e253850e8c472b9c57b8405151d065e3118196867f0cfc32c468b960e2bd47638b1e8d13191c2458dc908e6033425f80f489c31384594468796122bdc2808b208be70fd402b8adf0a2e13042f940019816307c0004681894e482a2dec25701f616f41a2467f8ab60ec233ec6510c9a289233bc977213225ca24cc4d10b2106ae2f285e70b26114a0d4c16b035206ac32d444d889a178a19fce5b0cad084e19f81508067181403f8213093200ca33ac5250cad182631d863916090836322858d1956305c106855b0b860ec469182cf1cad07ce32786510c26197c5068a0903e6284a2dec60d0c1645ec01880ac81f703ec32b446b8c8a16f2214cba118ce10a4235459187e6412c7ac41f98b2207e22dec58d0bca33e42de45f38c12188c66041c18c260702270ca2104ee25ca131c79f1d7e3c843b684e08087010c13183d0884f47d48f99070883b140c57a43d187a21074661842119751076213841d199500962f980248ce7488415446238c4619ac57a436f9d060dba164c26f0592)) (q (ReplayFast.packedGroup 6 0x13220bac649063607e418940018a860274000854503720bdc0ba41ef8a6e09441f681ee84a32b3456988cb14162b3c2a6839483df19f41284175875a191c32c83fb075e0f9429b86bc8003150c2a2801d00ae130414a80010b8e059c84c83ed0a6e07ba0b3cad9202a23845858a71166212942838b610541000614a801d0a8a015c323822d212e04d418f867d02ce1e7c29b876d0ce205d40f783ed0b3e07ec0a9806d1d0607740004295803a015c04e847704d614dc0ce8667034a07ba135c31b074e1aa2128c7a10d5640ec90088df164229bc5118875163105d600e8649045a0c7c1f3859f03f6054c03583f902ca0f542e1415384ce0b4c84c8ad9202a0ad4598409d8a8600740a984b3045a04d484b8537045a015c32381ef07da05d4212809d0cad05d60ba86768457191c5ed80fa82a7191c0a9853717b6199a0f7cacd15b62b4c5678195020d054e0f681530f3e1db40f68ec9040e259c1f6895a833b2aec0ce8b2083db43a481d89748003000484c88e083d3191c11685c2833b2c6456b8b09094a041a0bac67d21d1054e55d83ed15ad03d611690a880c713cc2d94051840e07ca00ecfd7003a03d40f7401d81ea00748fc80510b96192c0ce87a680a3054c07a91f9003a14d402b909706be018c3d3864b0c7601448a28a4682a703d400e815302e9067602b835f0ed231040ce4175a3f2172c32587a70e6e1da402b835f02ea04b40ceca4d227a25320baca4912a228c410391b482a700748fc8057212e05b427d835f203e176c52340f58a8603d48fc857d0b0903d629e86d90a8a0a5200ecfd70039031639e90c0803b007448980f50a7e460c285863b049a0314201891103f615140df40f5803a244c8c1819d003a244c31d81e91229007600e8541003a03d429f8446803b054c2a381530db200742a2851707ea05d4662415381ea1924116831f003a1b640a9851707c609ac645806b02460cac61941538a86111c07ac1530a82054c29f81ec811f12ec04782f501e907b60f681bf03f6172c8fc8175235d07b629e815283d314242a1824d0c961e9c0f6918282a7054c2e5801d0456192c3d382510cdd054e2a2840d0a8606fa00ec153003a07a46b082fb0ba107a60a9801d122618ec0f489110882460c86b80fd033d07a629e8153803a110423d81e902a607bc17d8fff23460e6c1d441efa306244c0cec3d91221054e00e844108f6067417d839710b23ffc8d1839b03aa364406681bf06fe054c2e641e9803a110422a854303dd054e0f4916f02a6420a0f7c4f500ae32ac12689150a9607ba23dcf4d0dad115600e85cc86ff21640ea837e888300742e8419d849a24540ce8910875313ac307401d8752151c00e43a9803a0a8c1d441758b0a0d7c0ba43a9803a15041d443fb8c8e183c897845a87530ea42b785848067191c1d68135063e116c141865700661af21d4c545003b47b41d4801d0a7e1152163c22d026a03dc168818988820334173808f01e9007623d85c507520b1c00e801907f5007623d822d026a192418f909707520b1c23b91f907c6062413382f503ba49340919249003a16b20c4c06b02ca411c0c48caa88f7171c17b847b2456123632383ad07c111ee1d48455a3f20a52224c22d21520544035831c888f06fc0fd805702263c7c285847714b510360fd86d91e3d0f8630786590cae06c42754135875e04d21d4c5430a7a0b1e36c829587c606fa115c35f221506b603f82948097004402581ad1b2a0bcc29e8547045506b6163801100960a8c2a281ac809700442a0804a83e71eec86e8db2809700442a284a30022072c1e48f2707460b1c0d6820921fe012c1d4853b03e50ea61e4858d075107ce0f985fa835b1b2c886819d0919012e00881cb21fe3c9c10b83c9058e015c28b804b04ca06b21d4ccab064f195424e921d0b750c86223828e858f151c00842a385e63642140c49d0cb909e62ae8caa84bb150400842298062415a077c3a30742110c22d86292105012e1fa8cc5195a18cc36d83a907de09dc5624011809600442d88240802300440258539048218ec871899280970d5c11489cb0022150c12e8229002247ac757839921fe03bc31686290c6e3f7c1a78d33058e0f8435c92150096192c3d3827902d200b414682f30546443423d83e71d7909e62ae8fe284bb08a44e580110a860974367827884bb004412e828104f3485c272425d88963a2c2b285fb0ca2187413c8f2312f908a629f801081270c9c3e2405d850a0174049808f089201ec19084550452111c2f341d784e2478a0e8d0a524a9018e3378f1d040e19fa008c5c90022263400881d1091a0d5c402806283a300440df81fb06ae26ec764876d0f5a357c2d889b483831034798401186be070412e81c1002201dc0e8827f0ad213b429e898e83a300440df81fb06ae07043ff81d11e3e13fc4768077008e24f40eb80870bad074647680770566014c120856900ae127c1f6850b03a21c5c66c41d78c8a03dc60b820d19e20eac0eb45d783f615a42c38db30b8e2ce20e0c1c10b930d5c0df81fb13963c7a0e0c357037e07ec0ec90ff00ae0fb42cf876d03823f944bf44f585f618847ff88591e9a191434e83a303aa116a1b7ce37237108e62e291a0802300441ab853d047222c2008c1bf03f60d5c45683f30b3e22bc3b7873d002108e611c88aa837f) (ReplayFast.packedGroup 6 0x7340328163079a183c34f80ed1b5a1adc29b8517042507363238659075e195c1278561092e49520dcc0051fae00040dc83ad0c8e195c32c83af0a760c1a0dcd07700023f5c00e8c870226067c32383ad066e195c14781b90a4a199a0e0c8eb06ba254a0d0c8e1022a2be20bacaf7022a237a002c175038207340f28365003a0014102835d02260682002c5450002007448a892b095e43b44988155000a45920f2c1cd0002070400e81e5039307a40e4835d13e6294432881eb1a4907264858651039107ae1f98547049907a610281e90ca2242a0f4c205039107962a281c0839b01a40e041c9925602a41f98547125107060ba8001003a3f5c48a82e10382072413590ed033e05543268113040a0cac198891a8393000400e81c9037b000448a801d03721e7c3dd82050eda1ce40de41c180023f5c48a8175038209ac0cf80572132150c1f6824c8383007400082e103820726328890b06ba27ca0e0c001003a1e7c3d0876d0ea20704102835d1fb63b240cf8a6f1d1614dc219916519d229820e0c001003a242c0e08537126107063d0875102ae374c8b241bd925604b449341b983e648640e4835d022a22920d6c115125505fe4b58115114d05d600e8001041e321c7eb830905ae174463f41678366429a0a9c3f30151050610285de8203055c8d940a3814605040fd82af0552020c138817f107e38f2051c6e10dd236ec3558e3d014605fa07cc41f085903167a78ec8815f0eec81b405b87da079416f40018002007402d80af0a7e217444d80c10056106443e8857056210141f68b53207502be43e917f105e215c3288317015e21c426785032042430c3ea854710b902be32885370a82221c3ea84d3036a055c3da854b1b7603e4057405b8002007402d889b22fe20bc43e863f0b0e194418b80c5110e14dc43885e90339031631f80d880b712cc448808100fe228442b8e57113a040408982d303f606b48f040019fae0002009c2070381000683b801300b60004047c2f70c8e122c1d6838708b500ce28181668003031402d8001003a0cbc02b803300ae0fbc000801302a6023c27b41538b8e0fd45ab80a88067294457b8afb10d621bc5078ae70ca2101481d83e907e200ca062c22d0026016c000801d09160b1c02b80f705a2065c17380cd00da099c0fd859f0ede1dac39e80c518861eec8118651037103160e6823515d502a669287bb06561dac39c85b680b7004c02d864709160eb46e4868908e60334073860e813b133c28190ca80b7015c02d8001003a027400e80a90ca2288c0de8a1081530fbc00e81ec813b2bdc4b5840b141d016e0098057003a000402d809d003a031432880a8818b0fbc5088503217e14d450c40a987de007405490e912d902a61f7848b05a203dc06680cf0b42007426785032186408485f80c5015214d44a740a9840e3e3c0548771022e091a062c53514c102a67c787690f221dc436a820705b633bc52a8cdd224e0a7c2428273011617f43ac8684813b015c1f78b0d0a0642fc29a8b1c80b7294457d896b141e081c52a816d15f1014e253914680273f5c00940438b8a48ba009c0530d1e0004009801d00a6065c1f3804305ee1232021c01d151e2b9c56f851712d6081c32383ad09662bdc2028f670cae0ebc72384eb0086320a029c00100262b7c00e805300b612cc3238057013a2c840548b02813b054c04e40a9880a18fc3f68d40813b00745848d350e761ce43b680a880b70bdc5478647075a12cc57b909915f209241f08a0f158e19440d240538002004c00e80530966015c02d8b03013a25c202dc05b0b0e07b4049c0c50b31014e000801315be145c00e8ae712d62a3c103864709662bdc2028ec90ede1c6c32b842f1c8e127c0298c82806718fc2c386511fca024c6d987790ce213540ff85ab03d6198c35d8fa08047008c2d340138066004c00081748127161c04941b9942209ac58541a193e609ac538419d899e0ca48394175803a05d42e383e70d1e2b7c28b8af1151e2b9c57b8405095617e46668d0919a100ce0098033000200740ba868f15be29445788a8f0a8e234484b82a10ca2283a0bad0f315f5059e267881e813b081c2ef405b991a1a1c020c2630c361874406859c8027000400e809d02ea171c020801316422ab428b8adf02ce2c0a009c05b002640ec8464041803a29445788a8f15ee12ac0208cef0bda25ac57c826b05e2283a0bac001003a05d40ce8aad188611dc591419d80b61e7c3b68ffb0bb1016e30d861d00b606848604175a13211dc57c409d800200745928afb157e02740a98b2e82cf331420290cd1999054e28681351f12031630e80c50edd027600e8b25157e000457d850d013a04d675f832b04c502763289097144d008e3c780228067130400083f5003a065c0ca835880271e7c3dd876d0e723e2475d8af6800314f47eb8543013a15140098001026a007401981b903de015a019c2f7023604840a984d70c8e196412283390065004e00e8545013a04d40ba84c100ae171c0ca816716c242643cf83ed0ce22b5c0098ada832b065459285ef157d05d602b826b0a6e067412886670349054e08d8121045e097c18e8226826b150c2598545003a02740008121023605940ba822d08ee19f43cf876d0ce2015c09a853704a20fb42cf81fb02a6051c0368143027607a42248347081e)))) (q (q (q (ReplayFast.packedGroup 6 0x22e02b854b02de0c042a0853b0302022c25384a508c219820c0cb6d16ee38fc06ac25b16dd01560b78d710d5e03740c0805516e62ddc5bc825b1d2a0b0c5b740559ae21ac434180dd0116393c22e846100aa0a641fe8311177502860b7823d01aa2e545c78b91171a01e406e8b9304c2096c5c38b8903c20b0c7b785a51ade1aec35f83670d061ad40c080a116d612948e340d582de08f406a82230846085401c833b1bae163c33c818b094a1a0c61a808b03023012111c23d18a23124627826104b630ec61e833b03c235e47b74215884630e41308c4c8427375c01c8c8883f335c4359867b06763212095c49702563acc1a0412b871a15040fc40f58256064c187807d184204ec07a420383022dd2100c1cb093a061a07fc0011841026609c80ff003602620ffc1cb0102126c0c3c567032504ee2a3813b030d07e60608547098d07ce64381ef926a08044b941ed85a635820f5c1eb03d300040f441eb86c200042a841e986f626c20f2c3551379074e00088ec839b13c431241c98d262b1a0e0c00121f1067e0cf80010373012c03b419f80021634432822300961714476419d800216020c4c39921a9001e75a8631000d04a62c4864d1bf103ce0e9841081d70d544ee40e38a76154a06fc3751dbd02a635e915c811f02e472e4005805a006c10a40019fae0014000883d06be225201ac0e30aad00160028001006a00040028fd704a9001600280eb011e02a40008fd72026037c52080010c8e02a40ce863b0a12192c3d7876300ae1fb487740df815200047eb819d0c76404c284864b0f4e1cdc2a388bd0a8615dc0e440a981d6001406f8001156a0bdc0798a6d0c8e122c1d68dc90a7a02a4159845b082e06241c884bf00da0fd42fa40f3800a124406fc001160e2c7c7eb8a6d01e62b5406f8b290c9a1e8439e876300ae141c89084ef15ea151446e40df81e600040758b07000a2c7c7eb82b3164e18fc1d6864705ee196412483fb0c1e08dc1c186571442033c24f8507080a152c18b856d01be1d7c3b086f10e321d143bb836b236610c427e8f13057e16aa079c00101d62c1c0028b1f1fae29b417b854711ba150c0e48fb1093e183a075c00501d6067c24881c1000206740e484cf046e06e40798a4107d61442079c0f302522b520e0c53d033f067c07581c1000907265258af4838300042608adf0be6145c0e0863b0c96015c3d3873723da292c8908a4083830fd457f8ae1152a44a4565419f8a8a067a0dec64f08fd067e00080eb09823f5c11b823f033a404c2878507033e067411b85c720f610146658e470a6e334c2a690c681d7151c00280eb0922150c1638001046e06740dc907b0c7e06f445e8a4b099e045479141bd800208dc0ce81b911ba2bd40799074837312dc20e40eb8a8e00047eb823720260674283823f0956150c28b80eb033f425c23b84ad203e067a075c5070b8e03ac6688405192a33320cfc8dd201a29b20ced01d160d03ae5798a691f62236a054c3ad0d11001600280a900023f5c80e863b0406142c11a90e320a902be0759240815302a47eb800104a902a67eb80050152000457a8001160e2ad428184cf12e629b40ce80f3212e11dc51080af165106760008ab5164e191c0ce80f38c9e1944079419d8a061ed43a087ed1f0d02a62a28001000a02a458388dd156a2bd426781150a0641cc04a864f01e7288416a8b16815314f4002401d8c9e0c32002c057003a02a4002401d803a001400080359fae00d200ec001003a00147eb90410966182483b80050a26192c3d787630f4e000400e8fd7208203cc27d866e81e70eb432380010cb2195c14783af0a96126c2d790ef148100d61b090b4800b000458f800500020d747eb8a6c800b00d4000893501e614dc32381630966105c28b8adf00022c1c5938af5080a18fc5ac819d000a2ca20cec3ad0c8e196432b83af0a9616bc3358d4081e700740008b2a81db101c06640af862e35541958064806b000458b80350a0e2c1a01ac001006a2bd405788dd160e15346a9854715a902be268864f204100d67eb864f0a8a000453688dd0a8606dc8378ad4803b00741b08001163e007400084ab047a17fc2e8820f12e6080416c8b451d81007600e8035015302a400090108153000457f863b0a16356c3288481143500d600e8001163d007600e8fd7006a244c289863b1a72192c2a587a706be465482688fe806b00740008934803b3f5c01a80010c8e144c00e909708ee13ec24180a914ad007628984ab0bfe171c83c801d0b96357c6ad87af16c21d8c64a857316b60eec2028a56806b3f5c2558034815312ac0578ec0806b191c0008a6d12e60b6c00e90970b82288200ec5ff0b8e3b045b08b5101e600d416640058b160672000c01d000200143f5835d1fae211a002c005015201a4000801d0a8a4534000916500ae140c1f7801d217e08d485d40a9800200747eb82e101da00740008fd700ae06e48a6811507de164c1028c430152067c328826b121506e629e800481db007400080051fae015c64381c10a7a453408a83ef0925019613b865119ea0ed4725400580023f5c00e8065000a15140e44065a0d60d22002c0011fae00140dc8065033e193448a801d05c2459407690bb0a6e06f2076c54d09a603b41ae81b5121503b648d89f3040a1d2c89b8f3080cb191c32c83af04d6) (ReplayFast.packedGroup 6 0x41402b853907ee009407c87c9022a2022057c5370a6a00040e0851715be02bc03e807f06fa319414b40af8a6e14d40e08517033e07140ea81f103b602bc2ae865c815f105c1b4904300ae092c05783d083e31a7413c80cc83b70f0c0e0419f878a07020bdc3ef00d5036e29a8b1e80e7036c1af807281b7036c000807300960d5c40b40db80e600041ab87fc80f3153467484d30c7e101428390e480e7067c0398353108901d675a8323012d01ce0bd80db0a7a21bc29a87d300ea01e403988851d321d4c356881c82f7150406dc07500f201cc06d888502f621bc74c87530d5a076c4168399103a3c9c3e941db80f201d406d888502f621bc74c87530df23fa20bdc0db110a01d403c80730a8a1f4c0ed817b09a621ea0edc88f01b6221403c81b303b633a443d41db8ea61be47f490ff1059067e000882281b7223c43d80db0a761f4a06dc07500e614dc43781150d4e207206ac0df047a076c000804b03e2015c017819f01b603520cfc0010096015c289802f0c76192c3d38769033e08b416f8405044e08c429c821c81b7144c31d864b0f5e1d8c3d68671000200440b78d390956153c30386030ae60ae46c583bb01b6377436e41f180020d5c4e581f084a30bdc0e041c383860f1a126c64f0a55092e3c590cd085500ce5aa8032848f140c84f42459736317c2118c5a837316c400081b919ed090e02b851321a6015a0ddc587037509064a0804b128508fe000836113a5014e1f68052846f04c40384235800242ba117c001048108b60008568844f00044c642238002264a0e9c00120bd03d607880f481bf037c0e942218aca1a620d7c1af23950876000821c842b01ec152421380e61802101c64505c90806000914a83ff02dc1ce41f980024172087c10f12750796000899483c319440c641db8002012c4ca41c79e523cec22f8f3483630134745419d9d5645e20ccc00106aa27a20c6ca1d00020d5c4c1418b8d2a235208fc11f1285061e269835a830b408c82482de830312942368c0905bd05e62608b3482eb47146b282a88277000409d893882cb0fac02b4151862a00ca0a6c0010029051e0f2892882770d544f3412f86d20702095c3530002279a093c8b506aa229208fc20713c5047623981c08157076c0e3869d01ee0332052c277063219042c585ed0156433c05241198a72275a007c3a5001d043e00088fa81ab0354085c0010331042600089c106ae2bc2075c0eb126503fe6528cd50b4a332a07ac57b22b9037e000804b11f1037618b82071e6209dc093876705a636ec8f483c281ab0004025409587ba1962045c0011dcd01060ce80410116000406f89e48117022c1cc8a2281170254020800113ca0a8c045409591be0254020800101aa279204ac0dd15ee025458c8157008200044f28b2102f246cc1c180df9d46022a06ec0951632055c328853d16421e843a88dd31611025604a853715ed025629d84df02ea010400089e5012a0356248808a812b2c2426784df0d0e0252050c4d322a9010606e80410a862b5a020cb2701aa028459091810081035605086510c9a288c0988b2c808303544ba8041180e237a06ecaf70082237c050800113ca0c5458486870486323459340d587da2aea050c0a10a7e2b5a050cb27191a00044f28315008214f422e8af702ea3f2c19690910dd2167439e85b481330a6440e408b86aa24da020c541164e151457b8547164232347e5908d008101ae000898e80ab0004125403f916a04544e3403d822a164a01cc001200100de1ab892c805f0004120911f13a5003e29791b68013125c2584003801209940e582f3078a06c400080990296047c610805706020bfc0958201000600e4214400986020bfc0e580570256000c07f820118da31bc3158421174e0024638400380ae0c0417f812b00060994007802f07a2151c2a283f4805f000c004c2ed05e607fc02b806b04ca003c34b803701920c0417f812b0012151c0a381cb007e150429383c501be00f4016802f02c2042414785970caa18d201ec34307ae0ddc2f34009839604ec01e8147001100f60e5814d07a2047c01cc54707e900de02b830105fe072c095806b04ca003c0c3802b0a8a043c2a383f7028e0f42007c25904ca0bb417f81cb05e6127479381b101e9000e17f82f31e4e000c24e839280073c9c0d882f30002026479381b1000230840c9847d05fe0c040e58057025607fc0b7823d0766052c050818d001e042c0018039006e373c19a803d00aa022c0fc87951945022e130825b18e901560c28c1a807b108c01e879504c2329201ec423047a084c12d8c76801f0ecc0e581ff00ae0c0417f812b1e4e000461081b1032611f40a580a1023e047408c823d001e2f7c5e88bd900f200f45d68055176a096c2009233059205941934055831a078416185a51ade39140688203173900f61308bdc801f0ecc0e581ff00ae0c0417f812b1e4e000461081b1032611f40a580a1031a461c0b7823d01ba35c435986af1b3e370c01e8055001e022c129825b175d003e19a812f1aea1014007822081172ea41308bb880ab2f5c5e78bab1d2a0b0c3ca8bb2807b0ecc0b781cb03fe015c18082ff02563c9c0008c210362064c23e814b014206346b886b10d061acc6cf80dd02a213fc08f810d230e0bcc0c2803d00aa022a01ec003007a35d45bb833501a9)) (q (ReplayFast.packedGroup 6 0x19140208adf0c5205242f18ec50a2e0fd402b81970a5905262678041186e2ca20a1c02321fd04160748adf15ce2b340b28acd0c8a0104082883b0e761db458382df00ad041629d88d481ff016c56740e98c8a0104323863701fe03a40828109163e2c8c04e8aac81d3432407441058c8a010407f8127020a191c4e389e313ce02744d841278b0e162c5944105862a03fc87e90c90c8a0104313873d00ae0b145759023162d03fe07f90c90c8a010456f86470c6e18a42f2851700ae178c67584331d8a050c202812716b2327c66789dd020a2c7a0a1c9d315fa2c1c18a864f0581049e20280791a9e2d6464f8b1713ae04162d183ef062a3c9207fc6450082191c0848ae7138e2bac18a8af50b0e0b1454740e993a62bf43278b07062a1f12065c1050381028e004893480c7018c0e4402380420e6405181d9004642ac29b85f281470e640e581d91fbe0134757862d069e34cc10f8169005a07a414640178172032c00b404d809a0754655869d03610136051804c8163081c51040a383aa07642e381d1029a1ae46d6404d84ae028c02691ed05e648ac75183a1082603a4221844d050608ec134820b0162124426083f9029102c676281da809b02c40ea81c503b2000412b80210082028c1768209077e119435c82810cba18a402685eb19d6065407f40b18146076412b80210162364c1b784c1082a0522058c26f028613040ca8c3106563222051c0210b9a008c1cc839f04323bcc051820f18aa00dc47589350396049c058851a8147008c1cc839f1de60e0c01080410012028a0a6cf2f1fae0e6477980ee8043053406f8021037f000c32b40218c8a06fc000804b029a00840e5854521fe136c32f85fa83c70bcc01141db893a21220dfc541029906e67f0839923d63abc87f802305da18b47ef90b9069d052602b85f702920f420a6c1b90002053423741b98002012c0a6857100ae06e416986c7037e192c06f87ad060219c480281f8837f012c80741b98002012c02b86c1029a00040258638829b000402581bf0c8a05340108659073211ac0dc865f0aea356a0dfc1db01ee1a740df839f091607fc79c80cc83c303dc34e83990af20df40ff8530837f012c0df8357103106fe0ed80ab81ee191405583c9088a0be40df41db804200040258c170732197c322805703c2184c06f414d829a076c2e280de83b70004025814d0c8a015c0108fdd0cbe076c0f0c6c11ab618f40fc81e313b1076e0a685d11fba000424886c2837f156c22c414d8b8e17347ad80010096090c18091eb009616f4010830100960f0c1c1835713aa277c6af87a51b760404459402181be076c0df814d0a6a14dc0f591ed009600820dfc407037e157c0f8855d0886064c1e081b303b606fc2a585350a6e0004025857509b617ec26581e08007000c6c841eb837e157c2ae800101be08246c841bf8a7606fc32b41e99d46008a0dfc1e91956212476284510c5214e40df81db03d614d429b8e5100ae145c2e384c107a107ae29a85e5089e3bd4842860e80430d5c45985bf0042270a0f4cc910096076c2568cab037217ea0edc3990cba0e641be81050aba0ccc0c991ea833f183432c84c50cad0676238860e83330bf48fe41478a2614345754141862e0672039c0731b09041e0398664812b156404a40dd822a0aec19640299c3e052a004c23d01be08f40148009038100a611e800103820d5401481e913c6081429c866d137900a6328810500dd00261aa823d004e08f400080df03d20024283850301d614f44e34009847a037c00089e3040a209408389c70a7a00a411e80df03d2051c00080eb0a9a037466b8c8b018e1af411480231c9a3904004878a81bb08f406e4107847a037c00089e3040a177c0f44029847a041c01480dd8ba217341b0800106aa278c11e80dd09ea090206ec36106aa08f400080230732093c4c480dd13cd041e11e81eb06c20d540008515138e009c0a089e2805308f406f8029234207cc0f4800106aa278c0cc802906aa000411e80df01d620948d081f3041e051c013854d191e031c35e80230012182a014c14700ae08f406f802906aa08f406f800113c6081408380eb033314544e385df004d041e11e84ab020e009a0a3c35500020d844eb405f80be32aa09cc3a310a1024e1f7861b0125048e24880bc820b0e6401140a3a3d60f2449a890b0366072c2c38651114a36cc19580a281f3037c47e40bf960e0f2c58b40258aba157c1b440238cba070401283c50786000407c86590c8a037c02082e90c52009c0ea80bf005203ac02685e30276008c02b40bd817a24c2012c0f9017e070401283c5078607141858f5081f33d540e040bf81be00940e0800124223d5460b8027008203ac32c85290c52197424d85e30276162c05f893111fa0c541628056817f00940e080012422196431485290cba126c2f18f5501d6305c02080271ffe3c9c05e80f90a86000407580bf004d03e609d8037087601e40f440bf80020d544f189c7128600fc3488f32817b00041aa89d6815f278c1aa893480df00044c48355121500de0008146805306640874027804e0d5401b4027800208fc47a40258382067c0e2802503aa07c405785cf0382009432e855d0a5100960008027005602f4060813908220704059801900de02fc00080290466030401580270a6e067c0e592110246) (ReplayFast.packedGroup 6 0x29c48f689e7062a3a8c1c183990cfa289437780bb82ae01e2057c0390275028e1f68180813314ec01c800f0a82151401c8b2321fa026457c409f807204aa04cc057200e176a01cc001007100b62a2806a8047000452740178a06015a007c1d3001e0524583802d1442027c06d801102ae0c5c0118973002e2bd408a80570a06091c06e87350e7e36ec35680991d51005e00b809f801e00b45108651028e1e843a88b070e9601e629b8010801f058400788dc805b049c0a14023805a0e6403c85390046078c7be4079805a04d40c48b290c9a2c7c3da8d45025a00442a18078805b00b458f8491014500b65108651005a058429c88dd15aa02fc087402d9442004401688dd02ae0c5c32886530df20db41c181e8805b004451086510a8e1e843a8802d00f30d1486f402d8a8e01340b3400f8286288456a802d0ca23f5c4f1800f16562bd403b86590cae0e0c2a5827b002214d40b480da805b02fc00bc53d163d003e01680a306020adc852804100ae2c1c00786290bc610cc03c804d002e3df45104079897214e458f80790021005e016800f00ee151446e8fd701460c0431485e504e2429400b85e30866127c4f1831512e62b54026808708d21c946dd8ff506d5003e01680a306020adc0208057002e2c1c20290a5192a127c44a86590cae0e641d183a101de125c2d7838f051e039c0a68ad5001e0b7446e82e3181a474c57a811b02421812016c0a300ae0c040168a21062e2ca45838895078602ec20383a3083500b600b89730732049c0008c1715aa008c05789e300823df446e8301028a3f54043893503de083c10d401785f647ac00b81df009a216200bcb291fae278c5108317160e19342e980570176005c0d382711ffa0a240fa809f005a00c40fb84cd07b6080c58f80410a0e162c8aa87470de6152c796836a817701dc32285370a7a01040088b1f0b160b1200bc895002e3f5c17d88951b0e0aac08280bb02c614d429c853701c603cc28b8e830c3102ee44a8d87020a237417d82ab00ae3f5c51080110352055c09c845b042a02ec07380e1068a115c07982448273071409c410585f604141d181c282ef07ec0cc410f821e2bd20b4c4270871059e00580a282c3074c00089e306aa24d4001c5450006054603b8656829b02dc44a80bb039d02be2a08b1f015e28842708b070a8a14ec03b8011068a153487087530df2089432c40bf8a6e194405f4147828e05262a388dc828f2bd408a8563028e1eec39c868a828f1944510812703a502be0578070826b0e6429a8fd703c214fc00889e300822b540118851078e2cac0c482f31652084449a41278a8604b2091c539037102be05789730246074a057c26b000e02ba091c2930a8208da04ac55b0129035629a8010817b22d432188d480a714e400840398072097406a404b88ee0832008c011000208741ab804b13a900460088053043a0a8c05e405380a6004410e88890179014e58b896f040e048c5678b1d024e015c02982d323d60872093cb1712de048c56786670f761dac02b83ed1f1d048e2a3801080fb129c02b4011843a000402b8127162e0044091896f026a150c03e4135840e235c56783ed010e1a02091c127162e01f44eb854315fa2b3c1aa83ed12621244588805b2132010430b8b1a80fb049c58b88d715d6015c1f7803d040e25bc03e8123162104b603b8eae81ff178402b401181fe2c740088b1481ff03fc09388d713ae2c5c5758315022a04d4588812d12de015c0a383ef10760ee405e873f03f6002c356816722e104b608a8207065a1b9c374876d0e7a04b402b413591ae2bac091896f040e1a3c01e40ff81fe049e0088b1281ff275c58b812721a2048c588888700ae0acc2a18afd01fe0102093c0bd1eb6235c05e8b1112de081c02b8127163616242a18acf07da12942ce8c092459049e02b821f162204c4309828f008210cc83f8543159d043e0bb805681d3002408740218042065a06fc0df03e5025e18181c0812716240e340918122024c02b83ef004201dc59181a1200e17542748b310e761db409d86131f120102049c02115f10246035800113b6015c03ec3ef0a1a024c09a40758cb20cfc16582cf0c1e179c0ce808e800f0a1404882ad041601f4003808100e901f61428091055a082c03e8096812301ec0488075012f058404b4021804203a2082d0fb08b5008629a80210446193c0108105024e18ec11741278042049c6ad4039804200e203bc0330a7e01dc0108149024e01dc0a480210072066c11341278a0a08ba03bc0330a7e00cc29a864500ee18a42f18ec50c8e17946758127219201040a48057032e0fd42028c9716a634dc65e85a30e6a42b40a881851379049e01985352192191402081490c8e18dc4e98afd160e0c5432785870cd21d9c7ac853f159901de019853f0c8e01dc02b86450082049c019853521fa43240a48637032e05340a8c9e302a22c1a0a6cd77062a274404e89d280ef008403b4149806614d43238645020a01045758ae7138e2bd42c3824d15d6193c3da4105804201aa019c03301d3008406a8038806703a429c8adf0c8e00cc4e389bd13c6191c4e9864503760102019c64500822b7c019810916062b4c0dd8b1e806700cc0828645158e0104547805b15e900ce08283150c8a010456f81490b0e145c1fa8057032e00ca0a4c105062a))) (q (q (ReplayFast.packedGroup 6 0x4ec1a981de803300640ba80de8033002400780050082161c2cd876d1fca0482002c0290032305c012839f2426017c002802b073205b4057804500ae0f240ea81f10022017407580370076009a002c02b182e009490980048057019c012c019008a191460b8cab0c1a17140128e8b0b1a0b746918f62804b011400c80250c1a183c655802922ba039c60b800d0b8a003c24b8645015e044c0fd82a703ea3ff409e402580320094797802b0c221714106800f022602ba015c025018202cc0228029098500960e08005803217143088045182e32ac01480f5004a010c137826d000a079c0249168804b023c42f401980be32ac00c802b004a157408e402b802232ac00c8057008a152c01482b3001e00ac8f2809100ba329c3b3876f1a8a1cac113807b094a44e203dc045006d01760078057008a0fb401b402b80320acc02f812e8033015c0228029003200ac04080b301823cbc261805d002207e40488209001e0fe42528cbe80bb011406080290166130c3058045018200a405984c30056104429b80190d1a145c30c404580ba0acc797804505ee02440b3909b001d01760ba8c17008a0b2c65580290a8607040a7839907260c8410b849b0122145c56f820f01be31f2022c045182e017c307860d096a12f42e283dd001e478c048864d0b120aac06f8db2808b305c02f807b0566011430784eb07420702022c64500f6067c3d18c1700be32ac014838d05960394066849d0a86145c23c8614805314fc02e800f008a024401485350022072c0e4800109a6073c321858280bb00a4033853f00a9011629f800f008a019c07e827f0082161c2a080290a6a004432781c902fa071c0dc81cf09a6052418a915502ae0e14379836c808b14f429f80770cae14d410a80290022193c00781c90456072c07d81cf040e33c43218315027e36d402040298a6a117429e80771b920114014833d0cb206ac033839923a5011629e8077001e14d400880910b1210ec10a86570a9614743a6876b0b5100a622e85350a7a01dc32b808d012a025c1c3401b840e072a006c08b00ce003402e808301220e9c2a2854300aa029c15482ad0ce63a0c022801b0051029e00781fb0db604a2041c0a704910176006806700ba0944154405d80ba029c03381fb0492024400780551bfa01aa02ec547001e015c29c8011001a029c03380830122478c020858702f6035c02e81fb0b3a1dbc39e91490072443a06bc06700d501fe32787bb1e6a1ce41f7807f0211020e05385d30105003600682f702e9020e29c801100ce024432685430f761ce40f2807f801e4524035400d801a0a14167807f014e0eac2a1803301e205dc22d400d80ce015402b8285001e0fb4006809106e60b3c03f80a7010614ec74183ab0a6e0fd4019845b02c6145c07380d70c29020e15781fb025100361428091001e162402b827100ce004402a8f3f07da060c3bf80830ed600320c1c58908763cfc1f683fe82eb019c0e040a7814e150429f8175070e155a0bac0a7075615041758373087e183a053c3ab02ea0d341e6408b814e022c17b80ca82eb3724079c53d00ed022e05381a300ce022a053c0a70c1d03c60488113001d029e0d18067014e03c40ee922b0a8a060c01982ab059e116a053c57f0c1d019e17d8d6105f6364417d860f23420a4489780a7045a15247a682fb0b9a305c7eb81f10732019c13c817501ce03cc2e184d9055500f61f7803c845b0bec307800104720104751800b0346101c44480a71e9a0bac06684eb092a0dfc01083f519d62b7c28b8cb91936169466340a7814e0bec307822d0a6e150c0548cab0c4108b67ff854505f6002c0ea854305d60dfc2b5804d1c6908a67a3802e844f07847a381c2801b0034157422586a604ea01cc03923ed008e01c8022801f00e400740bd807202f208cc039023102c601c80b080df00e40374037807200da0d6c0390359047e01c811e831700e40c540eb807203aa01fc039007d010601c8040844700e4311421d807217ca0bfc03902fd086e01c9018843300e435241958072065210ac0392191013e01c804e842300e490c420d80724782105c03919f9082601c885c840b00e43e7420380721f520ffc039111507e601c889083ef00e443841f3807221020f7c03915cd07ae01c8b0c83d300e44e941e3807228420f0c0391605077e01c89f283b700e453341d3807229ca0e8c039158d073e01c89bc839700e44b341c980722b320e3c0391489071601c8ada838700e456941bb807222920dcc039119506c601c88d8835300e447141a78072229a0d0c039133d067601c89c6833700e4499419980721faa0cbc03912d5061601c8978830300e44b841698072254a0b3c0390fe9058601c8b24829b00e44ee41498072282a0a3c0391291051601c8a26827700e44c441398072283a09ac039128504ae01c89e8824f00e445f4123807222e2090c0391215046e01c8928821f00e44b64105807224b2071c03911d5038601c88d481bb00e445a40bf807224aa04fc03911a1026601c8afa812300e404f8a71001e02bc048820712ee124405f40918072003c0488b0b00ae177c29e8af8812300e404f8a71013202fc0488a2501b7048c0a140918072026459188e10ca2024400887b51a8a1d2c5854091807202640078537012102fe01c809911c2003c04880af013e) (ReplayFast.packedGroup 6 0x3c7201ac2850ba60a4c2ab803506c63ee405c80cf0aa63eec5a78b47169a1b145a040af8eda19c42cd838b0c0d02b6065806e8153013400540a783a204540dc40a3865a002418a80f88143042c00180e8813b01ac52e816509c5019e22e83171fae017c06a8365001e006c1038645182e03dc19683830dce1b843c08dbb1e820dac048827100ce395a04dc6450081011600781e501aa193c02a8023005a1ed46a28045008202d403540459d1632ac40384330a9601140468e7302710216007802d038e02140ed853d01aa0844035864f207102160e981c7005a049c00784a9013605a41038087013a01e43278085053a075c020409d805a084403583f3076e41f430f409b838e003c016809b0c9e186c30e807904221644035409b838e00b4093800f0f6a1e7c6a2876d0136077c04e815300d5027603c874b005d026e0e3880700823b2404bc13703f61b7c03540958952015201dc54d0075024e09181150271006600c8126811b39cc2908157013d00b62a38055011a010c016807b82ca01ea046c54103c901c60388042810b057c0b44071800e1514105864f00e200043da8041001e161c00780410fae42b408f4071800e1514042854100e20014327879f0eda1e843958e8b0a8e003c2198195004202342cf4085800e150403880051d16151402e821c80ff193c3eb40078002151c2a0807f0732001c0028043001e01540f2843b0216193436d878880ff151c03f80070086003c13885890c9a1eec7f9843b039e02840e4407fa23a0de2003c091000e032a03dcffb217d006e29f807f0082017c007849100361244007858700021504042811f026a037403d81ed00c10216248858700be0c5432080c5040e035432786db021e134c6bb401b803600040628315039d01fe00780090082161c02f811b01aa14f424c80be802f005c839407b826a021c0e7406d80da051a039c68f001d01b6043814880bf076404985410a7a0434248805f01aa01dc87f84d1022a080c09180e11fae01fc00b803f017a01cc2a585590326380c1c9806d029604940d7810309f218d4099874280e7024c29e854100be04547eb80bd01c2005c87f8123062e081408b811101aa193c002821b092205fc29f807b03720e0c03e81651f6610f439d87350e5236ec233846d236638f421a83d3010a0564139827500e5017e0498d6105fe150429e809f03ee124408680d500ee43fc03f805f0326490c07b853f0446026c606407f819202dc2ad807e812714f42a08009011f06b40dd408d88ce006a045c3550339020e36d800e81031b6c603407f888601ee079865a80eb03dc7458067864a0d42032c3831cdd015e283805680bf14640b540118a66004202ec44b0021016e2af80108093157400840458a4a0042021c53b002100f600080ea807706dc1de40338c9a32ac0078031808217b4049402b822a01aa014c14300a900661a98234801b069c0db8168800b00ac00c85450a8e0014020800d076641dc007853b007601ac008864f0169003600c80290062151c2a281c700d600340b4800f0a76081c0088201226500c600c802900ce08dc0154019807a00cc018853900320034014816903b6049c0e3808700ae028c007403d80520004018853900660064006800f00ae00ec16f876f0e5607941a98023081208d201dc353039d00ce00280408063015c0078005008200443278019034a015400280570082003c2c38011003200a42a1807e803300340008019005204c406d400d805200c43238033003200342a18537019600a417b803b0c1d00c60008019001a1962015c0010031009602683c880330094048802b003200c431485950cb234f433a40318a7200a42f2803122f60a2c047860e80631a6c2f282870bc614e4018865505ba4762018c0290cae14dc0194019805600940488019007a03ec31485e50bc6010c0228031015a46dc229860f0cba0324773404580520a2c69e80c70cb9010e01490a5043e1374056403d804a02447978019005200f418090a5043e053c25a85af01de46b201ec019005200f430782ef00860cfa01ec025012211c413e402b804a024400c802900ce0bdc307802b007a01d4021c543006500f6014912f011e0ec401dc0a90cb900ae00c802501220bdc02b860f093e019c0078005008200a429c808f067e18a42f18433005630fc0e1402b804a0244033801905ee183c0148539011e0cfc31485e30866015c0078005008200ac83f81c8805714e402b8067001e0014020805b00a9009602b803b004a00f40148181001e00140158040804b00f40078019004a08f40028041005217fc103888900ae3b243b7872b0086063409184090a860522021c00f0026081402180dc807b01140128019000a01044448057001e01dc1038ec90ece36ec0a08139007a048a022c0290076009400c8197001e222402b834b02fe17c2012c03b004a0c5c0228135023e01940d04045804a00ec0028041003208f42ff8023062e0d4c0f9804300ee1a82021c00f040e14dc008915706a6081c13b83170da21bcc3bf8ea705360dc48bc914f091e034c0ac83891e9500ee02b80050442003c020864d005200ec022831900861f12022c18d03c6016c62181490a8604e2021c067005e003c04e84d3002214dc035403b829a07a402d809d039e150c0ce402b821e016c2a181ca804b)) (q (ReplayFast.packedGroup 6 0x84a004c651000a0354084801703c1001600386510f6a35140a8854b0002000c0048053011a194c37587a10e7a158c1d9820b036a147c04f820501c207340ac815b1d8e34d46ac8d511ae2045c1e781b30d66002c083800503fa06ea004c0770ca21e8439e87b51b761e7c3b6800d001e3aac00183171c96002402e8090801f001c0cb817f1d8e043a006c1510a9601dc32880070f6a36ec6a2879f0eda082c28e81b50866069c7558009862e38f472582710122395c01a804080030004327805300050006004806b005a000c0008353007e046432787bb0e7201cc8874009805a1e8439e821100d6002403984e6801301ac267802e800f151c00140058002002404780a28007000c007902f0019000e0078003001a001400386510ac6004400980770fda10e2009c1d100c6029c8394003802600540048003023500560098069001a003c002801100ee005404581bf017d0056280801d008500160088005001e0264267800d0ac60e040038651003240840d44011800a07ac007800d000e07bc0e484a9002a00440484015802a004c026800b004d006600280a0802b001c00780770026194400281ef039207ac08787a100121cac08280ff037e0382007c00d000e19440028015039207ac3d08fe50f761ed4395876d0da61b946dd854501c200640c5810f1d4210cc0078ea7227a007c13880411cae024200cc015004e004c00a854501c2001c32887b51b763a8c1c180bb236500562a2807909a600342a68007000a06d40d481b900ae0072009c00d00aa004c057802f00ae007403c4013800e00342b180af000a0654009809100aa01ac008c6510f6a36ec3dd87390f3e1ca403d8ffb02ca355c21c8ebf10761e242368d351e420644068854b022e10cc21b8555099a1d54008868302aa47c4044401380aa00342b18005032a130400386510f6a36ec05783f50042330c3c485c70866305c0618e56801b001400681c502c2001c009818500ce0052009c005001a004c0854015801a02ba009c005001a058424880e8801b004c00a80090032066c0fc800d0d3a006c655805b009203b2006c00d0122004c00a8007001e002400c81c30ca200c200dc013002a002400c819b0546004c00a8009003206c4003815700260054004801903363f5c0a682f300ca0f0a00cc491003606640554015801a0794048800f000e015406a843b0ca21ed47948d450bda0104655854b0451004e006801303ca008c04880d5000e09dc7f291670f020e0c00a85dd00a900562f6809b0cb1004e0068091000e0004009804100360534052818080270034048800f000e191400981c3030209dc18281408027001c007809101aa017c2a0853d0416008489f81970026027a006c0070012003400c80150382038c0338036802b00040038365004a005429e801b00ee121a012c00f01aa19441b280230096010418b8207030e00ba00cc00f001a035400080070ca20c5c00c849104fe010411080d9005d006606a8001000e0d940e0853d003601dc03a400d83ca00f4003804d0016000c0d881810ca2001400781c3032a0202003c025001a03540a181e5004a050c057802b001a00940a1800700e21e7c36987a10e7a1aac0148023005e0064043803300f201ac1088ec6805300a4012400d801a009401d8143003100ee0388024806b44f4007400d800200d4003802b000a011400680af008e013c0b481cb0076043a027c7a10ea200bc0de8dd3001e05c402840478ac6013c25482db038d003601a80af012a05bc0038035005602bc3d08751001a062c0de81731ba500360158035000e1e7c36987a10d5600340e58033038d00360b7802f037a003c2dc800c808b00d4003802b000a01140e78135034204ac16d811f02b9011601a81e5006a015429e802b0f421cf401a820b06a6027201ac143004b00d40a48007028e00140a280ad000204ec1a981df004a063402f81e30a7a01f4269813902ca139c39d8729245a011a012c00102760d4c0ef8007028e052401580ad004a0114023c00302450116058815c804b00140a28007006a052401587a10e56000409d835303be051c1698d910246439c21d8025012100d60568035000204ec1a9800303bd00d60158007000a03540a28147031a05240918083094100ce16d8e67207d00ae01980b3015a000c0028033028a052432780d5031a12a4003814700563f3402380b1168500ae0198007024601b400281450292193c06a802b031900ce0a180710032001c01180af0052003c1038033010e186c16d8060806719340488005010900ae2548178800f00d400381490122003c36d9098800f050c0488007000202bc017864d0f3e1e043d0875100560d4c0e7807908763d1c408854b19560102015c1c700f219343d087511e8e152c019400780020244022864d000e03540f287a10e7a0164015801880b3263c763802e808b024402a843b00ee195c1058058806b0a4c04b864f00de062403f80350ac6011201ac0710312201c020879f0eda003c84080b5015200d408d40b5831202be002810a815301042c3879f03ca12a4057407f80e2201c02086df03f601fc007406f81660134005806e812f02b405480ad012e02ce0ef80010449025e06a8043006b003c40380410b0e0624135823d000a042c02a81e5095202bc3cf803505a60ad43c88769012e) (ReplayFast.packedGroup 2 0x42a180028003001400080090272001c049800300a6193c26882191aa9000609680008013000402f800508ea035409c81e30c9e005a002c0050012001c000805f0071002600180090a7e001c32887a10d561ed46dd8d45000a00041d9810903fe06c42688d5d07be055c08084630a46063c15e8ff10912))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28798 : (runProg 6 (evenMask 217) (s28798,get4 s28798 0) p28798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h64 h76 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z875 26),(R Z5528 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1765,(R Z6900 u119 119),Z1765,Z1765⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4631,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R (R Z5663 u100 100) u107 107),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z7541,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3359⟩,⟨⟨(R u65 Z424 65),Z5104,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1226,(R Z5799 u107 107),Z1226,Z1226⟩,Z2243,Z3611⟩,⟨⟨Z683,Z5423,Z683,Z683⟩,⟨(R Z1499 u125 125),Z6743,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2498,Z3806⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4362 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5575 u114 114) u124 124),Z941,Z941⟩,⟨Z1823,Z7061,Z1823,Z1823⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z304 7),(R Z4724 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5683 u100 100),Z1103,Z1103⟩,⟨Z2035,Z7615,Z2035,Z2035⟩,Z3446⟩,⟨⟨(R u76 Z481 76),(R Z5130 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R Z5845 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2319 u46 46),Z3666⟩,⟨⟨(R u71 Z736 71),(R Z5443 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1588 127),Z6785,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2613,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4461 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),(R Z5602 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1895,Z7233,Z1895,Z1895⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z326 71),(R Z4992 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5708 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),Z7808,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3505⟩,⟨⟨(R u76 Z581 76),(R Z5216 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1385,Z6331,Z1385,Z1385⟩,(R u126 (R u110 Z2390 110) 126),Z3716⟩,⟨⟨(R u76 Z785 76),Z5466,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6834,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R Z2664 u119 119),Z3879⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4556 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1009,(R Z5630 u124 124),Z1009,Z1009⟩,⟨Z1928,(R Z7386 u52 52),Z1928,Z1928⟩,Z3318⟩,⟨⟨(R u71 Z361 71),(R Z5052 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R (R Z5755 u107 107) u114 114),Z1205,Z1205⟩,Z2145,Z3563⟩,⟨⟨Z631,Z5260,Z631,Z631⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z6683 u52 52),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,(R Z2449 u107 107),Z3760⟩,⟨⟨(R u1 Z814 1),(R Z5496 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z6879 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2764,(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4332,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z891,Z5534,Z891,Z891⟩,⟨Z1788,Z6920,Z1788,Z1788⟩,Z2923⟩,⟨⟨Z268,Z4655,Z268,Z268⟩,⟨Z1064,(R Z5667 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1992 7),(R Z7559 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384⟩,⟨⟨(R u65 Z431 65),(R Z5109 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1230,(R (R Z5809 u107 107) u124 124),Z1230,Z1230⟩,Z2248,Z3620⟩,⟨⟨Z705,(R Z5429 u124 124),Z705,Z705⟩,⟨Z1564,Z6751,Z1564,Z1564⟩,(R u57 Z2512 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z947,(R Z5587 u100 100),Z947,Z947⟩,⟨Z1831,Z7145,Z1831,Z1831⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z309 7),Z4952,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5689 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2044,Z7662,Z2044,Z2044⟩,Z3455⟩,⟨⟨(R Z514 u12 12),(R Z5146 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R (R Z5858 u114 114) u124 124),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R u110 Z2330 110),Z3675⟩,⟨⟨(R u71 Z745 71),(R Z5447 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1594 127),Z6793,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2635 u52 52),Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4469 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z978 28),Z5610,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,Z7273,Z1903,Z1903⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5000 u100 100) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5718 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z7823,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3521⟩,⟨⟨(R u76 Z590 76),(R Z5233 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1389 u92 92),Z6435,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u110 Z2396 110),Z3733⟩,⟨⟨(R u76 Z795 76),(R Z5473 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6858,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2714 u114 114) u124 124),Z4064⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4571,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1018 u92 92),(R Z5638 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7463,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3323⟩,⟨⟨(R u71 Z365 71),Z5069,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5762 u114 114),Z1210,Z1210⟩,(R (R Z2162 u46 46) u58 58),Z3569⟩,⟨⟨Z647,Z5270,Z647,Z647⟩,⟨Z1464,Z6713,Z1464,Z1464⟩,Z2463,Z3776⟩,⟨⟨(R u65 Z843 65),(R Z5506 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z6887,Z1715,Z1715⟩,(R (R Z2770 u118 118) u125 125),(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4340,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),(R (R Z5557 u107 107) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6939,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z2929 u119 119) u128 128)⟩,⟨⟨Z290,(R Z4668 u124 124),Z290,Z290⟩,⟨Z1075,(R (R Z5672 u100 100) u107 107),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z7570,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3390⟩,⟨⟨(R u26 Z450 26),Z5117,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1234,(R Z5821 u124 124),Z1234,Z1234⟩,Z2256,Z3647⟩,⟨⟨(R u7 Z714 7),(R Z5434 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1577 u63 63),Z6759,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 Z2548 121),Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4422 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z5591 u100 100),Z958,Z958⟩,⟨(R Z1843 u52 52),(R Z7165 u52 52),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),Z4959,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5694 u100 100) u114 114),Z1129,Z1129⟩,⟨Z2055,Z7707,Z2055,Z2055⟩,Z3470⟩,⟨⟨Z519,(R Z5170 u124 124),Z519,Z519⟩,⟨(R u28 Z1346 28),(R Z5869 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2339,Z3691⟩,⟨⟨(R u71 Z751 71),(R (R Z5452 u100 100) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1600,Z6810,Z1600,Z1600⟩,Z2647,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),(R Z5615 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1914,(R Z7286 u119 119),Z1914,Z1914⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z336 7),(R Z5019 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5732 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z7844 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3530⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5240,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1393,(R Z6527 u52 52),Z1393,Z1393⟩,(R Z2425 u63 63),Z3739⟩,⟨⟨Z799,(R Z5477 u107 107),Z799,Z799⟩,⟨(R u1 Z1672 1),Z6864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4584 u124 124),Z194,Z194⟩,⟨Z1023,(R Z5648 u124 124),Z1023,Z1023⟩,⟨(R u110 Z1952 110),(R Z7484 u52 52),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z3335⟩,⟨⟨(R u71 Z369 71),Z5091,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1217,(R Z5772 u124 124),Z1217,Z1217⟩,Z2196,Z3591⟩,⟨⟨Z653,(R Z5296 u124 124),Z653,Z653⟩,⟨(R Z1472 u30 30),Z6723,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2478 u46 46) u64 64),Z3783⟩,⟨⟨(R u65 Z851 65),Z5517,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1728,Z6892,Z1728,Z1728⟩,Z2829,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4348 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5564 u124 124),Z917,Z917⟩,⟨(R Z1817 u107 107),Z7012,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2941 57)⟩,⟨⟨Z296,(R Z4703 u124 124),Z296,Z296⟩,⟨Z1082,(R (R Z5676 u100 100) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z7607,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3427⟩,⟨⟨(R u76 Z467 76),Z5123,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R Z5830 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,Z3654⟩,⟨⟨(R u7 Z722 7),Z5438,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1583 127),Z6766,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4441,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,(R (R Z5596 u100 100) u124 124),Z968,Z968⟩,⟨Z1876,Z7208,Z1876,Z1876⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z321 71),(R Z4977 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5699 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,Z7799,Z2070,Z2070⟩,Z3498⟩,⟨⟨(R Z545 u107 107),(R Z5188 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,(R Z6095 u52 52),Z1378,Z1378⟩,(R u126 (R u110 Z2382 110) 126),Z3710⟩,⟨⟨(R Z779 u12 12),(R Z5458 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,(R Z6816 u52 52),Z1614,Z1614⟩,Z2659,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4535,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,(R Z5620 u107 107),Z1002,Z1002⟩,⟨Z1922,(R Z7375 u52 52),Z1922,Z1922⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z5040 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,(R Z5748 u124 124),Z1195,Z1195⟩,(R u121 Z2119 121),Z3546⟩,⟨⟨Z615,(R Z5254 u100 100),Z615,Z615⟩,⟨(R u28 Z1401 28),Z6639,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u127 Z2435 127),Z3756⟩,⟨⟨(R u76 Z803 76),(R Z5488 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),Z6869,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2740 u54 54),Z4139⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4614 u107 107) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5655 u100 100),Z1044,Z1044⟩,⟨(R u110 Z1968 110),(R Z7499 u52 52),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z5096 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5784 u124 124),Z1222,Z1222⟩,Z2212,Z3596⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5310 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6730 u119 119),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2487,Z3789⟩,⟨⟨Z859,(R (R Z5523 u100 100) u107 107),Z859,Z859⟩,⟨(R (R Z1761 u100 100) u114 114),Z6896,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2849 u63 63),Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4324 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5529 u100 100),Z877,Z877⟩,⟨Z1771,Z6901,Z1771,Z1771⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z247,(R Z4642 u124 124),Z247,Z247⟩,⟨Z1056,(R Z5664 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z7548,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373⟩,⟨⟨(R u65 Z427 65),Z5105,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1227,(R (R Z5800 u107 107) u124 124),Z1227,Z1227⟩,Z2244,Z3612⟩,⟨⟨(R u110 Z693 110),Z5424,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1553,Z6748,Z1553,Z1553⟩,(R Z2505 u128 128),Z3818⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4363 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R Z5579 u124 124),Z942,Z942⟩,⟨Z1825,Z7074,Z1825,Z1825⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z305 7),Z4907,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R (R Z5685 u100 100) u124 124),Z1105,Z1105⟩,⟨Z2038,(R Z7616 u52 52),Z2038,Z2038⟩,Z3449⟩,⟨⟨(R Z491 u90 90),(R (R Z5132 u100 100) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1280 121),(R Z5848 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2320 u46 46),Z3670⟩,⟨⟨(R u71 Z739 71),(R Z5444 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1589 127),Z6786,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2626,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4462 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5604,Z973,Z973⟩,⟨Z1896,Z7265,Z1896,Z1896⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4996 u100 100) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),(R Z7810 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3506⟩,⟨⟨(R u76 Z583 76),(R Z5220 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1386,Z6383,Z1386,Z1386⟩,(R u126 (R u110 Z2391 110) 126),Z3718⟩,⟨⟨Z787,(R Z5467 u114 114),Z787,Z787⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6837 u52 52),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R Z2665 u119 119),Z3881⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4562,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1012,(R Z5632 u114 114),Z1012,Z1012⟩,⟨Z1931,(R Z7390 u52 52),Z1931,Z1931⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R Z5054 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,(R Z5757 u107 107),Z1206,Z1206⟩,(R (R Z2157 u46 46) u58 58),Z3564⟩,⟨⟨Z632,Z5263,Z632,Z632⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6691,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2454,Z3762⟩,⟨⟨(R u1 Z817 1),(R (R Z5497 u114 114) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6884,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4334 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z902,(R Z5540 u124 124),Z902,Z902⟩,⟨Z1790,Z6924,Z1790,Z1790⟩,(R (R (R Z2925 u118 118) u119 119) u128 128)⟩,⟨⟨Z269,(R Z4665 u124 124),Z269,Z269⟩,⟨Z1070,(R Z5668 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z7562 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385⟩,⟨⟨Z436,(R Z5113 u124 124),Z436,Z436⟩,⟨Z1231,(R (R Z5812 u107 107) u124 124),Z1231,Z1231⟩,Z2250,Z3642⟩,⟨⟨(R u7 Z707 7),(R Z5431 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z6756,Z1574,Z1574⟩,(R u57 Z2518 57),Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4414 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R Z5588 u100 100),Z950,Z950⟩,⟨Z1833,Z7147,Z1833,Z1833⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z314 7),(R Z4954 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5690 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2047,(R Z7666 u119 119),Z2047,Z2047⟩,Z3456⟩,⟨⟨(R Z515 u12 12),(R Z5155 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5860 u114 114) u124 124),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,Z2332,Z3677⟩,⟨⟨(R u71 Z746 71),(R (R Z5448 u100 100) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1595 127),Z6799,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2637 u52 52),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4478 u100 100) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z981 28),(R Z5611 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1905,Z7275,Z1905,Z1905⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z5010 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5719 u107 107) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u100 100),(R Z7825 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3522⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5236,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1390 u92 92),(R Z6443 u52 52),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2401,Z3735⟩,⟨⟨(R u76 Z796 76),(R Z5474 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,Z6859,Z1659,Z1659⟩,(R (R Z2715 u100 100) u114 114),Z4070⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4581 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1020 u92 92),(R Z5640 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7469,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R Z5071 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R Z5766 u124 124),Z1212,Z1212⟩,(R u110 Z2173 110),Z3570⟩,⟨⟨Z649,(R Z5275 u124 124),Z649,Z649⟩,⟨(R Z1469 u30 30),Z6714,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2472,Z3778⟩,⟨⟨(R u65 Z845 65),(R Z5509 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z6888,Z1723,Z1723⟩,(R (R Z2771 u119 119) u125 125),(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u90 90) u114 114),Z5559,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1814 u100 100),Z6946,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2938 57)⟩,⟨⟨Z292,(R (R Z4686 u114 114) u124 124),Z292,Z292⟩,⟨Z1076,(R (R Z5673 u100 100) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z7583,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3422⟩,⟨⟨Z458,(R Z5118 u107 107),Z458,Z458⟩,⟨Z1235,(R Z5824 u114 114),Z1235,Z1235⟩,Z2259,Z3649⟩,⟨⟨(R u7 Z716 7),Z5435,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1578 u63 63),(R Z6762 u52 52),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2550 121),Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R Z5592 u100 100) u114 114),Z964,Z964⟩,⟨Z1871,(R Z7168 u52 52),Z1871,Z1871⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z318 71),(R Z4960 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5695 u100 100) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z7713,Z2058,Z2058⟩,Z3471⟩,⟨⟨(R u76 Z522 76),(R Z5176 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1347 28),Z6031,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2347 u125 125),Z3696⟩,⟨⟨Z758,Z5454,Z758,Z758⟩,⟨Z1606,Z6811,Z1606,Z1606⟩,Z2648,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z997,(R Z5617 u107 107),Z997,Z997⟩,⟨Z1919,(R Z7288 u52 52),Z1919,Z1919⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z5022 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5736 u124 124),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z7846 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3531⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5245 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z6603,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,(R Z2426 u63 63),Z3741⟩,⟨⟨Z800,(R (R Z5479 u107 107) u124 124),Z800,Z800⟩,⟨(R u1 Z1678 1),Z6865,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2719,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R Z5650 u124 124),Z1025,Z1025⟩,⟨(R u110 Z1955 110),Z7493,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3337⟩,⟨⟨(R u71 Z370 71),Z5092,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1219,(R Z5774 u114 114),Z1219,Z1219⟩,Z2198,Z3593⟩,⟨⟨Z654,(R (R Z5301 u114 114) u124 124),Z654,Z654⟩,⟨Z1484,Z6725,Z1484,Z1484⟩,(R (R Z2480 u46 46) u64 64),Z3784⟩,⟨⟨(R u65 Z853 65),(R Z5519 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z6893,Z1729,Z1729⟩,Z2832,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5566 u114 114),Z926,Z926⟩,⟨Z1819,Z7017,Z1819,Z1819⟩,(R u57 Z2942 57)⟩,⟨⟨Z297,(R Z4704 u124 124),Z297,Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5678 u100 100) u107 107) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z7608,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3428⟩,⟨⟨(R u76 Z470 76),(R Z5125 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),(R Z5833 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2310,Z3658⟩,⟨⟨(R u7 Z723 7),Z5439,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z6773,Z1584,Z1584⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5598,Z969,Z969⟩,⟨Z1879,Z7210,Z1879,Z1879⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z322 71),(R Z4979 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z7801 u52 52),Z2071,Z2071⟩,Z3500⟩,⟨⟨(R u76 Z574 76),(R Z5190 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,Z6155,Z1379,Z1379⟩,(R u126 (R u110 Z2384 110) 126),Z3712⟩,⟨⟨(R Z781 u12 12),Z5459,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u28 Z1623 28),Z6823,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2660 u119 119),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4546 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,(R Z5621 u107 107),Z1003,Z1003⟩,⟨Z1923,Z7377,Z1923,Z1923⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z5042 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5750 u124 124),Z1197,Z1197⟩,(R u121 Z2128 121),Z3547⟩,⟨⟨Z618,(R (R Z5256 u100 100) u124 124),Z618,Z618⟩,⟨(R u28 Z1403 28),(R Z6647 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u127 Z2437 127),Z3757⟩,⟨⟨Z804,Z5490,Z804,Z804⟩,⟨(R u65 Z1695 65),Z6874,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2741 u54 54),Z4140⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4615 u107 107) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z5657 u100 100) u114 114),Z1046,Z1046⟩,⟨(R Z1973 u118 118),Z7504,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),Z5099,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,(R Z5786 u124 124),Z1223,Z1223⟩,Z2213,Z3606⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5419 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6735,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2489,Z3801⟩,⟨⟨Z864,(R Z5524 u100 100),Z864,Z864⟩,⟨(R (R Z1762 u100 100) u114 114),Z6897,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2850 u63 63),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z879 26),(R (R Z5530 u100 100) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1773,Z6910,Z1773,Z1773⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z263,(R Z4643 u124 124),Z263,Z263⟩,⟨Z1058,(R Z5665 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1987 7),(R Z7550 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3378⟩,⟨⟨(R u65 Z428 65),Z5107,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R (R Z5802 u107 107) u114 114),Z1228,Z1228⟩,Z2245,Z3613⟩,⟨⟨(R u110 Z696 110),(R Z5425 u114 114),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1554,Z6749,Z1554,Z1554⟩,Z2507,Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4364 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5582 u124 124),Z943,Z943⟩,⟨Z1827,Z7075,Z1827,Z1827⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z306 7),(R Z4919 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5687 u100 100) u114 114),Z1114,Z1114⟩,⟨Z2041,(R Z7625 u52 52),Z2041,Z2041⟩,Z3451⟩,⟨⟨Z493,(R Z5134 u100 100),Z493,Z493⟩,⟨(R Z1282 u90 90),(R Z5850 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u110 Z2323 110),Z3671⟩,⟨⟨(R u71 Z740 71),(R (R Z5445 u100 100) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,Z6788,Z1591,Z1591⟩,Z2632,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4463 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),(R Z5606 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1897,Z7267,Z1897,Z1897⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z329 71),(R Z4997 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5713,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u100 100),(R Z7813 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3517⟩,⟨⟨(R u76 Z585 76),Z5224,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1387,(R Z6395 u52 52),Z1387,Z1387⟩,(R u126 (R u110 Z2393 110) 126),Z3719⟩,⟨⟨(R u76 Z790 76),Z5468,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6856,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2699,Z3914⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨Z1015,Z5634,Z1015,Z1015⟩,⟨Z1937,(R Z7393 u52 52),Z1937,Z1937⟩,Z3321⟩,⟨⟨(R u71 Z363 71),Z5058,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,(R Z5758 u107 107),Z1207,Z1207⟩,(R (R Z2159 u46 46) u58 58),Z3566⟩,⟨⟨Z635,Z5264,Z635,Z635⟩,⟨Z1447,(R Z6695 u52 52),Z1447,Z1447⟩,Z2459,Z3763⟩,⟨⟨(R u1 Z823 1),(R Z5501 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6885,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),Z4176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4336 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z911 u90 90),Z5543,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1791,Z6925,Z1791,Z1791⟩,(R (R (R Z2926 u118 118) u119 119) u128 128)⟩,⟨⟨Z287,(R Z4666 u124 124),Z287,Z287⟩,⟨Z1072,(R Z5669 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z7563 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3386⟩,⟨⟨Z440,(R Z5115 u100 100),Z440,Z440⟩,⟨Z1232,(R (R Z5814 u107 107) u124 124),Z1232,Z1232⟩,Z2253,Z3644⟩,⟨⟨(R u7 Z710 7),Z5432,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1575 u63 63),Z6757,(R Z1575 u63 63),(R Z1575 u63 63)⟩,(R u121 Z2544 121),Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4415 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R (R Z5589 u100 100) u107 107),Z952,Z952⟩,⟨Z1836,Z7153,Z1836,Z1836⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),Z4956,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5691 u100 100) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2052,(R Z7683 u52 52),Z2052,Z2052⟩,Z3458⟩,⟨⟨(R Z517 u12 12),(R (R Z5163 u107 107) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5864 u124 124),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,Z2334,Z3689⟩,⟨⟨(R u71 Z748 71),(R Z5449 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1597 127),Z6801,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2642,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4484 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5612,Z982,Z982⟩,⟨Z1909,(R Z7276 u52 52),Z1909,Z1909⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z5012 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R Z5723 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z7828 u52 52),Z2083,Z2083⟩,Z3524⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5237,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1391 u92 92),Z6475,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2402,Z3737⟩,⟨⟨(R u76 Z797 76),(R (R Z5475 u107 107) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),(R Z6861 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z4103⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4582 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1021 u92 92),(R (R Z5641 u114 114) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7472 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3328⟩,⟨⟨(R u71 Z367 71),Z5089,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1213,(R Z5768 u114 114),Z1213,Z1213⟩,(R Z2186 u122 122),Z3585⟩,⟨⟨Z651,(R (R Z5283 u107 107) u124 124),Z651,Z651⟩,⟨(R Z1470 u30 30),Z6715,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2475 u46 46) u64 64),Z3780⟩,⟨⟨(R u65 Z847 65),Z5510,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z6889,Z1724,Z1724⟩,Z2826,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4344,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5560 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6957 u52 52),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨Z294,(R (R Z4688 u114 114) u124 124),Z294,Z294⟩,⟨Z1077,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z7586 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3424⟩,⟨⟨(R u26 Z459 26),Z5120,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5825 u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u76 Z2281 76),Z3651⟩,⟨⟨(R u7 Z719 7),Z5436,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),(R Z6763 u119 119),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2551 121),Z3829⟩⟩,⟨⟨⟨Z35,(R Z4434 u107 107),Z35,Z35⟩,⟨Z966,(R Z5593 u100 100),Z966,Z966⟩,⟨Z1873,Z7181,Z1873,Z1873⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4964 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R Z7792 u52 52),Z2059,Z2059⟩,Z3472⟩,⟨⟨(R u76 Z525 76),(R (R Z5181 u114 114) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1349 28),Z6083,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u110 Z2377 110) 126),Z3707⟩,⟨⟨Z773,(R Z5455 u107 107),Z773,Z773⟩,⟨(R u28 Z1611 28),Z6813,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2649,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4506 u100 100) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,(R Z5618 u107 107),Z999,Z999⟩,⟨Z1920,Z7299,Z1920,Z1920⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5027 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R (R Z5741 u114 114) u124 124),Z1191,Z1191⟩,⟨(R u57 Z2099 57),(R (R Z7848 u52 52) u119 119),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3534⟩,⟨⟨Z599,(R Z5248 u100 100),Z599,Z599⟩,⟨(R u28 (R u26 Z1396 26) 28),Z6615,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R Z2427 u63 63),Z3752⟩,⟨⟨(R u76 Z801 76),(R Z5482 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),(R Z6867 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2735,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,(R Z5653 u100 100),Z1028,Z1028⟩,⟨(R u110 Z1961 110),Z7494,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3341⟩,⟨⟨Z386,(R Z5093 u107 107),Z386,Z386⟩,⟨Z1220,(R (R Z5777 u114 114) u124 124),Z1220,Z1220⟩,Z2207,Z3594⟩,⟨⟨Z657,(R Z5305 u124 124),Z657,Z657⟩,⟨Z1485,Z6726,Z1485,Z1485⟩,(R u110 Z2482 110),Z3786⟩,⟨⟨(R u65 Z854 65),(R Z5521 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6894,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2846 u63 63),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z5570 u124 124),Z938,Z938⟩,⟨Z1820,Z7048,Z1820,Z1820⟩,(R u57 Z2943 57)⟩,⟨⟨Z298,(R Z4716 u124 124),Z298,Z298⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5681 u100 100) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z7613,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3430⟩,⟨⟨(R u76 Z477 76),(R Z5127 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5835 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2316 u46 46),Z3661⟩,⟨⟨(R u7 Z725 7),Z5440,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,Z6774,Z1585,Z1585⟩,(R (R Z2585 u54 54) u58 58),Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4448 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z5599 u107 107),Z970,Z970⟩,⟨Z1893,Z7222,Z1893,Z1893⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z324 71),(R Z4985 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,(R Z7802 u119 119),Z2072,Z2072⟩,Z3501⟩,⟨⟨(R u76 Z577 76),Z5209,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,Z6219,Z1381,Z1381⟩,(R u126 (R u110 Z2386 110) 126),Z3713⟩,⟨⟨(R Z783 u12 12),(R Z5462 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6831,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2661 u119 119),Z3877⟩⟩,⟨⟨⟨Z141,(R Z4548 u124 124),Z141,Z141⟩,⟨Z1006,(R (R Z5623 u107 107) u124 124),Z1006,Z1006⟩,⟨Z1924,(R Z7381 u52 52),Z1924,Z1924⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5045 u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1200,(R Z5753 u107 107),Z1200,Z1200⟩,(R Z2131 u107 107),Z3548⟩,⟨⟨Z621,Z5258,Z621,Z621⟩,⟨(R u28 (R u26 Z1405 26) 28),Z6659,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,(R u127 Z2441 127),Z3758⟩,⟨⟨Z808,(R Z5492 u124 124),Z808,Z808⟩,⟨(R u65 Z1698 65),(R Z6876 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2743 u54 54),(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4616 u107 107) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5658 u100 100),Z1049,Z1049⟩,⟨Z1977,Z7508,Z1977,Z1977⟩,Z3355⟩,⟨⟨(R u1 Z398 1),(R Z5100 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5794 u107 107) u124 124),Z1224,Z1224⟩,Z2214,Z3609⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5421,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6740,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u110 Z2493 110),Z3803⟩,⟨⟨(R u26 Z866 26),(R (R Z5526 u100 100) u114 114),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1763 u114 114),Z6898,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2851 u63 63),Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4330,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z882 26),Z5532,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1787,Z6919,Z1787,Z1787⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z267,(R Z4644 u124 124),Z267,Z267⟩,⟨Z1062,(R (R Z5666 u100 100) u114 114),Z1062,Z1062⟩,⟨(R u7 Z1990 7),Z7553,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382⟩,⟨⟨(R u65 Z430 65),Z5108,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1229,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1229,Z1229⟩,Z2247,Z3619⟩,⟨⟨(R Z699 u94 94),Z5427,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1556,Z6750,Z1556,Z1556⟩,(R u57 Z2509 57),Z3822⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4370,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z945,(R Z5584 u124 124),Z945,Z945⟩,⟨Z1829,Z7102,Z1829,Z1829⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u7 Z308 7),(R Z4935 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R Z5688 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z7660,Z2042,Z2042⟩,Z3454⟩,⟨⟨Z506,(R (R Z5136 u100 100) u124 124),Z506,Z506⟩,⟨(R u28 (R u26 Z1290 26) 28),(R (R Z5855 u114 114) u124 124),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,(R u110 Z2325 110),Z3672⟩,⟨⟨(R u71 Z742 71),(R Z5446 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1592 127),(R Z6791 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2634 u52 52),Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4464 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5608 u107 107),Z976,Z976⟩,⟨Z1900,(R Z7270 u52 52),Z1900,Z1900⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z330 71),(R Z4999 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5715 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,(R Z7814 u119 119),Z2080,Z2080⟩,Z3519⟩,⟨⟨(R u76 Z587 76),Z5227,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1388 u92 92),Z6431,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 (R u110 Z2394 110) 126),Z3722⟩,⟨⟨Z794,(R Z5471 u124 124),Z794,Z794⟩,⟨(R (R Z1656 u94 94) u128 128),Z6857,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z4062⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4566 u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1017 u92 92),(R Z5636 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7461,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3322⟩,⟨⟨(R u71 Z364 71),(R Z5061 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,(R (R Z5759 u107 107) u124 124),Z1209,Z1209⟩,(R (R Z2161 u46 46) u58 58),Z3568⟩,⟨⟨Z646,(R Z5266 u124 124),Z646,Z646⟩,⟨Z1461,(R Z6699 u119 119),Z1461,Z1461⟩,Z2461,Z3775⟩,⟨⟨(R u65 Z840 65),(R Z5504 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6886,Z1712,Z1712⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4338,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5549 u124 124),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1803,Z6938,Z1803,Z1803⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨Z289,(R Z4667 u124 124),Z289,Z289⟩,⟨Z1073,(R (R Z5670 u100 100) u124 124),Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R Z7564 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3388⟩,⟨⟨Z447,Z5116,Z447,Z447⟩,⟨Z1233,Z5820,Z1233,Z1233⟩,Z2254,Z3645⟩,⟨⟨(R u7 Z713 7),Z5433,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1576 u63 63),Z6758,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u121 Z2547 121),Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4416 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,(R Z5590 u100 100),Z956,Z956⟩,⟨(R Z1839 u52 52),Z7158,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),(R Z4957 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5693 u100 100) u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2053,Z7705,Z2053,Z2053⟩,Z3469⟩,⟨⟨(R Z518 u12 12),Z5167,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R Z5866 u124 124),Z1341,Z1341⟩,Z2336,Z3690⟩,⟨⟨(R u71 Z749 71),(R Z5450 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1598 127),(R Z6804 u52 52),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2643,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4492 u100 100) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),Z5613,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1911,(R Z7285 u52 52),Z1911,Z1911⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z334,Z5014,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5730 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z7829 u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3525⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5239,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1392 u92 92),Z6515,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2408,Z3738⟩,⟨⟨Z798,(R Z5476 u107 107),Z798,Z798⟩,⟨(R u1 Z1666 1),Z6863,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2717 u100 100) u124 124),(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4583 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1022 u92 92),(R Z5645 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1951,(R Z7481 u52 52),Z1951,Z1951⟩,Z3331⟩,⟨⟨(R u71 Z368 71),(R Z5090 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,Z5771,Z1215,Z1215⟩,Z2194,Z3589⟩,⟨⟨Z652,(R Z5290 u124 124),Z652,Z652⟩,⟨(R Z1471 u30 30),Z6718,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2477 u46 46) u64 64),Z3782⟩,⟨⟨(R u65 Z849 65),(R Z5515 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z6890,Z1726,Z1726⟩,Z2828,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4347 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u90 90) u114 114),Z5562,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7011,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z2940 57)⟩,⟨⟨Z295,(R Z4702 u124 124),Z295,Z295⟩,⟨Z1079,(R (R Z5675 u100 100) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z7605,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3425⟩,⟨⟨(R u26 Z460 26),(R Z5121 u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5826 u114 114) u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3653⟩,⟨⟨(R u7 Z720 7),(R Z5437 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z6764,Z1580,Z1580⟩,(R Z2556 u114 114),Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4438,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,(R Z5594 u100 100),Z967,Z967⟩,⟨Z1874,Z7207,Z1874,Z1874⟩,Z3018⟩,⟨⟨(R u71 Z320 71),(R Z4967 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5698 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,Z7798,Z2064,Z2064⟩,Z3473⟩,⟨⟨Z531,(R Z5185 u124 124),Z531,Z531⟩,⟨Z1358,Z6087,Z1358,Z1358⟩,(R u126 (R u110 Z2380 110) 126),Z3708⟩,⟨⟨Z774,Z5457,Z774,Z774⟩,⟨(R u28 Z1612 28),Z6814,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2655,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4508 u100 100) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,(R (R Z5619 u107 107) u114 114),Z1000,Z1000⟩,⟨Z1921,Z7300,Z1921,Z1921⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z5034 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z5745 u124 124),Z1193,Z1193⟩,⟨(R u121 Z2117 121),(R Z7849 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3545⟩,⟨⟨Z609,(R Z5251 u100 100),Z609,Z609⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z6623 u52 52),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R u127 Z2430 127),Z3754⟩,⟨⟨(R u76 Z802 76),(R Z5486 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),(R Z6868 u119 119),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2738,Z4136⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5654 u100 100) u107 107),Z1032,Z1032⟩,⟨(R u110 Z1965 110),Z7496,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3351⟩,⟨⟨Z387,Z5095,Z387,Z387⟩,⟨Z1221,(R Z5781 u124 124),Z1221,Z1221⟩,Z2210,Z3595⟩,⟨⟨Z663,(R Z5308 u124 124),Z663,Z663⟩,⟨Z1487,(R Z6729 u52 52),Z1487,Z1487⟩,Z2485,Z3787⟩,⟨⟨(R u65 Z856 65),(R Z5522 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z6895,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2848,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4354,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5573 u114 114),Z940,Z940⟩,⟨Z1822,Z7060,Z1822,Z1822⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z302 7),(R Z4722 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5682 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,Z7614,Z2030,Z2030⟩,Z3443⟩,⟨⟨(R u76 Z479 76),(R Z5128 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R (R Z5841 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2318 u46 46),Z3663⟩,⟨⟨(R u71 Z733 71),(R Z5441 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1586 127),Z6780,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4451,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5600,Z971,Z971⟩,⟨Z1894,Z7232,Z1894,Z1894⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z325 71),(R Z4989 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5705 u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z7803,Z2076,Z2076⟩,Z3503⟩,⟨⟨(R u76 Z579 76),Z5215,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1384,Z6279,Z1384,Z1384⟩,(R u126 (R u110 Z2388 110) 126),Z3715⟩,⟨⟨(R Z784 u12 12),(R Z5464 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1640,Z6832,Z1640,Z1640⟩,(R Z2662 u119 119),Z3878⟩⟩,⟨⟨⟨Z160,(R Z4554 u107 107),Z160,Z160⟩,⟨Z1008,(R Z5626 u114 114),Z1008,Z1008⟩,⟨Z1925,Z7383,Z1925,Z1925⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u7 Z344 7),(R Z5049 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R Z5754 u107 107),Z1203,Z1203⟩,Z2136,Z3550⟩,⟨⟨Z625,(R Z5259 u107 107),Z625,Z625⟩,⟨(R u28 (R u26 Z1407 26) 28),Z6675,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,(R u127 Z2443 127),Z3759⟩,⟨⟨Z811,(R Z5494 u114 114),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z6877 u119 119),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2744 u54 54),Z4150⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4626 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R (R Z5661 u100 100) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R Z7520 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3357⟩,⟨⟨(R u65 Z415 65),Z5102,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1225,(R (R Z5796 u107 107) u114 114),Z1225,Z1225⟩,Z2242,Z3610⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5422 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6741,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u110 Z2495 110),Z3805⟩,⟨⟨(R u26 Z873 26),(R Z5527 u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6899 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2878,Z4320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28798 ok28798)
