import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235573788) (lf 8191102056431446442020) (lf 57349)) (node (lf 53330676293661) (lf 918820090991296540) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724033677) (lf 126452293746746) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1130496975964553252) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 136348770959418) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 1035922479140782124) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 126458870415456) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 6124949611188743929864) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 1117024658312331376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 864790091615698996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 1117010363788755030) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7674755336560062316552) (lf 3277089) (lf 3277089))) (node (node (lf 5972893717) (lf 131951596797976) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 116560447045686) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1130496974353940492) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 1071938082556870676) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597573) (lf 94567328596012) (lf 7453376409769309945894) (lf 1597573)) (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 9150503900445091135552) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 1130531060959739942) (lf 1007735) (lf 1007735))) (node (node (lf 95118293049477) (lf 1138794) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 11543593004) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 954875278302806092) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544902529086) (lf 7453160220494521352200) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99516339658901) (lf 7084324427007554584600) (lf 99516339658901) (lf 99516339658901)) (node (lf 991297) (lf 918833287144243252) (lf 991297) (lf 991297)) (node (lf 53332690018385) (lf 1035951068054077536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 6272559594774731063308) (lf 3391803) (lf 3391803))) (node (node (lf 50029859676187) (lf 963853891597418520) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459208065340948484) (lf 1080963973643976758) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16175145191) (lf 1130496974890811412) (lf 16175145191) (lf 16175145191)) (node (lf 3252619) (lf 6125057705276382412822) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 1035926879670681652) (lf 8191264204709729747014) (lf 4630585349)) (node (lf 3691372583) (lf 954848891365916700) (lf 3691372583) (lf 3691372583)) (node (lf 1080987069898653840) (lf 1116998268758081600) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859763) (lf 1130522266477199422) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 116557561544788) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 1008900880974168108) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 8265105231896812109908) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 6125057697579801018376) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 810731502924365848) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 1035926877187555380) (lf 4094124061) (lf 4094124061)) (node (lf 1859779) (lf 137999716098084) (lf 1859779) (lf 1859779)) (node (lf 3195211) (lf 6272586616372495335436) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236557) (lf 6715389547731715719196) (lf 18143888236557) (lf 18143888236557)) (node (lf 117661100425350) (lf 1008911876090232890) (lf 117661100425350) (lf 117661100425350)) (node (lf 109412288176132714901618730) (lf 1130517865746268182) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539325) (lf 882790193923620890) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7231862348606289805445) (lf 100064887128118) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 860197) (lf 6715425585324827770924) (lf 860197) (lf 860197)) (node (lf 12544308434414017740820) (lf 14227947604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 1130531063375659082) (lf 7986667575) (lf 7986667575))) (node (node (lf 1712273) (lf 136348770959450) (lf 1712273) (lf 1712273)) (node (lf 34638307680295) (lf 819754095341912116) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117012018962530456) (lf 1080980467258097748) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3227925) (lf 7010528434717234380808) (lf 3227925) (lf 3227925))) (node (node (lf 7896026202252887867526) (lf 7527136356769936703512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96114251527134608856825886) (lf 954863182198292534) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 129757942939812) (lf 1130507969201946632) (lf 129757942939812) (lf 129757942939812)) (node (lf 3490135) (lf 8781559983183671934988) (lf 3490135) (lf 3490135))) (node (node (lf 6375612447) (lf 810733700873879580) (lf 6375612447) (lf 6375612447)) (node (lf 112163810721930) (lf 116556688949306) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929871) (lf 1130531060154433562) (lf 62129856929871) (lf 62129856929871)) (node (lf 864774700667502616) (lf 765703198936973344) (lf 864774700667502616) (lf 864774700667502616))))) (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 7674737337554715590692) (lf 548869)) (node (lf 87046201075363972919820304) (lf 85769020981276) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8707800064226900869260) (lf 136347898544186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171728) (lf 1130517866685792292) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 614411) (lf 12886040640) (lf 614411) (lf 614411)) (node (lf 11068532865973856059428) (lf 94566456180780) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 65427317907527) (lf 15033417824) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007675) (lf 7969624018563054534664) (lf 1007675) (lf 1007675))) (node (node (lf 46732801155093) (lf 6715317487938654404632) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120623157) (lf 112162266251316) (lf 8120623157) (lf 8120623157)) (node (lf 69825364451415) (lf 1117015860944044122) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408169) (lf 8191291192222633558024) (lf 3408169) (lf 3408169))) (node (node (lf 5972893705) (lf 9150503878454858579992) (lf 5972893705) (lf 5972893705)) (node (lf 6644392003) (lf 126456051843126) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 1130512367516958732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211631) (lf 7674728321559367811092) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597575) (lf 1008900883859898412) (lf 8781559997477323096102) (lf 1597575)) (node (lf 8338730055520019054755) (lf 10470015004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192721) (lf 9150539929242110165056) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007699) (lf 1130512369530224682) (lf 1007699) (lf 1007699))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174653585) (lf 7822338316140471222316) (lf 16174653585) (lf 16174653585)) (node (lf 9076798002144061571222) (lf 963882476483821644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 8559964864919107715080) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 8855211858086892765208) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399019) (lf 7896161325630509187124) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457315920) (lf 9150666047623862812768) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 7453151215494289850380) (lf 3277119) (lf 3277119))) (node (node (lf 50031738740763) (lf 9150593950447406153752) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295867589) (lf 9150593966940080570422) (lf 14295867589) (lf 14295867589)) (node (lf 136355549880550) (lf 1130514567077117972) (lf 136355549880550) (lf 136355549880550)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 1116991672963498036) (lf 8781650087062056714310) (lf 4630683653)) (node (lf 100066766635142) (lf 1035913683048022044) (lf 100066766635142) (lf 100066766635142)) (node (lf 6107603027) (lf 116561923440716) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1130512371275055172) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 1008923970718318603) (lf 1187857) (lf 1187857)) (node (lf 4094074901) (lf 1008900881645305900) (lf 4094074901) (lf 4094074901)) (node (lf 136903762043093) (lf 1117009263874228308) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326217) (lf 7674584199774221926408) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 7084369463003828371480) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074925) (lf 8486511179185817124916) (lf 4094074925) (lf 4094074925)) (node (lf 15906709731) (lf 138002266234954) (lf 15906709731) (lf 15906709731)) (node (lf 3178833) (lf 747674506507845644) (lf 3178833) (lf 3178833))) (node (node (lf 10478020867438799912972) (lf 7895981168451274506268) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1663051) (lf 13690830906) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1130534358420930582) (lf 7315742765) (lf 7315742765)) (node (lf 3441023) (lf 972862187813208090) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 1138746) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 14362034262) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 1130534362313244752) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 123154631311456) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161687) (lf 1008905279020417076) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909840411) (lf 1080981565830021206) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 8781415865796572561416) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 8265006119719660945432) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550622) (lf 1080963973643714614) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731273252903) (lf 1130517864806744072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 675621310113693716) (lf 3473755) (lf 3473755))) (node (node (lf 4228112407) (lf 8855247889082935050268) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 117656200593466) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 138000118136864) (lf 61030076833871) (lf 61030076833871)) (node (lf 963853892201398296) (lf 936839987327189024) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 286739) (lf 1008892084880637959) (lf 8191291207615796346916) (lf 286739)) (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 12885639232) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074449) (lf 1130496976098770982) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1663115) (lf 14228185172) (lf 1663115) (lf 1663115)) (node (lf 11611185293) (lf 9150449846254446313516) (lf 11611185293) (lf 11611185293)) (node (lf 119311441748167) (lf 15436071014) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056413) (lf 666607513789169672) (lf 2056413) (lf 2056413))) (node (node (lf 83418980840614172431630340) (lf 7526974227183351070744) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120623129) (lf 123157382692916) (lf 8120623129) (lf 8120623129)) (node (lf 105785658223678075989245982) (lf 126452293746778) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 8560289124092278980616) (lf 3260715) (lf 3260715))) (node (node (lf 119307280490633) (lf 8855392002071987912728) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235326147) (lf 12214845494) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 1044912087216488460) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408241) (lf 8560262109091584475156) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335443) (lf 819754097288069172) (lf 8560262118987189125158) (lf 1335443)) (node (lf 12148056227) (lf 8855355975473992138780) (lf 12148056227) (lf 12148056227)) (node (lf 12396716473473078771728) (lf 9150548936441364922432) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056439) (lf 1130522265135022122) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 112159514902604) (lf 253969) (lf 253969)) (node (lf 16107536528) (lf 8855355984270085161004) (lf 16107536528) (lf 16107536528)) (node (lf 1777753) (lf 1117004865827717196) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 6272586614173472079880) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 7084360455804573614104) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 954862084163272756) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 126452293779558) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178821) (lf 8559955859918876213260) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957989897477251082) (lf 1035911485635477528) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 954875284410613892) (lf 9150620988537844842550) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076801099) (lf 1130488178931875862) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 7969930271034297679894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 864791193341919286) (lf 8191327260602071187536) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1008892085552283676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 126457528238156) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130517868967493702) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 117656804737110) (lf 2214731785) (lf 2214731785)) (node (lf 12148162724) (lf 94566456573996) (lf 12148162724) (lf 12148162724)) (node (lf 136903762043033) (lf 1035944469642133588) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260685) (lf 6272640657369000624136) (lf 3260685) (lf 3260685))) (node (node (lf 100615985504407) (lf 9150404799263056248856) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244535) (lf 1116991671688314932) (lf 35738356244535) (lf 35738356244535)) (node (lf 15235326117) (lf 1130484879457419272) (lf 15235326117) (lf 15235326117)) (node (lf 3375445) (lf 6272631652368769122316) (lf 3375445) (lf 3375445))) (node (node (lf 120956816408724) (lf 9150359765465805717532) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979623499) (lf 868410) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974509) (lf 1130496975293464602) (lf 1974509) (lf 1974509)) (node (lf 9328607239) (lf 7231871359099246788634) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 1630343) (lf 9328869434) (lf 1630343) (lf 1630343)) (node (lf 32438747488291) (lf 8855247897879028072492) (lf 32438747488291) (lf 32438747488291)) (node (lf 119311307415701) (lf 136353804124246) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 1130531064717836382) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1080990363735162982) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1116991671687921716) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 1008923971389489238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 7674728314962298044424) (lf 3195163) (lf 3195163))) (node (node (lf 2214797335) (lf 9150449835259330035736) (lf 2214797335) (lf 2214797335)) (node (lf 12819284126) (lf 7896071254737473241142) (lf 12819284126) (lf 12819284126)) (node (lf 108203214782563847118798886) (lf 1130534357481406472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 7453178241490100633620) (lf 3375457) (lf 3375457))) (node (node (lf 12819095707) (lf 7084369465202851627036) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 136347495645242) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 138002265882656) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83571944275992) (lf 909820588183601184) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 8560289139485441769508) (lf 1106053)) (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 131954281152576) (lf 5302214727) (lf 5302214727)) (node (lf 16175177961) (lf 1130514568285077542) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 1138778) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 117659287601196) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 136355548954736) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975227967) (lf 675614713043927048) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 99516339626131) (lf 9150287705672744402968) (lf 99516339626131) (lf 99516339626131)) (node (lf 434201) (lf 136351522422836) (lf 434201) (lf 434201)) (node (lf 15034212510) (lf 131949851967578) (lf 15034212510) (lf 15034212510)) (node (lf 3522869) (lf 5682263784414951669772) (lf 3522869) (lf 3522869))) (node (node (lf 972861642219094152) (lf 8265105198911463276568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 963870382929657910) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 1130488178797658132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506545) (lf 936831191234117654) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1089541) (lf 918833289358835764) (lf 8191327239711350259754) (lf 1089541)) (node (lf 810742502000967812) (lf 954848888949997596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353681) (lf 1008911876761583680) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056419) (lf 1130511271360757822) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 1080976070084001868) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1080976068272013388) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 972852292208558088) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 7896017195049270280216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178115550791936065562) (lf 963869282344288308) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709958062288) (lf 1117024657037197418) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227975) (lf 7674521151578461880332) (lf 3227975) (lf 3227975))) (node (node (lf 85772310036618) (lf 9150666008041444212760) (lf 85772310036618) (lf 85772310036618)) (node (lf 12027736546106338197510) (lf 1116992771602710582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 1130496975025029142) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3416479) (lf 8560289131788860375062) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 100064886997046) (lf 8560289168072744091736) (lf 13221601413)) (node (lf 319497) (lf 1035913684658733084) (lf 319497) (lf 319497)) (node (lf 1744981) (lf 13691240524) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 1130534361642156102) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187981) (lf 126452897726554) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 1080980466318524500) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260687) (lf 7969741112153366380552) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 1008889885857628184) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 1116991672091082804) (lf 69823350956087) (lf 69823350956087)) (node (lf 129757943185604) (lf 1130493675550572552) (lf 129757943185604) (lf 129757943185604)) (node (lf 3490133) (lf 7453250294686092181516) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 1008918473160097850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 1130514567479771162) (lf 15906480301) (lf 15906480301)) (node (lf 810731505138958360) (lf 8191327230915257237530) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 684626317392527492) (lf 126453166161978) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 100067101294636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972894631594852500) (lf 868442) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712122600) (lf 5534653800828964536328) (lf 16712122600) (lf 16712122600))) (node (node (lf 12013723795) (lf 126453166358630) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 7896071253637961613364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 1035945570495938646) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 7969885227341442498568) (lf 3522845) (lf 3522845))) (node (node (lf 5972893719) (lf 117657945423896) (lf 5972893719) (lf 5972893719)) (node (lf 1581246) (lf 864791191127326774) (lf 1581246) (lf 1581246)) (node (lf 131407277777063) (lf 137998104789004) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 747678904554356756) (lf 3490145) (lf 3490145))) (node (node (lf 14966841503) (lf 8486322014807327686684) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082885) (lf 1117015860944044090) (lf 114912724082885) (lf 114912724082885)) (node (lf 16108085478) (lf 138003608223776) (lf 16108085478) (lf 16108085478)) (node (lf 1116976279800709144) (lf 6272640672762163413028) (lf 1116976279800709144) (lf 1116976279800709144)))))) (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 8560036937906308562980) (lf 90117)) (node (lf 53330676293657) (lf 85767947239452) (lf 53330676293657) (lf 53330676293657)) (node (lf 121509793800333) (lf 131948912394298) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 1130507971080994852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106507) (lf 9060728890) (lf 106507) (lf 106507)) (node (lf 11476942986) (lf 94565114003500) (lf 11476942986) (lf 11476942986)) (node (lf 52232775720983) (lf 15033253984) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 7231754255613330292744) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 136348771008632) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8855301945472603127860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1035951066443415642) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 7969903241739952013320) (lf 3227943) (lf 3227943))) (node (node (lf 2214797321) (lf 136349643374616) (lf 2214797321) (lf 2214797321)) (node (lf 5570617411) (lf 117659958689846) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 855760902866583564) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 8781388850795878055956) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138823) (lf 11543863340) (lf 8191246172719034187814) (lf 1138823)) (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 7896161332227578953792) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 1130534359494672422) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 16107233392) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 131952938975276) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 8855392030659290234956) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902398014) (lf 7674521149379438624776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525703317) (lf 94568200896536) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705049) (lf 8855355988668131672116) (lf 8120705049) (lf 8120705049)) (node (lf 53332690018337) (lf 1080987063388291168) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506491) (lf 7010429357724455305228) (lf 3506491) (lf 3506491))) (node (node (lf 32437539397651) (lf 1008889885857890328) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289283) (lf 1116992771199811638) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016103) (lf 1130507970007253012) (lf 16712016103) (lf 16712016103)) (node (lf 3375481) (lf 8191102048734865047574) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 98965375500340) (lf 8781560015069509140550) (lf 1409392645)) (node (lf 6912663591) (lf 963856088204754972) (lf 6912663591) (lf 6912663591)) (node (lf 131956429430928) (lf 105561572851776) (lf 131956429430928) (lf 131956429430928)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 1035922479141044268) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 8486466160781729382484) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 6272631650169745866760) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 8855247886883911794712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575925) (lf 98963160776756) (lf 4362575925) (lf 4362575925)) (node (lf 1859747) (lf 137999850315814) (lf 1859747) (lf 1859747)) (node (lf 3260747) (lf 7453178237092054122508) (lf 3260747) (lf 3260747))) (node (node (lf 33537319477275) (lf 7084324429206577840156) (lf 33537319477275) (lf 33537319477275)) (node (lf 126457193447558) (lf 105560230330426) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 1130522263792844822) (lf 1941613) (lf 1941613)) (node (lf 3359103) (lf 891797393312579610) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 7046733833) (lf 7084360466799689891884) (lf 7046733833) (lf 7046733833)) (node (lf 12544308436063486509076) (lf 131955623329876) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 1130534361910591562) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 9060728922) (lf 1204243) (lf 1204243)) (node (lf 34638307680279) (lf 9150404814656219037748) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454570648) (lf 1117009264277127252) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162391) (lf 7305676339897124077576) (lf 3162391) (lf 3162391))) (node (node (lf 7896026205551489900678) (lf 7822284261949826400280) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 96114251527134608588390430) (lf 100061598400566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892455) (lf 1130511267736879112) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 8781587004781436207116) (lf 3359067) (lf 3359067))) (node (node (lf 2080595991) (lf 8264952078723155656732) (lf 2080595991) (lf 2080595991)) (node (lf 13691871370) (lf 117653784674362) (lf 13691871370) (lf 13691871370)) (node (lf 69826572574823) (lf 1130534358689366042) (lf 69826572574823) (lf 69826572574823)) (node (lf 10201653272) (lf 882796790993436704) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 155659) (lf 954848891969896476) (lf 8781541981979301953572) (lf 155659)) (node (lf 87046201075363972919787536) (lf 1080949679992553500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8707854109071898132620) (lf 112163071557696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138960) (lf 1130525563267301412) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1155211) (lf 105562445267008) (lf 1155211) (lf 1155211)) (node (lf 11068532865973856010252) (lf 105564659515436) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 52232641372183) (lf 15435907174) (lf 52232641372183) (lf 52232641372183)) (node (lf 892989) (lf 8559919828922833928200) (lf 892989) (lf 892989))) (node (node (lf 46732801187861) (lf 702645108646051864) (lf 46732801187861) (lf 46732801187861)) (node (lf 532535) (lf 116560312827956) (lf 532535) (lf 532535)) (node (lf 105784551419033653416149022) (lf 123153758814298) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522857) (lf 8191327221019652587528) (lf 3522857) (lf 3522857))) (node (node (lf 84122774184073) (lf 954846689926742040) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 12214681654) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 1130514566540247052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3285391) (lf 7674755343157132083220) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 94567328989228) (lf 8191291208715307974694) (lf 1204363)) (node (lf 1351717) (lf 8265060165114212745244) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502292496) (lf 954868682575216704) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 1130514568553513002) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 1106046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174817425) (lf 918828888023990316) (lf 16174817425) (lf 16174817425)) (node (lf 9076770979996205891734) (lf 963882478899740748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 693629111553441800) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 9150359763266782461976) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638710399003) (lf 954862083089530932) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457315872) (lf 1080987064327864416) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 7674512144379207122956) (lf 3309887) (lf 3309887))) (node (node (lf 50031738707987) (lf 1008889887871205400) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289221) (lf 1008906380545622070) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030211084363) (lf 1130517865612050452) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473785) (lf 7674728322658879438870) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 98965375664180) (lf 8191291228506517274698) (lf 4630814725)) (node (lf 126455045701766) (lf 85769021243420) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107619411) (lf 117661435084876) (lf 6107619411) (lf 6107619411)) (node (lf 958517) (lf 1130517868833275972) (lf 958517) (lf 958517))) (node (node (lf 1140957193) (lf 1008923973604081750) (lf 1140957193) (lf 1140957193)) (node (lf 3557072917) (lf 9150593961442522431532) (lf 3557072917) (lf 3557072917)) (node (lf 119311441764505) (lf 8486511196778003169364) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178765) (lf 8191093033839028895752) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 100065759117336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074909) (lf 1008905279691817012) (lf 4094074909) (lf 4094074909)) (node (lf 15638225093) (lf 138003608412254) (lf 15638225093) (lf 15638225093)) (node (lf 3211601) (lf 765688905285763084) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 774704903854850076) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081294923) (lf 14227767354) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194637) (lf 137999044313114) (lf 7584194637) (lf 7584194637)) (node (lf 3473791) (lf 999883785980084250) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 112159514787898) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 8264952087519248678956) (lf 32438747504683) (lf 32438747504683)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 999917872384557144) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 1117015862219309152) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 1035926877187293236) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 1117010363385856086) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 7453340364479616499720) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 8486367048604578218008) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466742) (lf 1116992771199549494) (lf 12886466742) (lf 12886466742)) (node (lf 56631493189671) (lf 1130522262853320712) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 6051225691885624573972) (lf 3490139) (lf 3490139))) (node (node (lf 6375596055) (lf 9150395794262824747036) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 123151745499194) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 138001460477984) (lf 69826438324303) (lf 69826438324303)) (node (lf 83572212580376) (lf 999890383049900064) (lf 83572212580376) (lf 83572212580376))))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 8781587017975575740452) (lf 548883)) (node (lf 3422904355) (lf 7822284264148849655836) (lf 3422904355) (lf 3422904355)) (node (lf 5436465223) (lf 123158187999296) (lf 5436465223) (lf 5436465223)) (node (lf 16175194345) (lf 1130507971215212582) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 14228217940) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 864785694911365164) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748119) (lf 16107044970) (lf 119311441748119) (lf 119311441748119)) (node (lf 1941725) (lf 7969660047360073564168) (lf 1941725) (lf 1941725))) (node (node (lf 86321931657363) (lf 8486204919017992585240) (lf 86321931657363) (lf 86321931657363)) (node (lf 532533) (lf 126455917625396) (lf 532533) (lf 532533)) (node (lf 123710025162911) (lf 131948912394330) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309867) (lf 8781650052977196253192) (lf 3309867) (lf 3309867))) (node (node (lf 84122707067016) (lf 9150539907251877609496) (lf 84122707067016) (lf 84122707067016)) (node (lf 13624729795) (lf 918834386655871030) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 1044912087619141644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441009) (lf 6125012669280108625942) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597587) (lf 98965375107124) (lf 8781623047872106397734) (lf 1597587)) (node (lf 12148121765) (lf 9150503880653881835548) (lf 12148121765) (lf 12148121765)) (node (lf 132506252353741) (lf 963875881829974080) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 1008918476045942860) (lf 385041) (lf 385041)) (node (lf 16107700368) (lf 9150503889449974857772) (lf 16107700368) (lf 16107700368)) (node (lf 53332287348821) (lf 1008918473831350348) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 738665108095631368) (lf 3260675) (lf 3260675))) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 8855392017465150701620) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961617) (lf 9150666050922397696102) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195205) (lf 8781316788803793485836) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897410068490) (lf 1080947480969691160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1630279) (lf 1035927978309894198) (lf 1630279) (lf 1630279)) (node (lf 61030076801067) (lf 137998775877654) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 8191291199919214952470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 8560262142076933308496) (lf 13221568645)) (node (lf 319525) (lf 9150593952646429409308) (lf 319525) (lf 319525)) (node (lf 14430134467) (lf 13691076684) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1130522267014070342) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 1117010364661170262) (lf 5435957257) (lf 5435957257)) (node (lf 12148162708) (lf 9150666019036560490540) (lf 12148162708) (lf 12148162708)) (node (lf 136904298930389) (lf 8855473099850629562452) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383))) (node (node (lf 118208171548823) (lf 819738703521300504) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356244527) (lf 98964503085108) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906709669) (lf 1130485978969063432) (lf 15906709669) (lf 15906709669)) (node (lf 3391829) (lf 7453223273088327909388) (lf 3391829) (lf 3391829))) (node (node (lf 120956816408716) (lf 774704906270769180) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829979639883) (lf 16107044922) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 1130507970409906202) (lf 16175177933) (lf 16175177933)) (node (lf 702645114081869848) (lf 7453232287984164061210) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1122313) (lf 123151745236999) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 9150395803058917769260) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330671253) (lf 14362329174) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032793) (lf 1130534363252768862) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 98964502691892) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 8855446079352376918102) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 7969876220142187741192) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233367) (lf 864774699795087384) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 864791190053584950) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 1130484879725854732) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 7969687075554907602964) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 44535388872717) (lf 8456454202) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 138002668584992) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 83572212711448) (lf 999917870841004064) (lf 83572212711448) (lf 83572212711448))))) (node (node (node (node (lf 1138821) (lf 85770967695388) (lf 7969759143044550311974) (lf 1138821)) (node (lf 12013838499) (lf 117658213859356) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 136352327729216) (lf 6375989323) (lf 6375989323)) (node (lf 16175177937) (lf 1130517866820010022) (lf 16175177937) (lf 16175177937))) (node (node (lf 81000833945388945089052676) (lf 15033491552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 11543461932) (lf 4228243499) (lf 4228243499)) (node (lf 119311441649815) (lf 16107159664) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975096895) (lf 6051207670890045292552) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108525670547) (lf 702645113209454616) (lf 117108525670547) (lf 117108525670547)) (node (lf 991285) (lf 12080627764) (lf 991285) (lf 991285)) (node (lf 123160269340830) (lf 136347898544218) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178809) (lf 666609712812425228) (lf 3178809) (lf 3178809))) (node (node (lf 118757524684936) (lf 8486466127796380549144) (lf 118757524684936) (lf 118757524684936)) (node (lf 15235375299) (lf 963870384271835190) (lf 15235375299) (lf 15235375299)) (node (lf 7584161895) (lf 137998641659924) (lf 7584161895) (lf 7584161895)) (node (lf 3359091) (lf 972859988789952534) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 8560262121186212380714) (lf 872488965)) (node (lf 1368103) (lf 8486457122796149047324) (lf 1368103) (lf 1368103)) (node (lf 131956429430988) (lf 9150593972437638709312) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056403) (lf 1130512370872401982) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 954857687458938924) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1117004865827848268) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 999873890375434248) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957683957892) (lf 810731501850624024) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575931) (lf 963869283418030132) (lf 4362575931) (lf 4362575931)) (node (lf 123709823844560) (lf 136347898544234) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260743) (lf 693631310576697356) (lf 3260743) (lf 3260743))) (node (node (lf 86871821664394) (lf 1080947481909264408) (lf 86871821664394) (lf 86871821664394)) (node (lf 12027736550504854511622) (lf 12885426234) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 109412288176133265261609002) (lf 1130507970141470742) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441021) (lf 738675003700281370) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 1035927978913873974) (lf 8781695132953935151192) (lf 11074183301)) (node (lf 860199) (lf 1080949679992946716) (lf 860199) (lf 860199)) (node (lf 48933972254741) (lf 117661971955796) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 1130517869235929162) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 126453166162010) (lf 14026940557) (lf 14026940557)) (node (lf 4228309031) (lf 100067638165556) (lf 4228309031) (lf 4228309031)) (node (lf 1117015867454570708) (lf 1117009263874359380) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293455) (lf 8191102041038283653128) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 83569997725720) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705591) (lf 864791188308705334) (lf 69823216705591) (lf 69823216705591)) (node (lf 129757943185572) (lf 747672312786239496) (lf 129757943185572) (lf 129757943185572)) (node (lf 3539285) (lf 7453367388276404027404) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 7527082315773431414812) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385855918090) (lf 112157300195386) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 1130517866014703642) (lf 1957999) (lf 1957999)) (node (lf 819738704125280280) (lf 8781650062872800903194) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 79174032212100) (lf 7114014727) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 11543199788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990909030104334484) (lf 16107044954) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122584) (lf 5682227753418909384712) (lf 16712122584) (lf 16712122584))) (node (node (lf 14161207443) (lf 131950724382826) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 864790090541957172) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 1117010363385987158) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 8191246156226359771144) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 738667312554737676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 765693303332274196) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 819740901202378780) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912724082829) (lf 123153758814266) (lf 114912724082829) (lf 114912724082829)) (node (lf 1966319) (lf 138004279394336) (lf 1966319) (lf 1966319)) (node (lf 83571944439832) (lf 7305658340891777351716) (lf 83571944439832) (lf 83571944439832)))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 8781397866791225835556) (lf 155653)) (node (lf 87045020344130017658339344) (lf 1008892084880883740) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8707854109071898132676) (lf 8456585274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 1130512369127571492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 221195) (lf 9329164346) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1080958476085575724) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 131956428636256) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007723) (lf 7453115184498247565320) (lf 1007723) (lf 1007723))) (node (node (lf 29139004497941) (lf 6346382606463792283672) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362526773) (lf 9150449850652492824628) (lf 4362526773) (lf 4362526773)) (node (lf 69825498701915) (lf 123152416637018) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 8560199052099731406856) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233353) (lf 10201579544) (lf 48930482233353) (lf 48930482233353)) (node (lf 6644359235) (lf 12214550582) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 1130507969470382092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 7453250299084138692628) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 954857688331354156) (lf 8560181054193896308774) (lf 1204359)) (node (lf 12013887651) (lf 131951865233436) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 954868680159297600) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1130507971483648042) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 16107266160) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953428113) (lf 136350985551916) (lf 12953428113) (lf 12953428113)) (node (lf 9076798002144061571270) (lf 9150539935839179931724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544365527102) (lf 7969669054559328321544) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99516071190661) (lf 8486276976612030644248) (lf 99516071190661) (lf 99516071190661)) (node (lf 991257) (lf 9150503893848021368884) (lf 991257) (lf 991257)) (node (lf 53332689952801) (lf 1117015860944126048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))) (node (node (lf 50029725442067) (lf 1080947480969560088) (lf 50029725442067) (lf 50029725442067)) (node (lf 13758931139) (lf 100064014581814) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803303) (lf 1130511268542185492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408249) (lf 8560036930209727168534) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 1080962875944468532) (lf 8191291226307494019142) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8265105201110486532124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 1130531062570352702) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1302663) (lf 117656804606038) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 94565114265644) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 9150548947436481200212) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 7231862342004387381256) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 9150395792063801491480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575917) (lf 1116991671688183860) (lf 4362575917) (lf 4362575917)) (node (lf 15504007363) (lf 138000118751274) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 7969687071156861091852) (lf 3391821) (lf 3391821))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200121478) (lf 1116998268757737530) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584194667) (lf 1130525562327777302) (lf 7584194667) (lf 7584194667)) (node (lf 3383707) (lf 909811792090497050) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 860169) (lf 98967589650476) (lf 860169) (lf 860169)) (node (lf 119311307530437) (lf 136353669906516) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 1130525566220091472) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 9329164378) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 12080070708) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554264) (lf 1035945568885227606) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211543) (lf 7969759126551875895304) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551422750854) (lf 7896071238244798824472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96114251522628260181950494) (lf 1035927976698921014) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616135) (lf 1130512367248523272) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 8191327223218675843084) (lf 3391835) (lf 3391835))) (node (node (lf 4228112411) (lf 8486313007608072929308) (lf 4228112411) (lf 4228112411)) (node (lf 112163810721930) (lf 1008923970718318650) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826572574767) (lf 137999715434528) (lf 69826572574767) (lf 69826572574767)) (node (lf 10201686040) (lf 891803990382395424) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 286731) (lf 963856091224653852) (lf 7969903257133114802212) (lf 286731)) (node (lf 1335331) (lf 1116978477548388380) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 116561118134336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 1130531060825522212) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 11611234469) (lf 7822284272944942678060) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215151174) (lf 131956831289446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711434936395595836) (lf 5534689829625983565832) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 83417800140907063963435012) (lf 7084252369413516525592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 450585) (lf 117659824472116) (lf 450585) (lf 450585)) (node (lf 105785658228184424664121374) (lf 126450951569498) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 8560262102494514708488) (lf 3195179) (lf 3195179))) (node (node (lf 119307280507029) (lf 8486457120597125791768) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 131953610063926) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1130517865075179532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309935) (lf 7969930269934786052116) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 8560226090190170095654) (lf 1335435)) (node (lf 3557138469) (lf 8486421093999130017820) (lf 3557138469) (lf 3557138469)) (node (lf 12396716465226540220432) (lf 963875879414054976) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 679987) (lf 1130517867088445482) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 1138814) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12886311056) (lf 8265060173910305767468) (lf 12886311056) (lf 12886311056)) (node (lf 9076798002144061472918) (lf 112157300310092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 6051225685288554807304) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 6715425574329711493144) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064422427) (lf 8265096207105371308084) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025212121) (lf 1117015861346893920) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1035911484293300248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931077) (lf 1035927976967716918) (lf 13758931077) (lf 13758931077)) (node (lf 61030211084331) (lf 1130525562193559572) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506553) (lf 8191246163922941165590) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 100059450884103) (lf 8781587038866296668234) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1116978477548650524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 13690945612) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 1035945571099918422) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 1080958476085968940) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 8855446078252865290324) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 8560027915313891016712) (lf 3195149) (lf 3195149))) (node (node (lf 100615582834835) (lf 7527091320773662916632) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 9150593965840568942644) (lf 4094009373) (lf 4094009373)) (node (lf 15638225061) (lf 138004682154094) (lf 15638225061) (lf 15638225061)) (node (lf 3244369) (lf 909804095509102604) (lf 3244369) (lf 3244369))) (node (node (lf 121506572181645) (lf 8486276978811053899804) (lf 121506572181645) (lf 121506572181645)) (node (lf 50032947060803) (lf 737338) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194605) (lf 1130493676758532122) (lf 7584194605) (lf 7584194605)) (node (lf 3506559) (lf 1071941381091754010) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 116557292929082) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 8486313016404165951532) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237829) (lf 14362165334) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 1130525566756962392) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 123154631475296) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 98963160514612) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 117656200626262) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326231) (lf 8781505937789120135176) (lf 3326231) (lf 3326231))) (node (node (lf 1677910037) (lf 864774698452910104) (lf 1677910037) (lf 1677910037)) (node (lf 12886466718) (lf 100064014319670) (lf 12886466718) (lf 12886466718)) (node (lf 61029808136231) (lf 1130525561388253192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 6125012668180596998164) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 810733703289798684) (lf 6375858207) (lf 6375858207)) (node (lf 59928820162635) (lf 126450683035706) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324271) (lf 138001863180320) (lf 69826438324271) (lf 69826438324271)) (node (lf 1008889888475185176) (lf 1044926379994693664) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548899) (lf 1035913685531148316) (lf 8560262117887677497380) (lf 548899)) (node (lf 6644129827) (lf 9150449837458353291292) (lf 6644129827) (lf 6644129827)) (node (lf 6376005711) (lf 126456722931776) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 1130511269750145062) (lf 16175194321) (lf 16175194321))) (node (node (lf 24740152582149) (lf 14362402902) (lf 24740152582149) (lf 24740152582149)) (node (lf 15906218125) (lf 112161729380396) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881991) (lf 16643981418) (lf 122610110881991) (lf 122610110881991)) (node (lf 16779149532) (lf 8781316786604770230280) (lf 16779149532) (lf 16779149532))) (node (node (lf 99516071190675) (lf 702645111867277336) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510361) (lf 12080463924) (lf 4362510361) (lf 4362510361)) (node (lf 15034212566) (lf 136347495776346) (lf 15034212566) (lf 15034212566)) (node (lf 3457325) (lf 8781695088973470040072) (lf 3457325) (lf 3457325))) (node (node (lf 972861642219094152) (lf 954846692342661144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1130534357749841932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457393) (lf 8781343815899115896854) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597603) (lf 864790093830291508) (lf 8560289140584953397286) (lf 1597603)) (node (lf 11611185285) (lf 918820094346887196) (lf 11611185285) (lf 11611185285)) (node (lf 123709085556881) (lf 1116998268757950528) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 1130531061228175402) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 1035940073810214988) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 918828890439909420) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 9150593979034708475980) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 747672307484590088) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 7527082313574408159256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665770) (lf 9150539922645040398388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709958095064) (lf 1080990362862747750) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 7231799293808627335180) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 1116976278525526040) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687883331) (lf 1116992771199942710) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 1130493676490096662) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 8191327228716233981974) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 918834388870463542) (lf 8560289163674697580624) (lf 10000375941)) (node (lf 2617548809) (lf 1008892086894460956) (lf 2617548809) (lf 2617548809)) (node (lf 14430134419) (lf 131955086458956) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1130525565549002822) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 117656804900950) (lf 5436088337) (lf 5436088337)) (node (lf 99517749035156) (lf 1116987274044571692) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622493337) (lf 9150621005030519259220) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211535) (lf 7453232278088559411208) (lf 3211535) (lf 3211535))) (node (node (lf 118209782161559) (lf 10201022488) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823350956091) (lf 9150666023434607001652) (lf 69823350956091) (lf 69823350956091)) (node (lf 15637979301) (lf 1130488177992351752) (lf 15637979301) (lf 15637979301)) (node (lf 3424597) (lf 7231871351402665394188) (lf 3424597) (lf 3424597))) (node (node (lf 990878240020267148) (lf 810733698726395932) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979607107) (lf 16643981370) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941709) (lf 1130511268944838682) (lf 1941709) (lf 1941709)) (node (lf 774702708119928856) (lf 7674593216869081333786) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 9739988966106397196292) (lf 123154631229498) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 810742499382820908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990910679573217476) (lf 15033172058) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872496543863466164312) (lf 1130534363923857512) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 126452897923174) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 105565196386356) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 9150593984532266614870) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 8191237149027105013768) (lf 3277083) (lf 3277083))) (node (node (lf 1677910025) (lf 112160387203096) (lf 1677910025) (lf 1677910025)) (node (lf 35738356260897) (lf 8265006136212335362102) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108608643239) (lf 1130485979237498892) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 8781343814799604269076) (lf 3440993) (lf 3440993))) (node (node (lf 12819095703) (lf 7527091322972686172188) (lf 12819095703) (lf 12819095703)) (node (lf 12249124496039062568972) (lf 1035951066443415610) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110621361574202983892762670) (lf 118755108257824) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1080947482513244184) (lf 1071978764487606304) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1204357) (lf 85771236130844) (lf 8560054953404329705510) (lf 1204357)) (node (lf 15235063971) (lf 10469720092) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 12885934144) (lf 7449731147) (lf 7449731147)) (node (lf 16175145169) (lf 1130522264866586662) (lf 16175145169) (lf 16175145169))) (node (node (lf 81000834017446539126980612) (lf 15033524320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 123156845821996) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 16644030584) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438225983) (lf 6124994647185017716744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283283) (lf 6641602569237720039448) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606745) (lf 7822338320538517733428) (lf 8120606745) (lf 8120606745)) (node (lf 14967029918) (lf 1035951066711900256) (lf 14967029918) (lf 14967029918)) (node (lf 3227961) (lf 6051198665889813790732) (lf 3227961) (lf 3227961))) (node (node (lf 118757524668552) (lf 963853890255241240) (lf 118757524668552) (lf 118757524668552)) (node (lf 8338874188302428700867) (lf 1035927976699183158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032807) (lf 1130493676355878932) (lf 8121032807) (lf 8121032807)) (node (lf 3424627) (lf 999881586956828694) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 963869285632622644) (lf 8191327250706466537534) (lf 1409359877)) (node (lf 3691307043) (lf 8855392004271011168284) (lf 3691307043) (lf 3691307043)) (node (lf 123159329734800) (lf 9150620994035402981440) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056371) (lf 1130514569895690302) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 963886877818667092) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 963864884297777196) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 112158642618444) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 1044909887320227848) (lf 3514795) (lf 3514795))) (node (node (lf 7822230220957885309060) (lf 8264952076524132401176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124085) (lf 9150548929844295155764) (lf 4094124085) (lf 4094124085)) (node (lf 7181492323) (lf 1117024657439916144) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 6051225687487578062860) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 1116976278928293912) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 954868679756480570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261412394) (lf 1130512368188047382) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473789) (lf 747682203089240090) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 1035927979182309430) (lf 8781695136252470034526) (lf 13221666949)) (node (lf 7046750217) (lf 1116978477548781596) (lf 7046750217) (lf 7046750217)) (node (lf 12544308436063486623812) (lf 123159530176596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 1130522267282505802) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187977) (lf 7114276871) (lf 1187977) (lf 1187977)) (node (lf 4228309015) (lf 7527091336166825705524) (lf 4228309015) (lf 4228309015)) (node (lf 1008925627905638552) (lf 116556689129556) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326223) (lf 8560036922513145774088) (lf 3326223) (lf 3326223))) (node (node (lf 6715326495144419672198) (lf 1116976278525132824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705583) (lf 12214288438) (lf 69823216705583) (lf 69823216705583)) (node (lf 127558517031076) (lf 1130494775062216712) (lf 127558517031076) (lf 127558517031076)) (node (lf 3359063) (lf 8781532961585907662860) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 7822230220953321111580) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 1008922871206674490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 1130522264061280282) (lf 62129856929895) (lf 62129856929895)) (node (lf 83572212318232) (lf 747687700647411744) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 83572078723204) (lf 9060565050) (lf 83572078723204) (lf 83572078723204)) (node (lf 94569476931722) (lf 918828887084318764) (lf 94569476931722) (lf 94569476931722)) (node (lf 990910679573102740) (lf 16643981402) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905708339416) (lf 630578716770140168) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013756563) (lf 136348770959466) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 8265006135112823734324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832738461) (lf 117656200757334) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 8560181037701221892104) (lf 3211553) (lf 3211553))) (node (node (lf 2214797333) (lf 126454038577176) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 864791192469504054) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 1130493675819008012) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 909808493555613716) (lf 3424615) (lf 3424615))) (node (node (lf 35736342732825) (lf 819740902544556060) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713566560397) (lf 126450951569466) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108085478) (lf 138004682096672) (lf 16108085478) (lf 16108085478)) (node (lf 774704907143184412) (lf 7453232293481722200100) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 286725) (lf 918820090991050759) (lf 7969759141945038684196) (lf 286725)) (node (lf 87046200935750735069642768) (lf 1035913683047759900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8117504253868195217548) (lf 131949851967546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171752) (lf 1130514568150859812) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 352267) (lf 12886007872) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1116987273641410604) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 136354475212896) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 7674476113383164837896) (lf 1007707) (lf 1007707))) (node (node (lf 46731190542357) (lf 6641530511643681980440) (lf 46731190542357) (lf 46731190542357)) (node (lf 450613) (lf 864790092957876276) (lf 450613) (lf 450613)) (node (lf 69825498701911) (lf 1080987063388209242) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 7969930263337716285448) (lf 3309863) (lf 3309863))) (node (node (lf 5972959257) (lf 8486421091800106762264) (lf 5972959257) (lf 5972959257)) (node (lf 5570650179) (lf 123157516910646) (lf 5570650179) (lf 5570650179)) (node (lf 131407143297191) (lf 1130511268005314572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 7453367392674450538516) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 94567328858156) (lf 8560199068592405823526) (lf 1335431)) (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192781) (lf 8265096213702441074752) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 1130511270018580522) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 16644104312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174817453) (lf 11543756844) (lf 16174817453) (lf 16174817453)) (node (lf 8191327264458147414166) (lf 954875279644983372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 8191029983444245594120) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235077) (lf 774702705905336344) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308769138041061400) (lf 918833288486420532) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 53332287299617) (lf 123153758896224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 7305577262904345001996) (lf 3244351) (lf 3244351))) (node (node (lf 50031738724379) (lf 83571340165144) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295802051) (lf 1008906379203444790) (lf 14295802051) (lf 14295802051)) (node (lf 16712081641) (lf 1130512368053829652) (lf 16712081641) (lf 16712081641)) (node (lf 3424633) (lf 8191210135125922136086) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 1116991672695062580) (lf 8560289158177139441734) (lf 4630618117)) (node (lf 127005875298467) (lf 1008892084881145884) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 1116998269160849472) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 1130534361105285182) (lf 991349) (lf 991349))) (node (node (lf 86871083401350) (lf 117657073041494) (lf 86871083401350) (lf 86871083401350)) (node (lf 1482805) (lf 94566456442924) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 1008922871206723668) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260681) (lf 7305649318299359805448) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546404981246148614) (lf 810731504266543128) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 98964502954036) (lf 4362575901) (lf 4362575901)) (node (lf 15504007331) (lf 138001460928574) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 738667307118886924) (lf 3457357) (lf 3457357))) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 105561572507706) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742797) (lf 1130531059885998102) (lf 7315742797) (lf 7315742797)) (node (lf 3408255) (lf 936833390257373210) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 1105978) (lf 319495) (lf 319495)) (node (lf 1333122666856742920) (lf 7527082324569524437036) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 119311307530389) (lf 14228111444) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 1130531063778312272) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1035951068926492768) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 918833285130829876) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 117654858448982) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 8560054936911655288840) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 864774697379168280) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 100062672142390) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616103) (lf 1130514566271811592) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 8781650055176219508748) (lf 3440987) (lf 3440987))) (node (node (lf 6375596059) (lf 810733701947621404) (lf 6375596059) (lf 6375596059)) (node (lf 13624688778) (lf 117654858416186) (lf 13624688778) (lf 13624688778)) (node (lf 69826438324327) (lf 137999849668640) (lf 69826438324327) (lf 69826438324327)) (node (lf 918817896196046872) (lf 909818389160312864) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 548875) (lf 85771235835932) (lf 7969930278730879074340) (lf 548875)) (node (lf 2885984291) (lf 85770363158556) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898083468) (lf 117660629778496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194349) (lf 1130534359360454692) (lf 16175194349) (lf 16175194349))) (node (node (lf 1400971) (lf 13691347020) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 8265006130714777223212) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215151126) (lf 136354877866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 5682263782215928414216) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 85772107743256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 991287) (lf 12080332852) (lf 991287) (lf 991287)) (node (lf 105785658228184424395685918) (lf 1080990361923141722) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244331) (lf 8781623031379431981064) (lf 3244331) (lf 3244331))) (node (node (lf 119307280507017) (lf 954846691000483864) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 136351656640566) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 1130525561656688652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375473) (lf 8191327227616722354196) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597579) (lf 94567329153068) (lf 8191327237512327004198) (lf 1597579)) (node (lf 11611185315) (lf 918820093004709916) (lf 11611185315) (lf 11611185315)) (node (lf 101553901350691461298487312) (lf 8486466149786613104704) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 972870985852846122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046286980775231620) (lf 954875280517398604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16107700396) (lf 918828889097732140) (lf 16107700396) (lf 16107700396)) (node (lf 9076798001593970114710) (lf 1080976068271882316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 6125012661583527231496) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 810731499703140376) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115739) (lf 8486457135990288580660) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025212113) (lf 1117019159479009382) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 9150620972045170425880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295801989) (lf 8855473083357955145782) (lf 14295801989) (lf 14295801989)) (node (lf 59930564976683) (lf 1130534358286712852) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539321) (lf 7674755344256643710998) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 100064886734902) (lf 8781623067663315697738) (lf 10000343173)) (node (lf 126456052375686) (lf 85770363420700) (lf 126456052375686) (lf 126456052375686)) (node (lf 14295916739) (lf 123158993305676) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130514570432561222) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 1035945571368353878) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 1116987273641803820) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 9150593983432754987092) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879251) (lf 819738702179123224) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 9150620987438333214772) (lf 1564735) (lf 1564735)) (node (lf 15906660517) (lf 1130480481410842632) (lf 15906660517) (lf 15906660517)) (node (lf 3342673) (lf 972854491231813644) (lf 3342673) (lf 3342673))) (node (node (lf 86321998758028) (lf 774704904928591900) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829040083011) (lf 15435874362) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315497005) (lf 1130494776270176282) (lf 7315497005) (lf 7315497005)) (node (lf 3539327) (lf 6272640667264605274138) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 116557561364538) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 810742498040643628) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 131955757547606) (lf 121510599237781) (lf 121510599237781)) (node (lf 1117028512710705334) (lf 1130534362850115672) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659219) (lf 126453166194790) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1080962874132086836) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 8486511197877514797142) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162395) (lf 7453367386077380771848) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 8855301930079440338968) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550622) (lf 105565330604086) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214782563847118798918) (lf 1130531058946473992) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 6272586620770541846548) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 819740897981153308) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 7114276922) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 138001997414432) (lf 69826438291535) (lf 69826438291535)) (node (lf 1035911486239457304) (lf 1071947978161569824) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 8781623046772594769956) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 112160655638556) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 12885770304) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 1130512369261789222) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 42334217805837) (lf 14362435670) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 116559775957036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881943) (lf 1032298) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975227999) (lf 5682272789415183171592) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117108257235091) (lf 8855139800492854706200) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705077) (lf 131953475846196) (lf 8120705077) (lf 8120705077)) (node (lf 123160269340830) (lf 8456585306) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391797) (lf 5534689831825006821388) (lf 3391797) (lf 3391797))) (node (node (lf 118757524684948) (lf 963853889181499416) (lf 118757524684948) (lf 118757524684948)) (node (lf 15235342531) (lf 8265105215404137693238) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 1130485979774369812) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 747680004065984534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 12080701492) (lf 8781695105466144456742) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 7896161312436369653788) (lf 12148056197) (lf 12148056197)) (node (lf 132505178579089) (lf 105561572720704) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1130534359763107882) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 112159515033676) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 954857686116761644) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 1035940072937799756) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 936823494652723208) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 7822230218754297856024) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550665754) (lf 954862085505450036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095056) (lf 1117019159881777254) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 7453160222693544607756) (lf 3211591) (lf 3211591))) (node (node (lf 86871888846986) (lf 83571340296216) (lf 86871888846986) (lf 86871888846986)) (node (lf 12027664488512300269574) (lf 100064014712886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 58830516477995) (lf 1130494776001740822) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391869) (lf 8560262110191096102934) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 963870384875814966) (lf 8781650092559614853200) (lf 11074117765)) (node (lf 7046750245) (lf 1035913683316555804) (lf 7046750245) (lf 7046750245)) (node (lf 963886882651390098) (lf 136353133035596) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800679) (lf 1130531063107223622) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 123154631229530) (lf 9731940489) (lf 9731940489)) (node (lf 12148048020) (lf 819754092120686644) (lf 12148048020) (lf 12148048020)) (node (lf 136903762026649) (lf 1035944470984310868) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244303) (lf 7674593206973476683784) (lf 3244303) (lf 3244303))) (node (node (lf 100615985488019) (lf 954846689523875864) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356211759) (lf 1080962875072053300) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906414757) (lf 137997836353544) (lf 15906414757) (lf 15906414757)) (node (lf 3473749) (lf 7231889365801174908940) (lf 3473749) (lf 3473749))) (node (node (lf 120956816359564) (lf 7084360458003596869660) (lf 120956816359564) (lf 120956816359564)) (node (lf 99739700883462732043010058) (lf 1032250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 1130512368456482842) (lf 1941677) (lf 1941677)) (node (lf 810731504870522904) (lf 8781397861293667696666) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 684626317392527492) (lf 126452897726522) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990910679573217428) (lf 15435874394) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775456473) (lf 5460866824533992112136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 126452293746699) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 7822284277342989189172) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1008923972731666518) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 7453376393276635529224) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592289) (lf 8486367065097252634678) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777095) (lf 1130488178260787212) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473761) (lf 738671705165398036) (lf 3473761) (lf 3473761))) (node (node (lf 14966579351) (lf 819740900128636956) (lf 14966579351) (lf 14966579351)) (node (lf 12249124497688531337228) (lf 123152416636986) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16108085478) (lf 138003205521440) (lf 16108085478) (lf 16108085478)) (node (lf 1080947482781679640) (lf 1071984262045827104) (lf 1080947482781679640) (lf 1080947482781679640))))) (node (node (node (node (lf 1335429) (lf 810742500255236140) (lf 8191210143922015158310) (lf 1335429)) (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 7822338327135587500096) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587536) (lf 1130525563401519142) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112710479126669) (lf 15436144742) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 8265096220299510841420) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 7305586267904576503816) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86321931657349) (lf 6715389545532692463640) (lf 86321931657349) (lf 86321931657349)) (node (lf 532505) (lf 8265060178308352278580) (lf 532505) (lf 532505)) (node (lf 1843297) (lf 9150621011627589025888) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 6124985642184786214924) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 9150548914451132366872) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 100062672404534) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 1130494775867523092) (lf 8121098345) (lf 8121098345)) (node (lf 3473779) (lf 1071939182068498454) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483101701) (lf 98965375369268) (lf 7674755370644922777670) (lf 2483101701)) (node (lf 6912532515) (lf 9150539909450900865052) (lf 6912532515) (lf 6912532515)) (node (lf 131955422757008) (lf 1035933475868033088) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859795) (lf 1130517868430622782) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1008922874092453972) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 9150548925446248644652) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 963886874530332756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 1071931485487104008) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 8486313005409049673752) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 963869284760207412) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 137998105485324) (lf 1892579) (lf 1892579)) (node (lf 3162443) (lf 6125012663782550487052) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236565) (lf 6641602571436743295004) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 105559156588602) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288167125515646877738) (lf 1130514567211335702) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506557) (lf 765696601867157530) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 100064618692662) (lf 13221798021) (lf 13221798021)) (node (lf 303113) (lf 85770363551772) (lf 303113) (lf 303113)) (node (lf 12544308436063486623764) (lf 126458065109076) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 1130525565817438282) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 9329000538) (lf 14026940553) (lf 14026940553)) (node (lf 3691307031) (lf 8264961099116549947444) (lf 3691307031) (lf 3691307031)) (node (lf 9150593986187843240088) (lf 9150666041026793046100) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3195157) (lf 8781397851398063046664) (lf 3195157) (lf 3195157))) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 96111964126363120197550110) (lf 918834384642457654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757540286628) (lf 1130496974085505032) (lf 129757540286628) (lf 129757540286628)) (node (lf 3424599) (lf 7674755338759085572108) (lf 3424599) (lf 3424599))) (node (node (lf 4228128799) (lf 7896017197248293535772) (lf 4228128799) (lf 4228128799)) (node (lf 13691871426) (lf 1117009263874179130) (lf 13691871426) (lf 13691871426)) (node (lf 69826572574827) (lf 1130525562596212762) (lf 69826572574827) (lf 69826572574827)) (node (lf 864774700399067160) (lf 1071946878649925664) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 83572548509830) (lf 9329000506) (lf 83572548509830) (lf 83572548509830)) (node (lf 11544125578) (lf 1008900880973905964) (lf 11544125578) (lf 11544125578)) (node (lf 1761367) (lf 1032282) (lf 1761367) (lf 1761367)) (node (lf 16712007896) (lf 6051162634893771505672) (lf 16712007896) (lf 16712007896))) (node (node (lf 14161240211) (lf 9329164394) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 8486367063997741006900) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008927826794610844) (lf 1080981566769725526) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244321) (lf 8781541966586139164680) (lf 3244321) (lf 3244321))) (node (node (lf 1677893641) (lf 10201415704) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 112162400469046) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1130494775330652172) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 972858889278324756) (lf 3457383) (lf 3457383))) (node (node (lf 53328528777241) (lf 864776894657544220) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306155323589) (lf 1080990361923141690) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958118) (lf 1130494776941264932) (lf 1958118) (lf 1958118)) (node (lf 810733704162213916) (lf 7674593222366639472676) (lf 810733704162213916) (lf 810733704162213916)))))))
set_option maxRecDepth 524288 in
private def p36358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45263738142a28f038c07491111ba145160749130a287014483c5141800a050a89fc051211944f6028807aa277013c03b51398122031a89bd133017544c689880baa26b1e8437351338dce1e8436b51318db242a40a1512fa25e377c0f58db0a25f078c0f38dc4a25b16d46df511f810a021c6e851158f621b8a889c0652229440688086c09c9b087c141404b841e021c20083fb1c9a398c025837f002d44362b183bc87c30dcc102400187c2440c0378e0f000244b412f911ea2070f84897474386e60b641b543e180020a441f046ad83c6050a354c06b00ed00061f0868f0d52023c0618001052d1aa66ca83e11bfa033404186910d1e44c471b82970e86000406281f903ea07c47398dc91bc6074c0e086a902ce05bc0b491328d5303a403290fb2206444c05d82991c46092416c81430dc61b9435486ad0df61bc410381af035a14141398a5e80030f846fe8d95050a0dc41b682d906e644d400081bd038244646f14001819a440c04182050df61bf435486ad0dc61b3404c8001000a00e4021803b028636bc6b8910d1b9144d60b3817d030644ce6d78d7100b601f23a1d12d004e031c6ca83e11bfa00c48888de3038244c471b868f052e085c711829900ce00d40669103010607e40fa83e71ce6372473190fb01d213a43a1513187c20a34141821f225f388c1298e0ea25b0f8406082a506d9422e1f490ad07fa0fec72c8e4d1cd201a4209837d0d6239cc28c851d0a3e11fc84550df8f621cd2358c41300d2079c05d86d30dae1aa435887490e7210ac28183b68e8706bc05d86f10deb1ecc36a43e187c2442c71b80871bfa440c86f80c1018607e40fa81f11ce637246f190fb02e243fc074912d019a034406a8d951ae239a402680ab07d20fec2008e631c9a13a41bf81af07ae1bd43c58742a25b03a40328087222602ec135826d180a06b45f786ef0a0a1aa488dc6fb040d444e07480652225437e6fe911b06e2437c1788e23225a037412c8d70a25b442c71b83e1225244ae88b80c6a2531a44045808d03a6205c1378800a24f081405d9125a2021bea891c1d12243062c03c50df86e20b646fe9103222e3724032817106da0dcc86f81430dc61aa437d911b040a032406680d11b2a447e6b8911d809a01ea88dc1bd2232378c87f81c101b2365288cc08d036d43fe87f81c10116365288bc63d0c6201b403782ff21ed445607480bb22271b4c36a86d70d521ab435886fb0de21b9c10381af0a060512888c1f121b9443e374878b0e091b7e3d986dea21b062c03e510b811e09fa884c0d51cd1441e1fd83e2a1bf038c07490de8d6f1adc38351058f8e1e0e3dc8782a20707640ed81dd1bc63724879c08d22050f861f090f721e5440e07b81baa2031ec436950ff837a06fc0e08daf1b2a43f602a80a6a1f7107c20d90f99cb242b473150f7818a0dc2879c3e121ea439c8798d70a1cf439c03d50f581820dc2879c25f04b2383c71190f180de43be10b824887c30f846b890ed80d643a21f0c3e10c6219e41f085a304b2097c7118e0f20f701bc10b824a8f2b181c35dc6bb0f290f861f0907b154943ae2808536a1d3423c873c68f0c720144029855ea0f70d3c340907b0962165c8318aa6a1cb014c03d50db81ae01e2831c64f0d421afe831867487c341ec258868f0d0218e41a78559154a436c551861f084a0f8454d8aa71542398c32783d10d422a543e184330d7e2a743b885050a51436e2cf8e74a0f7436c83d50e3804200d411c507ba0f62a92870c05320f1437e86e8de2a17f1f0c35f878f0c0d41ee83d81f521be39bc348863b064a248c0a690dd1bc62a6454d8a7b096a069c54b90bf1389437e0aa83251245437604681baa0f743741788e6f0ce639d46e4863b0c6241ec2558e59090a2a6283dc06f0d1e18e42be907b0496085c2af50dd8c7a18c417f50db8c6219ea86cc66d02aa0b0c17e4223899219ea110c2210446191235ec6bd0f59435e0ff852aa1ab055417f50d38c9e42f238bc7b90e2d434609090cf857a0b4a866c2c3006d432e333867aa18b431429550a7a14e00da864c66509a219ea863c65b0d4543163a987b90ee5430e09181d0a183113426584fb217f048c23b50bd8d061a8a85dc12905a51e763ce862e8eab1ea43aa45a58b4a42e633186788e471dac3bd87228ec71f143b150b78ec61f143d1475d8f8a1d7285ac2ab018d027e27e809f03a51e9e0a0848e8eeb14a43d387a90ee942ce2ac90b18d2611d2857c01d00660ec213ec08f043209f203ec06b00f942b6048839307cd42ae39d90a98f161ba2853c21b043a1912852c0710781428e04883e6a143199428a509f81ea115a84ec4f50815426e331867ca13300cc1c7839102760b3c322509781de04d284ac4f5081d424e2ec8694a12301ac847c0dd00f54236035807aa1170edc21590898e6a12b63d88748894f12b431a84a6a10f1a4429d50858a5e1a52841c4432103030428c507f9ace13a46b643e181220e341f0507d80e241ee1c583c2a0f301ac06f807a87c30fe41f0507788a6115432182d120eb08dc1188036a0e713f434a50718d0e0f442e3906f89da1a343b1906d8f8a1ed22dec6870b8e0f442de506b851241a634687150f2e1ef2833c5d920cb13d434a50638f4641863e287c2a0bf113c228803696e30c841878b7109722dd233ac6470ce9) (ReplayFast.packedGroup 6 0x379a8eac0e701ca373c8798db6a3a7023c72651d181b20ab28e7c08f051a0a026ccc16b1b312d2e5cc8b4aa39b016c10b8238a3970cc40d64d9d807600f46ce8df71ae5472606082aca38f463436751c581d2050a8e0c33104e946de225850309dd46ae0438274836f023434882ad018203640db91a5a1ba03c40eb49418e4a2504241807322db43cc31e86310326466417e47218f721c8289dc06301a207741028143220344d437f4ddda1ba03c48798ddc9283120c87987250c7a18c417e9199128237768d28d971b3305ec6d949418c7a18c424190f30e4a0bf488b82ff222200c4125919905a6250418d89b50b4619e261cc1f106d91c4e2c385fe89071c4c6cc84830a4f01ac027908e89071c9416c86310c763554031848306e6149c1b391171b96097c12c826501a2060c6e68dcf1bc2085c178824b1b6245f42b1857d0af2375c6f184211872377c257848b0292339c37187b10df633f4282820a9873018c28e847f0292305e374878b0e760eea3f8c7a10e720ee239fc47f0a2a377a293c3790907120c39f87f10a4d256e31e863105f51fc618f8c168e7f018c39282d91b960db488080d103b207d40fc8db11bbe05bc03a86c10f621b8c39f81490286122c00580131bae42b46ec841b07ba142464b45278e263664392863d0c62374c3f8818d05f9120e2938ddd0d2218c431d8dcb06da07d40fc8db11bbe12a429a84828a4f09946f08ddd1ba6149c031910112b644ec0c480748a4f377434880e11bb6372c29d852717ee349c1aa8c38a2771b143d0874d0566180430e86131bb6378c20b84310a4e372a4adc0c901a6256c1595101807600fc6bb8a519b9a26de06c82910559256e30e8dda8e271a44081871312b60c6c4db81d10596373488084d109b214546ef8df7232e297c525850514a137de0458df6a2031a440e888fd14ba465c6fbc0d9052245b24dbc1030d2218c431d84770cf6336c08581d114b9256e081863d05a62c5235cc6b90e9d1fc64db895b06aa25b2389c1030e2618c46fb831906360b2c3f889b51b9a19e48ca8d5504b2373c10b85a3049537de4a0817d1b951c4e31e82d28d6b1c4c00b876f0d69370e34687a50f721eda678c0bb220201d25d3c01d009a075c0dc4b99973236cc0c28d52973305dc0b98d569697370c6fb816f1ad5120e241852319e12cee06080c522751c9639291b3236e222e1a783788f9f18542fd46bd8d7a1d62392c725180a2d9c59d872516ce18f416882d30f9e47346e9485f8d2203048e582ac8f9f21f443f80f1037204848e3895a8e4b2d2c445885f0c7a18c431d872515c20b44169805b233243bc6e782591aaa0dc403e8191031607e46ee84a91b62377c2418b988e4b222c340833d05720cdc392872f0f9e0c6c5da8ba70632253a5d3cbb70c621a0433d84d109b22e643518ba69697222c8e091ab1ba5222e8e091c516960dac6e9888b0c7a0c3459d896d23920b4a5a5cb4b06f2473687b837103e207d46d882df21de373a8e5c29103ad2d2e31e82d11695472608a812103712d2e8e28b3b8c621a04187830d060e25045a18b510cf6134426c8b3b1696112c28486a309de1f1c3b2c7b90ec947168e2830f1a75471e0789199037243748de812b018237ac03b816f1ac1471647f8d170c7a18c418683070cf626dc5a984d109b20b4c67e85151a4e045409085030372377a8e1d1350e1d47061b9836b0c620c84185831f176a2edc5cf894f0cf6134426c8b990a2a142472151bf8db602ea8decdd321e636ea3b0c7610ef61f323a9c7b90ea546ee09082d2a3730f9c71e51b5850638928d9c373236a46cc60251b7978646d68da835106b6310a8dacbb706aa2de28d9c35916cd1a8e32c85070d4546c671e841d1c8d46be046827ea35b07c41b851aba1e618f431882fd06f22de2879c1ef21e5469e04691a6a353023401d803d1b0a368c8d3c0f1039606e28d2c16f02d6366a3dac7b50d19468e30885fa8f871f143e190d2a34337442da8dd8a33f41fc6aa519d81d246128cdc04f00f9461e20f841b230d46660789110a1fb030406190fca32f465c8cc8d73037e35da8ccc1c7038236628cbcd9b1b9607146bc517da2fa36c40ed8db28bdf019c36c8705017617bc12246f584ee02ec37a870ca32b014403e51939c5642b4714519187c60fec1f4803b0135463e3d08702a31b1e84362518b9ace42b46b24081810202140438dcf1c2207c48a85181a30201940a1814505b211fc1b583730416147c28a8e1f0916140c2838e171a2e42b42da8e18a313107421091879c3242b470b518580ca02ec899814aa303038c07491808e3f1f1438f5183871a103a8c0d1111b9d45fe16f8bac87f7024485683e31b120fec728517d83ba078c6e5517b9c3215b472751798f661b32836cdcf1bb215b48568dd68f3718bc346906d0f3545de8b986a2a2eb191c86991738d1a41b43e151719ca2453c73247bb8f761a328b7c5e30bba345a8b6c057014d45ae0ed81c10176026c8b4c6d30f621b2a8b3cc010bbe2ff2891c06d0d22448c8b2c691009a013c0ea5163883a108472751618e7a1ae605d86b90db9457e36b80baa2bb02ec1dc86d722b71e8439c515980ce01a470b51078116441a8abc38122ab122c1de51538ada0ee28a8d0dd00620a0a8a7c4a30a3945362da838109d20f728a5d0ad1ca9)) (q (ReplayFast.packedGroup 6 0x395420984211cca1f3c7394251847a07cc0f8825105ba390a903c419083a39543898e7286af16d472f4251847a05ec0f881d90186018c12891d71c26379c0b79187240233c470891af05060a14018803503720f9c0de8e1901120d5c3d986cd013248168ed8d7e86af1b5437e80bb06ae0812678c17b2402461c11e8de702de07c470991d703b2018c043829b19e1480601d803d1afe469c6cf425184a239d62118415083e43ec42fc5ff0bf6161c30a8e5084a3474c11e81f104a21cd439c873b0f621e843c586cb0dae1ba473a92011c4a217c14e8e4704c60f3c7225203854638da900c2dd047947f62da87cf1bf939d611e81f11cea0b747014e7585b20314877425185b208f40f880631cea0b74128510d8186018c70390ad07ce38141bd848b076d094606280c31c7a42b41f38e3b006a0dec245910d04a139d68e9823d033e25040f88e750b6a47d616e8e249ceb0b6473a823ca3e30b747234e75818a018c124824f042e158c8ab8b5b1cb2383c2be82631ce92d6e2c383cf1c0a098c72b423d96b60b6411e51eb8ac60ee28efc56304952d6e87981f31b8a47ac0f88dbb02f636dc8e98db9053636cc06881d900c6021c05d86db0ede1e3436c878b0e521b4c3d88749018a2d6c6da82170496158c8ef8dc90bf6180430a8dc123db149421851df83b2030434e85f306c618048c1c37305652d6e87981f31b8a47ac0f88dbb02f636dc8e98db9053636cc06881d900c6021c05d86d90f161ca40cf89410182030c347822b04c6371c1e78dc90d3a16d41b18dbf06e60f8c1f382ad00660a5c05281b8879f15e42ff423da1e605ec6db91d31b72067c4a080c5018643bc124824f1b6a00d413183e71b8e36fc2bc85b51b9105ee0cf894103e607c487981d90186018c31e863104760c0c11e8b5b1b6636ec6e280d1053e47ac8f6817b017635d436986d50dae00ec3d887b30f421b2c355870304aa36d48e78db904220f3c12281b90ac606f42ff80991b9209bc34e8b6ca2ab108c87d4b5b833e25040f8825504ba477c5ad8e0323e239125adcb5b0182477c159825504ba47d411e90f303e218f4318823b0606067c4a081f303b2018c8aa80870422479c3c591ff240216d48c191fd136e382a900c1f31bf647a473986131ce137ee6fd86131bf947fe5d2835516c5460e031825504ba47d40cf894103b207cc11e90f303e218f4318823b060603048ef82b322aa479c3c58211010e030c348868f0b6a47f472f8e7107c60f9c30e9182a3fb0a7c11e90f303e218f4318823b0606076403184230d3a02ec5d286d70f421c0c122856d23d247ee6f890ad1bdd47a638086e903b2030c031816f028605240718503037206f410351558d2247dc8aa91cf1c6647fc71a51558d22382c70686130c3a383c8fe8e0896b703048ef82b304aa09748fa823d21e607c431e863104760c0c0f9806316b62df48aa835d23d247dc8fd8e0b1c1a1a743098e0ea3bf095412e91f5047a43cc0f8863d0c6208ec18181f303b2030c031837322aa0a7c8f491f723f6380470591af23b60a0c1538d7d041a17ec04191df1c1e1a741b151fb83e61a448e78e331c6a47ec8ffc6130c3a38dc71691fd8a6e1a742928baaa3f7473c0ec80c1056217ec1488e371b02108c34e808301760d8c36c91f98f161ca28fbcde9239e37928fac0c101a2032c0698de51bf635e46f9829123e7187415851e9853e08f40cf894103e6076403191e70f161ba4380872906c609046fc8dfb0d3a47646fe424183b2030c031816f0481455611e819f128207cc0f881d90186018c6f58e0301a205bc8e78e2523ce1e2c37487010483050c10280e323d108f60cf894103e607c40ec80c300c608f41728deb1c86095412e8241048603440b78e031c8a473c712808723e20dcc8f985fb1c8e108c2da80bb1c7a1b5c85683e70f4238ec1bd873922a947ce309861d1c8e38fc2118525224b02ec892820aa3e3473c71280c101861a4434782b3136e184c30e8e470b6a38f46ccc3e323060f9a11ed0f303e637148f581f11b760a7c6d980d1033e25040ec80c300c647b405d86d30f621b2c0bd8d75007608f46cc8d9701e206e40de809b01320fa414283e3235e36fc6dc83ef0b6a37043e78dc8847b43cc0bd8d75007607cc6e291eb03e236ec14f8db301a2076403191ed01761b543d986ab0da61ec437d86cb033e250406080c3047a0f3c0dc81bd040a02648f7c37307c30a1415643cfa1e636cc061803301c603c41f380171b2e36fc1e781c7013505ee87981f31b8a47ac0f88dbb053e36cc06881d900c647b405d86d30f621bec8d38d9702f609546da83e11bed47b604380831b72476c6ba51eb8836107c6df90ad1b7947a60de81b890bf07c46f5816f01a207cc72181d900c6217c6d180e5028a122c71d90ad1c7a022420d80ba90bf07c46f580d103e6390c0ec80c300c6469c0788d850372020c0de80bb0836105420f91911c790f860de90f303b236d46d983e110bd479e14c8211010e1b6438280bb048a158c2f485ff21f639ca8f2c0e903c6021c19882e5035a47148f1d1350de5478630985f6a3bf1c9c39587a10ede1c0c36d82450176158c21185ff21f5473e10c91cea3bb01b40fb849702bd1cf6396873ca3b7022c147827ea3b3184c2fd5169a2d202ea256c0bb086212b436951d781a2) (q (ReplayFast.packedGroup 6 0x10848fd4cf18b6a38925d0c1f91bd5020612c80808d8b05d48e245ef850a09d22f4c61d056502060408de68bc347fc1a8835917e508f65b98c3706b62efa040c1d900c603440b7823d03f2096470f91870bc2388c0408e11239e17ba040c081053a02ec36986d70f621e8437d86e7230117862fd861304ca3882128c28521f908f611e816f01a205ec0ec80630bd209446e980e9238a44ec37181bd03821ec46c286c100ea37dc01f8e0284a307642f486c5047a05bc06880c300c60a7c12a825d04a209fc2f080e9238a44ec37381bd03821e84393835f066236046fb8e008bc305ec061827f223e07640608063128237846e882b1042218743098ddb1bc6105c2da80bb20da1b5c8c7824484a31b142f48255027e18f43188303047a05ec34886390bc225046e691cf052237440e98251054e17ec6f191a10b6a42b483685951766177c5d745e183b205bc068829f04aa018c04280e9238a44ec37486e7037a1e2c3d082510db21c9c15380bb06be17ec19881a714a22e7c2f08ba08d8b17a409f817b03f608f40b781d900c6373c70991c50d8a1b9c6bf87a10e4e476c708829b0da30cc41af45e985be17a2362c17b1b9e021411e816f01a20764061806303820814353870106621e2c70886d104fe0a1401d80988d4f03a40428e49035908f61b9823d05b20dac67882e50d8a392c353803b007e36146fb8e028d4f05ec6e980e9010a05bc06881d9018a030c03180750d821ec435386e3002e05141bd847f07ce38f41c083c11c75392e061820d042246d2464c40101511b160b780d103b206f472582070dfe1e8436288c89c9705ec16c836b05ca374c074813f03f605bc0ec80630a3e145423f81450dc61ec436088c98d2205ec0e981bd05b20dac1728dd3027e07ec280816f01a2018c03a803f1191392637986f10f421ecc37386fd028a367e1038d9988fe147c28a4cf186e608f416c836b0bd30b74709423d86e605bc0bd81d900c608f41288dcf238a1b8c3d886cb0bd217be12f8dfe8bd305ec6e7808506e603440608df7055a35fc1428353807617ba128c17b0182030c348868f04a20d4c4a082551b9a473c12e82b31bc218743098de31b3246821a9c06302de07648e286e90f161b8c3d886cb04a20d4c2f447058ac617fa2f4c0d10182018c12a825d055a0acc14287050bd20a8452886131c6a473c7064705810a030c1068007050636042f7c1c1013117a636c808503b202ec38282450ac617fc52885e90bde345c60281a714bd294671b91cf1c1d0d4e031816f03b24714374878b0e221c1436c808501a203041088299017609142b182ad0bfe0a1413b827523ce17a419881f91c8d09460b780d103b203040318353010a4714374878b0db21c14388825504ba476c15682b3136e0a147008e0d04220a643098277017609142f48e0e847b0dcc0bd869103a608f41a980850d2205ec0e9806302de07641a991c504aa1b9c3d086f301d206f412881af09d223268ed89b71c1638040fc91e51c050d4e0bd825514a109460de816f01a205ec0ec806304a21e2c3748701238a05241038dd908fe147c85685151bae122c6ef425182de034436382410db21a440bd81d301a2076406180630082094485683e3220e0ff40528e491c9609fc2098e27053202ea128c03f136e381a120c06300e908f6348817b03a606f40b780d1027e076406180631b9e021407491c50dc61ba437387b10f161e8436086d90de606b40d7823d1c320f8c1fe8e15008201d211ec08503b218f431884e91c3e07e41818e1323660d4c1e980ba82f70764061863d0c6243cc0f881f302f608f412882410606475c7098e1f1bce48046788e11235e0a0c1428031006a06e41f381bd1c32022446491ff23d2476c3c58d7f0da20262464c16f2402475c102913b0e0247543c58d9f0da2469c04c8d7e848308f40f990f323a648244648e750481232634886310c76021c04180891bd236047159193215a441c24584af0a6e38b429288c8848348248e98251047a07cc0f890f303b2018c8d48e251bd203440b791fd01761b5c12087a1000a45228fed1d31bd21a44318863b054638dc2ff85fb0c2a161c29b8e2d095e38a4292848b19ee0d745f24241847a474c6f4816f01a2482412881d90182030c03186d30dae1ec43d086cb0df61b9c0a1824101c60dcc0dc81bd055a48341428098a35308f40ba91fd04a208f40f881d900c6482c00291a902860a6c89b520ba3fa4824128823d03e2076406280c300c6482c0dc80310066038c1f381430dd21e2c36c873b01760a6c14e824b1c7a391c2b1858722ae38ea8fec0cb23f9482e0de9209047a067c4a081f303e243cc0ec80630d2218c431d920b23fa483405d829b053a09cc6f58e470bfe17ec30a85870a6e38fc2578e3b0a4a122c5f2520d84a208f40f890f303b2018c31e86310da61b5c36c87b10f421e2c37d86e702860524072920d23d2081c28382fd174948366bc91a71b3547f60cf894101a2034c6f98d79220e47f46f8520b837a07c4905828506f206da905c0cb2412094411e81f103b2031403180990d9e1b343d087b30dce1b540a480bb08fe122c14d829d1c76391c2c383c4a413474c128823d03e607c40ec80631c8637e471980d1010e0a6c90480bb0da61b5c3d887a10df61b9c1bb8240a41307cc9038e5f215a) (ReplayFast.packedGroup 6 0x1ce436a87b30e1a0df41dc85630496093c10682d904ea47bc1af51ff842a084c2e7879aa3fb02048e9817b23f725048fbd1a11bc547a62da83dc9193030406188c88d4f05ec04091d31ba2076403186a6a3cf02048e98de902f637440ec80630d2236040e981c1149e38cc353c1f71b7205bc8e286a706a20812527c69d09d2293a8f2c29b2405477e71a874d02f602048e9911f03b20314061806307ce479471b82a323bd479671a817b0102474c88f81d9018a018c14d91df8176475e36b87a10e720dec01a806323be0ee271ac74d076602048e9817b03b2018c210841f082643ec6f18e37000239cc73491071c8e07dc6ca83311bfa37240e08c1782de1a9a3a6c081018618e434785fb079e18543a684190826396c1f3838d0ab11d362fd86150c0217fc2b18081079e05ec8e9911f03b2030c0318c1704ca38d4733829b01761b7436b842d0f420fa439c83e307720e0473046dd8e9a1d3c3d0872d0e721b741dc80bb06f60e0414d91b987ce38aa6fdd11f1ba2376c14d84ad8a4a12b260bc081079e05ec60b82651bc1305e2fd85ff0ac602041e785db03b2099472281f503f237ec6e38c171ce146d60ba8144a34f2e846fc4c1781d2018c0b7848b182e0512174c29b0662004c00a81b307aa09ea171c2e905c61e6a8c8d0ad1cbd461e04091d31c4a05ec88f80c300c600fc107801704ee0dec8c0c5b52371458e0b780e922931e848a4515382de44ea8a5c16f238943ee8b18e590832398a710ce4303ee36ea358c6d301750b868838e3c810302046f380d102f6373c04286b103b2018c8c08e1f230e02ec36987b10e920b842fd86010c2a47b470d408181020b848c0825d23b239c2706c0d30c2a37ca040c08105c217ec2ed918102f6095412e8dfb1c1a38568ec8de09c1b17ec2ff86910c7218c48ec86150b22383429b8e67215a473c2928e611c6a13a43f8c33117d50206170808103ea1fc2358c2e1010207d4358829f0fe3476412e8e448d630b8404081f51c260a6c70891d9239e38841318dfe85c302040fa82e106eb0dd415082a31c250dd6711829f1c8d0b868da808103ea460406182e11c4637f47238e7306ea38dc141821904aa383a1bac17b1bc602140ec806321f602ec36a87b30e1a1bc406080c30662084413a828521fe06b40d88013000a13a473190ad07c639641f4916b1b2a441c3588e6885c346d404081f5230205ec1708e1f1c86377c1ba8e3306621fc420e84211a87452c72f47f186ea38cc108817b1bbe02140ec80c300c602ec36a86d70f661e84386873904f616d472f90ad07ce39541bd915286eb030c14183538432095470542e1884646d40bd81d90186018c17089411b9e0d4c88f8dd1234202ec2da90ad07ce1b5c83687f11bad0d4e0bd82e7a39e09546e642e185c20b9c6f3825523ed0b9e21191b503b2018c04280bb0dae1e8439c82e105ce1b643c5876d0da61ec4365808103ea05ec06183751a86464434e8e1509d238ac13f91db050a0d4c6c55191810a030c712827f23b60a141a98d849c2b076406080c50c7218c4288850d08fe147c2928e151c5238b41e284430c3a163270ac17b0d22476c8e781d3149e070412a8d7c9a871a447098e191c221a7427491db03a635fc0e08a4e86eb108c8da81d900c6021405d86d70f421ce417082e70db21e2c3b686d50f661d0404081f50c7218c434083b30b2a0dd46a18e131c321a74274838107ba2fcc2888d110a7a16ac197832b0912121c3cd437588460764031808501761b4c3d886cb018615b41ba827f23b6473c142825506a635f21bace251c561a742748d1085cf030c03183c907ce00d41bd82831c22454c8c942e1884646d40ec8063010a02ec36c878b0e521b5c3d087390daa1ecc3a0870d0da61ec4365808103ea030c31c863105c242b41f183e70b2a0fa41bd82e7071a109488383751c2a469c6c481c1232138560428e151afe01040e0809aa34f018c8a9437580c60dd2173c0c3010207d421181d900c6021405d86d50f661c343a086d90f161ca417083e706f642b436b87a10e720b9c1bacde722a637ba173d18101021a4429b80c303ea108c0ec8063010a02ec36a87b30e1a1d0436c878b0e520b841f183e90da61ec43a486cb05ce1a74198836118022fec1008525232215b470d42e79c7e149421542e1810a108c0ec868123520b847098e4b1a8e38f427485b517de09dc68b83db07ba0cb41998697234d0b86340869d06620d845f98365180a0dd427484e70b6616b470c8d4905ce0b843cd51a9a35237aa8eac5b517dd46d604081f5230205ec06880cb01a6372c6f58df91bfa35e46f991db220e37a48d4cdf1066216d42748bee8103020412c8db6a34f173c1c383890f354606040817b0c7a18c40fc81f7060636ec6d88db704aa09746da8dc7239e36e419891d91b9246041218b6d0bce2d9a8c0c08103ee36dc12e8dc723b205ec6d881f91b7609546da91cf1b720cc48c08085053e36cc06881d900c646d48d391a9180146d66e486390c6209ec5fe870d0b2a1ecc85686d51b7e107405d51a983ee02046db825d1b8e47646e4817b1b6207e46dd82551b6a473c6dc8085053e36cc06881d90186018c2da85eb1b7e02ec85683e70dae36f43f8c37b0fe1469e31c86311b9216542da90ad1b7d4606061820d04220a0c6dc4e75883a)))) (q (q (ReplayFast.packedGroup 6 0x7e45d08c171b7536766d78e350e9a05ec04091d3223e076403181fb0002367405d829d229a03a46dc4d9d9b3636740748e0a9b3736bc71a874d034a366c0fc914d1b49068e0d18daf02ae38d43a6817b0102474c88f81d900c6475c8ef80bb236a0ecc318863b095e07ec6d58000a3bf36bc0bd808123a6447c0ec80630da61b543d887b30d821bc40d7800501d236cc0c18074a3af068c6d781571c6a1d340bd808123a6447c0ec80630356367405d914d236b07e48c3ce25053a391a8a6c08123a605ec0ec80c300c607ec000829d1bd236e4719848b09d2460c71586e907ce1e2c1bd873b076d36760ab81d90da61b5c3d887a10df61b9c6ce850103f2367e5d08e2102de367c8c14d9d8dae1e8437386d30f621bec6d7815702f6076403181fb1b3a382c886c16f0e8708143a191c49c1736bc71a8081018a030c6e284e902d636fa6d7c1571c6a1d340bd808123a6447c0ec8063027e07d47108e251c8e0a7405d86d50f661d046d7914d1c7936be0bd808123a6447c71a81d900c6055c3a68e471c4a0a7405d80c5018605aa0d1c1a70346366c0fc874d1b3600040fa83b30102474c318863b095e36946d5c29d1b7238cc2458ce70bda33b26d2cd9b03ea02040de81571c6a05ec8e9911f03b2018c05d86d70f421b9c6ce81c11b42460c2458d8f1bee097c7054da19aea37dc12f8db49b3b076403191a71b66122c8da4d9b837a055c71a874d02f602048e9911f03b2018c7128e471bd60a740df81c10176368c6c286d51bee43f43d98e03050a1aac386918682af38d43a6817b0102474c88f81d900c6479405d815704a1361e0bd808123a6447c13a8279041e383c70585b52219232617e90ee84a338d43a68081018a030c8fe816ba3ae0f9a0abc8c902f602048e9911f1c6a0764031874d23ca02ec36c878b0eda1b5c3d086e70da61ec437d815704a238dc7168de902d61a9c719869d0a4a1432128c15702f602048e9911f1c6a0764031874d23ca02ec36a87b30e1a1bc41988251035905ae0ab88c902f602048e9911f1c6a0764031874d23ca02ec36b87a10dce1b4c3d887490df6030c7168de90d4e38cc27485251c5610ac1f483e282af05ec04091d3223e38d40ec80630e9a479405d86d50f661c3437880c1018a030c0de815702d6465c6c3833123de06cc00880e704ea36941428059014d361e6f481bf1b4105ae0ab817b0102474c88f8e3503b2018c3a691e501761b543d9870d0de205ac19881b304a3004c0088275050a480a0b5c1bd119205ec04091d3223e38d40ec80630e9a479405d86d30f621d2436080c1018638b46f481c11b0237dc02a80a91c020fa401f842b03fe01d20abc1bd02f602048e9911f1c6a0764031874d23ca02ec36b87a10e721b543d9870d034e055c6d7816b000e00fc6ce8e011afa094413a416b919205ec04091d3223e38d40ec80630e9a479405d86d30f621b043488dab0a6e07dc6c391df1b66366c0b58074a3bf06fc8ef8d969b0f23243488dab0a6e07dc28f808123a605ec88f874d23ca38d40ec806301761b543d9870d034e1b5c3d0873902ae36bc0de86d30f621d2406080c31b0e479c8ef8df31af202a4904c3e90855477e0bd808123a6447c71a81d900c61d348f280bb0da61ec4360816f00e936ae04091d302f6447c3a691e51c6a076403180bb0daa1ecc38681a70dae1e8439c81571b5e06940de86e71b5607dc28a847f23be48246d98d9b02d60512904c1bf2306365a8efc17b0102474c88f81d923ce460c6bc8de923be37928f3cdb91aea36d48efd0fd0bdf083c2f7518380c605bc0a24daf838237a46f2820f050e09d26d5c74d1c6a05ec04091d3223e076403191e501761b5c3d087391192069c0ab81a5037a1b543d9870d0d560d3c06280c30d221a3c31d81fb230606fc0e08dab01de361c8f391df1b5e11d41d183e7006e102c10690fd002e0a141c082751c5536be077863d05a204ea6d5cdab1b5e36b4292869d17f5479e31e80ef031a361c1688132a3bf030406183e30152362c2748d8e9b0f02048e9874d23ca38d40bd911f03b20304062805d00aa36048f78d86a30702048e9874d23ca0d3c71a817b223e076406080c5018637f46f48df923de46a46f6838d07cd055e0de8081069e05ec06280c300c618f431882171bee092c12491970ac6016c17e8157006e0dec1dc48c982f602048e9911f1c6a0764031874d23ca02ec36c878b0eda1b5c3d086e70daa1ecc3a086f10da61ec437d868123be47f48c18e371a8a38ac1c08de923ce23243538e330d3a13a41ee8bf3035e14442d885ab065e0cac076920189121e6a464c3810da61ec4398808123a6030406181bd037e37dc6d08e0100aa00fc46480a91c4e0fa41d051838e9a477c8fe817b0102474c88f8e3503b2018c8f280bb0daa1ecc3868331230609d41429200a3071d348ef91fd066205ec04091d3223e38d40ec806323ca02ec36c878b0e520ecc06080c5041a474c8f286390c62092c124858b05b218748c1835ea4031d348ef91fd066205ec04091d3223e38d40ec806323ca02ec36c878b0e520ecc06080c50c7218c415892010c3a162a901c17b0102474c88f8e3503b2018c3a691e501761b643c587290dae1e8439c80c1018a0ee42b19201849e0ab416c837306bd47be03180bb0db21e2c39486d70f42) (ReplayFast.packedGroup 6 0x2fbc0d985eb0de637f43d0816f0dce47c48e24da19cb237bc87d841703820fea2f7cd8716b602040ab874303f2365c0fb804b02f6474c88f81d90182018c05d86d30daa1ec43d986c10de21c343a08da70bde42b46d080e903660cc46f58e3d02de47a400480749b4336ec6df82e923d117be71d83310bdd361e5ad808102ae1d0c0fc8d9703ee474c2d78d8696b702043a1871316b6070a3a1c04b02ae05ec04091d3223e07640318dad1b42365c0fa8001053a37a46dc914702de36ac0d786f30de21e843d986e70dfa1d0a6d5c08123a636846d681571b2e000414e8de91b4706f46d74da19b5a02040ab8dab009605ec8e9911f03b2018c05d86d50f661bc43a08da303ea00046d081af002603a46de8db9215a39226d0c17b0102474c88f81d900c602ec36a87b30e82012c7058e35215a368400980e91c9347a46df4da19c6a42b4705817b0102474c88f81d900c602ec36b87a10dce1b543d98741009636846d98df102ea47a40a2847f1c91368685681bd02f602048e9911f03b2018c05d86d70f421b9c36a87b30e82012c0e08da1230611fc72491e91b1637dc12f8e069c9303141bd83c09c6b06f40ab8def038236246fb825f1c09382e0de808123a637a46d7c1c11b0237dc12f8e009b471b643c5876d0daa1ecc3a0870d0de2447c0ec80c11b4606c40d780131b520cc471d8e47215a47a471e4da98db21e2c3b686d50f661d0471291931bd238cc71b83d70d3a0fa4286851f0a4a10f47164da383b2030406181bd1a96369c6d48e3b1bd642b40df81c11c7a368c6c285b500aa0f6c1f480a89b530cc42f78bf317de42b41abc69d06ad369e6fe8e4721fe0cc414281b3002209d26a5ce251bd238cc71b869d0a1a08041bc8c368e9b0cc434085b509d213ac1748c0504f209ec1ec8d4b0d320d348ff470f9b8a13a46df45b79ce613a487c404b82ae02040ec874d03f207dc0258d970e1e36740e190ad0e2646c41988d9f182e16da6cfcdc9083a36fa60bc063182d070e0fb81f902ae05ec04091d3223e07640318def1b7a070c074816f1c9136768e98e290e2616ba6cbcd9705360a7471d87131c8d365e8e98e251c521c4c8f2470f80961d340fb81f902ae05ec04091d3223e076403180bb0daa1ecc378870d038642b438986a70e1e06b400880e904f644b46e4470f8e9a012c35386d70f421b9c36987b10df607e428081d903560cc46cf46a78dae1e8437386d30f621bec0fc808123a638943538de8838736f47148e3b01d2472a025c74d03ee070c5ad804b0b6f39d46fe404b8102474c0ab85af017206940d381bd02f6447c0ec80c1018a018c0df81c10096105c20e83fb1b7e36a46c58e4f1bee43f47038285007e083c13a870f0f421abc373801723060dec23f83c08097070405c81a5034e43e487f8d9508220f4c1e58285052239a45ed82791c1e012c38785b38f421aba2d7d193083a38da0e1c74d03f202048e98b5b03860b8e8f2918683871d340fc81f716b6069c0de815702f602048e9911f03b20304061806301761b4c36a86d70f621ecc3d086c10df61bc438687410dce361c2f790ad038637f45d08df105d216d41ec827907d2025c14280ad1af1070e0d281a7037a07dc0fc815702f602048e9911f03b2018c34081c3037e07046cb816f2306471423f844b0a2a147c10585af0b6e16b42d985b51c7a352417145b782de05ec04091d3223e018c13d800700e916be16c86811a9a391c87c91b30b6e16bc1714d979b2e35d46fb91e68bdf06f46f781bf0382369c6c48df721fa17bc7024d8782f602048e9911f03b2018c05d86d70f421b9c6f48db902de47d48e24b5b837a055c04085ff0e2637bc0e08d891bee2d6a3a6c15702f602048e9911f03b2018c0d18dab0e9a07ec6d68001053a02ec36986d70f621e8437d86e71b0e36746e2910d1bf136766c3808123a6055c0d1817b0e9a07ec6d68001053a36ac88f81d909d236bc8568df11b3a36fa6d7c15702f602048e9911f03b237bc6de8d9d82de444a6c3c17b0102474c88f81571b56076403181a30e9a07ec6d68001053a02ec36a87b30e1a06f40d38d871b3a39526c3c1a7037a05ec04091d3223e055c6d581d900c6068c3a681fb1b5a000414e80bb0dae1e8437387390daa1ecc38684e91b5e42b46f88dbf037e07046d48d8b1bee43f41428d869b5f13a40d281a703b21a446f78dbd1c9e460c0e083fb0a061424212853717f536b604081571b370f3c38982651cad1d3604081571b56474c0d1817b223e076403181f504a20cc414d80bb1b361b4c36a87b10f661d24378870d0e9a06b4008827504f60a146d68e551ce642b41ab4dad82f602048e9911f03b2018c05d86d90f161ca40ab80c109d243e434e836106e60ab26d5cda522aa395490391909b4b17ec38986151caa10547284d9b837a02048e98157034607d4128829b066205ec88f81d900c602ec36986d50db21ec43d9878b0e921c34394874d1b3639547398d9d9bf242b40df81c11cbe36b46c785b521fa0a1413c4d9b84a20a6c19884e921f21a741b083771bde42b48d4474d82ae02042fd87130c02185472a8def23da3942128ce3b1c8642b42748e3c8347464c2748e3282af05ec04091d3223e0764031874d1c6a055c6f18dd104a20a7405d415783462f340d18daf02ae07640318d9b1b3a)) (q (ReplayFast.packedGroup 6 0x15b41b882d904892fa671d836d06e608246f748838102382c2f781e7010a0cc45f4869d180a18c485686390b2a30042ee8c071106024402586910d1e0f8c1f380c71c6a1aba706c56d23da379a5f4cbe90196034c3534be99c460a6c8aa806301761b4c36b86d90f621e843c587490e721ca48568e5901224554025910d0bea39a45f3c0e11c1a0f9a2fac0630122142428283b708560dec1f483e48bdf382c856808122aa079c042804b0c6218ec2fa8e472116474c0d18e2506e20db42f782d905e20dcc6dc84af1bd203a42459153230a069c5f385ed17d1422e6988daf1c15295e2ef85e322ce069c52b4e478002391a698c2591c211cc63d88731074117d67058091010245540f3808500c617bc698806f23a6068c8f2816b01750e162fa83850be517be048804b0192032c06985ef050636b601380c69a6302041a783751c1602448aa81e7010a018c05d86d30f621b2c8458dad1a6144b601d809c9a631a740409155010a079c1a7837500c602ec36d876f0f1a1b5c3d087390c62382c85686390b2a139c34081a31a8a38442b68d31180217cc197832b070b17140318e4907760e14900508b812202140258e3704fe0a0c142803504320f9470783e9211600fc04e8d94a21b0b6c1b24e0ba21a02042748e6322aa079c042804b00c644b4715829d230e38f41b882d9228e02ec36b87a10dce382a8c3ce2b06621a744428883229b0384063514781a237c2889ce630c7218c4889512d89d205ea889c59522f63002886c4e91cb6034c0408e6322aa079c042804b00c605ec715829d01761b5c3d086e71b56443471e837105b20bc4387914b1be1443673183310d3a43fe72d86910a6e37c473ac52517f5382e12c8e1905e21b143874b5b85b63862040c04b01022d6c04890ad07c60f9c72a83e906f6382c7328ded81220f9c0148dec9c17104c06985fb0bfe18042b1842d211239225adc7cf010239947058e3316b6395e0ed8df896b717fc2b180811cbe012c73a8e4306e22d6c72b90fd8822018c1c083b89ceb17fc2b1841101a60214031829b01761b5436b87b30f421bc4386873905d2392472bce550e2615dc70f825d1ce1392603183b89c1702043664da78c2609947384b5b85b2397c20880d3010a018c39c873b0f421e2c36b86e901760a6470f82f11bf2452c38742718e9210b2040c7cf00961a443478b5b0bf6020413884e900961a4471e8e5b06da305c29b8df11b0f149443a4c17a22e42d2138c7cf00961a44347827116b702441f183e700522d6a138cc17053609c427481e7010a018c3878e5b01a6105405d86d30dae1ec43d087490e721c0c2fd85ff0c02158c0d58e4f0e26386417282110489305e27487431b4e024401483e684e31f3c036804b0d221a3c6d3829b182e09c2357c38d01b2103a138c4e903ce02140318e5b01a6105405d86d30dae1ec43d087490e7217ec2ff86010ac606ac72787130aee1aba0d5c41501a6018c2188503077502060d381ab04e202046e2804b1b0e390c1b8836d05b20dcc8a98df88103382c02585fb010238d604883e307ce10dc706c029018d382e347808101220f8c34883e7071a103c0148e0c8103020427482710356069c025870f1c7a0dc41b682d906e6454c6f8408189d20cc40408027004600a414191b884e3012c1388d871c860dc417882591c3d361e1988e330d9b023c1a9ce4d05060d4c70f46af9cc2097470c427180da0204138825100960db42748e0b01220b8606382ab0bf509c6036808109d206ac0d381a9010a012c03183b3083e361c71a84251c920b8471e80cb007602441f183e707d20dec04d86cf0d9a1e843d986af0daa005c13880ba9c9318e431891a306e217fc17885909c6b01b4040868f09d2382c04883e30d220f9c1c6840f00da383602588c89c17012c71e837105e236aa6c3c06d0096361c3088e2b1bdb02441f185fb086e031a6c3c06d1b0d36ae12c8e18810313a41988dab0346023c7268283043202046d7c08f1b5b0a0c01a83e68103020470c4dab86620ecc6d384250c22055c2fd46118c7218c40478e4d0bf617fc30885909b4f13a46c3c04b0d221a3c3a18c1781220f8c1f38b5b871a103c464c0d9018d1d0e715817b811e39341418e190432020612a8e06809705ec02580cb01a602046bb8ddb220e1f3c8fe46b59b1e441c73246a79b2a441c73442e19c8638fc6c284e905c117be7198d811c5a13a48838e2a82af185471640818096034c06580d10102474c6f48d791be6441c6f881571bfa16d42f7834f234e13a463c45ef809603440658d7901a637cc8838df10102474c6f481571bfa16d46f585ef06620dfc5f78ded079a10045ed45ef809603440658d7901a637cc8838df10102474c6f481571bfa16d4059817b223e031431e86311bd646a41988df903ee36cc07485ef119237922f7c063007e083c35a827a82af012c0688e0d0bf5012e040817b02ae012c6eb90ad0e2647f20e1c3310365012e025815702f602048e9911f03b2018c3a181f903ee365c5ad85ef038642b43538d870de21ecc36a80bb1b3e46c41988bf317de305c2f58dfc9b0f06bc0d880e9066236ea353c08102ae07e46cb817b23a6447c0ec80630b5e1a9c05d45ef96b61d0c0fb81f90096055c0bd808123a6447c0ec80631b0e17bc6d090ad1b3e46c4074833117e6) (q (ReplayFast.packedGroup 6 0x18c05d86d70f421b9c36a87b30e1a0cc443b821104f60f441c14be9a2e237022d7ce59229e37221a9c1e5010a0d4a1c1c06301761b4c3d88749069e012c31e8631070616b472c8071229e1e341818dc905ca213a2d6c5fb0c2a184c12e8e668707012c28c82158a3e10aa00ac1a5053602140f2806301761b5c3d087390daa1ecc3a0870d0de20cc4040850100961a042d782131a92147423f83b70e1a1bc40428013002a0e0c0d6827b04ea0d342d6906e84270cc414d81e5010a1a0427582e90b6a0f6413d887f04f230141f485cf0022083c10a8213050a1a640d681bd069a025c3cd8d3f1a82015c05745af834a0a6c04281e500c602ec36987b10e92020402585af1cc617ec3e785190c02396c28f84308e9b17ec2ff86118c2616422d7c1a5053602140f2806301761b5c3d087390daa1ecc38686f101020ba41c241a583ca020404281a501220f9c01a85af0506012c1e491930842104c71b8ded1c5916be04883e7006a0a0c02585190a3e02441f3837b07c60fa41e4806323260e1439a87390f621e843a486d7085602ec7168ded23c90696040804b0c221d340d2842121f616bc038808f0f1906963a682a303ca0204042804b00c602ec36b87a10e721b9c0d291d31c562944714914f1b721474074847f092a05140bb8e3094a30e041c24743886236641db43858096018c1c241a58e9a0a8c0f28081034a1d0a43bc04b00c6385c8a78db70a3a03a423f8495028a05dc70e43858a3a11fc1db41a5811e021403180bb0102012c8e791db04fe0a0c1428027041a06943c683851c9d1e36348851d0a32031c24a80e10a750e1636a87b30d561b4c3d886cb010a018c7028d89007e0e120d2c08500c602ec36a87b30d561b4c3d886cb0f1a00fc12a8e191afe0e040d2478d8daa1ecc35586d30f621b2c04280631c0e35f41c0803b034b069404c4743854602140f2806301761b5c3d08739009638ac708878d1c52453c3a18db88f1b012c03183810ada0ef423f851c8e9b020430886cc8e87147407482e508fe4612366ce37011e3934711825514a1184602585190a3e1d0c8e987130bf638a430886010d9a1cd43d887490862055a3a1c04b0bdd18463a18e4f1c5210443088e508e870ecc20c84131c56184472d46cd8096147423f80630e860e041db45ef8a3a14641e6c6910c7218c42fd85ff0c2a184c2c88361892a14ea1a9c0e905ca4612040c08106c20f348568e5506a617bc1b28e431cae1ad6739829d08420214025806301761b5c3d086e704b2387c1b882d905e217d66fc914b1b890d962f7808503ca0cc41b245ef8196034c35a4365a15a39cc72a8421053a018c05d86d30f621b0436b87a10e721c0c2f7806f0db21e2c39486d50f661c343a4804b17ce39942fa8e490ac6092c127820d05b209ec2f383648beb0a74048837b002a0f9413d83e917ae177c21645ef9ce60a7472a84210096018c31c86311c3e1654108856d048a21dc1dc83bb05b20b94004847f1b8a01d40b3816286a70d841e68e3301220d4a1e6c361079a03446fc44e78ada2ff21e6c08106c239cc72f841d010a067c0258063079a390c3668e33053a096470f837105b20bc46fc8183225e451438743cd81020d84739841d010a018c0f282a301761b543d986f10e1a1d041e691d31c6616d4198874d04f600440d643cd81020d84739841d010a079403182a301761b543d9870d1c3e0f3471985b50662084413d43cd86c20204739841d010a079403182a30176023c36a87b30d561b4c3d886cb06c2021403191db04fe0a0c6c78285041a00ec1c2d12d01320f340d2c1a5002d0d860258e0b180202048aa808503ce17bc705838506c2391c14e806301761b5c3d086e70e721b4c3d887490df6012c5f385f509ce38fc1b8888305b20bc42f9c183238a3702273c04b17ce42b434891a3180a139c04880630be617743c645f38122018c2f945f580962f9c04281e7053a018c05d86d30f621bec0d385f51c7e0db444183731c6917d603180bb0da61ec437d90ad00962fa403180bb0da61ec437d87490dae1e8439c85f50122301c353878d886210b428183e9076e0dec1f246a78bba325a2fac04b17ce14148d18e3f06da220c1b9820886c3079c042833106c2032c06985f50d4d0d8614d826906c117d634e8bd68be739241dd837b0a0648241f24361a2aa018c05d86db0ede1e3436c878b0e5201bc2fa869d06ca0d8416c83731c1a01bc34785f30c020acc06c90ef052e0aba2fac04b17ce455403180bb0db21e2c39486d70f421ce436987b10e9201bc8568e591cd217d41b282d9180e38362b1824e980f018c05d86d70f421ce40488e4906f60f9a1c2ce0b00960e14600c0d101a6220e5f38df2870b02048aa808503ce17bc4418e47053a018c05d86d70f421c0c39c86d30f621d2437d86311c1642b431c859500961a445f38c0723460e146008c050bba3834273cdef0a6e39d21c2c08503ce0a7403180bb0da61ec437d84e7034e0ccc19683852115468e856804b0a0a17d471d836d06e637bc8c3c1830415301e6038e50870b1b4c3d886fb00960e145f4cbe9221b14946f7508b8096384c1b683731bce38d60c18204870b1b6c3b7878d0dae1e843818739053a012c0318681042215b41c282451a8e0b641b84be781222f9a603c29d0096018c70d8e3f0422) (ReplayFast.packedGroup 6 0x214031916706ea02ec36c878b0eda0964845516f8c7218c472a8e590b2a1a746888bf31a2e238c2ee83311a32452c7145167802a012c2d785fb00e2452c12c8e0b1c21452e047827f22670aa4063512fa3d20f5c71283ef23b63612845ce1f1c461a7428685251bcd144634e8510a0df079404282e91c5209548e78e0487bb005404280630c7218c41d984130b5e0dd42ca83dd1c86384c72381e70ada02ec6888d0d0da61b5c2ef87b10f421d2439c84310a0e0f321eec3b30b5e0dd4209808500c607941ee80ba9caf48147084e0b86622f321eec06308260ecc2d786d70f421ce41e686d50f661d0437886d30f621d2436081e50c6218e42ca80150fe20f7404883e307ce0fa41bd842d22de39221eec4250d2214dc20983b3002a02147058e4922f615b41ee8e1f1bce17748f647f1884a1a4429b80151ce637f436685250fe1382e00a808500c600240098381076a01d40d78df103fe340a1e6c3b3076e0eec1bd8381214645ec73140819b0a476c71240158096005404080c901a2032c6f581a19af2022c8954081879a382c0d080810096146428e819f00e61a4472b837105e241bc29880e11696066c43e808b0fba074c0d387d2a0df1a441b08e509caf06841e68e0b10be012c0408519034a00548d88e569ceb1bec10543cd879a0684040804b0a3214740cf86910c7a18c472e853101c20dc488b82ff018e128c0aa808b1bde394c6c481d3030a07043e943cd879a176c0d080151c7639d485691b0879b020402585190a3a00541e68e469c170054040804b0a3a14640d08e0b1b36391c20b91d3084a11fc042869120de0dc416c82f11c3a422629d84951c5236f414e919ca0df00540d08e0b1b36391c20b8e579b2e395a705c4250102012c00a8e0b1c8e105c72e8e7586ea395a72ec5190a3a1a4431e863106e214ec24b82fe9caf0684040804b0a3a11fc00a808500c6393671d914f092a36ec72080e903c605dc71ac0bb22660512705c08111ff109402585190a3a1a441b085ae910702ec36986d70f621e84360873900ea00241db45e586f60e048518e5a83430ecc040804b0a32147400a808500c618c431d81a1034a17944418e4721f635f414e8e1d0176382c71e88ff1cb538760cf81db22fa37ac706c2f106e1382e1c0847f00c61b5c3d08739076d35f68e985190a3a18c431d8e2d1c4a23fe298837105e212aa441c04b0d2217ec30a8e3f1be614ec1b684cf182e060c3f245e58342012c0408519034a474c28f851d08fe0054042806308260f7c72385e51c7a38ac1b8829d1be20b6417881db233a36fa2f2c01500c60204025851d08fe146428f81a107be391c209808507020edc39a87390f621e843a486d7086210ac1f783d10bca02ec0d48bd08bcb474c14e85e51b0223fc3a6c0d910f90f7e20985fb0bfe18042b18e0c83430ecc00a8081010a012c03185af1c8e10841ef8d7d070a1ce43d086d70176076c0d088831be1068600a83b30b5e391c210808500960f7c6be806301020e1439c87a10dae02ec0d081a903b61cd43d886cb033e1a441e4874d0e66024c01d809b07a2074c504438588420ecc025851d08fe018c1c2837b0702428c8bd83ba9afb0a7415083751c22386c04780e122550e16210838487bf00541d985af1c8e1084040804b0a32147c28e847f010a018c70583df1afa15b471a829d0176076c6f34d7d80c60204025851d08fe146428f8015076616bc7238e0b07be108431886390b2a02141dd8e1d0e6a06a40d387b101761bec6be4e35876645ec2b6809107ce384401a82829c3b10848b38e0d8776422421843df88420ecc36986d70f621e843a4873908560edc1dd83e906f60f7c8bd4e0b802a0ecc2d78e47084218c431c85950102012c28c851f0a3a11fc042806307020edc39a87390f621e8437d87490dae10c421583d107f606a40d380bb1afb0a8484543fb8c0230142f183fa97ff0fec60285e318050fee8b38bfe802b0204025863d0c620d3c00a80c901a2032c0698733066235e40458d7d10fa0fec6f88def1bce01c48a78d41060636cc6fe8ded85ca16d45b34d7d802a034406580d31af2022c39983310192012c43e874d220e37ca43ec06f018d1d361d986390c6216bc2ca8df11bfa379c2da84e68e6737a48ed8d788d8736348ed8e2c8b5f18e4318874c84271bc4386874104250f2e36183a18f661ccc1d040158102012c00a827b8a32069604883e7071a00a41f1868f17ce031c06c9094802b069419881e5010202140258063002a147423f827b0796393c038914f092a36fc72e80e902ee051437387a10de606b46f881c11b16022c3c643cb8102069400a827b00961464198841d08220f2c1e98bdb10fa21fc2d7885f1cd2352621a80c68b5f21fc43e804b069e18f43188d4121f616bc711914f05ca0c0c5b34d418c7218c42fd85ff0f1a184213dc3b30832104c87d87cf1cb500560d2829b03ca0204042804b00c602ec36a86d70f661e84378870d0e821b9c00a827b0426393c8a78dbf0a3a03a423f8495028a05dc72e427b802a069414d808503ca018c05d86d70f421b9c36987b10e920204025851d08fe301c69f887704f60d4c727914f1b7d34fe02585190a3e0e0a603c04b0a3a11fc0318e590b5e1254074814502ee39ba1c1c85f0bf61804218427b8102069414d808503ca))))) (q (q (q (ReplayFast.packedGroup 6 0x33b42f6918482af05ac07591d3002a0214025806302ae0b8c05d86d50f661d041b281c3010a018c07591d302d6055c17180bb00de0054025832d07bb0cc45f988710d3a031c0708e6882af018c2fd85ff0f9e055c2b18e3f0bca0a6c8ae43659c4a38fc7238be70d2e38f2196c6d90f161db40b580eb23a6005402586810d9a38b46a2869d0a222f9c5f98d170912121c715832f0656081e2d885ab0f3505ae075804b10ee109407591d3010a012c348816b06e20b64178832d040e366c00083650a3a146423f908886cb02140318e3307ba0a7489b4207865a05ac075804b06e20bc416c836d06e60d3c21291d3002a1a4428082070a6e391c38985fb1bde305c1abc52511ad0cb60b5804b002a021403183ed065a0d5c00086b5053a146405d851f0da61ec463c91a318fd0d5e2fd83df1b4d0cb60b583ed076603ac025837105e20b641b68373069e10948e980150d2218c431d8501040e14dc2578e47066617ec60b82a711be09bc413416b81d601bc00a80850096018c0b58d9701761b4c36b87b10f421d24373832d06ca17d47238e431c7642b43c683571c7917d68e9806f002a012c1c1851d0a32301c0d285f506622fbc43885b50f1a393a2fac47f00c638a425184951b7238c4074817702890e0e72a8e331ce642b419891d51cbd0d963898d3f1ca90cb6042806301d605ac6cb80bb0daa1ecc3a086d30f621d248e980150d020d943628d471c4a391c71d90ad065a38f21b2c0eb0e2644341c1416b81d6474c00a80850096018c0b585f505c602ec36a87b30e82070c7128e471c861a5c28c81a51c79070e36b87a10e721b543d987410de203ac8e98015010a012c03183650a3a146423f81a5076e1b8c00981c286cb00540428e731c660d9434b8e5e8beb03ac8e983df0bea390a1efc04b00c6147428c847f0a3e0f7a2fac0151c1638ca0b5c0eb23a601bc00a808500c617d417180bb0daa1ecc3a086c51c4a391c34b8e3d012205aa362c6d90f161db428080eb23a6005447187f08beb03ac8e98015010a018c2fd86010bea1b146f546dd87de22c2362c50106ba12b22fac0eb0bfe158c2fd860123a614042128015010a018c34885370bea382c6f445f58a4a47b446b86dc87bb018c2fa4207810a018c1ee829d01761b4c36b87b10f421bec37386c5040d0f7603183dd1bd236e48b186fe8d2f0e048f443ed81d6012c1b882f105b20db41b991d31bd236e40b780e91b4644ea1edc6b51c65081e1038db28713345c1c3cd050a0e339a199cbf317d6141c5f1432d8b6a44bc5f78d1707b60e1c1c48333065a1a5c1f6879a91c71a745f9850d066214946f4487783ca3872371c6d70f421ce48e98a511c5516b60f281e71c850d7621286910a4a14dc1ae456b9bd60a6c6f4435d97d6342c682827306ba3892075c0eb0096445c00a856b04b2386c0708be70f9e031c70c8001011e237c2da8e108ad703ac025836d002a1a442128e5d0a6e09646f38e1f0a4a342c68288d7182e17ec68385df00010f766f482078a4a461a075c3dd01d638fc070801500961f3c72382071c7601c485683cd9c7a031c1abc08f19e2237a103ce471c2618e431883b30ada165446c88db018d03ae1ee8015009618f431881e501d6081c28e85190bde147c1ab8385215a453c24a83031b3e17841e6918905ca2e942f58b9e879b01cc6038e6f0dc62e646fe87b11ce90e1600a819f0d2243ec728910703a6368450e435780960ecc21090fb17ce39a2103c20722aa39cc210841d232245ba103c5af0bf642b430a8e650836396a075c1e5010a012c03180eb0bde0dd405d86d70f421ce43738357070a21dc07583dd03ca0214031804b002a17bc1ba80bb0dae1e8439c86e706ae0e1436987b10df6146428f851d08fe1404039863d0c620d4c5f48531040e453c1818db31696178410542079bde394c0c2820704aa06f40e08e051bee36221abc04b0a3a11fc03183cd180d05ee153827e81d70f7400a804b0b5a03ac70f8e1b1c461a7407088e301db239406340eb83ca021403183dd0b5a0dd405d801501d60ecc85680ed02f60cc45f7835717e505ee85683b300e2012c34d856b02f6464a34dce651c6603848b8456b80e20054025869d11ca031c0cf869101c203643618df303a606c60e08a4e81db0794042806301761b543d987410e1a1bc400a8e690d9a43e4070833104220ba41eb8871036209d41f48097037a0a140568d9481d70dd400a804b0c7218c42ca916f01d615b446c8d0d17da3444198869d0bbe38cc8a58d0e81d71b543d9870d0de2079400a80850d0239cc6a686cd066208445f78bf3036206cc13a8bed0d3603b4075834d0b9215ac3cd45ad8bf618542d68e1a87bb0f747268413082e104447f90f89c9b41bc70983dd002a021402580630a3a146447f847f0a3e0dd47238e4d0c7218c41d9908b0ada165439a8d111a1a1ec48d1c5df0e9210c28cec7b30e8141be1ee804b20de104c20b84110bde43e2837c3dd084a012c348851d0a3217bc1ba836120dd45c604780c6a0df012c28e847f0bde02140f2806301761b5c3d0873921161b543d987410e1a1bc436987b10e92146428f8e171cb210ac1f4906f1c9e459e04883e2a0df0054042906f07de47a46c491db1c51422e03183cc87bb0f746a1908b04b2384a6a1c4150822350a845c1e5002a) (ReplayFast.packedGroup 6 0x2fac19980c7093603746b585211ad109b672d80d51be106ee71f80d51bd503ae00a8d5701aa35a203ace2b00ea38dc20e8e1100ce00546af8dd10096447c6f480eb017603346c0804d01ba01b403d40eb9c6e107470880670dae1e8439c80eb229e1474714847f070209c41de40eb8db21e2c3b686d50f661bc46f48e37083a00546af80dd1c223894719869d09d214346a58525035e0f6c0098da880eb1f3c71680151abe03746e88e2b00da1a446f485ef018e14dc71984e906ad012e025829b0532384a025c5111c49005624380eb07ba012c1b882f122fa121c02581bb01d609b41ee837105e20b641b691d300de42b4048801500c6375c88f8dd11b6209ec0ba807501760a741708de280eb018c36986d70f621e8436086e7228201d2136c04b180106ee07580151282012c1ee91d306da0dc41b982d905e209b4244914707be023488c81bb037a038c3e785ab0b6a0002136c3dd23a60f9c24380eb00960db400a89410bc23744139826d0bf6305c153882087cf0f9c243c04b03550f9e07583dd00960dc417891d3002a37642f0911f1b6205d402580eb06e20b641b68373002a018c3e78dcb1bb6104405d86d30dae1ec43d086fb0dce082c0a4851f0a4a1cfa1f1d0f305fe46b21efc0d1002a372a1eec0eb002a012c31e863106e20bfc87982591b9d0b9e03182e701750d9620c87131c750b9e03183de82d70f746e440eb802a2504025816b01d6374c723808d037600cc8c0836501d705ac02586910d1e03ac8e981ab090e1784212809107c60f9c357887c81d7005402580eb05ce024485683e71bae00cc0dd42e782d6012c0d582e681d705ac00a804b00c603ac28e847f0bca0f2404883e307ce0fa4019837b071a43746ea8de320da010421083bd0bdb1cc439a45e5809603ac28e8519076605ac31e86310c760b9c87983030956133c6ee894b130a0d6c4aa40eb8c6205ac31c83b30b2a0dd400a804b00c6068407583c901220f9c019837b21ba378c6ef906d08421a741dc88f70e721e8436b80bb019612248838d7681d705ac02580eb035618c431c83b30b2a00540258ddb1bc6373c6ef85e101c21a742b6808f11ea031a075c16b002a06841ba804b0356034c1d990fb002a378c6e78dd90ada03aa0d5c6910355178600a91fa8b5736e48a98de8890f00544a0804b1bb6378c5f391a085cf00544a08de31b9e0b9c8d043df84921b5c16c914887bb16d46dc42719c6e15b4708416b802a012c34884870f9e0054025869107ba05ac3e780150b620f7c13885fb002a012c037871310fa42d46eb82a9036d09c62fd861302d60054025863d0c6216bc03890b5047a0c0c879827087bf17ec3e784890766104c2d783df0b5516c6348868f011a022c0488d7708161b746ec45ab802a06848e9806f0c021224025806310fa42d415481b71bbe37ec6e54511853e38420b5c01500961a440b584878356374a0b5c7cf002a012c348816b07bb376c0d5c08d223206ec01280f107ba031a0b5c01500961a440b581ab0e26121c6eb41ab8bf6184c00a81ab011a09c66e7825d1bc106ae3e784890b5e42b4038816b0bf609c414d8087002a012c0318d410342350c05d86d30f621d246d586010f9e122400a894107a210b20b5c7cf091217ec30085ff0ac609c414d8087002a018c20983df034202ec0b586d30dae1ec43d087490e7206ac2168ddf1cbe0fa404683e2891303440698df284e30054025869104e2474c6e88487811a44640dd80f110fa0f7606c81d6879b437c3604365802a012c6e98e25011a4542138c04b0b5e17ec038914b1a6105ae00a894107a205aa0d0c1e903da37148798dde82d7022403180eb0176158c36985f70f62180413841579c56473c70340eb80c602248b090fc802b005407580cb01a2032402581a0802b055c1ee83cd1c8e012c00a80eb0196034c0b58d85220e0d9471e43ed9c26391c31c86310b2a38ec2b68d0c82af055c1eec0eb0196034439943db8c7218c41d9856d0b2a2364688869d0d3505ae71f8e690d860cc40e18bef0b6a05aa1e6c7cf01d6034c0658e3f02ae1b0a11ec5e104790e1619882e516c50d962da8c7882af0cc40ab432d8d3a15b46884157802a2f32076cd191a26179c68740eb802a012c075806f23a603b40ab827b1b3a217c8aa832d1c8e10740b580e1018e23942f588de865b455400a804b07060cc41c288710f1909ee0ab83b30832107c0b58be70f9e43ea0b5ce6504f6396a0abc413082e10446a190f90a321c4c0d28e4e81db03ac025887702d603ac8e9806f002a02140cf804b00c61a440ab80ed06da0dc41b982d905e2217c0008365053a02ec36b87a10dce0cb40708be7018e022c46f81d30b6a203c6f881c11b150d960258e2d1bd236e4070816f01d2031c89d808b03823602196c0630be637ca076c15702d603ac8e9806f002a0214025806310be365c05d86d70f421b9c19685f507ba03b2196ce3f1c8e03845f383cc81db38dc7128e2d0d3a038407641c386621a745f9415782d603ac8e98015010a012c1d98157069e0dc416c82f106ca000419680e903860f6c28e8d7d08fe0a748c243658bf61f3c30982651ccd070e1d986310c76140425781c2865b055c075804b06e20bc40b591d3002a02140318dc11b722f9c14e8dbf01761a5c8ce86d483870214074848b19ce)) (q (ReplayFast.packedGroup 6 0x27bc4fd820713f9055e0408017076600e406080c303ee055c89181a3003e0134141817a83470304062807a82f705ec19881a30706070c50183dd1bf9068e27485b71bf2363c2da81c1141105ee71b8d811bd206c47194157802a1a446b8919f1ada355c0e18d5f23b6074c0d88d4e8103005c042803903b21f3c8ec85ff0bf6158c30080811c323984033829f02f636fc07482e502ae0cc410882450e0e1c0c3b787a11be21bac37b8727028606b40fe86d082af095c0ab417b9cb60ecc0ec81f71be209b472f8d430959020601c85fb23b21f3c06186910c7a18c434781a3060605ec8e791db04fe102c15381d301020d5c1728dc704ae36d2040c23d0102069c139417b8c7a18c40d1830300721f3c04280c1018a0054025817b04d20cc4138911d1ab909c616d821100ce17fc2b187cf03b21a44347808116ce2d8c122840507a61c1c02c876f0db602ec84880ea84d303040628015223a357a0bdc6910d1e102c0e982690662020413882e51c36379c0bd8d7e84e336cc6e0817b1ae909a67168de91c2236046dc83ef03820b944fa41a3807207dc4ad82690346387a134c4e906f208f20d1c1f723b20b820bdc1c107de280204ac6910a6e00548cf8d6d1ad2355c2928bea81032d9c5b183d116bd005e042803903b245642d790fb06ea025471e8e131c8e38ec72583810ada05ec6dd80e9034616d47128081239e380c02280170d561ecc36a87370176455c06691a6834705ec6dd863d0c620c0c70985af1c8e38ec2b686390b2a45fa0bdce130b5e391c71d856d0c6218e42ca8691027e38846f584e907da16d4712808123b607040e98a48812b18c401c85af0c721654061863d012a3864731917b02f616bc731917b0c6218e42ca869103ee397c34e91131a220cc40d38e2b14b2476c0e94095807216bc31886390b2a456404280c1018a030c348863d03460c0c138832d04d2473c8ed827f0506074c142820d065e0d4c70b8db71bce395c6ff838101d2070402280cd002e025404c4353802a0b948738d52865f005419790e71ab90cbe87380151aca353c6ab856d038227e2196d0e700f109c600a90e71ae1068e01c85af018203140fb90e704e105ee1818dbf05ca2d945d68bb306620d542ef8e2b16ee05ec5d74079802a357c198832e8073005401c808f0506007c0138079211e355203cc039011e0a0c013801f002a01e48478d6080f302140d18039011e0a0c013827f050a476c8e781e5229a01e413ac0dd034101e600a8d67002a35c420e8d5d00ce01e2139c9fd13de0d544f842718c6218e42ca80151aba35c46b2919f065a35b20d1c1a3007106a62458ca88347023c1418027229617ea0d0c027013b007c03d40958b661b3a03cc0151aba35a46ac8d4f053e01141f780cf00eb45a404e40398c7218c401c807507b607940f185ad1c7a384c7128e471b76453c2da85951c760fb42b681a917f901d603c8dd303d2068403a8db080f307940f185ad1b7601d68a785ae8073447c00a863d0c6201d4181827307b6068c03c80391ac238f47098e471b7603742da82df012905ae00a8d61076601c4128807b009e01348b291971495025600a8d6100e22d9c5cf81a713f6459403d40398c7a18c4181804b066200e470c8dbf1cc6019c10880e905ca2db45b3869d0bce397c122851d0e0e11fc3b786eb029500e631e86310606012c198832f01ba00e416d835680730cc4426884f16c62d9c1e984e902d616d41ea80e91c4639cc108851d08fe0d4c0a586e90dce1e2c3d086b30e221bcc00b8275035a00e404a8285037a029c6ca4079834609cc31e863100ea0c0c31c859500f238f47098e3b1c8e36ec2b685b522fd01e631882730c7216540d183db0c7a01d4181833100f238646df8e6322f60b945b24079834609cc1ed83310c7a18c403a830304e20cbc06e806b0c6218ec28c851d0956133c03c804f009a45941bc9197141e27bc1ac89fe86af0b746db432f802a35746a98ded1ae109c68768384834709cc1ed863d0c6201d4181804b002a357c7128e2b1c2236e471b806b01ba0b9420e82710766068c28e847f06a60cae6f480cd223a36020d1ce3303461a745d242719c6e351431c86310d0238a42ca827116ca2e745d98bad040f0cbc19584eb0d32081a139c63d0c6201d418180150d221a3c3e783570906374c6ec8d551b9e36c46ed806b01ba0b94063808b04e616c21abc7cf00ea1a441ab85af00e20ecc1ef851906c214721efc7cf0c7a18c418186910d1e0e1406e80c70116102c1ef8e3d04a238fc36e8d8487bf0cc4427887110fe21ac38783d105ca38621c2c63d0c620c0c00a8d5d1aa635848cf838486af1f3c31e863106060054348868f1abe38947158e111b7201ac06e82e5018e022c430885904e7102c1e8885480eb01d4139835707b50f760e08d9486af0d5c03690e887b747dc2414357802a18e43188d5d1ac2359c6b883310b6a2fbc8cf914f0b2a139c6b242738f9e01b400a86910d1e09cc2418dd91aaa376c6e580dd0b5e031c8a7808b0b6214dc6ef840b07a21494459427380ea16bc2ff914f0aee09cc70f82e184b639c2139c7cf0d22453c29b83b300da0054139919f04a213a406e83311cb637c46c380c684e71f3c348914f0a6e01b400a82730662358471f8deb01ba149446b80c684e71f3c036801510e2) (q (ReplayFast.packedGroup 6 0x1e8439c91eb0bfd02760a68100812b104420e8e688103005c03780150c7218c404a8081013a35840b5809d1c7a005c8e98e250102391c2da80151ac203746f5806f223a08f204ec081012a005c03780150c7218c404e8d67016a05ae13981b30c3a162c125801f20f102d604a809d02f600546b380dd002e020473191d31c560794171911f1cb609b420b80bb016a05aa0bdc06500d236fc0bd8e4e82d7037436a86d90f661e2c3868729238205ac1f040b5a3a638ac00a8d6700de083c89e8e06813b020404a801723a6447c03786390c6206c406e81c304e2027413981b30c3a09a204ec331016a03748e982e300de06cc300827f0b6a2fbc10987b30f1217c42b1809c84ff44246fe427181ba474c037832a8387005c8e9911f012a02040d8806f038609cc06e827104f318740d9427381ba1a44347807b0036008402680530f1a0f042068513087909c603786390c6209a62c5809d813a092a0e1c01723a6447c04a8081036203740f282e300de1a3c0e183310366187c134827100f615f401083c284e343ec05d806910f616d472c42698662037403786d50db21ecc3c5870d0e5205ac156828504f24704107807b00a216d4707416b81ba0794037837302d5070e8e982e300de1a3c71b8e2d083a070c71481b30c3e09d42be824a838701a41c080bb0da61b5c3d887a10e921ce40d986010e8506ce06e8379056506c60f291d305c601bc00a86390d1e35c46af8d57083a16d4198887f17de21ec10987b30daa1cdc3c480bb019203ac066914d1a9e07dc6a981b11aca06cc300861d0be2158c83e8558836700548e98d5f066216d460183fb0afa18e434782b10522156a0d8c41d002a0e040d886010c3a17c42b28d6e836321ec60280151806178c1de8485210614c46b54081802e01bc00a87cf0e2617ec2ff86010ac606c46b08e3d06ca38fc0dd8e3b01ba01a41c083b90e6a1ec43a4842d07d602020d8c017012a17fc2b185fb0c021c4c3e791d3223e07940d88e2b1cb609b4727829b00d2104c05d86d30dae1ec43d087490e7210c46cc83ba8363079400b80950bfe158c2fd86010e261f3c8e9911f02ae03740d88379055a0a14134829b066209c40d981c31be637bc06783811af20ee44db87371bca1ecc107870d2381070e3e780dd00de44740e141b386620a6c14281b103ca180405d86d30daa1ec43d987490de21c3413c91c10022001c10781b307a201d42168e0905223632138c71300ca01a43e88dbd03ee21f2134c1b123a601bc6f48e2d1c520354034838107721cd43d88749085a0fac8728e26840f070c6f980cf1af1070e06a80cd1b1906c620c84111ca105ae36882d9013a09220abc0151abe03ac6b48d6505361044034838122b9025600b91d3223e01bc00a85ad012a358471e8e251bd6390c06e841b09d2055c72382e30b6a23740b58e3b0d2e1d043d986d50176033488e8d8482af390c20d80151ac203746f591d300de1f3c3898e3f037638ec1ae852500d20e0405d86d50db21ecc3c587410eda0f5c28583eb0916120471c8dbb1c82014c0c78076812b005c8e980951be2397c715833102ae398c34e837906ee2f1a0abc0151ace037472f8df100de1a44318863b0f9e1c4c29b8e5b21fe14945f5850917ca1294257818f00ee013c0269165232e281204ac01723a602541bc81b11bf238cc198837702ad06c627481b10662070c0ab83771bf906c671b8de90d3a0ddc61b40958b5a005c8e9911f0c621f3c04a80dd0e2606c4103826906f20ab415982850c02184c33c827304e203546f48df9066213a45f88321177d09ce6f98e651c5a13a41988377177d09c605d86d70f421ce436a87b30e1a1bc436987b10e9218c433c82711bf238cc7388e5506620ba41bb8bc50b3a0ee2138c4e904e247b46f442718662470400881b284d30a6c2b58e331c5a13a41ae4207883236920d8c6910a6e01a47148e551ca237bc198852510e5025600a8d5f066202520bdc1f7229d055e5df8bc309d201e62da8e7280731b6405d40178072030c0ec80171ba637646e7808900ce0a7c03c83db1bc6473c8ed827f050610746e68d77050a007c022815700ea03346e54157802a35541f790791bb501e670a825b1b9d005e01c80c3002a01e46b080170362389200bc07902ae391c01c8e131c7a00546b0801707660304062863d0c6216d40bd83031b76081c5d0911d0d2236140e981c104a30b7c4fd423d9c7e38f4348868f1b0a102c0e983ef038228ba103cdbb04a20b7c5cf417b818207dc0b5415780f24764722825b1c2502068728e3880f300e406180150c7a18c4040837500f2359c70c8157060636fc172817b1c5606c613a828282f738640338e63010a076431c8631066208445b68b670bd6177c2f38b6916ca09142c687070c3a1dbc13691be82af020403c8e6300721a440fb895b1be2397c34e8157066238ac8ed8d8b03a607045ad837904e5055e5ad8b6c80f302041ba803901861a4431e863102ae0c0c03c91cf23b60a0c0e98275010a00546ae8d531ae2355c6ac8d4f00ce0b9420e8045038203344fd916b07a227da03cc63d0c62055c181808100f205ec0d1c04d212105ee31e863106061a440e9817b0662068c2da91b306f22f0a0d1ce231bfa36546e482e5038227ba0bdc6811c6e35147088d811b7237a417281c113ee) (ReplayFast.packedGroup 6 0x5220a1c0650285026e041809a859b192c16644638c92118a230c64908c1117e324845e8a171a0c34f43358d120cd2278c68709e113be34384ee86731a2419c43378d120cda22ec64908b913ae34186a089cf1a0c35244ad8f521e72244c7a90ef9121e3d4875e86eb1ee41ba43fb8f721d121f6c7a10e390f9e3d086e087cb1ec435843e38e5e1c621f0c72f0e150f7e39786f887bb1dec3bc43d78ef61daa1eac77b0eb10f4e3cb8786878f1e5c3bf43c58f2e1d1a1e1c7c50f010f06396874e87671e2c3b643878f161c021c2c7c10d190e0e3df868c86eb1edc34643658f7a1a321b0c79f0c5d0d7619881e505360d7a1abc0e900ca1ab21a9c4fb21850cce34391b6865f1a0c35142238cca088a057c08b015d02ae04580aa849301bc124432d81220f92126c06f0499092e037824a849f01bc1274281811e0a02195c07107850576036815c82c701b40b1416580da059203fc06b00fd02a604580a8814f022c05340ad811602b20b0c06d02c1057e036815e836b02340da41b9811a06e2181c071078901d61e480748507023c14142e98826350a171c01523150b861c990a4853f00546b8427f802a35b2139c0151ad509c600a8d6884db00546b34269802a3592128c0151ac508f600a8d5e842700546ac4211802a355a106c0151aa5070e00a8d50837700546a741b7802a35520d9c0151ac106c600a8d6e82d7175434a41578f2e1c52076c0ed038206fc79440ed9e9a07147be40bba202081205ac04d00d6436a03dc071078d01e63b7872a80eb005c31e863107c601d203bc0ed090501d600b807521ea43dc1b880772216030c141801f011207640fa81f9239e476c142807b002a02d46a9407780ea01dc03c80bb002e0dc40fa8b9f02ae00546a982df1ab902ee03b8483002e01d41b881f503f200543488631233e1c3c2748df91c3e05c416f894f16ce069c4fd81d102420644570867b06362ed203cc0770906005c03a837103f207d434886310c76074c03c80bb1a2e292c8cb816b167606442548535070d02ee00b837103f207d438784e91c3e05ac1284079802a467c05d4077802e01d41b880c303b207d403b807902af013487b90f500f501e603c8dcf07b6096c70a407980ea1a4400b81d300f20dc406181d903ea01dc0fc836b21ea06c42da91030f9e17ec29b82a702ae280c13789ca82af18c431d919702d62cec0ab8191095105ae6fc81c11b1d055e199826f158e2b04040c507157901e600b837103f207d4348868f07a21c3c2748df91c3e01e46c782df0f9e070420589f480ef00546a98d5d05be020203ac017069e1a4431e86310d02445c17f81f506da05ac06e8157011e473c8ed910b05060b440e982a7003e06cc03b8075232e063c33d81b7090628bc5048a4b14be279c52d8a5d09d2172c19e9174836f18f416881b707a2276c18d8a32836f278418d8a4c82af05ac00b86310c7a0bfc0dd8157036d03b60768bff034e297c52b8a5a836f1a440e980dd222e06cc0db9197102d03b668b80ed0bc634320dbc0dd036d06ee00b911701ba44720abc0170c6218f417f81f5222e1a4431c868f03a6055c8a785af0b2a00041ed85b51c2237a46c08e29038215b440a8a49229a0f442058a2c82af1a4400b81d302d60374318863d05fe445c34781571b96377c1ed8d770f9e102c6ed85370a4a0fbc0e18a2a82af1a4400b81d302d60374318863d05fe07d41b691170376055c1068df882af1a440e980dd02ae0836274880f038706cc8cb41579c6601e40ab8d8e8377005c0b580dd0c6218f417f81b783ea44aa0d9c04f224106c67088253227e38020b5c0151aba05ac8e782531ab105ae00b86310c7a0bfc0fa836d222e0b640b581b1011623220d8c0151aae3554348868f03a6353c0e08817229a35a420583ef145d05ae00a8d5f1aaa355c0ed8691010216d40458d7103a6353c0abc5fb03820a9c89487fc817700546ab84830d22074c6a781c1149502d600a8d551aae467c6ac8d4f01d201140e080cd013206bc36587b10ddd020600a8d5d1abe0a642da80811ae101d6348868f20f2102a025c0e502d2050a00bc04b00de005c00a80751ac203740d8807a80eb012c8e9806f002e43cc0cf863d0c621a3c1bc82fd036e1c948778249052e01d400f80d900f501d602591d3002a359c6af80750b6a35c203cc0791c6501d600a8d5703be02248e987130f9e1c140ab404b802e01d471e80151ac206c406e806b1bd6384c0cf91bd21e618f43188303011a1a4431d80770096476c141803121ba06e40f981d71c860de40c88e410cf614d425482df16e2148c5d4404b802a35840d8806b01ba01dc0b380891bd6067c8de81dd1c2643cc0b5863d0c620c0c392804b1c4a16d472387cf1c7e06ec20880bb0dae1e84373870305be02d40a14075802e43cc31e8631060601d484881b1809e02343488ba682f70144848416b80ca019c6db40b580ce0044382824480eb067c39290f3011a00546ae8d671aae354c033829f0112077c17280811ae210742da8d5f235e473c8ed8283050a35646a78031019a011403a90dd07a207cc5d2869d1ad902060448067002a1f3c6b480eb082202ec36b87a10e061c14122820d04220a0c6af40178102376400b91d307b61c4c6eb83810832374c6e8829b223e1f3c6ed8dcb00d2077c06a80bb0dae)))) (q (q (ReplayFast.packedGroup 6 0x7c15f81329a7f0ebc02d855e886b10d429b476983a61cac07890dc87a70f4c3b44d3180da01ac0ca4d1380da057c01580c69a1f01bc125802d018d34362268d0b8cda1912682c4f70a6d0f5e2e2850507ae18ac3128cf18a1a441428540018bee00021ebc5050b8a0f5c63c4ced8c9e19d21e2c34d07891e7e2ad855900be1e7a1e2c5cf012e0d941e283f699cf19b42524ca98582047416a4c798a0a13b261bc5dd0a7a143260bc059015d301e045808f0bae08cc14b4c0589ae19ea601c08b011a073a600c64305a12ffe341888497fb1d74247479b8cbe14f43cd4bf38c920aec1ad8b5a97df2fbc79c83eb1e692fbe1f783f11f552fb67d382df203d239647288d70a1223b2472c5030a0e23925f4c02d04911a5e213869692b7256c29548658f1a21925f3c4cd0f152e7627a8b9c97cb1f1446b4be3a0c213aa5e1c4fd081529462e78a50976b176c2754baf8c820b425cec5d317392eb62e3882a974f025c1e88f52974b13cc263875897433ddc0e08f1c973f191c5ad4b9d8122022c219840a973309bc5b4c08f16d22e640e081c51ef52e665b4808b011e3c840df8f4a96e3030c0488371002d29462e488b690cb13043adc44908bd0f8e1f1875a8def022c015801b011a1bdc0e7485195c2214401580c302ba0594528886496db169c33e4a51a1922942432c02b018605740b290c910c91e563ca836496d3022c047808d1e823efc0e38f6e96cb02f41594b63878614425afd17309d52d6e344833f066921465708850969717142e588b69677207c2e4884290a30c3c190885095c3030c563c37106f12b060bd82d6957b110c2054a898a0a13ba2dcc03b0482471c2dc4a5f8d26074a52cc08b011a13dc0e94a5790ca2234182884894a30c2c44646bd8d7a117a527c0bd08851cde39b87ba949b1e3422e4a4b838a3d3a524c21f049528b602c80aa94570554226847520fa12aa501c6830b92179c1ba87c713f10cd62e4826f0669089611282270c89110628d80c1088128061c7844d076127fe2b683ba93fb03a447f49f98cae13aa3e1c7c30f4527de1f783eb1e4927c630389db8d761eaa1e6c3cd076d05de79681771e2d1b9e3738f63083a3d7a373c4110dcd26de02d813892b70f741c1494181ca03a478c48ff80ca38d20d6c1e3035a478c0a248f780be00da47ac54511c719ac32248dd8abe17542eb80ae8343068412548d9892a0c0a311c1dd226e05221ebc3d70f9a1da41e985df0a1a188c2854295852a232606c80aa8f0313f43c0486190c20de243dd1ad03a121de5798349151121ce26c867e8f6313cc3d848618da614ea42fc4f70f65216644587f090ab111c259845e8fe3111c3f8484f888e12cc28390c508bd2136295881587ba1f323f8c4b3065e117c3aa87c88fa313dc29a47c589e61a52399c4f308e904f63338732826f04f400e81368f83177c27547bf81e206d23dec63f0ab11ee6445832e8f6f0e4c19547b38bae1a523d8c53b0a6a1b4c1bc47a986ca1aec30640db81b602aa3d0c05907fa1e7e1c683b08f3b169c33f47978c82157a3c6c3d507051e2e332867a8f13111c3a9845c8f0f08cc16a4781814a075a3bfc3a908f51df60aa877b8cda12ba3bcc2bd0e8d1dbe33682fc8edb113423c476b8ab618e434a456b86ca0f4c2b5475f8c7e156c2ac805f071e0ec23acc44d08ed1d3e15e82d48e930ea42af47478cda055417e47458a8215623a1c66d02aa132c25447418a8600da39fc4490e731d9c39bc75508bd1c462a1871087870f0c3da47358ba21a52399c5a70cf11cc66e186748d5b007411c436189fa027c063808b03a508162b883c706c1026610286ad01311cbe02c80a88e5b459c851838d21291796032848b0bca42ac0a5472b89ee075a394c04107720f361e682408e4b07bc07b81b48e3f1764206471d85ba050a38cc0fd03691c5606e871380a64232388c541006d1c3e06e807e8e1b059c03f470b8e16105420f903e8e17412c20990408e0f172c303470589f61a52381c4fd01550e5e1cb83950c891c0627a84048df30e441d846f782721bc627d81d28ddf113423a46e9857a0b422f4c0e10bd11b9e20b8f608dc707d41b846e183ee057236ec01b21191b6e30982b08db3186c34a46d78c3a110a36ac4f90d291b4e0fc914c8da307e406346cf826a04f407982d08d9b0df41db46cb8ba61a52362c0ef02c91b0e02f83b08d6b07d403680c68d5b45e437e43358d5a0cd2359c38b21491ac617a82ed0c891abe16f835681370fcc04d46178c2e1a52356c71f0f691aae1c5849521491a96245814a8d470f9488d46a186fa0ee234fc1f501de057234dc0db080202aa1c8c391071e191234cd1730a151a5e1c1868d87ba14a2340c0510d510c060af866d05f50be617c8637060118be38891f906bd0b9e03782e68beb1a0c8bb45f3819a45aa2f8c05d213117be038878c8bcb106c8ab45e18d0645d2025c1dd00951706038914c8b7f07748c145bb882639222dcc083225916de00a919e8b671a0c83145b18d06431a2d6c01520fd16ae34285c08ad71a142df45118d0a16ea286c6850b7113b634384ec835b02140d64277810e09da0d7c085035d0ee603483b88133020c04c43d981120f621dbc069076d0ef603483bc877701a41dd424580ce09120a5c065029505160328144828f01940a3414980ca) (ReplayFast.packedGroup 6 0x377e2248c789bbb112463c84bf216e33b26edc4550c892b7e1878ade9baf14246774dd581de0bfa6e9c45502b21dea362c6c5033516ae192893c895b12b42d54dcf8bba335a2d5c53d0bce16aa6e6c3d50f5a33b2645cc8b1925372e2ef85b29b930eb46e3c2350abd12b625687849b8b191c3248b349b87178c4fc4a05867a0d2c502462380ca188a2b5c6850ad5370619e834b141136fe34183750f4a33b26dec9e906822bba6ddc4bf192936e625f84b318e1353e259897897f72fd42f38bfa86770d1c19d89d495db12fc58c49e795da0d044f3476989ee1da2515c0d31a9d17962658a2a81cf07ac2f2404381ce010a1ebc5df07ad27fe21089fe8137033c04d41ad81d206b26dbc0e123e536d60f985188ee32e943b8480389fa200a6d9c1f51c1930de2e28c36809701940254daf810a02246ec80871b5e37426d8c1b90066446485181f1002d1c760f9871c9b2f15d46cb4bad8b9e2eb25ffc68917fd36ae21385289b531e4430348839106000c00783cc9b4f085c1264da58c860bfa362c1630d8a06726d1c1f90a3135d602d813a949735d45258fc882db1fd4752816d1d25368627984768cbb197432986591a6d05e63fa817903023a326cfc0e10a711a9e64586a71921322e2f185df19153676335853f0b15366e2cf859b191d16664c1859912f91afe35f8af5063a257a35fc317064624ca143c10b0fe102ee0b880e90382033405d418b809e03bc0c58134816f19141c880b38a8e00da04cc64f0d7e142a022c0b7016607041438045013136662bb832a8e3b03fc86e40bb83ba0ddc05d871c9b2f18cc31c863f1b2b08841254d8f80b2029a6c6c4b7097612f46674703817e006438180a69b1313e423d4d87889211726c2c5310a2d14ce29986949aff42ac1de4d7788ae19126bac1c7037e3d123b8c06d00e21dc425346f389c613ec6bb410f89f61d62021c043038a043a1f3c3e70de500a6014801909e635d26bec5591af318fc23d4d77889a11ea35cc025003204ec26a8132885f1ae42174a2b8cda28aa6bac4f5076135c6037806b005235be8518d6d80ea09b26b3cf0107e23a1a6b1c73b22b642a48af800b0289357629f855a914718fc31984aa8be716a429f855e8b2702142f9458f8b2618cc2c7489f83ba3ef23bfc44d09f21dfa443c64f0a15200e2ec80a5081d1fbe0f189fc8daf1b5c7488e7703823a3a36bc6d71cfa071475546d7838e06fc73d45b190a60c2c443442990061b5c21484d70fc510a62148d610cf2198c6b388531ac616c4037825904ca40d23aec5d10ab116c6037806b0fde3b6a214c8030dae12c42d880c500de01ac6b881030b46169c3f1889b1122228c44f84d10852109c44a8855088e19743a8875d091a0ed46bb8d5d1ada35bc1e5c041079609026b6cd7102061b5c401889b11221f8c26888951aee35d46b64d7780de01b417c88ab069e1fc26bac5a70dae200c3f184d11aba214c06280bf00de097c18388370562145c11990009adb1b5c40187e309a235b26b8c06d00d6064c40187e29adf145c76d4d6d818a01bc035851b1db63bd42aa82531d95200e36b80c500e201bc0368d6d0cee35bc17f86431006219e28c84ae9007059c40184dd0dad200e03686d700de35bc17c9117069e359425884c91136225441b88671156192c19e8659065e1f341ee90d7100613ec34a85c30be935be18688529adb35846b647ef80da01ac7538f1105be1fba6b6c07100de01b44298d6d0cf2198c6b3889f1f463eb42b48fb89adb050444a878b8cca19e236bc6d700de01b43c58fb5205e0b7c86588529ad7111c22e4d658cce355a36bc07100de01b43c584a70dae408c6b28fa28daf01b403884a704b21b5c44a472986fa1ca26aec5a31ab935a6038806d089a12aa6b3c0c50cca146a36bc07100da01ac7858ea7090a3bea2d8c5b100e201bc036806b0f16129c36b8f0b1d4e3b6c77d82df090a432c42b4d65890a225236bc5b10f1619fc05f806f04b21b5c815478b818a1e2c28d4d5582f23a622d8c7710b61216e0b88e8c8ff73a640b68e908feb060c0bf81751ed11f7e122910f02951dc606285188b631f7c035827f0b6202fc3b8843d0daa02fc22185d308791dc6036806b0ee11f7e2d8816709ba199433c80bf0fbe35523f7c56910b51fb63f690470ace41223f6c5690ada41723b8cfb302ea3c222d8c7ef0b6212c46b284d10fda1fec32b85290ee2418428585e30b4e1fd26b2c5b10fde031428d85a70ac602fc038806f088617f481590450ada415a3f7c5b11aca168c3f74d658b62031405f806f00d6134428d85a708863c2412c902a8fbf169c22145b18b6235844298d61018a134428d806f00da1f7c1b78bed11560d6444347df896219e41bc834f11561f7c44d4d6380e201bc0368fad05be408a3efc64d0d1b1a3485e45b189621fb43fd8d610fb61f7c1bc834f0b611f7e3ed87ed0ff612c43ef83590b6316c4346c68d0f9935863338678851b0a341564d5f854e08e26aec8530486227a6acc5d704661e5e3cb82d09aaf01bc03682bd05fd3556036806b1aaa3a8c0b88eb69aab060c0ba8f989aa7175c2b04d518a7e16426a7c6c70e760edc00482409a9b014c03e4d4b804200a4017803520be11e26a3c57d20f535160ef8377224d06be07381c5035d350e110824887370e6c3224d4181e6)) (q (ReplayFast.packedGroup 6 0x199c86340f381e603d432250c7858a0bea862c31b1835430e189831912e542de86e81cea157366c646859d1931377618d831318352f062828c7c977f0c4c6094bbd97822efc5de8ddd178d426e03680c506da0be2733c51302b612ba571c65119f12b6656c8ae29bc3399c6264ae39bc22b8a56cc31b15b11e9e3d38c60896f31944c184b718e14266396909ca11f2a5c2618922a1173184261897e95332a6425e89229c13382463047a78f4e25fa2c6c6690b191e9e25b8c6c8ecf31c45c7898318ae198422583d10a121e9c3b384ec8dc312ac37084a4a113193c3298cfea0e31424838504f87a2413a700c4f70d290ffe1ff853a96a338045a850178c6e19ea806d007201a16d480b47a78a121e9a5dac64f0f4a1f1c5da8674a10719ac2c6507f8d061a1466e50798892111c61649f18bbe27c467647a788961e9a7b7cf6f0f69142e32c848f0a1541be2808d04a0db136433d50638892112c662504989f611da823c3111265411633486450167151405947619c9a00da316c3a308f5123e3b0848e89df18b42775041827e0be25fecbfd0f4540fe18d8a74a05719b486a50238fe231c280fc45311e92f8e5f1878e909b213485e4ce98a0a141c67440818a0a02027dcc5050a0e265a72dc5051cb5252618989489f6b14f432f85dd1f67090c2b8450d861a24c21cdc39b21450f4e1e9850c9f5b00d422b4fab820612c422f4fa78a3212a27ccc1d103a6015409c4b21964215627becc5b097625da7bdcc6b096e25ea7b1c45320e9258619289608f331e642944e218ee61f1c71049db93b633b266fc4530c892cc61878b8096571d545954b2d99aa168466f4b2b9ec6117a58ecb1d16562cc41e88b2c9eeb040c8674f6f8ec613ba7b4c12b046e0b527b1c10305a53d8633c867f0cca1372710c6590a0e38827afc5071bd11e661ee87989ea7109c6314f4f86920d0c5454f458bc6181a79cc501110d3cd629f855c9e0317447054e198ba2158256ec30f15b92c8602f823895532aa42e785c7156d2aa665085c9155129be70c8b2114dd397600f80350761238e29f88e299731a1465c4cb39cba171c2e48aaa951311245444aad9966171c2e48aac996732cc2e78ac89c9f0e942af4b059c9e2c141a28a72898313044c14efb897e130c4bd4ad9861e0c8456c44c18982321a77acd090892333a576cb1115da2c2a737c6bf062b2c644c18315183537861838e6e82f305e40b64abd8116024405e8abc9b73378477a4d8d9dea36e473a89931b1a331277acc5d190e12d46354bb3a14a163a32ac64f0caa19445d94e9382be0be25a9c42716112d0e5a9850516853a4625c8b0c968f29941a28af496732ce45a38503167d2ce6283850516712b8e5718b049d1f03641584e8d8b3e2c5a590c5cf164139d626284b912f139ce4bd84bd18d50756046808b03a9252618c8307129139c634386851a2939be1898b7a997b428c20648878bbe221a1ebc3d107ad2b4626b867e956b2b442e385c915692b4656885cf19792ac62cb90b8955f2abc2e385c90b8a2ac2734c0652289399e2138c7a9ccb0f4454a4ad3884e324a566cacd0b9217145694ab39cca171c2e48ab29ccb2b3c2e78cba9cc7168c84d4e618b4619f272fc12303ad397656285cf1959396e2838c2c9cb314fc1954e57848e345e852859099731a0c3438d16959b34e42e68ace955f2abc65c85cf159939561c6832c955f172c2e68aae8ecf121c3b34bb78c9e19545db4e53869236fa728c6510e612eae02a80a697372eac2818b9a9c9f0d0c1a48a909c9b19ac2a386449c970154724c0d9014d33d6284850519e9391631f8635048e1652398c6470e611ec626a87b09c87174429f85a10ab132de3278651196d390633486448f0b1e14244857093f3179c70d910513f138762e88e1c9c7f172471f47758eea33b271fce1b220a38fa70bc44719d5275e70b89bf068a275a4e1c34306960d244e14e218a1638842944e3f8bce195c2854df3963637cc64e4e3d862630d271dc43322cd38e608389469c6f007c1244e358a0e142a719c66705f538c670e90b90bfd1d062b0855b075a1d02716c66b05fd38a626886650cf91e2e2d3878a96db19945b64a4d8c922932713c109121d38961a785f492430c644904e238866187a709ce13160d388621285db0c3d387e02b80ae87370e641cd4e1d8b4e187a70dc53d0bce143270cc5c90b8e299a5dac597176a187a70bc34d068e298a70ac3b10abd384e2f38afe9c231dec673815509c9383e31985589c1b3dd47c081c11e65382e29f85a10ab5382625a8c6c8f1b1e34231495b8a0e256a703c39306592b8e1858ae2817706dc0d98211037602ec1064e058cd2165267ec65319f91c8e32c85090be90ce639183389c0743740e94e0186263102622c313188937fe19289469bfb10cc29b4dfb88a600da6e0c65b06b213aa4f3cdc113cd37e633484a4895b1a1429e86570959089e318869484330a0c11382190ab52cb65958b2d166137ce18b8c1c9be312fc6444def897e320a6f6c4bf1909377e6ef8449097e1ce2596cb2d166d379e2d1853f1bcd37ae2d190b89bd3195c2f1850a965b2ccc1eb8b2c99a3334466c4de78cc6162a668c5e319a137962ef85e71919334e2ef85e719a532fe2828507197d378e08581091235353e2608d4e9bc336e463284b918b5) (q (ReplayFast.packedGroup 6 0x73427b8e010f4218f46b88057046646ec5ba8d05210e138428990b48e07174427d812f0d2a18ec31e847b1ed20b541d48233119107360a9810d03460734118823300ae174438186950c7a084414091bb047a139413984c1211e422c137818712b212fc4ab4703811613f438180ab018242d20e6c153039a1e862e886950c7a0b420e6c1cd05ad12b620d870a88b70f44256415382a62f1c08685d109f61a5431c855f00b21d246044153821a068c2e88bc71c161e8427b84fd039a0a9c1bc834f01b228b4055855f0ac2007c01086411b2e165c3098281065a054c88f845b15da0c6c260445b99722ddc4fe88d918fa0cd45b5845b200d0cd65598aa50a0a2f5419f85f50c4e195c19a8d2e91b3349446c900c93fb27f461cc31b163527f62d98ced0f464184869831b168216aa3d0c5d1178e382c08681a30c021a5431c855f0ab601643d0801704da036404489fd0a3e0a9c5ba80ab2216184c6b6827101d60fa411e829f012a092c6d9829d062a08348be8065085d27f63d080170c6218ec0d189fd04e636e46b6824f1b660d9c7d349fd8f4209b404480170c7a18ec26d84e521fe11fc0b3911104220a9c0db81d10d36442c30981db031a03ac11e829f012a083414e89fc978f043402b8bc709fa302615388c8978f015c08681a30ba21a541538239006a085c6b7415389b61394815819302a60dc25bdc33f14d52366565822d1699116e7728255203510c632a873084ef16d413b4315806a00c488881b3a146005a086cc39021a13ec0d9812f04d711ec0e5c64305a506ce08684fb1872022c2e881b315b2426c0e5847b0c7e157c02b847b174a11f431a864308a2417c26a821703df0bfc17d81f502bd072e0918e6e836704347378123021a13ec61c847b08a2074427d81a30396437423d847d03de11340c984e2835b0ae419a41698662441c7b1410d9872390c0d185d10c0206f483181b309ee0c541638e010c7218f42af8f6904622dd41408271047a021c0868119039604840db853b1a0a084407584e111b2477423f8269041a104c0b8911d035a09ac3f7410d84a2070c086827308b62f2c630826f152d043612881c3009209c427b851f037a341410880eb03a223648798269041a104c07281690862043436f874a862b06cc83181a3062a12c473784f70a76067408f8b74862b06cc61c85d1062a157c31c8e00862b174461c8e43036637cc27b906300ae08e45ba80350a8615642cb85370a7614045bd8315099e2ef405590a308092ef6060851c96f70c847094ac3958a179c5614b778c9637125bac43301b506ce0d990631872022c2e88b430f2e015c8848d710e061a525b9c24b20552dae6048ad49527122c3f746178962129c6dc436b861e2dba180d0d1057a0c02198c2bd1a1506ce01a90630042174461c85410abe08e42ac8e430366232466383310642185c8744331a1a20c8426041b3806a008411c81a311922a4c0d98c3f06d506ce01a80210b2e232411c81b306622dac5bd8a9096d72dcc5bb4617a37618f48394331806a165c27e8bc70502068c86890cf09ca072c1398617080a0f243db839916ea339c5de8b6b207a40e41988fd896d70c944cc41b38346310c1908b6b036641ca621c1a3187f4344272827320e52f1e28c850103ee07cc12581d105f20484874832116ef02641878b76952732e42cb8e3f18862a4c6238bc7187e172419f8e509c7f0c8464e4b73861e2dca180c30105f12dd654890d7188238fc61e4b7396e614145ba5063987235645a14e17a0c6385c6644e1381320c6c7094b43a18a0c841898b1896832d0c28285e71681447e0e6819c987330e414291d0987330e488e5109a0ea4404884511d95160c845524c39987217441488e0a96bb19ac866864486ab0d545ae4b7b96f630a287fc4db09ca053c08990ff0201446e2ce8c909ceb0e2c8804b7b96f62f145f98c409ce739d47394dbb9b76280c647511798520d545ef511385fe443e07d8644a21b03041b64c099a7609bc604510982320b4a61ccc3923a1441e3368dda975f2ebc2ad5105871a428a880c2bf058200da866c2c32201426e037909a9ba7374c8668d0c8d37016434d508fa11e130261cc2911871440616280369dfb3aa42458efc99533bec4bb84c518b930e60528e55220232a461c812f1cdd440e1398694987313ec2e88c38a20332a402c80a5034617441d880352202092c6b6869499d7141c67549a3997e268a880c1cd05ae39ba86ac31b06422bd2260c4c118c932a62e88ca909f6048c61cc695002e30e40e84ca98ba2016405281a3076200d41258d6d1c021a5402c80a507620e3c1c581a3039a43540ce819309b6125c6a74b7999520b5415f803696ef2de42f38b769c27384c5804bfb97f62fda87fc0f7032543e63368455058a191287bc4fb20be00dc08d84769be332746f88c66a1df05440ca50e5a1ca30a25e1c0a517853ee60aa82f89efb048416b4d4f89ca1df426d4cc79836303425f8c1299832bd418c895e934733042848cc693333ee44d185091331269e6a78f7c9343269c28189a096732ce4588488380d2220a337c66f0c8943b602e83b102720af41c850e9a1d20c2c18f8950a1d32dec1868970a1cf311c1858bb8a1cb0c4c59a4b6b86b20d545b550c5a18a2bd286dc15b0ef5435e61a85051875435616b8ad8a18f) (ReplayFast.packedGroup 6 0x8e2393d101006e0454169462f8a8a0efc2c84571888e12d46e6845e8adf0af45e58b728a2304bc86743c78c8618dc25443818c6e0b421afc4f9081d0ca682f8474847f0f1c3e541ed8a7a177c32786850c8e0c3c19090bf13e21f0444381ed0c0e1e443c98783091230dc288856f0ae20a6c240823f065209bc1af872722b60e02194c29b03da0dd4194862f235523562ef864f06f20d3c85f87c0918b017c56146df88361054211904c8d9b107c36641118dca1b7c08843b781be01ac368438188320e041db46a583d61a92214c429063620da455c259205d226e036806b0335211e33688d48667069c1994831906e0c6c4188429914e0b7644d84291156141c28288c485b70b7416d8fa2906319b43328831108e0c1c4314efb8216118a418c66d06360c3c4184e6b80de01b4729c6410c660bfa35ec6bd0ce939463358d569c7f175c6bc855e9c77459c2e98e3b0e5938f6112828293af161c12544ad8a0212b24e1c9c313ad37262ec8dc88e9317543a44c438bae310a6b1c66720d91e6e342879a94570194898440980ca358a203c4090d26101a2dfc04104810f360b78a2b215216fc009800507991fbe04287ee9c5f01448534e15854a031a709c05d215e04d2705c05d0761380e16082d29b4313546d04dff86820dd26f9c4d50a6937be6f78c608f871f0c6764ddb864a0c6c49b440d811602442064dc582b20cac2554dbb82b20bfa68ad0cd220d342e0a682fe81af035c0554cf58a820e9c2ac4cf187161562675c5610ab615041d844c5913a13143f24cdf8a7a33c2664c6410c660bf22c2c5850c89086e0fc836c835b19ac2c8410d821a17440d6821b04660b4415f8bdc998f114486e4cb384960be2621c543045e156a61fc05d027130b616290dc981333d46758d088e07150c3814bfb88a60e725fbc66d19bd2fc6089809c95c719745714beba02a3c3412a903097bb0a0c14b4b4182b60db2180c237221106b608681ad0602086c0eb811916812f6621290ea968b38f45a24bcd84722f2e10b902a978f0c846164b7583ae074c08c8b7497830af447a428984de0a225d9c59d18292ea660684b5181d2e8e1d3844f08f52dee3348dda96eb023401b4b41a392380a381c5d10e052b0e0488ac2855b02f41564b21865a15043cf458d8b1e16341704aad8b1a2eca53fd1a503a52566060843c8dc7017c2ac430189fa13ec34881ad021a0c4410d86e3239225641b590cf02320c0483d8e430cd643b24acd1bb02420b0485b46e3835a086c7be86e906d743a419ac32106d50c4688682ac84372d0c0d6c10d035a13dc10d41ad821a06b427d821a8137011c04d41ad821a06b410dc1d303ae46641bc41cd8c82086c59041ad854e13f40e681ad1be21a0c18884c1211e3bec19a833f0c8e08ac8458aa9086309bc835433594fe2f72188c1ad1b7212c40e6837902f6066c0aa86e2835b13f434881cd021a17440d6823116ea13941bc834f05020aac65c8b7b02060b3c08c831106ce10c464e83350ebe238c1258b410ba21d7c64e8379069e15441988c872046319219ac4e50b42321c5528c7d12b20cd2218c34f08622ab25a0c5590c66150472c82ff02be14646734aad864a2612218c5d108621d7c471843d13f92a6e7868a7584b240c24fec5d10ecf17fc30f44318b2e168467685b30f4641848698431155a29d45fd44318c8e14146598bcd15360cfc6df4311821a06b40e6823716ea0de45bd810309fa32e4155834f09ca2b841b880c503f207d4884843d22ce0c4464e8431168232543b38c7c886313942d0898308620c345d4443198fa2f047358334862310c45c88311130910c63238541197217443278bb50ea610c430f85590bb60e7c275846320c22aa454b8bcb067e1ed2218ccb90b2e16843098ced0f46418486989fd0a0a32cc5e68a9b067e10c25bdc1cf219e46b25bad1bb02420b045ba41ad89fa07342e886ad16f626dc08f8239006a150c1d88e430ab2165c1bc834f03592dee0e686ad021a2dd60e790dd16d707c41bc4b418ba21d7c30f85ff1c8619a402f83b1071612ba356c0310d59073608685d1039a1a5431c855f062b35c40e981d7011a0c54078919900ba005c561c38d006d27f65568a7513f91e8618d8dfe839b13f42e882a71c16073465c845b0f2e0b4437482d706f23df45d7839f0a96190c31b810302560d3c30e84e50b2e184c70a8371071607e40fa84af0c2e1e8455a8c9d154e1954398833f17ad1e863d08aad13fa29d464347a199722b0c5528c650f42192419a4ac399da2ed43d1875320c2118c4d190d294ff12fc5e54a758c8e36fc19f8a9c93fb2f645f58bfb209e2fda4acc6491c5e2f541378cda8f432fc468a8cc917e62e8a22dc32d0a820e342af41cd89fa17441538e0b06f20d3c22d85970f42073222dccb916ee06b46f88aed08b60c6c4ac445b86362a9419a83491b7633220d6c1ad187232720d6cb77035a2ab44fe8d2517f22b2c22d8b4c93fb16cc6df8bfb12ae2dea0d6ccb916ee27f45528335035a2c624fecced0b661e8c83090d30a0a2d046598e53158525665528d2517f2116e77a8cb51a3e342413782b908b5255e1a4833d14fd236619f833d14e91e862e88e0b0bfd1c0e00f80351c29073627e85d10c3e038421e41ad97e2345419e81ac82a703940a2410d8ba2022c08681530e06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292483d82968fc31f8480182651d811f8612f82611db90b6e16d8bec8e73244c51d810913c913b66f18e3913d90d66224873909d90d561ac83548d0f0d141a389c488631fd442d87fa86d31364268851480470da401183211111008e3f282a71046228443483690fca0a9c57080230ffe43443f086e90456226434386470b9210c23ffc7e5054e1ffc1b4801b005a08e4780831b10811ffe2ce83688ffb113472041d5825e07523f9ca5110660cfc40f47eb873e44223f3c5fb1b391f961b4859f1149075627d81d48fc3292c400833f0ff915ae2b5883a8fbb1f7425a84bf11951f7645e84b9117d16f647288c68ad712d441e440d888e12d422f43c382163832011c02311dd03b62ea840c80470f0c46f836901da006c045802d004600bc2b58b7509ee0f0c47484fd17fe02340e7812f0206191c603887f11821fcc478882b067e21921e1c0ed0036022c0168023005e15ac5ba84fd09ee02340e7812f02060da41e1886f10e221d443583d11bbe22121e1c0ed0036022c0168023005e15ac5ba84fd180e13dc04681cf025e040c1b483c3104e2a54414882507a2377c41743c381da006c045802d004600bc2b58b7509fa301c47884f717fe02340e7812f02060da4323833f0b7a0f0c3f388af10ca22ca2dec3250fd50f0e137833f01da006c045802d004600bc2b58b7509fa301c4788bff06d2191c1e1808b01da006c0168023005e15ac5ba84fd09ee023452f80bd0b2e16f42ed843d0c3d15ae37b80ec890709bc41f40ed8fca1f84015801b01da04cc3ff40ed81da17443f283690c8e301c5ff88f11072120c4008809102e1ff413783d1067e1f7440987b50ad61d8c3158c7910391f760478091180e1ff440b880104de38ac3eac5d10f89120e048808d09062a5441587d510420f440d38dd91f8a07fc3e2882889070244045884310ba025c24187dd10fe0f447a68d8b03fe1f1443a4483811602340d3826f09063cec3f981ff0f8a23a242ec86b04de22da421c08f011a20fc43587e7034e37447df81ff0f8a22ca41fc0910116023c04680971eb23d041e881a710fd20e6045808f0fd6203c4588827012e21e47a58d8103fe2f92076c7e50fc200ac00d81350ffe301c076880f104e21e45b440ed8fca006c01581350122023c07687d31002202440b87fd07a209bc7c2817d1fe103b6045808d16d203b45588839118222dc43f882b020e025c0d38f189073217473247ff907e1ffc41c884307a203b2525c34d0682301c41047e591320da45ce889d098a174c338808d0fca201443481ff034e3f2420684e48fef292c7b947e18fee0b1c015801b0fc22e640de813301da295c55885d308192ac63f587e707a21fca076c091011602340768ab11f8a071c7a14b998fc20da4045808d063a1bc43e947e1858e006c01581390fee0da4045808d039e1f8418e82a70fa61fcc3ea8b990fb92ac6048808b011a03b47b8440d89f20ea42064a57863a0da23fbc36914ae0c743fb4a578b3e0da2528c33d069220823f0c317063a1f8247cc2391e0123c65288bad152923be1b4859f064a1fda1e9c3d10b8e0f4c276436991520da40178ab10655239e2ec907291b7171447e48b597423daa0e2cf471f7607147bb436984ca0da2446c5d5157921e6438826f11bd2176137887107a221aa2b3c1c51e910da61b485971ac222a22b2c849062622321b4c59706d22b840618023017a0ab46038be91aa2198c52b436986d21b742ff856510ba379a2b2c5ff005a09342b2856690bb217447785658ad215921b4c0c315c20da21ebc8f111ce23bc47c88db07ae22d236ec0bd0db915962ff802d049a024476a808f1dda3b7c2b288ee90bb2144016824d011e17fc7758ee11dda15a442e88f906b621e2776ced10b6a3b7a770cee10b6a3bb2775c02d049a02447758ea11daa4084172885c9dc7113426384aa8acf3bfc2b38ed29bcf023c77180911dee3bfc2da88fd1bce23ba3a0c5d50e8144262ea8558829f045c0a784cb033135e627c83a91af21d226e3c5d7075e371a883c2970153036405450ff8a8608bc3a44adf86362b7a7d9c4c3126526ae026819c934328fc08489ea933326644d089aa8cbf197c7d950eb8b2a350c1758644a1d30bec17f81f5222634340af4289867e0a2286bc2bf05a143162eb82331ab942f62eb855aa02713e41d484749a2b345401b41e783c6076c0f38f9c9d3f018c03280691d3d402e0f181db1d314026809900b082e4022809c4130842404a85bc5250411423e226908b8cda0554255448f8cb2123c85e506b888e196419785070966123a194c4f70369035e27d8328809b013406b506383660e3400b4743889a1d0a827cba509e6131c826c05d08e9410e0aa8198a07b19243258936a07317542b0503189f611ea380c4330e013cfe0e381bf1e7d40a63248374a04340c48108565205140c62b4856720853db67b68f1e9ef34294010908c9ee73cb47b981c11efd3db67b681c11ef12ee61838bb8a05f16d44504be997d2031a811c03f04813a960b88183030e3a9280dcdb1036d405601d824090b705f43fa885aa01b0e9c01b5007810e02147a04fa3927a24e428389469ed314fc2d1855a843f087c1244f63872601ea6e6c2bd00b60b4a61bcd9720f6157a5e5c0ef02c12b0e0aa819a910f18bc866902a885b10442164783848e) (ReplayFast.packedGroup 6 0x3ca4120832d0d92145c1f483c10429037e0b98f2f05ee001c79380791e2e0094015800f1e563c6c06381dd01be39dc0b7819f08fe12146c28f2c83431554798419f800e3c9c215888282e705dc0b98f1a82ef00cc04490a31e5105ce17b80791e2e07ac0038f27091610ac071817111fd00460088f1f0056003c1ae4011833e001c7938079004a00ac018800f05ee092416c82c502021154008841f018e2ef4797401180f23c5c0f180850856038c006c1a11455001e00382d900f23c5c018824905be3c7a003c0071e5600ac00785c0800f00cc1958563214a01e478b842b0902003479784951e5a004473b857302ee1bac85484090d6e1b1c78f8241000e0912008c01102e63c6a006c48100660cac2b190a508aa11fc03c8f170856038c6b981eb082a4614042800d1e323c7c07e8576881300c40078409094515ce03c8f1701c611fc24a8177028d128e03c8f170856038c012802b001e031c14d80c91cee3c6c0b781dd028628ac85480030d8e0902204c01313ae3cca1aec29b08110bde012802b001e0324063407980f2079678f80f784a6096478e817b1ced01e607b8f19010a03ec07c842b1ae615cc16c82f7029a0bc43228f2303ca15fc79380690a46128c79991d308423c842c291bf00f20d741bb8f1a8b0b007406486a9106639da2bfc57301f203ec6b982f70c8a00c42c0824a8aef16042c486448ae700c412445238062092a215c42b0a463ccc14e91d31e41148e215802b0062003c14d8e770496143e2bc82651e61128e2bf858488573c7c14c8f2100620a0a009c417084210747958f271e5202442e0400983d20194240816f00121274360918d21be44543ff814308fe002c009842b1e661d2c79384130b7621042b18826893b1204120400983d2019424080030012001401f81431e3a1bb489a907b0e7a158c2dd8f270b0e3ccc215c4170546457a1cdc0d1030a090213bc29d04ed004600880212121004619580111e3e15f4798802304af003c14d4011a14a128c78b849d08fe0cac2b1806b001e35cc2158f2b0a1e120412b8f310ae615dc79982a10fde004478c8f23073602345ae83708a1f10ac79584171e663664798825784ae05ec78e43bd86ee082a007c3bd001d120606a8f1a8813096473b400f9cee003c41043bd801e20ea1d9c615088509d62be824a83ef05d473b41a182e23c6a007c1d90182003c78b81f503ee3c8c7978f1b03420ef413a824f049243c400f8f1d0d52063c796848104c2148c7998f3108461a74389857d1e4a0ecc793427583420ef40078f170182054435480511e3a098413a8f308343059c204870f1ced003e0d0800f1cee05d41de43b98dda1cf41dd41a18182092400f81a102ce1aa42048e768343092400f80c1211a0ef2007c1a10ac6030428785790afa3ccc793870d084203043898f2505b23c6c0078f2b22863c7440f87df1e45003e210837d01aa003c1dc8f230e7607c40fc90a912821a94797450f848e09e20d0c0c103410ef61de8f1a8903143c0a890f10902093a287c0c10d52007c028824b09033c742bc82611e610ece24086cd0a1e0ecc39d440983063c6a1dece7710b620a2007c1d905461084007848b1e5e07cc78c8941010a28aa007c4090c46021c0078f21077a158c524485b90863cc473b80d11a8e41ec79385630af23ccc21087290aaa3c92421c2651ced1c7678b848b1e5e07e423f8bbd005a36b21b1c1f502c909e606e824b211a01440298f3484eb0bc413a82791e5509d638a8f2505ee0bbc6b98d970c8a3c6c1788f2306ee077c16c80d506c609d412543638ac615f42bc8f271e6601a4209837d05460ee439d915b23f2457c1b180850d3a3c6438e8f2e905741ec414c25f1e39209603782ef0c8a0e4407d905f08ad207e06f8f1b03ba1b74870908d076e3c9400f8f2f06fa092c24585631afe05223efc82501be0d3c09f8829199209e41cf822b0ab900460f4806505ca00348af9185231e0044122400d801600343ef41df83ba077c78b82f11e451ace07c910e872703847958411082610547948f271e5e0e4c25190a48857037c89f881e8737014440f429b80d60374063407380e6064c41c815502ce038479580c905361acc79390fd04ca1cf479886c9204620aa14dc0e11e563c6c06480c11e4a27dc2df86c9078210ac28f85250a2e3cba0dec2ef05ee35cc1cd403986ee077c043829b007235148fc81bd06ba06d478c4841810e0a6c8af48399072067441c8e7702aa210479584130822105c7938f291e663d8c2c3883a908320e473b815502a220fc793841f1b0a3cba41fcd7306064294335839705de20ee12c8f1e9073063c41d88391e5520ee0aa841308223c9c1708f28907320e406f819c907306740aa815100da3de4793841922723ca2419c2651b2e3cc2417c39111ed20ae2aa8f1c9043208478f48299c6e4232413ca491e4120968708f24904305ec40fc2531e3920762eb85f2898332a4260449985a2433c02d81348923126424886448943127425082208313062475c81751f3506260c48d54902f13b44ca4809a19a1dba254c15b0cda12a2400c9f71f110fc64008f8b07e23caa400c3f307d63ca23ffc16f02911d2e4eb8587006a01ea2dcc15509b510b606585b887b30fac21685b50e9646741ec47fb80ba04ea216c3eb08591fd68778e6e8fcb)) (q (ReplayFast.packedGroup 6 0x39320d7cc6918fe141c63a4043835e0f9c02147ff80b6429a3f7c1dd02e2082a3f0c4f50a751f7e31a8da4828305047d8478d834e2a222fac24b20f6150c2ad435b8a0e0d6c2fa469d8bc61a7212bc5cb04ad1e1629f85fb0b1508a612382288e6f192439b476182be358c0b2474b89ee218239ec88b0f851cee5fe86748e73069c7b7472989ee14ea390c53f0e911c761a685cd0f7513362668b6c8e1b0d343dd46f589e637ca376c4f51bf91bae2d18d608dbb17144f846cd96a20c6c1908b008d931b2469985e71a711b262ef85e31a5d1ade69b8d3d0bba34ea352c66909551a863938125219d0a2e1a6809720d20a2a34ecbe30c0917062e084bd0986316a2e0c977096a25e22dfc9a71ef631722ddc0870de916263568d748b0b12ac07786e08aff166c7da457780ba11c485781388ae7169c287456985720cf416645239c4a0de228bcd9505fd143e2e8855a8a1b405c16844ef8bc612820b4c2bd02d107a60aa90e303d243345e644e98ade1ba2151c0d5145509e6151827889cf0c2c28644a396fa0c344b944a1a17e139a209c4470ca61af21e6c413079912763078694866f434c3e387210eca13bc19b4485869a0d04543448180e239d2215c6490f190fbe77883ef1ddd10665f78fa8882b10544a5830b12bd105618f830d16dd10261cb90a48783007c0188134877b1ce41de8107021624fa1dec98d020a2cba1ddd0a3080d0e6e1a8835b18390e4e0e9805503a10d7607a8dfa85ef0af45e0876085e71c44119803e85cf08cc5bc42e5981234b2151c25b0fc109e63f0825904a63b3213ac6312125098e25f873084bb1c442ae4257884e1812122c5d320c9088688082d4843f0eac6c442159b9a1ba20fbc545077e162a0f4c05b00a206620f2c2bd2055077e15e853f02d23c020dec6470f2906a6279853a834300cc010813282130684083810913d1068651e810516650626083810913c1061618c8b3c82ef140c67f417399ca141c681416f9a0e33a468c415d82ba3e740ba8eba82bb060c0b88ea682870c6c4a140f78c6a190c17e40df9c3614f43c240b98d1e157a005c06f001501e6752818880e71134809406389961d6201fc5d70abd00e6137903a804b0cfc574401383f2146a007c5d917850036320863305f500261fe8e54800f13a40d44005a1e2085c83d82b11c86017c8678238800705cc73b883b000a05cc73b800300263c8a001c005017205cc73b8009000620a2002c005004a05cc73b80e11e5620ec0038f27082a105c7978f330b0e00e2003c1730826108479580071e65000e0128217049619ac05f80bd02e639dc0018d7305d60032002c025017e02f40b98e77000635cc00280f71e3e002417582f304be3c7410b800d801600347924009801e3c5c01280c902e639dc124824f21e23c741318f3101c215f47958f1b1e4e1c741e64005801e3c5c01280c902e639dc0318f2303d23c6c0b780091e3e0b9412e82551e62001478e400980123c8c0b98e7721e23c7401f8025001e3c5c78d816f01c23cac0f480c900c6087c7908841231a1272004cf2300e63c7c004802501c23caa005c217105d00260b98e77001e3c5c16c80091e35001600583e514561b040028240801700940078f17019205cc73b800b028615548548f250d8e16fa039c00f04760be2007c00f03c9004e15180de801f05cc73b8f1b001e0bc479180131e42473c414400f80e605cc73b800f1e3e20ac3348184801f003c001815d00e605cc0bb807921be00940708f2b00e611fc20989ff07763ccc2b185690379061603c90df004a01cc23f81731cee35cc41585631a86127c7938393077505de0ce849b1e4d01e603981731cee35cc07b8f1f105619a403c8f2d09260884124802501c23cac78d807300f23cb424b8f2f0a4a03dc78f86fb019205cc73b82f10306077c1de8f2280f301cc01281731cee03dc78f882b0cd21b0478d80c9017e02f40018d73030a01e42df8f1d1e4a43c410b82ef105d01ce0bb8f270006003c0b2815f1072059c0398f1f0342158c2b685691e6606f68f08f308343009406481731cee095478e872904ba06847924073804a05cc73b8003001e05940af882b0ac601cc0de8f2882ef000c007816502e620fc73b4025801e0094790808f03ed009610a8f2902ee3cc400780f71e3e009443e902f1e650856007809103ef21f40f2419f8b4241ea0bbc84302e71b7412b414788261a8201ccd73007201ec250824a807300d412540138306034416c80630006003c01c801301bf3ccc132825f1e623c742bc907a80f300fc1cd8f1a804b15e46874011887e13d4221400d84920bc478b8175001a3c9c1258563001e143c79980130e52034478d400d84ea3cc413c8842800f39dc003800d001e4532006c02f0122008c7948f3108323664793400780de20ea001c00f0056009401980071e4e004478c8003083e10642098f2f1e523cac1968d491b69000e17b80791e2e05cc03c8f1700063c7c16f80791e2e10ac07181770019000e00180071e4e01e478b80e30062037c73b85230ac60eec39d90a904920b640ba8146800701e478b800301be07da001c0031cee037e0088f1901fe00cc00e8025005600c46b9824904962d742ba8278800701e478b847f01be0bdc21580e30062000c173817383ba3c6a001c1731e5e00cc00780890006) (q (ReplayFast.packedGroup 6 0x295609490ce87d713ec0eb417583d605d4036c06d1ace0fac1f98e8494a30c641868ada94973c340ba8fb6948b0cf41a48a7a8d37048c27d84d503ae14ec34d86e4948312f46254a1f90360bfa507c29701b20aca46fc12f039523460838e26919b0f0416a48c5944e12d450d48c1869617b61a68a64815b03640564019803217b2453c019143d022600c808891370064507441980321062031c01900c51ffe00c87fe822f006408b41e9803207a2350c0190d411d2e00c874a85cf0064173425d803209720efc01903bd088600c822085e70064179435d80320d72059c0190165225600c9044910f006444342f780320bda417c019105d224600c88c490130064404486d80322d72388c0190e21035e00c80d690c7006470a472780321c9a180c019060105a600c816890af006487b48538032374a423c019220120de00c8d4890370064866474180321d0205bc019016d1ec600c87b08fd30064899436180320d82368c0190da11b4e00c86d28fc700648a647d7803242d23b8c01920e91d8e00c9076818f00640634037803200da1a1c01920bd041e085810712650cee1a1833a8d73111c25a8b2a8d0f1a1c508834d15150f9614e83e48d670c6c5884629857a1022310c621063a0c244a54621a08e2b6a2d8c33f067a29922b8d0cb1f56433a214c5d9014a0a5a1f7c32512bd0f8e7a98c5c866700c47d642dd91be2302062c5d5212902fe2e9909480e3091c841406f8d66057a036c3ef1d05006606285b1003201b46b28ac680db01b43f18319106d01b600c8a4521920b7400c406b8c4218a435e40298466175c5d740278baa419200cc8a7064a1f8c0378019099e226a00cc5b100de009c036806b11220c3c44d819300320de41a7802910ae355c728833280530c3c4298653004e01bc44d806b00da064c00c8a41020622443238e6b0dd202fc349802909ea32e46ac85590b2e19d42b887a50ea610344368aa91bfd00666b886b909ee1a542eb801880df1f8c013806d00d601bc26d819a80df1f8c1878853063601bc0f28836804f1d8c03883e30fd2009c18d8e6b10c61f5a1f1c3e308520c3c09490cf10ad0f8e26583e30ee101c640d876300e201b43f48895004d1d8e3b1881b0fc51d8e3f1847f00da01ac214812903250cce42388cd0b3a16cc2f388d085271d8c19940bf9ae202fc1498694948f097c12c900085270a4c39a82b090c735c4037806d0fbe0cc23edc8ab1e15009e18787da803302fc037806b0032009c15882390c3209e2003c3f3000d1f6e43183250fb52906036806b1481291626c889a9037135444d480d89fe1a52405c12f0dc90f8e09483e28ae320344058571103529060908192947b04bc0e59030912b19b47714891912a12d444845b1a13616c251dc4b51ad5214609482d710a20de486790bb099603e4518c17b032522d680e82591dcd164632086370c7a190c6a1859090a304a486782d71a6222d405e8851227e066245ac12905ae42ec321847900be0b0445a900c94570c3c4f948b5857e42ea451c5d5075213e46be43a186960e82372c4fb08f917b6079846b0ffd108e2a182170ab507160e288b4883b291c522850914a9071e1658b38838b07140e381bf1e79105e27984568773105c211841d20950e8677d810b05990df60aa8824828f0fcc023837d0bda051a042c0851cd105161dc8144811319b425588a30c76190c507408787421b92041c087010602247ac4a1fa0be11ea507cbf71a29107e042841e9417112c612441981221a841cc8bc083d72fbc20c8f3707e63eba0f3c13f03ba079c0f58fca940b296c2e38a308d9b16d436649ff81ea35d24fbc46b213d27c629e85dd07a527be6ba87fb0abd27ae3338c0493d3100c39749e586820cf44f549e39dfa3c4244fc89f03b6078c7cb489f913e3e4a4d3d00b1d56077474b49a193423e7c0ed8f949343078c0ee8fcc932b07c438c49438a0a140c63947ed8fda40d24a0c109122e042c4a148ff83ea0de48e448f7a1e6073a477d111039d23a6070844291bf11fc7398c870976260a465c6930a751ade36486b6918f13d421984058816036420248c19ce631c2202c40b1b1e101245fd0130c7e1d2245ec2c5013922de213860c80c7113403184cb107e045c1c5847491670d545eb481799b2171c65143378a0a0cda254c513095113b62e285c71645041627688171482041459b48b18066008409d48af82b20402445c32b11450cde0d3833686b3042c1ac488995ae27bc0858b60910b2bcc507810b17c1220e85787fa90ff1134399487990f226840838105166921e64c9891902162512438cca10b8a328a437cc4516a921ae4358b03063225ba435c313063e250a418d10d19650f8e4188d688407243c5088203143d0b361f182cc90cb18dc31e86431c7921866de833d0696282a07cc0f906c5217650289e3140a0d0457440fd81fa06e242dcc091a35045e08b8127006d181e2e6860689cf0c1c27348438cb238d2144c5c905110ece07083b284eb13d413a41f78cd207da316c4f90c591d36045874c8e03174c38048418196405241fc4cb211d18be334862e904319c4410443589ea10d241dc083200d20e6226904e906742bc876482b80d638ba20fc41f152520a61629112904f191c6df48218c9e2b8a2e0c66d1ccd12de2e084b6903f150472c43e78586) (ReplayFast.packedGroup 6 0x27fc871858910561b0c3ae482b804618e4319882b033927fe2e8856119d6220c029819c910f0a9c2e88597110e214421b875d0ab6065c0e689d788e6089c14644378c8210da443c5970ba20a9c44382bd051a18c44064887910e1584675888300a60662443c589032d010e2cb85d1000a0a9c05d8167001619c408684db08b2221c0a6818f031a1c9444589d708ca154460b83790d6206dc10881c30376145472a81db0b5a010a4ebc6710b2e174400282a70176136c4288887029a222c0e6911b0016156431985430d020d3c2d888b30bc2257e18d8a6e9117008c2cb85610ab60ebc388488790a217440b681cd051a18c4319875d104b11b434a416d8ac2156c23286390c8218cc28b40bb89d202ec320816c862f257c18b89328407008c2cb82028017002c00287bd864a1a823bec0230e2203bc86746cda32a35342b046a18b3a25f2340c24b05f5161e1d487bd202512462e885f4886f18cc1464203806e1c441d2875c83e71dc42a0816882db07342ad400b804607cc1d283ad1036001400586710ba205b426d810d0406154421b814d0ee227bc0bd867109b6067221bc5d10046206c10183f982f6066a101c0230b2e156c3a0863f0c7218cc101437d84ca3c2a146c5f505fd07ce00285970ba2156431986410c7218fc01181f30e22080e0a6851683e7002c2cb85d1207219c40b684db00a206fe02d819c82db008c2cb8cf50752228c2ac8543022d04062a0888a8017008c00583a5075a206c00285d10b2e02ea07fcdb1020102ee5b984232055002e2cb85d10ab2190481c821d16e60016338810d0ba2008c2cb866b1c863c0429f805f001602ec07384e31ce6001467a8d17048e05ec1398b68800b002c33885d1021a390c78080bb01ce39cc271800500be008c2cb875f215e01f413982f71cdd039e02f853f0cd6008c2cb80e719ea345c40d824716d200dc1a18117013b36c404e40e780be14fc33580230b2e39741d884db1b720e2c6a8817b04e617c41be81988177002c33880051c863c0402f853f0cd60434011859707520e9426d8db91a2e206c123817b006e09cc28a80f311c6209407f80bb02da3fcc7c78fd9037e080a05dce431e02017c1d280230cd6165c29f800b1a2e091c01b8671075236e426d817b04e603cc4128198801719c40028e431e02017c29f85d10046165c00580e7017633d4226832d10da418c886843d0d520db46b6861f03f2436c12389d681cf165c3358e431e02017c2e8802302aa039c67a844d09961d0c40d8fa703f21d1a073c1550ce2002c2cb80051c863c0402f810d0ba20ec43af83bf02f61a946a7821b0ef2220c0c9400b800a390c780805f00460ea41d2881b0016139426080e720c609cc886868081cf14fc33580230b2e2c0a005c0231c863c0402f83a5103614fc2cb866b000a04343a380e7032a43e40058886832b174434890a306da102c14891c881cf008c7218f010a7e017c1d2881b02aa0ea41fc90e1086e07cc471816901ce27fc0ca41f384da35b430a828d048e0a7c35086cd0479039e29f866b0046165c87c849100163542002ce431e02017c29f866b0ac6174416c80230b2e00140f9858719ea345c123817b16d200dc28a8e5520c609b4071827f214a0bc413480e70419161e0f98e431e02017c2e880230b2e1d7c85784db1b7205ec13988e305ee0a9c0e641f39c863c0402f853f0cd6008c2cb83a9074a136c6dc8d17048e05ec01b827301e6433c6af40059c863c0402f853f021a174401185971732001405d8cf5089a21b4831814f86ce1f5a05dc66b07621d7c272862f03ee0efc2c384a4800b390c780805f0cd617440118597110e091c0bd800519ea053c01b40059e0219ac0118e4300be165c443817b02aa17441d8875f077e1df41538b79055637dc002836703e602ec2f84b999c863c0402f83a9074a2e6427284c1174246541394ba18046390c780805f074a206c29f85970cd62c0e47190f900162c0c17f4b998046206c3a3836716f12df62ff8b2e909b0d2c0858736891f111c283848f0fe2040c09f81928403141c100884c835313540d44b7980461f5a5bac023018d2db64cc831d167111de322869108ed2da61a1886c8f131e243e34b61873e35aa5aec15105f105b684f816d13312d4617f8b47857a057c07782d28d43008c3504b3d8d2614bc30f4ae382622b8a1d5c4f9075611dc23a83a3022d0eae27c844f0686045c1d5847c835b19ac68b81ad089e0e2c3994b2f8ba6388a2c3c5870d4a2cae0ad85189653413423b4b038c7e127c0d64b018ffe11ea261c4c3126e12f459444c3896a130c49c4a9385f62a4c17f4af381e206e2044c499078205640444ae98b9e0a2a571c11d006d2ac61628d0a95270d9c0af4a89829a00da522c82903dd0b36223810b059a117a50cc81b0c890cee19d8a1106962bd2462cf4f168d21fe229889487c70f8c62447e1898e21fa19bc341066d1bb621987e081b713dc1bc82a706e207e40f88d050dda074c1c980da916706bc282850918d51f4605284fd03a51d2e5eb834114510e6e52c874b0fa10d464628a1886730ce45b7833907362eea19cc8b306a20d545c842bb857609bc19c45b1948a16c45724a7b99820c4c18f8932809b048c0eb81d1009a13c6879819286730f4422581a7067213c252dc30f064a252a52bc30d171d)))) (q (q (ReplayFast.packedGroup 6 0x155c8e6847c81ff165c67a80fe80e313cc011844d098e2e9441c82e70e6614fc1d3886d00e2466c41540718046165c03880628367001417381b3000a167c1928980872b09f411e859f19262f4c1378aa2836706cc15e80050046165c3748231046e1a0434788e30e4e0e543f346818b3e001402181b30d02165c29f8559073e43448628cb918c62a8c5128c7b069a112463784b5149a172464946818dd2133c339c15507f117061bc85350da614ea146cd5d0d263cd429d828d0a6d010e002804305cd15462ae85610c7e42c2298c5410a862b8a254d1090846228a23dc0c10561108e31986410c7218fc28b80ef02be07d4339431781c20ac2175c59f02870c940a142e78ce2366c2ce8c8c8553293458e428d8d561e12021c59700860014862819481cf0d0c4714043808606cc2cb867101ce1ba473984e3232a09cc002828c83f714fc33580230b2e156c79a868f075e0e9c72b8b688087039c29f86710046165c0d982bd03f61ff43478cf5008507ee29f802309ca1304374919504e605a20dcc0230b2e156434786931601039e002859701ce1a3c0dc81fb051906661778198851b19ac07f90e3043718a43f341fb81ce06e4347853f004605a40d941f78a7e0ebc5b441b98dd206ce002819586363a3207fd0a50fcd039e2cb8d5d0a7e156402f866b000a19c407f819501ce434411c90e303f506560118597032a17ec0fb419580be206c1d887471b461d0a07fc5971aba14fc2ac805f0cd619c401183a9074a03fc6dc8d1709b6091c146803681ff008c2cb8d5d0a7e156402f83a5103605540ca86ad08aa434408a80fe832b008c2cb853f0ab2357402f83a510360554335803708460bfa038c5fb00e105b614481570ead001600285d10ce2008c2cb816d09e633d40dc819518860d0c0d9821b054e39ba10dcae305cd06ce08b8da0832b165c2e8802302da33d40218005036605b42798671032a14ec26a8e6e832b0aac0ca859713f906e600e83af0372222a0cac5d10b2e33d43358e431e0214fc5ba805f032a08e40fdc4231a2d06ce00284330ce2043421285d10b2e05b467a84f3004606cc88d868303f60e7c2ac8e19037218fc2a186ad15c611ea0fdc6470aa106e62cb8cf50046156431f86390c662c020d9c4390ba2165c67a8023018e065485286151b39065622684c7095105b600285970ba206e40b68671021a06540d987668373001421c816d0ce204342cb819503660a9c2e88c430496008c3f481fb046644fc5908d6d0a6606e444187f48373165c0dc855883f70014011816d0fd219c40868597032a06cc2e88c430496156c0dcc00d03ea10da0d9c5d10b2e1d7c721853f218a42bc441800b0f3e165c721838b1b3a0a9c780866b1aa205ec01182a90c2a1fa40d982eb0da223d43488536836719ac6a890c5002e238c3d982ef037206cc0cc8179062d06ce29681fa832b2cbc2ff82a70866390c78083a5048a06540d9416d8b2e05b42a0875d073e174429880050ce2043410d911b0d06191c3b384250aa3167454f8c51078a28820b6c5970a62002c0b685c11c1615443a745c182da165c0028671021a086c298800b1c3208dc340416d8b2e14c4005816d076215440298597000a19c4086821b0a860d46125827882db19c4086816d000a086c88d86830a62165c0058e1904560d442e085d10a86092c011800d069e1d145da85b10d06191c4af83748e8b10e435a43518ce2191c70483510b3a2a7c628828b8b920a2a2e0c5d1086d14c60028671021a086c2cb8b7c8437008c7218f0100be086c019838f071a438c17b8017029e0c4210dcf010a7e17442cb800b118e37dc71d416d800a19c4086816d02aa1ef40ac81550b2e390c780882f00be18bc871813505de0b4a0b6c671021a00142cb821b13fa19b42e884330ebe05b4298877b065641f43a2421b8cda008c780882f077e114c87185c1095e0af43b787d7043520be78085970ba220bc6fb853f00161cb4463482f8b2e14fc2e88023086610e43af800b018e0efc2e0477d8c4a19445268cd68d87307c2e78a8c8d433d947ec81c11fe51a062e885970efa10da339c543092f092c006449186ce2d721bec36706f103fe07f886c851b05340bd81cd84e603cc0cc416d8ba21d7c08084ab0eba0e2c00540bb8cda3712005c5d10eba1b0c2ad4005800a002c1908bb2801717440118597051a33d400580438dd2433c08e8770801719c408680050016010c35080bb051a124415385970ba21b3488d81cd0c8218cc2a1868105e205b4356827882db150c31986410c721744011888b105e05b20e6c5d10eba156c1d781cd0d5a04cc24b837d02bd125e336844d08ed12462e8859719ea1b340118179086e34fc3ae881b13ad0df64ac8766851b165c338810d0016010c05d85d10d9a19c4260818b84e6203205dc5970ba2010c36680052236002c338810d09ca138c33685d10b2e33d401182a70176056424b849b111605b402f85510922214c72a8d6c82db17442cb8cf50046222c3b882a7039a15642a18681069e16746408c7714420cdc5e740bb851a05b415e81cc808719cc02185970ba219c408680050016221c0a6818b111605ec15380bb0a2a446c459837c905719cc139418b829a165c2e882a70176008c3af8db9105608548678711031609cc3588378905717442cb875f054e) (ReplayFast.packedGroup 6 0x224c44e88970fe222b22a3c2d301f303e40c941f5846607d41bc83998a8e27520fac3790732432c0fa439984660ac4060867713fa0dc201ec4ff0732101a01dc03d0076000a20fce811dae033c20f4b039dca3c3c2da8f02883f3a747578ed3083e3b6a56bc6a715ad2c067768ed495df03441054aeb80ba017c16b4ae38a1a064416b46af9e0a3b9c2da8f1487473a6475a86af1d55087e23883a3043d2b7e8cd919505ad05de878824905a2350416b416f82ee05ba2a3c6e9057a199c1b3907b16a1151632085450a8d2b6686784990cd603ca56bcde519352a8e0548d590bae08cc5464485890a1cda4f4cd590bae08cc11082a50f6627a4546ce5d17b92a166b184d90a1a05ec3de416f99e634ac284816e9503250c0d7417799d205dc0b747998b2a43ac8788c008c1b1e643064a778bf643aa537c2d105a6016c84b45818b020bfa512c4471411284e0818a0b90a2336c738873694131a241a08736940f31b463084b3190527fe6368c61192e1fc464149fd8dd2433c4fdc2bd0462063412582fe93ef3564119888b91160b5a4ebcc8b192d27561bc847b06e1273e2ba824a939b37b463149298e22206c68648a78ca2194c61742f385e638fa2ecc4270b961832179c235114d0b56047808b052d088660382330442049408a82f3074a24a2110c2330bb20b5411086411c9d08861198c0705aa08843208dc88b3f1c642cf465f8a7a179c32f49c58b8e1cc24e0cb0d096a2c2a1d5c0ed21fe0eaa3f3d0790fcd26fe35587710e8125062ea85f32071087e10f82d2902f205c1694929908e0b4247ac5f30ac1237e27286e091b328f40ea83a706012346096811b0e2104264a08109132123362ee8256820f041c46889d891930d1c1a289c68a631d2407685311af1087e321821e820314fc08041e181aa07821e6c0d1079907b62e281ec8e831aac3a040bf886602fa1c7c38f13ed0c5634883148d57150435540f985da03e2316c44f0c5923063478bdc87b310441ec40df8bce037a24cc2bd09312076721881c83c3078485b459d857a2dca0f6c59d03d90bce60382f286030c04145488b80ba1b3a444cbcb1c060582443c887069a0cfc504488795060d044e7410f825e043a3fec53f0ff921de09788df209121c63a98b6090a72a341a68a12905f19a4320882f108d20e632086370bf61652386c645072211ac70545478a8e1c32417c3bf0b2920ae09481cb1b41205e321862d043f0afc571821f108d1fd621287a88fcf282c61146d38d121a143698d931412025c5ed404380862bbc19f8a70832b08c40ca47bf83f20dc202bc0570522232239cc44b0a121ce23dec37903eb1b140fa819a86b30f441ac45ed8bda26fc19f89d48b0f17542c346e5833a03bc0cd45679eda3cfc2b38fbc82e705cc2828dd68d371a6c4e6834115011a6e1a6833f140d12fe342907f097e349a310c99503e2167e3df82d287d71b9451683ea894f236443b43a181aa10ba184c8ff06f207e4257428b85a20b5c0958846837307e40fa84a6832b0afc466400b8b3a002c002830f1711002e0ca800b0b2e43120cac671000a2b6400582a70329002e1d0800b000a1ef40dc83090016001434d862083730a2c35c8647197216c41b286bb0b3e002c2cb874703710c26005800506121ef64288a5a8613191c14586b9197218ac3da90610f7a002c2cf80050612188458a8b1716363ce437a47bd9972165c005828b0e8e191c31586b906ca1aec2cf81b986122c545888b1716362c242ef81b88b3f0014145859f17191d5e3ab8a950b8e2a823abc5c90b9e314a145c5970c8e0014338810d00161d1c780822b061e32e45c58a7913e60a2c5bf474f977a14da3a3c53f05cd1d161d382bf15c51d0e423870d95c60b4a005c59f000a002c1878b8c8d731ae464985c915451ae62e285cd154118ae46089c506922762005c00b0743001419a400b800a0a9c5988597000a3c0400582310492390c338810d0742114431b830f171629e42e486b88743165c0028f0104620924721817b00be14fc01186690c5e1d0c3b890a308aa35b4322400b9e0214fc002859721c6002c1d084b1097e1bb456f43a18b2e14fc78090e31c86017c11c8217155a176c115839f0ce20434002830f07410b361a582cc874332e41d086470c550e865b38b15074227ea315c70d0b9218aa386c74514ed18ae386862b0e8b29844e083a185720e82315c33f04de29343158b628e1b2b5c53b8889069210aa35cccb90c8e2e0453c8b8313e61ae438647438046165c2c883bf108d039e15e8231046e039a0fbc53f0046165c67a85591a2e091c0fb46d38d121a1454145998b322602355c3a522111a06079813489db13b458a460990e2172c40b405780ae016c0eb44518a7e35441c58d16872b190428b42eb88aa02ea0fbc3a703ed0b9e1d4910883f7150422790b28373109c30441b39366172449441ad94da0cfc57540ff86920cf45404071869a10aa021c349067a2a12002c00505ce001402181b300e203fc01181ad0d1e06e415e88e3089e11443b881fa837300140d9804300e203fc0d685d70baa14fc335864703f63a3487185570d5a06e4222859f19362a8c63d8c6f192631541a49070835b14fc33580230b2e357467a85590d9a345c12381f7072a431417540ff94aa135407f85d70a7e13cc2cb81fb035a)) (q (ReplayFast.packedGroup 6 0x1541f0414980aa05243d38071070e19fc22f867f083226d44ce898f088e194c18786bd1eea253a22fc00b192910661938a4a882726cc2e68926870f01541c3814900e21e9c13985a90a9a2b641f04387829201c4865819593ee27520a4c07100aa06542098419140e052437482d105ae190415f812515c2117c1c384810ab9117e02a88870dd20b5c081859703ce2abc65c845f19f6336c2238a0a88bf2edc398441986f21ef41b382b10a3a367a0a4c19500e2052435743e197160c3c64a414982920154503841300e2106464a800b07c11066867810300aa0af40388a0704e6065447184451446318435c8a0917a105260388413032a0524357441380e2065486586ae832b08cc0ca43e18bee275c82d43b784661432038c07109c20f841db83e100e213842d1837900e20e6427043ed8b46092a1f0c07113ed0e8e4a7817517250e1e2c8824d04f101c603886e913aa01c40ca42678c8242f20cac2d1057e190431e838680e3065411983a3073e12c402a83e106f2151c1588115017a26fc55783790a8e040c038800b04cd01c652e8cdb159a2b3c738807087c308cc1d183b79ac227521d1c555032b12c402a819500160de42a3810318da104c630435b86821ce20cac4b100aa08cc0ca8a5d19f6336c5668acf088e0de41a68a130a8d06560ca805509b219e431b82d302060de41a789fe832b12c402a8597032a19c426d8d591bee15b40628aaf04cf32e4443882719fa1cc20cac055192a32e45118c9318da318426c84470c92320c1198aa10d720d3438e87550ae22e2c5e8866106b6325a07ac40f22cd03261b18a3080ab032456f80c9032a015433884b70016138413380f50dd2222c79a824d17d503d602a823701ea032452d40f584ce015433880c909c212dc139800b219e0af409a80f511c617dc56b905a870f00fc2eb869517ba016420180a884cf015406489f70ce216a429f867109c212dc1398ad913a9082e0bd826681930324105826785ae0494848420b82f603220f3c2d7024a0b4415f86e9090901160228ec08193032416882d7024a1ba402a81e70c7a15ea0f3c6e90ce2250a064c0550192079c1198267062e082a133c2330d5e002c0d886711b72086e786821b20f629d211dc43b149e26fa0f3c0c904661abc0f3856d041714e45de82b083cf015433880c9029316a46dc82730aa615542b68418819308cc1bc82b121ea08cc02a83790a8e045415880c9046e08c4005858b0bee092c0a48ad71e2905262fb8ad7083d03261bc8233056203041b8823300aa19c426d8df706f20ac407085530aaa425455785a9046e151c08a80bd0e221dc4064818d059e040c13e84b10456002c16c866b0bf6188417f823b0afa2ef4396839d088a052403682670e120f843a987af08be33b465341498a3e059c1b9814903d6315446a8c588293079c105804104821b043639115070e0d5c0a487ef1f96122c7e1420b8416210436086c7222a0e1c1ab87ef1f81082e7ab8f5b0b6a3d720bcc36306f101560bc820b05a20b5c32080550d9e01742ae405584160b5c08186e902f201545d78ae10d260e8c0c883790d8a14ec1db853487470b4415f86e9049209e2105c055041613841938adf11650c9e44482bd14dd082e0bc8055005227a428f837902f6151c15880c1019227f483d85f9041606345de8d9e84171adc1b8816706e60b1c16c895d064e167c38d83ed1342445437f820b04ca0e8a4fec17900520de415880bd02f6151c08a82370e2209f4118858b21e217ec4fe458b817a1c9c388866b043617ec2c5868f19e127a60bd805509b636e40bc89e893fb16340fa49e984e600a4357821b0d6e41ec2fb903304b23c3a10dc66b043525760b38373058e0b6419386b70bee18841f689a11fee3c5437f8aee9287136c3de4629857a19ac17d8367057a19ac5a8417982f218a445ac52705ad18a60bd817980aa05e431486e911121384459c079130518a60bc86e90f7a05e416b812500aa0b4431e86e909b615ee0138aa313a912164a083a515c21c9a204c57b081105e602a8233159a12142d4853f09c212dc1398ad9111213843148179132626f44ae892b17e62542314c4b7020631c45138c65144a2f52242c0550d0a12142b682330b5214fc45983790a8e0b3c2fd89d50cd60bfc2ca818d210e18a2459c56d0aa608cc2aa85a91b72136c13984190d5d1b166388c65193a216464346af833623fc36244199bee08c420c8407101912160b3856d1bee08dc2a98231046615542d4853f06e60b1c2be90f105620b6486780bd0182032419381030b3e1c9c38d83ed177a445437f86af0a3e0de484a872d1b3e0bc41ce84b1088a12140f587ef06ae3cec7e383f31f8112165668ca5090a28ca357cdb909b6289c0d786a08adb08cc6db41f591661aba02ac1f500aa19e431b82d11ac242e46d3856d1169224611888908d5f1abc12d8b00916b17dc56b8f1504b63b7a459c26504b222d481b85b5204d15b62fb8ad704ca107e12c903683eb2b7c0bd8ae280ab07d42d185f705a20afc374824d05ae21942b689f70d9e008402e805500f60c5c8518897083e094c580456d85a21ba431e89e913a9107e7638ecf1cfe3b047648ec50ada051a022c41f1d5e3b4474080451d69225e12f8259200a3fe42da8ffc835f22cc0d78943191107d62d181f48cef) (q (ReplayFast.packedGroup 6 0x17ec2c6816c839707d41d1830f061a26d20cfc147000e00e4279826b08ce134c167819f20f617dc0d3c0d12156107c78a419f8a7e238c347855882eb035418b4147800e00e426980d509e637dc4288db713aa154c2d486950ac618a412882710376051c2be82688073001c01c86e905a20b5c570874500720b4400381750c82190c0bc800705a21904428857309c505e623a86930abd05d601c80d502631ba44ea40c9884e183201cc039000e214409884e305ba09cc064805f0e6a08c41d38473033d03260ba8039000e214409884e305ba09cc72180c882eb04c401c85a120f6001c42884e305ba14540d787da826300e43ce8039000e04c433c86370c660b4c238875c82db07d4629817512fd04c62d3803982f2001c428816d05ba09cc01c80d50b52032402f82310b0e0e9c0428742819321440648131059e08c40e581fb034d072e21190b30c6a41ec874416d82f200e406a80070cf618dc16981310cfe18cc47483030462154c2aa816c82f3001c118823702f211c41d3819fa19e069a0bcc237046200e4003885101aa138c18188e902f219e46b086350c66193435c819f07920e740d3cae10e85067e06881a7061a03445c48b9117062e2c0cf8b86834f25ec4bf898512f225f40cfc50719bd05e611b82310aa615340b6cdf701ce1d0c1a1839d06be459a01cc0d5000e039c01c814f80be03a611883a70e8500e600380d501ce151407480c9007204c411883432165039e05e82b0807303a400380d51cc637dc0648851062e0b3c2b180e7029e0b7401c8515035e22aa0a7c2e11ada1022073d0f1056202f416e827301cd03a600388511bd6138a06ac0070466175c16882bf17ba0b4416b81310c821d2405440d195ae275a064c1cb08f1019e62c8c4d0a12312a02acf1104b240d2022c2531db500e67798f071df2051c744400780aa00e402280070072019c02a40a7924a090c48f407194f20c3c5524067911618643cb4039800e465401c403d92a2253c484891f12a60d342e48826807300f40038055064e0a9c218837905a637dc43289950c6e019c33c84e1096e1fdc48c891512162414005803880cf00f41698637056a433c02a8379132a0d3c6fb8007064e10c4153861d00ce01c43df853880e3169c270406789ba16fc33d87f7123224544858b9f120900f602a80070206016c19382a7026a00ac2e8803d00ce029c87880710cfe02c603c808280e313840388e30814f053c1bc408393060c3c4a540679bee001c02d813501e2001c26e85bf064e01e44cc85150d42243a01ec22b0b4e138403c897f12f225dc491898300ce2552003c20b000e015401e804585a21904287403d807a01062a38378807b040c02a82a706f200f40cd82ab00821bb404286b480830d3c33b86b4807b01042ff8055007a001c08a82a706f2011405380718866186c29991671ad9010602a8007022a0a9c1bc803d008a2a140c68df704fa0b3c0b38071014e183c041883b016216bc12286950a5a021471d87d706ce01040058b8f17aa32546388a27154a315c63e83410575010602084ad0e16104482a40b185c242942c18d6d072d029e2e8861e80e3186c30a85330b1e0b846b64045855643c483d83670ba2390c44888c71c1600bc43e403d807a136a020c04104b240b481290351fda3e9424583cc80833b747738ebd1d163aa44f18299019a0b7c311403d80aa001c85c8d6106f204541b885ff1c3a2b844df8958800f082c00386e905a20b040bc819b000e0b5c16882c10dd218f402a86190d2a05e409282ab054e029c88582bf0492187430982a302ce0dcc26d852d010620ec71d85a1060603a4022825f148e225c7d08ffb091631b2003c007219e0b4c16080c906f1001e003862106f1001e02a82a7000e0634357837905ea0d3c1678555022a09f40cf8df70c3a184c15181670c020dcc01e851f0a7602fc8439167010a032c20b837b008209640368c5718a6312462584b5160501060588041160201c476c40b1816203440ed8fe71fc63fbc7f483d91fc103467e98fd11fae3f3c1ec8fd4807b155416781031bee187430c8db90cee09cc34a80cb007a1dc2065c6450a821ffa003c055054e155413e819f1bee187430982a302ce18041b9819b000e136c170851f017e032c12c806d18a62a545e48a17189a09bc0d38eb08197227c068804180823f9c7f18fef1e923fa47f0837f01960f62003c055054e155413e819f1bee187430c82a30336136c396800680cf05b4206400780aa0a8c0cd84db017e147c1bc8e9f107618743098619054e059c30083731ada1a5429680850fae0d9c00381d904b2019a003c89f000e0104068cb0100da314a003cfe51f7a3e5c7f58fe31e923fa40038fe68083034457786ff231a210412080411ea90216450888f10d2208c40284831131020e1bc819b0652136a033c2a100da019c73e8ebf1d6e0ee4067842e80cf0a844d380670106021416f8ea11d463a9c20d83a0810b020c04289f50dce0ee436f81c11fb5021603389a7054203541c38e991d563adc067808481ab269c73e8e7b1cf23a1c06a8084865336c40f883290d290e1e066912485430a641508ee88547169c02a40e984a609647568ec31d363b247599009134e03a414c82df054505260bd88b480ab015445a817b00a901c67048c9480ab01c40a4850d0dd2) (ReplayFast.packedGroup 6 0x4020a9c00705ae0b4432186370582237c07e83090a3104d657080830b5200ec0a9813505a5054e57080830b5200ec4df811502d904d616089be8107001c334808902a6058416982d100b643c409a8031043a18440414161800e19a42c8864106f2184c3cc4153800e022401d815302c20b4c02d82310269058601d808902a643c441c4153800e19a416886430582079c46f41358cd20b3c1ae8895022a13942c2408980762b8440b803b01122b8427c86cb0b5204744df4089800e14c40b0877e8077001c0a986e9219e085415e866d007643241118d610d0229bc17f857520f500ee00381530cda0af401d83970656001c0a986e9219e085401d8089057a19b41cb81350ef2079408a834f042e00dc0cfc8a910d2201444e8899066e22b209ac2bd0d0229bc2c04089857a207c686403b82a6085486786e9000e00ec2b7808902a61ba400390cf023a07cc11980848077001c0a982bd042a433c374803b203e04d442881e5022a085c01b8023197222a44348805114a22b444e889306822d2c3278262826b022415e87fc811304d4015808882ef071412f82591ffd054e0a98177000e199433c82230aa620320bbc1530076001c8648223111635644ea40fd81fa12ba0a9c1530076093c2fe85a9034d054e0bb803b000e19a40cf82d705a6190c16082bf02a607542c8819d000e126c0c941d585ae0b4c0038df721e208dc11980e7105e1b6c0608719039628ac51341cb8dae09642b3419f8076001c29f819f00b60b3c118823301ce027a0cfc00705a205b4092819f077e2b84423419f800e00ec0cf41c59d92094c76b419f85a2190c29f803980720de20bbc85102d9058616787fc82a7001c27286e1077e08dc570803681fb063425240e5877e164201dc03b01671e2c003403b800e0aac01d86e9219e085415e866d01661be407280fd029f139453781010d0103f60ef84e881130af4272808881cb00b401584991c861672059c2bd1a1a17442a687fd087a1d9a058c2d705a60b043b840838cd202cc2ca405783f228c427283c6807700ec0a7403d807a1d2c64e8c8904c6319a01ec03d17aa2e3c5f98c64807b27e4072403b90a205dc003844d08b2058415582a715c211fc16380c703b223fc05882d705a618dc32083091c0e03f4090876d096208ac15380ad08621d74721859702a6067c01d803d0106159c02b8910833f1b5c036891082432bac24040b1854e0aac57080c711fe21440bb8161015a459c88580b1024211bc34a849d0c32072a0b0c959158d054e0f5894d061e26220a7c4ff0e6904c60ed81dd036e43cc106410f821e1304139412f8a76038436c843e82571e1c1198266824311c470941118a261f5a06ac0d50dad039634d88271921029e118853f013d00f601e824313621a0c01e80a70486244a053c03d014e0394121864715d2261a072c9af048600f204fcb7b10fe00da041c0e50222054a02bc3f110023e1a01cc66914ed001e0038ac10071001e01c80070242466a020c6e906e100e6003805709fa0de401c90cf10f500e600380830072010402b812b09ba0de452c814f0232027c11989bf0b460e6204fc37914b21ba41458035050610a48d6809f056104ae0ea821f1479015e003814f025e13dc02b82330281015e02b812b0dd204c202bc4f705ae015c3954141862e1d3c158413186f20b4431e8e01052a46b452f412f800e010401c88d909b9020e01c8007010613dc1bc804109c204bc288887a8107136c42884e28073001c0cf80390a1a432c33d839b111218dc169812f0b7e43c4850807913321f6a01cc14f000e00e404184fd07360e9444683008107020c01c8007033e053c43b84b7215e09cc0e2805f0466155c1d8875f1c0200bc21d814105ee058403c85990261058647f815e8283001c01c8877029e07140cf84b704e6155c70090af02c205020e2c039000e21dc857819f096e053c37481610736050652d843b0281020e01c814f000e0e6c04184fd0aaa0e94446828a810700e4003819f0aaa1ba404180070072155443b90af033e1ba40b08078807307143748039029e001c405819f096e0e6c867810304e61b14002821a838b00e4003880b033e12dc0a7839b11122b8418080330d5608ec52d81418282260a01cc0071016067c25b859702da001c0cf814f06f20d3c1b38b4700f200e44c1414198e22e3c0ba8140833f04840ce41759932315c2138c86829f001c020814f0ba2169c46c86791ec218c4700414f821a001a020c1210081051e2e885430abd04c682980e9930225d4213897a81ab071412a8566807325fc4c08dcb1309001e003885115be001c01c80e905a213cc31e873501aa04c4074c14715c2001c0a7803901d2001c27981750e6618ec39a41758072001c0a3885109a605b652d81f51305051e0748007007213cc867811d028e1cd42aa83a70362008c3b84147800e433c08e82bd01d200e427988510e6a390c318907b1525019e62b8c5900ce1f0a074c007028e017c0b68ae101d105b60a38007007213cc867811d0aaa155c1d387710d2a008c0d84147800e00e4279826b023a051c399844f02da2b843b8416d89e60de41b3851d0a69051e0ba8007033e051c01c84f304d6119c2698df7059e43c4118816d215606c434a854f0cdd07d652d8a5682db035401c8281000e031442888890a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x189422e831b166d08a616182288533147437a428b889a132c33681551f4d02ee22687591652068405d8132804b009402142818b5223d402c8cea84fb209c3be873084d710dc2ad426782aa133c080408580c2021401b41f5899e05540cb41618c9e33b43d2875302c207d42f641ed83820c6c0f64263821a16a212ac4690d29093625884c1158636e2124c6b10335090625884c11b72220c821423b904e1e8210fc90f097a286a10bca4112e906b66ed818986363eca093c31b024d05b66ed87a119da1e943a98d8708c606240b641358d162c5409a833d17b504d630083f715a6320a07fc9cd026a0fd41fb80ff07a2378468340ff95a6348a012c025067a0d244ab80ff1506233453e4025962a009410b88cd0359087627d803f11a238fa09ac135195d02862eb85430e2202845ee421b956e2b24541833d04c5085e533833f15cd00960128a6a824f049c53885cf1645085618d8ada841717142e58a2e83eb07d41a583491b0e272a104c1c106360c3c56d4203861e2982093c5cb0b9a299a06ec4f301ba01fc389908d09aa049c23e41fd845a2e9a0fdc325126907d60fa834b0692271a0faca69069a27720f9c1f306960d2448241f3923a0d3448341ed9d222c420f5ca49141d079e1419106836316a48cd81b10e1907960a8836c82c31cc40b08aa91b0e2aac2e38ac483bf0c94190896d12d607b44b741c18dd207020eec55d0abe17442d441db86420c944b941d9994a025c55c41b38366171420941498baa05220ebc6530e7507561238a4483a317440a490af0abd049608a8125006d07166108c4107a230d20e0c007066906e61858bb0833f067c51b844b1471069e1268da721ad067e22484471485065648b85d9122105ce21881cb0fa505b64cb8a3b1315058655485cf0b92361c656415389a6432a0a7c83721390526097855e826b361c651412f872235da090ce49017d033e39886510ca6229c191899a816702cc54880b3019d02c64b880b1142904760518060821f280c48a40f589621bbc16e40c183a2075c05580c121b903be0778cd319a103be6708dcf19b901c63418698807b01c401e40cf868e2742066c8f10e61032e464885281670d341a28a14816307fc0fe8c3a814f1a0c25f40898fba230c47584b311a5020e32b869c80e305cc688850319f100f60b98d2080773024172885b0a063402003c149007600f40038a5900af13dc1bc836714fe03640634007807a1ba4003803b21a2144403880571ac2433c33682bd0b4641ec17d8d6d06ce46641b0916680e300f401d8071027a0432038c03d0dd208cc01d803d219e046400386e901ce07ca02bc4e5021d00f601d800700ae08cc6ac8c070ec63df416b82d105160e2c31b803c80af00ec00389d50f160432020c65b0486037a01ec3790d3e12bc0fc8ac68077010431e82d1046600f4020863d05a21a4401d800717ce02246fb827d037608f40738057215a005c1b383170bde14da02bcdb11b5e406c28f826900d20dcc1088131019a07042fd8209053e1bec21083e4807b010431e82d10466010431e82d10c6218ec003803d215a0de418483708083010401d800700ae01c42678ac280e319b415e8215219e1ba43408a6f05fe14fc83d4057898e13cc3f0807107fe1a52020c04115c20aac01d800706f2015c26786b50335015e003803b17ce05b2020c0570076275483382d1000e0de403889f71ab2301c267812103720102038c4c709e604ba01dc007007618c431e82d300e2020c86482230cf20f0453783ed05fd020e038803b0c7a0b440418233011318f4168827d047a37dc0dd901b0422070404485550362001452e89d104de2832044c1bb2036070434886390d1e09442ac80470c3a184c138840f053e0fcc4038a35145e17ac14e8592810701c401d863d05a208cc6fb827d037608f4474827100ea0d9c2fd8519053e09fc174829d0422033c6d88daf203604c40e0852510221a8c1928a5280eb1a44347801720c603d2038c03b0c7a0b44003807516e218c431d803d215a01c203ac03b0c7a0b4402bc23313a900f613690f100e900ee003803b219219941118679007a433c10a82bd07821a0453789cf05fd00f601d80b30076001c8648223032900ee01e86e9046600ea008c08b00222af201dc007007a085486786e90076015c33682bd0ade053c226811d01da032a008c091017a00442034057807a001c02b8379069e067c0ef4057807a0af410a86e9000e039c053403d810600f401d8ae100ae1edc04482d705a637dc09080b1080d022602b8083054e00ec01e8e4b011202c630e86ab065502263db907d080d015e04182a715c2022400387d711fe02c416b82d300ae0de2058c083054e2b8401e80070cd2022401d8e4b01de001c1df866915c20b4432186410242350c1dd861d07662ab2041c03d0076020c47480b10f6e41f46fb8406816316a457082d10c820484884408395c200f400383bf016200f4044803b000e020c33480ee81070b440908940807b2b8409a8007007a0b4c321863700e30a9c18487d6807b022409a803b15c2020c0b086330c9a069c08a82a7000e054c02d82310e4e080c1d28bfb079232e43eb837911fe0d3c0fc861700e20f842e4803c834f001c272837903720dc20b0c089026a2b84153800702a603be16787630196191408a80ef09ca) (ReplayFast.packedGroup 6 0x1fe2658122809b0c6c59f403f8c7e18e41ca4025892e157a005c02509620824338803f021a01fc00585d7054a23d4389824d075e0e9c06b808b051e215c01880a080170094258803f0ce2043403f820900162abc88580a709f601342628e7301ea19b43ac83af074e046c40d88570e2208a40d840a78ce227346f788d51be101fe1408728807f00fc1528671054e175c47a872f0412035c01f82a70ce2175c11d88f4807f009425882090ce200fc05380ff098a39cc885807f0cda113423d8fa70a32056467380bb0a7e08a41df8179075e00da05dc5a906560e9c2a8407f8412029c01280ff1ce619b401f844d096219c4780807f02b60404255907d03b901fe0e08209007e009425880ff014e39cc78080bb0d220aac03f85d10cda113426287570c563e9c0ac812d1c3230dc30e87a103820de41a785e102ee0c6c1928521127904b61d783a71251048e226883f02aa0cac08083a702f103fe01280a7041200fc0f6837d0515029e01f84f3004a12c405383170a75029e06e81c10412029c27980ad004a12c42e88f010176087c54c8217012e06ec34a40a784fa3c04151403f804a07040d681c1004a18ac3ab84b10412002c33880ff1bde36e40538df102aa040409189cd0ba20aac01f41238bbe06f207fc025038208240a380ab86362702026c1231356024a021c5c511a900fe2af87130481009601f82090ce204340128043087601342eb82a511ea1c4c1d783a70156035c045828f10360284018885709c6056407f87fd04e208340748171042103fe2d4826a8143028401b90bd045216a206bc5d711ea0a943898297044a16a410c40ab824613c41a9404d8ce200fc0218025009a0822049c4fb1cbd013608680e7009a024c06c8a2d0156007c09686f301ad024e086847b01ce1bc48798cc7185a06ac86e88e300620074019851710ae19b4271404d89f60132021c03f004a296427d81c101ba010c2eb8695043a1dac22d831504da35b414783cf047a0a7c2da806386362c52021c03f0ce2043418b80250546070400587a11a0a140439e40258ce200fc086820905b2070400580250bae0a9447a8713073e3974857804300c62f72033cf0704be403a031c0931972018c150806716360cf45eb406799da1e941fd875301fe1b7409a4063863613b2021c5d7050a13dc700876b04260c541418009047a005c1368d6d041e44441e78db31f3206dc14f820d02ce09dc8e18356804b19c401f810d155e070400580250086209c03187a0808732e402184a70dba193c58a83490435018e104803f004a32e40058671021a2abc32383650e62209c13c86bb05750096338803f021a0c5c10480250cd614fc27b853b1a0a0a3403184e1092a144c3b480d90e9a1b6c7024063804a00fc338810d062e341428081c100160de41a787c3094e07d2012c671007e043455782090382002c65c8063004a209c398882104f21e82012c4a713b60092031c671007e04342d4831709ee14ec682876b00c613842898769052a007486e839280c719c401f810d062e3414280820919722abc0e0800b06f20d3c3e184a702c100fe10480670a7e018c152803f0e5e1c4c13382258bae0a5c29f803f0cd62f748e9845b1ada0954112426780c6175c033853f007e08ee152872f1519018e10480670a7e442c11481c10c563c04557800b0c8e32e411d826706ca1cc441386bb0576039c03187a08577194c8448cab116e33da031c53f107e11342658063077e05e434883af10d90a8e0d4828181c210fa11dc20900ce32e40e0862b1e022abc00588270e62194c639823b04f3002c65c87310c4e1894413864701ce055465c8379069e0d9c14d819302061cdc55d8be116b63372133c00b0382019c7808aaf0c56209c3d081f599723c0455782090016058641381470e62194c639414782aa07d426785270335019e33880670bae0a9c15288f50b521cbc0b040cd8f861e82033c2790382002c0338aaf0c5632e441387310ca23242033c1c10412019c00585d10c5632e4133855f0ac2051c3208d9716e6124441080cd0fad099e155871304ce11b4239819c84cf1794133427d89e606a42f280e1087e174430e82990bea1242033c67100ce175c15382810b52058610c829680cf058455781c100ce18ac1514161838208240b08067026e18ac056800b0ce2174438182ab0abe092c03f85411ca61c9413e406780ce0704315800b0c8e32e415d8aaf104e1cc41b28651196e1aec69088b71a690aee0b081c10412002c2e887030abe19045b98267904232e4315808592be1cc2033c16100ce08241bc83670ce2077407385a90a860a6c1a8406782c207040568209001617443818e190abe092c30e86410c661504133800d15620bfc1a78067031a063c04240678ce214e428087c31452019c6338c7f192e0d6458d427d84fa13840ac808484fb1fdc3ab8827145105860b08279838218ac005895f047505861cf81c10c56002c65c8161155e09f20b0c1610382220c104867105561c4c0e8c19d0b72064a0b0c39f02c22abc0e0862b015a002c33882ba82c339740e0888305561c4c125839f038218ac104800b197239540b08ab51ada08ec1bc81f503260bb417a81d10a9609e215dc5a90da60a8206bc3eb025a035a15ac4f30a6e14ec2638bbc8547002c11d42a18c8e209c1c1873107aa)) (q (ReplayFast.packedGroup 6 0x267a03fcb59063226f2009c01316860a240ab80050d660c940fa8c3902be043403f810119da1e943b2831b13b22c2c572878d161d057e0ab8c390d72055c0098b4305120c940fa85b1000a209c25881e9001622fc18d8aec82af004c5a18289190e2c641ce8bd502ae01fc0868c9d02023194513815f18f90a2614482b10d66194c00284b90cea1e8c83087b91871097e12f85cd207d0ac618d8b0c8513004c6438aa5163231c4325834902ae0904647865d193a141c64a85e70b9201c20abc013154a2c641a4822d0c9632e464c85cd06ca055c5ea82891929035e1b380d68547208416e86750f4641843d082a3063a2c5c5868f5f16250a8e4bc89811ebe25f214dc31b0b55057618d815d14e1097e18d8b5680c70a042e4806284b30c6c59940d981b2150c17342418cd6390c2d08f0108a2017c3c141018ba212c426081e902aa3c04080803313de065a0d9c879026e0ba20afc10b0e7e1e320aec5c9162901fe1208f0100fd03663558117114503061d18a7281071e845b6877480a333b43d586bb0bc6182a009c01300a204f41a840518dd632e400988c500a20fb40608313163629940418b12818332e460e8a8b182a020e2e6859b054501b62838529102a37a2028c9eb14f6004e375813d002601b46b085550aa61ab487190cb0cce3014864837920f6014447482b101b20eec1968d6d0d2a13fc47784570ffd0146028818f143d01b60098d610b2e432c8ca90e30d5a15342a9855506f241ec23d88e9069e031c06c83bb065a2abc6b6806d09ba26dc17b88ef086206d407481cb122e246c041891280db1a5423d84c90e0a11bc0af90dd0862072c487406188f641ec16f4013827a3584333801306fa01848648c050a360ac414d80d902ba01b205cc73707d501b6181824b1b2e0ccc72e80b880c3004c1be8d6100c20de415880d902ba030415880d90e1e14648b3806c81830c540d9406d91d203040848177008a03a42928319030601b458f40c1849630dc00f80310d2604e406041b38cce20cc85788ee82bb13f453f410984b2094c12f8eb480c3004c1be84fb0562036453f4013a196199c00990c9180a11ec474837905620a6c06c851b0cce4464030803f032622c485181091c16157c3478333060504262ea840b13de1a440794061831a0bc406a804515021072009cd61219612c43338379069e0d9c063870f01b2004c26e813700ee018401f8431207a18ac2cb8cb90a3206cc0ae855f0baa03a43dd87a90eaa04244c8875b134905760d9903d0c56165c1cf907d095e11141cb83e5137501de09b81c30002041408485df00ed004e1bc90cb0992004c474870f0cce0fc401f874905fa06bc0ae42fd81d2266417e825f1e110fc61bc90cb0992004c38782f1060706bc022406182b20bdc2a580610e2101161818a4700890cce12583331b290d6e325835a87db19243258b0a87d70ca40778b5e87cb32e4526837501de36a21cbd03d0f6a293483083971b8626321f0c667075e11941d38a1887b3264c18f8c28852730ec6188a1518522f1442a8751052630d21e6cd3b19b633ec62083771a490f1e4c4831f18410f065488acb15aa2afc1bb8ab887730c7c61d8c47186202c425d895a87672a4418f892a85570de415586d087470c4c54843a196aa0c644dc439d96320c644c14399969a0c644d4437f86fe0c641898962872f264418c8b32872b0df4747876887270e4c18c831312cd0e4e57d831f12750e1e4fd867a86ef1fc41bb884e86af2efc58842c986ae0b2442c437f95ee0c7c49b4371867a10aa1b0c353063e24fa1afc939063e2be21aed0c3128e0c7c583435986fa029453f43578a0e1964291435392d60c6457f4351962e0c4c60c4347a0f607ba1a2c345063e0c4c48e43459242298a1a0c341063e0c4c49e434195fa0c644b4433f87820cde1258dd503dd0ca632b865919850c9e3338031049620a2191cfdf02fa3e0a17ec51513320bf2184c36702b60be2181ca471d950c0643e82de85fb03a480842599fba096475942f789261ac217acb350ad22f7a175c2c51b7507fe4c98ccf03fe28fa174c03b1f1d0b960d0862c85c3145401d843b02ea0b74271905085bf431c74942d18a3a14da166cbe30c0d0b064f28af10696283215fcb35067a2f7a15dc2bb14e60cfc57842bb86920cf454342b9888e2132159c78910850a8e2f1879485430c6c41e429597fe12e443a88d710260d6c476428f800a0de41a783670f421f8c83787c2851b1a0c4978939120e0d6c49d428186360c9448e427d9f4624f46d5893484f30b0c13bc2472055075e002832f0a0e0d3c82081d684cf115445742558cd6206c17d82fd048e2a22120c4cb0ce508ee88682b28453193c3298321186508963ad840d178d066e0a8819a843b029427e878103a603c461f421b89c21bb210cc5071485082e190896084130c84192890c83eb0c6c49941ed86362c7a0eec31b15b907267dc90d90495061e1b388088303061c0c081c8838332e439841bd8636130a0dbc31b109506c615c82cc806700cc17541ad8b46207203bcdb100ed06ae1d484a882f3172c8b941718b961a5a0b0c53f086d037e32b80de826b27b404b8b268247082c50240ff82aa422c3bd84cf210103d60e0800b21a9035e336815908aa3e9a05dc321063620d2053c6530ca2233a050cb4b1171) (q (ReplayFast.packedGroup 6 0x2dc06ec07301b300dc06bc24b156102de28a8d610aaa1c5405b80c1838609fc0e38212816f35842a585550cce0c9c0a44039800200e203fc0611b1a137c5bb8137020239c403f82c110f2141c0af8f8f0ea20f54220906107063e344218603074102766c684df0a2a06cc002816c807304dc26e85bf219616a401c887921563e4201cd0cb00c20014151400180060004111809d00ae00e441f828b02aa0efc0c340398446027402b853f089a19b401c886d103602dc8518477002e035c0994039813a14fc22681a1077e2e8c3488038816f0274111805700fa14fc226847f0bae0b64436881b1b6236bc80d80b708e204cc47a80730ab2038c0ac804d05061dbc10685791a8e08f41b3806503c6052c14f82a5052209a413d9135053a110c103915e816f1dfc082843b006e09c411780f502e9027611180638bae16a46218cf500ae00dc125804c80af175c11a83af11e9000602b80010006175c031853f013a02dc47a807300de11d4348837902f6092205bc3ab1caa02dc23580bf8e2a067205bc53f1b8e0e9c40d866b08ee21b408b82470e2a35b204ec00300c614fc6e3866b0a2a000404e8031045e0b0c87f807301ea1c5423280b7007609fa04ec00100ae018c00185150bae0274237819100d602e613f8694813b01bc29f8dc70bae02741d38cf5174606b434883790d6228c204ec81b16d2027401b409b86f202161b3886280e7175c2a1822f0abd01be31f8dc70685018e000851500ae16a406c806300d700ec18d8b3880c717dc21d85a900c6001435b817520ad018e2fb80d120b9015e00080030bae145402780570cd6138c16e8e6d03ee4164031872101ea0b82031c53f1b8e15541178b690342352a02bc001009e015c28a85a905ba161c82c800505c1018614d839880af0004271404f96da00ea000c0030bae14543338c050dd60de438785f701a206bc0008f131fea1b540c1843b01d2415a01ec5f70a2a09fc14f816f0a0600f42ee8388809b19b417540138cb20cbc6e187c11a39000e00190d5009e004c0a3804f0006004c026805701ba018405580030ce20434315800500c5018661c800280af004c02680030ce2043405f8e4900420eb48518700809b004c001800508f601341cd837909620d3c3f18d050a0201463e18c38809b004c027862b000600143d880ab00a2049c413804d0ca6015c39840518026013c3d880030ce201442ea84f5029e043a028c00300c2097c0018005104219d43d19061002613d40ae85cd00a20c6c53640618006208431580050381015e344907f110a01aa028c05117b237a2027c0030d7e000c009804f073612c4147404f8006013c02b87a10502001403780610c9e1a0c398831b0b9e07ea037c7a100ae1a0c14080050c8e018c10b821f0b9e025c1c283df03020c6c14640638c9e1a0c042404f8006013c00980570f42193c34180050ce201bc03080630e6101be10d809b0171015e19281f2809f000c0278281028617343d0864f0d060014315873100ae01860018013031205f46ed40578d06191c07a822b042e2ba410f404f8026000c3158281028617343d0864f0d06001402780731bb60624398404f8026000c3158281028617343d080050ce2013c0de8826809f04d4030400380de000c009805717ce39c45828e6f01820434267815503d243044378ac3168a065c5bb90e50b9a013c224810302261c441c183d508c20e7c12e855f0b2e1fd446540578026015c6b180031685015e0018e6f06ba0d143338679027a165c2d1886b00ae04240a08509072505061af831906262592084c5e30b9a42fc6f4406f8006004c0378d63168503168e4851c80df270c737835d068a199c33c8153027a1a0c2cb85a306fe21ac2e690290f223d1402bc35306260d82001c01300ae004c0378147002601bc084853f000609043d880c503360504349869111ea0de487186ad02f6162420b86b1032505060098109048205020cdc241062e11ec29f866b215e220c38a819305a21a441bc82ed025d0316009806f021209043d8847b000617540a788f51bee1f8c062414f8482175427a847b0a7e0e941d690a5029e42440cd414f8cd61fec72580f3034a053a0cdc66b0326095417886950b5e1652087c8f521c6043a0bec4f3098e170209ac4f30baa1c841d482e5021f37dc65e4109802601bc06e800316ee0aec1bc834f154a32746478a03192903760d484d501ba066c3f140bf8866174405f909d074a428a082c2c504cd02e621983a9018a37dc5d58d78813710e415a406f80060e72030c5a90355000e009813d072a004c6b18153026e18ac09e86eb17ce06c400180610d5a465470f834f06ce41ec0da8761039610c44898915120a246c81e8a028007358c0a981371ac2165c09e86eb21962f9c333847b0e1e0c5c1bc834f00ee000c2e186930a9214dc0378501086226044c284ef0942177c4d6400380ee0d3c18b80ad08f604dc31584b106e61a545578cb90a5a44641998109039605dc02281e10dfa45e40ff8003020a0ef40be903d021d000e0cf81370006026c05c81350632246a05cc42b0172192c4ee41ff9396272428489d28363004c09e86eb0baa13d40a990cb17ce358c23d870f0a3a10d429b853300ee0c02039c4c700e5061629e83d282bf137c6c6813710f221540ff8f7e82af08b40d84101830a) (ReplayFast.packedGroup 6 0x13417c818d052223da026c073049500fe01880130006155438a90cb027a175c0f58369060500f62f182b28063004c53d401f83ea260a009c09b000500360068c89002619246428c4f0b96007c0d784ee803f33bc5a48bf51a060cf439140139996268c64f8ccd0b9613ba006c00d193606bc0098c58801b00342478c6f035e312c009c5cb0191003665f832907c61a32000c001001a04f45a1400d801a0b0c0018c430002004c00f8e6f04ee16a200fc66d0586310c11785d70b4607ac00ac2ff16820bea009c00d058600c400080130cd6091c0f782ff03ca0bea009c00d0006310c2d486670cf6000c0068c430b5201cc2a1801f0002004c72e89eb07c20d0403e803d0281004e001800d188601cc161822f0a8600c400f90ff027616a433384dd0e2a0da40608148801b00343358001002639845a140138002005400984d116850056006866b002a39840008b42802b005400686eb09b50056009800113d62d0a006c0130002000c2eb8015001a19b40aa8b73007e0b144f78b4302aa13440cb400d80022d0c333867b0026199c02b8003002a175c006803f0abe08d406c88b114610036001804d0522000c000801300ae092c0a885d70abe0db4006404d8e4a004c0c6818f0002000c00a804d0bae13fc1b48067142202e4027841c80cf175c8cb869480af01340018013002a220c05f80030002004c00a804d1106015c0c988310e25015e3928013031e000419d84b1000600540268883073e0da465c80570042019c054824b0395019e508819f02460c4c15440578006004c00a804d0cce035c11a824b06050136865804d1ac1013e18989df0a062782026c0130cce00e400180150bae01346e4855f01b222c451880010026199c0018015009a372406c8039031e12c41ab872502a204fc45885d70abe013c177829106a2072c51480dd14361a9c0cf850a809f199c125836d05f5013601c8541007e15340a6818f031a047401b4039874a0eb406c40158bae01bc4f585a900ae33d401b8117117a05346d88161032e20942ac401394f6000600182a700060004027803900ee013c00980010006020c37585d7010a23d40bd815502ce1bac00a88b103a1005611a85d70a7e15642b1847f006e019c071804d21f203c41968d470af20054134820d21f6269c0a2408591061bac38a81d08107000409b80770a7e1bac02780130cda000c2eb84e500c223d411a806708a60efc255815b10c5018627284c10cda000c2eb8d4d215e018413982350aaa1be401b875f077e18bc17784aa80ef013c00080030072013c00980010006175c125804d00ee43240aa85a9020233ac09d8a3080ef000c2eb804f0002020c03e837900ee2032041c1370bae092c11a85f717ba02d403f80d10646020c08382cb1615020e74a81831f0101fe21d80e902ed019e40d8037113636c4082404f80260004001804f0dd6019c13c8155009e01fc027853f1b921bac2eb88f50106114c1df88b101fe42340e840838bae14fc6e4881b013e1a441488cbc80ff14fc6e483a5010a2022033c0030a7e372426084e500fa09cc03382c3048e0f9c716849f0bf63912033c53f21f2027c01b8643077e1a945958df8809f013c86480a30b52310c355881b16e5013e02785a909ca1aac01980b6809f19b42eb90cb014601f401a8543058601cc02787e51c660bfc03b82f6809f0ff4201909300ee005a01ac24b0612218a009c001000600d400980399cba01ca009c0350006004c375853f0cd600042eb8db909b600e402788b100ce23d40bd801300021bac26d80351b72000c2eb818a80cf19ac1c5838d032e01842aa8d5105e20bbc00b839080c310ec07a871500c1013e00185d7009e382c4f780f311ea05ec139404f8876000c2eb804f046a23d407a805300c305d4033404f806e05340cb403989b636e409b806100fe00146ed81430f4233b43d587ad0d760f74192843b01d209f40ca810b1f1900d6009853f0cd61bac00080031b72136c01a8039009e08bc16180730e2a09cc0a4404f8002004c01a86eb09b6000c2eb853f1b7200e44f78dc9006e0e9435581ad02f6067201cc53f0cd605340e6817b0e2a250201ac6eb09b636e429f80031b9219ac03e82730072206c0ea80348073018409b83e906f61aac2cb8515009e02740d98f8f1e16020c0bf80d3079500d637584db1b7214fc0018dc900fa09cc436803701f603dc28a804f069e06cc00280cc804b01cc2eb8024802700e400080030026150445880350b5242f40bd81d0806b000400980030bae042401a817b0a2a13fc34a81af04fd00d601080350bae079a084c0130a82000c2eb83a50abe05ec00185d7002615041d2855f0072000445890cb032614541f48167050a063c14885fb035e03447b3842d1e2503762828218802700e400080030bae004c2d480dd02020ec470780d6820316a462185d7046a23d402c8bdc81bb16a426d85d7016e05341fc826a816f310c01b82350e81004e01c80010006199c05b80d7003e08d41bc80dd069e175c125843b0abe0fb45ee803f034604fc0bb8cb907c60424080885d191231ac6278179002504266378c8520d6326a080c42716a6285c625828718b103762eb801f046a0164460880c81af0ec406e40b78cce000c05180b7027600c406b40a38bae007c11a80a317b902de33380031036)))) (q (q (ReplayFast.packedGroup 6 0xce42488d31032014415c88c2801b00045ff8023011603b40498013001a191c15081b70ca6239414a8731013221842ef89e6801b220442488d31032240c1ad88e0800b000c00080c3017a343c00681552192051c7dc87df004a368c002400d8002022c00d808f005a0034153813d047200cc52c8b9d01ea22ec440884911fa2064416809704de08b47a840338002030c05e8d0f003600b41538239006604f408680890fe6008c01d81b7104e0c6c59d403b9102212446988191186055c4164033827a000406180bd003603b407a851d211a00ec022400d8002000c5ff8023018600346b18a59053200cc0db803f008601362e190650025010e0538023015619d43d28b7706e900fe430804313cd0036000800d007e006c05e80230186343c044804c80a3236c480404d8b52423426d8a9a807f030c28d85f9005e01ec05e8d0f004603b41eb806b0b521fb2006c001000602f401180910116006c6b090cb13d612c4846844301ce175c16a83790aaa0d3c203800c806700ac00d813b0bfe022c04688491206230c36483c310310096061828a8007000401280030063301c156402594f6000e00080030dd6001c00a4003800e00040018015802a0c9418d87d8802b1fe418c8848800b00bc1958e108007001400080bd0036030c687808d011600ac016813d1ac2432c111813901ce175c5ee854d039e000a009cb4b0142171c47d40038002000c17b8378800b000406180bd1a1e344c37b8003817a006c354808b0056023409981728003000400280030066001c00980311c85000e0028003000214fc0b486e8800b000400182bd0cda001c374907b0029000e00080050006004c0198e43004a00c61889062804b001400082bd0026390c471838f05a50016000800521a21ba415e90cf02320d1c333810d002700040018033055d0016000803300a2004c081800700ae00940028821009a00c433a87a50ea60892018c0cb06421b0c4138c2a804b015c0008033004a014411580311ce200fc63240578002001c019802500a2387c009823100620af409483370c62015c10581db00c21f540ef4061800e04a40ed800505ba138c28a868304121a1c57980cf0d42173c0408321151d015e11882bd02520cdc31880070066015c3ea82ae80af001c059812900c101460098001004a08dc11880310066018c0288057022a04944df83a50b52048400080250462004c018806300a2001c1148005020636e433a87a50f461d4c830824b044a0c846138c2b18461f9c0eb4057800a001c08182bd14de12dc270919503b633b43d28753064201e44b1840d12c90146000803100260094118823700c6001c081803300a2045409289bf074a16a470b81211ce202cc1e08db905260f3402b85c90e6d01460038103057a0cfc53784e1232a18c40288245055d018e2ea82bd025213e41138336806b018c01a40619ce20ecc16e84e3078e173c0308063863e260a030c971016237d41dc405799aa338c6678cc5147e445c32b820080a30f6403c89a9137a267c1bb8970809b0c845d4403f8c92315c5138ae9154900e66718e71147e329488b8ab903b22ba41888d82806b0fbc60d403384661ba2018c0010026199c01882bd067e0e1c37440318cce0af452a90cf066e08c437440258dd20002009d0cf0001000e0038001800200c46b180131685000601a8001021a00e40128003007e175c019815502c2000485e8235188619b403083bf0f0900e601a8b43004a00cc001803f18862dcc3218035000243042eb815502c2156433690bd046a03641c58039073e0a9c7088501211612c4115815501fe44fc0c981c902060d3c02680510d66347c6948d091dea27c4692405183da32d2026c04d00a214a43b987770e2e1d4c35d846305ea09640778609000a1812028c175084e00143e18c9a809b315c0028050807f00d400185d7007e168402b85f3006a000c0008025006614fc0398235168605543368061077e0df40264061903600dc44d845517e205ec8b64057807e00940008033006a000c38a8555073e16842b190c10cda07441268103023e015c50083b101ea0efc738817501fa14040308cb517f234a46678b4d0b960dc2030cb770a521dcc3a98463165a0afc0b88ca480af175c05284fd062a1a5201fc001006a098a019c003007e310c01a8e6f054e00942eb80010d9a00cc29f855900ae10ec033827121f204b403040578bae14fc2ac8747043900ce01f8003188600d473782a7004a040403184e5098200cc01b86ab0876019c8559052807f000c01a8e6f004a175c000810d0b5214fc01f85f3046a465402b843b00ce01bc13884e5098243e478381391f1a05fc00f406f800600042eb8025006a39bc086803f0be608d402b80730b5214fc27d82f3023600dc1df916717f5019e074832502e9015e40182a5088500fe01a8001000604342d4853f004a15546a6803f01ea10ec0ba827121f204b472e8060807f175c27e872109ca13048814035804a19b433c8025219229ec01f85a3004a000c0398034809f2d4c58b404d88a6219a01fca7b004a0004111800306fa155401f90af21ba168c72e90cb0aee35342a5813d1f320de4348824b05ee10c403f403f89fa0d62012c01316861bac0098b431ac20004131813d004a004c11d40258002098c01880030002199c01f867b004a) (q (ReplayFast.packedGroup 6 0x122028c4330ba237dc84c404d95660004873830b048631040e280de8093174c202402b80022e3a00fc001009a252c0268049121e00ac00f804d12e9007e00684f50cf218c40b5400d809a0034003801e80570144026802900560a9c0014051809a248c02e868300ae08ac026830700a219e41c0893280a30144026800d000e251202bc09707d2015c574405d86160c1c0268001128e001c2514057809200040568d911af6096c13290f1232a356a028c671001a001c338804f809a007a025c00700950136025800700022942025c001082901260008049082900ae000802a80930de452c80491a0a07e43eb800280930de452c800101c2031c06d89d503e21f4421f40478b423c0429f8047001d00ae4a4802a808f05ec2874045859e35d201fc5d10b4e38c2004c6390bae002435590bd0ab21c54851800f9ada000487840098012003c1178282801f00248e9863d0c7218c431d8033074a1c546b740098c72372400785d7050a00fc14b88dd0012100438a80171ada08f4136821301d601141a78db3079e083c04a8e47041a16d414e80650b7501160988210807f003c6fb85550d22003c1f485d70e3e103c3e783c922860a7c0dd82e304a2406c11e80690842011c14e85930421003e2eb80a5001e1e043e880f111ce444431c831500ea17a42ac400f801e1f445b58862801f024405e8a59054e110c007403d846633ac095805d1aa500ee01e803b187900f60038b4f00020c1c5d8403b800206e2019c55f0d1e1912017c0070009009601780e5013d000e01f800700060094001803f000e008a001cdeb007e001c000800315b600cc2cb803b162629444998045162241b458d85e3007a181c53282750e0e2c2201ec007007a1e4a022c03f000e000c0008a51126643240188adb0076001c5898b1b1ebe1f2401ec4890afe2c52001c0030062432402140039bd6000a013c001060e2e1a001c03b00660c1c18c8597000232e44a58b891722178c01e87c70f961aec3038a790bae011433d863100062e1c42f87c5004e27cc5c08b7f0696172c81440038bc6095c5bf800307562e02022c5e309b2135c5c38b8104ae000a01ecde90a122e12019c03d0066010e0008319060e252a01ec033007e001c0008adb061a24ca019c03f0cf2199401886330cfe12c485c800700762b44439803316362c4c5858b110bc601b415987eb009d00ce4398ad10cf2199401886330cfe12c485c8001007600cc2eb8559073e00f46b5875120c20c1c5c88b891ebe2e1a01ec001060e2e02019c03f000e2b441f688730cf21994018864d217200ec0198c6718be317454b85e30a0e17341a480708067001c56883ed10e619e433280310c6619fc25890b9008600cc2e185cd0ab22a7c54e839f007900ce85c86790cca00c4439800715a20fb4021803305923202019c6790cca00c485c864d10e6001c56883ed0086178c1648a9d069200ca021c44700022e446488aa7056e17341a4879b192d00fe01f804300020c4c1838b6e80872bd4000830b15b500fe000803f0086105419a8b8f055e00045c3803b0bae356411082330e2a10ec5bf8f69034e0112021c001007e2dbc01d8415066a2e3c26c906d172219fc32686630b2e2e241db85e314f20d54166403f8616000420a8335183600ec01f8c1300862a2c2eb8d59044208cc605843b1ed2069c38a8045884e05da021c001066a306c20a804509a200c433080431bd63052021c0431839011600083351836307432d8e63182a010e2f1859b183a0004303878f20c20ce4275403f80020cd460d8415197213646f58c1d0cfe19ec60a85970c6e178c8dd83b715161a1c30385cd0f2240a44158c0c807700045c6803b1832001c1838b16807700ec1828b168077001c60c800106162e32019c1af00e100c60188b0d00020c1c5c140318002001c607830b170500ae496830b1261009618d80138002004a011cb19061e00560008ada80272e3c1838b188023323c64e85e719290036000836a800b000419a4003888e195c28384b310860acc28587c70f921f343a9848707ba2154246852b0092012c1da80868003000404880c30006005c1b680070002000c348808b011a003400290c903a60092002c001000a0052006c0010186000c0488691017a022c015801b011e023428e800d0022296414c853702761f3c8cb83db211a16b440740118002000c05e801b211a030c28e8091011a09fc2db85bc800b00040018091017a006c002908d1ad9003600080030c7a18c401581ef002a0016000802d0dd6092a001c001000600c4003800380060004006813d00090036000800316c9001605d85648007000c00286eb001a051c00980010022008c05e801b211a09341bc834f115206dc2d9803306362112019c5df11410096000801b017a42340a38013005604ec0e84013804a0002006c00100060014008800d14b2004c02686eb004600cc0db803f104e0c6c2b540338bf600ac00d813b0116023442488fd1202206448188c30bbe0f0a009c011017a03b421f81a88023006c01682a711f1003600180050dd6003429f866b000200bc2fd80111806427c1bc90a521d5004600180050dd60004006808917fe008c015801b027600cc0db80110026209c43086dd13cd00462fd853f0cd602f4017802b00361754008908d214a136c09781990b29) (ReplayFast.packedGroup 5 0x135400484d9099e174400786330ab6156401283b1002e0cd470b8e71073e08ac258810d168600f40598ab3015e0042007c0090ba2006c26a801d0ab6156401283b1001e005e00382a721c5003e2e8801d0ab2002400d84d5215e1e7c2ad875f099e136400c800f002e1914086804503262d0c00485d10ab242bc01e82bd11fe0592007c5d1003a1564004801b09aa00941d8879f0ab61d7c26784d90032043400786450be203e200ec01b09aa00242e8801d19d6150c030801d0a861504002801b09b2377400d84d911521c9c58c401d805a007401085d10ac2016c1bc801b099e00640c9800106c500b600d84d9004217442b082371685008631c85d11c02006c26c853f0012017c07a80590a82135470585430032064c392824b01aa289a00dc01b0016008429a84f3003200240168e191c160672016c01b003206fa012c6e30ab5006e00485d1001614d427984f70032006c2ac867f004a00bc2e8801b0ab20e7c005853509e6002427b8539084a00647388025007a31945138c57154a19241e240259106067200dc00b0a6a13dc00484f30ba233ac00c86330a82150c33e86e5033a00dc6ba802f1151006600580090ba21c3c00c817b0ab6386431c86410c66014c37a86f8803305ec30e800b0e1e14e40c882d70012169c07a80128023293401c400b8012459c012804903f2005c005852d0f65002e00d802d0b42006400580110012140430e803f0a7613cc70b80468093006428e40478076325462b818518f9006e00c800b003600b401285d1054e01240238766809300248b381f9002e0094153805c808f43145a1402d8032002c0049167003607e400b8deb0bfe015a012c02500320312012c37900021efa00dcbbd018d006600581110012459c005801b003213342e880250ece165c01f80490075009630e85d1004a18e48424025887200248b385d10ab644fc0079084803319a4721853f1e02168400485d1008e00945d28cf50031009602f853f07621d7c72e90e30662009200dc5130fd1002e0049167009a1334005801b180e2d0a00dc00922ce013426682ad00170434153808b003600b400382390016238445d88fd109220640fe882c809b030c28e40118022030c28e80110012459c2ed85d1009a168402380510c3d0136266801b005a002402680f5000a01860038d5e809b23cc48185e711f90126026802a8023176c2e880610c3e168401f804900ae0042030c0490a5e1b6202ec52f0f66472202bc5a71c3a014659e86d8809300248b3801703f21f5c1b6403f85560012019c00117710026219803f021a10cc27a85d100a21a54113863b0c7218f40048033220a))) (q (ReplayFast.packedGroup 4 0x3e00085a50b4e19fc1278369002d0036006800f00260c6c0114013801a003c009400d8036003400c84d10037004c187800104290066000801b042a0064009401b80320c1c1878b188033006400084d906d2006c00b8b39060e2e6c2828509172d005e00e825b04a6005c80c401da06a0984132900102f63b6a00dd0b90002093a00cc01b060e2c3c0038019003700045c240198616304200bc17b00a9004602780070069003e33f800d8b4e000a005c007126500261638001000600142e8831b060e004c02180270b4e19fc33c8e2915a22e44258863300622e0471088710eb9001600680050012001c58a831b001900260078009001a16842cb800b002e004400c834d0696000486a82a704050066342800103ba19544e2400b801612c429c861d001d005e017800c8023003c2d3810d001216842cb8a170b8e28a450e8a2107a2037c121800113e5003600785a70022168401d8597001a000464a85c718fa0f440208b8e801b004400785a70b4200ec2cb8009197600340038c210056179c32f823f1b8100360068009001e169c6528649196211242d0803b002232ec2f3853d0cae39c42cb8b2500022e5412182b70409004600785a70022001c00090e68023003c2d3803316b1003600785a7001613cc29a84d50019003e00f80010036) (q (ReplayFast.packedGroup 2 0x3c60e8e5b18250006003800500260c3c186830b0002004427389690b4a169c33c824f005219944b989650a0e47240b1836f0a360b6a003c013061a002400580070019004e00a802b064200045b780070025005600b80011722005400140178096004a00ac0050b4e2e1c71480310a0e003a009c0090029) (ReplayFast.packedGroup 0 0x18013061600041878007183500060008007000a004c18585a71c52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36358 : (runProg 6 (evenMask 217) (s36358,get4 s36358 0) p36358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h88 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s36358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4068 u93 93),Z7498,(R u1 Z3 1)⟩,⟨Z774,(R Z4968 u93 93),Z774,Z774⟩,⟨Z1963,(R (R Z5580 u93 93) u127 127),Z1963,Z1963⟩,⟨Z2878,Z6356,Z2878,Z2878⟩⟩,⟨⟨Z194,(R Z4416 u93 93),Z194,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5230 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2194,(R (R Z5688 u36 36) u100 100),Z2194,Z2194⟩,⟨Z3124,Z6718,Z3124,Z3124⟩⟩,⟨⟨Z436,Z4724,Z436,Z436⟩,⟨(R Z1392 u92 92),(R Z5348 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z5816 u127 127),Z2401,Z2401⟩,⟨Z3472,Z6869,Z3472,Z3472⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4846 u36 36) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1672 1),(R (R Z5444 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6056,Z2655,Z2655⟩,⟨Z3801,(R Z7081 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4200 u93 93),Z7612,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z4997 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z5606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),Z6444,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z290,(R (R (R Z4500 u36 36) u100 100) u117 117),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R Z5713 u117 117),Z2232,Z2232⟩,⟨(R Z3233 u64 64),Z6758,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z478,Z4771,Z478,Z478⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5369 u117 117),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2459,(R Z5846 u127 127),Z2459,Z2459⟩,⟨Z3591,Z6889,Z3591,Z3591⟩⟩,⟨⟨Z603,(R Z4875 u127 127),Z603,Z603⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5485 u109 109),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u114 Z2693 114),Z6124,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3854,Z7202,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4296,Z7820,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),(R Z5020 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2080 u103 103),(R Z5648 u117 117),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2962 121),Z6588,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4576 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),(R Z5285 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z5754,Z2255,Z2255⟩,⟨Z3351,Z6793,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4795 u117 117),Z503,Z503⟩,⟨(R u62 Z1510 62),(R Z5392 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5898,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3663,Z6920,Z3663,Z3663⟩⟩,⟨⟨Z654,Z4922,Z654,Z654⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5514 u93 93),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2745,Z6216,Z2745,Z2745⟩,⟨Z3879,(R Z7299 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z87,(R Z4356 u117 117),Z87,Z87⟩,⟨(R u28 (R u20 Z985 20) 28),Z5193,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z2161 u46 46),(R (R (R Z5668 u36 36) u100 100) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3034 57),Z6668,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4644 u109 109),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1352,(R Z5323 u117 117),Z1352,Z1352⟩,⟨(R Z2292 u100 100),(R Z5787 u127 127),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3415,Z6820,Z3415,Z3415⟩⟩,⟨⟨Z543,Z4827,Z543,Z543⟩,⟨Z1577,(R Z5421 u93 93),Z1577,Z1577⟩,⟨(R (R u114 Z2612 114) u122 122),Z5996,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3722,Z7026,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z714 7),(R Z4944 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5550 u93 93) u127 127),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2828,Z6288,Z2828,Z2828⟩,⟨Z4000,(R Z7411 u80 80),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4080,Z7547,(R u1 Z7 1)⟩,⟨Z782,(R (R Z4975 u93 93) u117 117),Z782,Z782⟩,⟨Z1973,(R (R Z5586 u93 93) u127 127),Z1973,Z1973⟩,⟨(R (R Z2902 u24 24) u64 64),Z6384,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4424 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u24 24),(R (R Z5234 u93 93) u127 127),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2206,(R (R (R Z5692 u36 36) u100 100) u127 127),Z2206,Z2206⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6727,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z456,Z4736,Z456,Z456⟩,⟨(R u28 Z1398 28),(R (R Z5352 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2413,(R Z5821 u109 109),Z2413,Z2413⟩,⟨Z3509,Z6875,Z3509,Z3509⟩⟩,⟨⟨(R u28 Z566 28),Z4857,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1678 1),(R (R Z5449 u36 36) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,Z6076,Z2659,Z2659⟩,⟨Z3820,Z7147,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4228,Z7622,(R u65 Z27 65)⟩,⟨Z859,(R (R (R Z5001 u36 36) u100 100) u127 127),Z859,Z859⟩,⟨Z2050,Z5615,Z2050,Z2050⟩,⟨(R u57 Z2943 57),Z6468,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z295,(R (R Z4508 u36 36) u100 100),Z295,Z295⟩,⟨(R u88 Z1224 88),Z5258,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2238,(R Z5717 u109 109),Z2238,Z2238⟩,⟨Z3318,Z6762,Z3318,Z3318⟩⟩,⟨⟨Z482,Z4781,Z482,Z482⟩,⟨Z1449,Z5373,Z1449,Z1449⟩,⟨(R (R Z2475 u46 46) u64 64),Z5850,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,Z6895,Z3610,Z3610⟩⟩,⟨⟨Z615,Z4887,Z615,Z615⟩,⟨(R u114 Z1755 114),Z5492,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6148,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3861,Z7266,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4308,Z7831,(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5031 u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),(R (R Z5653 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6604,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,Z4595,Z334,Z334⟩,⟨(R u28 Z1300 28),(R Z5294 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2271,(R Z5766 u109 109),Z2271,Z2271⟩,⟨Z3359,Z6801,Z3359,Z3359⟩⟩,⟨⟨Z518,Z4800,Z518,Z518⟩,⟨(R u62 Z1518 62),Z5398,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u114 Z2587 114),Z5930,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3689,(R Z6933 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z678 u46 46),Z4928,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1871,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6232,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3883,(R Z7303 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨Z2167,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2167,Z2167⟩,⟨(R u121 Z3058 121),Z6688,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4660 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1360,(R Z5333 u93 93),Z1360,Z1360⟩,⟨Z2310,(R Z5793 u109 109),Z2310,Z2310⟩,⟨Z3427,Z6828,Z3427,Z3427⟩⟩,⟨⟨Z547,Z4831,Z547,Z547⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5428 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2623,Z6012,Z2623,Z2623⟩,⟨Z3738,(R Z7038 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z722 7),Z4949,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R (R Z5558 u93 93) u127 127),Z1924,Z1924⟩,⟨Z2837,(R Z6304 u80 80),Z2837,Z2837⟩,⟨Z4014,(R Z7418 u80 80),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4093,Z7558,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z4979 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2910,Z6404,Z2910,Z2910⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4474 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1114 88),Z5245,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2217,(R (R (R Z5701 u36 36) u100 100) u127 127),Z2217,Z2217⟩,⟨(R u126 Z3198 126),(R Z6733 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z464,Z4740,Z464,Z464⟩,⟨(R u28 Z1404 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2427,(R (R Z5831 u109 109) u127 127),Z2427,Z2427⟩,⟨Z3522,Z6881,Z3522,Z3522⟩⟩,⟨⟨Z587,Z4865,Z587,Z587⟩,⟨(R u65 Z1695 65),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z6093,Z2663,Z2663⟩,⟨Z3827,Z7168,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4254,Z7628,(R u65 Z31 65)⟩,⟨(R u114 Z899 114),Z5009,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z2055 u36 36),Z5623,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2954 121),Z6480,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4524 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),Z5265,(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨Z2242,(R Z5730 u109 109),Z2242,Z2242⟩,⟨Z3322,Z6767,Z3322,Z3322⟩⟩,⟨⟨Z486,Z4786,Z486,Z486⟩,⟨Z1461,(R Z5378 u117 117),Z1461,Z1461⟩,⟨Z2485,(R (R Z5865 u117 117) u127 127),Z2485,Z2485⟩,⟨Z3632,Z6899,Z3632,Z3632⟩⟩,⟨⟨Z623,(R Z4897 u127 127),Z623,Z623⟩,⟨(R Z1760 u100 100),Z5501,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2731,Z6172,Z2731,Z2731⟩,⟨Z3866,Z7283,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4320,Z7843,(R u65 Z64 65)⟩,⟨(R Z969 u87 87),(R Z5038 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2119 121),(R (R Z5658 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4606 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5309 u117 117) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2278,(R Z5779 u117 117),Z2278,Z2278⟩,⟨Z3376,Z6806,Z3376,Z3376⟩⟩,⟨⟨Z525,Z4811,Z525,Z525⟩,⟨Z1554,(R Z5413 u117 117),Z1554,Z1554⟩,⟨(R u114 Z2596 114),Z5960,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3707,Z6947,Z3707,Z3707⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4935,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1879,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1879,Z1879⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6248,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,⟨(R Z3918 u93 93),Z7324,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z5205,Z1034,Z1034⟩,⟨Z2177,(R (R Z5678 u36 36) u100 100),Z2177,Z2177⟩,⟨Z3071,Z6704,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4700,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5338 u93 93),Z1384,Z1384⟩,⟨(R Z2320 u46 46),(R Z5798 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3443,Z6858,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z552 28),Z4836,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5434,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2635,Z6028,Z2635,Z2635⟩,⟨Z3758,Z7062,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z745 71),Z4953,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R (R Z5564 u93 93) u109 109),Z1931,Z1931⟩,⟨Z2848,(R Z6328 u80 80),Z2848,Z2848⟩,⟨(R Z4034 u117 117),(R Z7428 u80 80),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,Z7564,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z4992 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u88 Z2917 88),Z6428,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨Z268,(R (R (R Z4484 u36 36) u100 100) u109 109),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R Z5249 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2223,(R (R Z5705 u36 36) u100 100),Z2223,Z2223⟩,⟨Z3229,(R Z6749 u80 80),Z3229,Z3229⟩⟩,⟨⟨Z472,Z4749,Z472,Z472⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5361 u36 36) u100 100),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R Z5836 u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3570,Z6885,Z3570,Z3570⟩⟩,⟨⟨(R Z596 u92 92),Z4869,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1703 65),(R Z5477 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z6108,Z2671,Z2671⟩,⟨Z3831,(R Z7197 u80 80),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z35,Z4272,Z7682,Z35⟩,⟨(R Z911 u84 84),(R Z5013 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2076,(R Z5634 u117 117),Z2076,Z2076⟩,⟨(R u121 Z2958 121),Z6572,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4544,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z5747 u117 117),Z2248,Z2248⟩,⟨Z3328,(R Z6789 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z490,Z4790,Z490,Z490⟩,⟨Z1472,(R Z5382 u109 109),Z1472,Z1472⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5869 u117 117),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3645,Z6912,Z3645,Z3645⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4901,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1788 u36 36),(R Z5508 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2740,Z6188,Z2740,Z2740⟩,⟨Z3875,Z7290,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u109 109),Z7849,(R u65 Z68 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5050 u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2136,(R (R (R Z5662 u36 36) u100 100) u127 127),Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z6652,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4630 u109 109),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨Z2287,(R Z5783 u117 117),Z2287,Z2287⟩,⟨Z3386,Z6814,Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z4819 u93 93),Z535,Z535⟩,⟨Z1560,(R Z5417 u127 127),Z1560,Z1560⟩,⟨(R (R u114 Z2607 114) u122 122),Z5976,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩,⟨⟨Z705,(R (R Z4940 u36 36) u100 100),Z705,Z705⟩,⟨Z1894,(R Z5535 u93 93),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6272,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3988,Z7392,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4404 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1047,(R (R Z5210 u36 36) u100 100),Z1047,Z1047⟩,⟨(R Z2186 u122 122),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6714,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4708 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1388 u92 92),Z5343,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2391 126),(R Z5810 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,Z6865,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4840 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5439 u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2646,(R Z6044 u80 80),Z2646,Z2646⟩,⟨Z3762,(R Z7069 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z751 71),Z4961,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1951,(R Z5570 u93 93),Z1951,Z1951⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z6340 u80 80),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z4044,Z7489,Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4074 u36 36) u100 100),Z7499,(R u1 Z4 1)⟩,⟨Z777,(R (R Z4971 u93 93) u109 109),Z777,Z777⟩,⟨Z1968,(R (R Z5581 u93 93) u117 117),Z1968,Z1968⟩,⟨Z2881,Z6368,Z2881,Z2881⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4418 u93 93) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2196,(R (R (R Z5689 u36 36) u100 100) u117 117),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6723,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z440,(R Z4732 u127 127),Z440,Z440⟩,⟨Z1393,Z5349,Z1393,Z1393⟩,⟨Z2402,(R Z5818 u109 109),Z2402,Z2402⟩,⟨Z3501,Z6870,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4847 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1674 1),(R (R Z5445 u36 36) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,Z6065,Z2656,Z2656⟩,⟨Z3803,Z7094,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4208 u36 36) u100 100),Z7615,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z5608,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6448,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R (R Z4502 u36 36) u100 100),Z292,Z292⟩,⟨(R u7 Z1149 7),(R (R Z5255 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z5714,Z2233,Z2233⟩,⟨(R Z3234 u64 64),Z6759,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z479,(R (R Z4772 u36 36) u100 100),Z479,Z479⟩,⟨(R u28 Z1413 28),Z5370,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2461,(R Z5847 u117 117),Z2461,Z2461⟩,⟨Z3595,Z6892,Z3595,Z3595⟩⟩,⟨⟨Z605,(R Z4876 u109 109),Z605,Z605⟩,⟨Z1743,(R Z5486 u109 109),Z1743,Z1743⟩,⟨(R u114 Z2694 114),Z6136,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3858,Z7224,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4300 u117 117),Z7822,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z5021 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5649 u117 117) u127 127),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4584,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z5287 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z5756,Z2258,Z2258⟩,⟨Z3352,Z6794,Z3352,Z3352⟩⟩,⟨⟨Z514,Z4796,Z514,Z514⟩,⟨(R u62 Z1513 62),(R (R Z5393 u109 109) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5902,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3666,Z6926,Z3666,Z3666⟩⟩,⟨⟨Z655,Z4924,Z655,Z655⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5517 u93 93) u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2772,Z6220,Z2772,Z2772⟩,⟨Z3880,(R Z7300 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z986 20),Z5195,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2162 u46 46),(R (R Z5669 u36 36) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3046 121),Z6672,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R Z4646 u109 109) u127 127),Z387,Z387⟩,⟨Z1353,Z5325,Z1353,Z1353⟩,⟨(R Z2293 u100 100),(R Z5788 u127 127),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3422,Z6822,Z3422,Z3422⟩⟩,⟨⟨Z544,Z4828,Z544,Z544⟩,⟨Z1578,(R (R Z5423 u93 93) u109 109),Z1578,Z1578⟩,⟨Z2613,Z6000,Z2613,Z2613⟩,⟨Z3733,Z7030,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z716 7),Z4945,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5551 u93 93) u109 109),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2830,Z6292,Z2830,Z2830⟩,⟨(R (R Z4002 u36 36) u100 100),(R Z7415 u80 80),(R (R Z4002 u36 36) u100 100),(R (R Z4002 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4082,Z7551,(R u1 Z12 1)⟩,⟨Z783,(R Z4976 u93 93),Z783,Z783⟩,⟨Z1974,(R (R Z5587 u36 36) u100 100),Z1974,Z1974⟩,⟨(R (R Z2903 u24 24) u64 64),Z6392,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u24 24),(R (R Z5235 u36 36) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2207,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2207,Z2207⟩,⟨(R u62 Z3192 62),Z6729,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z459,(R Z4737 u93 93),Z459,Z459⟩,⟨(R u28 (R u20 Z1399 20) 28),(R (R Z5353 u36 36) u100 100),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2423,(R (R Z5822 u109 109) u127 127),Z2423,Z2423⟩,⟨Z3515,Z6878,Z3515,Z3515⟩⟩,⟨⟨Z574,(R Z4860 u109 109),Z574,Z574⟩,⟨(R u65 Z1689 65),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6080,Z2660,Z2660⟩,⟨Z3823,Z7158,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),Z7624,(R u65 Z28 65)⟩,⟨Z864,Z5005,Z864,Z864⟩,⟨(R Z2052 u36 36),(R Z5616 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2945 57),Z6472,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R (R (R Z4510 u36 36) u100 100) u127 127),Z296,Z296⟩,⟨(R u88 Z1228 88),(R Z5260 u109 109),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2239,(R Z5724 u127 127),Z2239,Z2239⟩,⟨Z3319,(R Z6764 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z483,Z4782,Z483,Z483⟩,⟨Z1450,(R Z5374 u109 109),Z1450,Z1450⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5851 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,Z6896,Z3611,Z3611⟩⟩,⟨⟨Z618,(R Z4888 u127 127),Z618,Z618⟩,⟨Z1756,(R Z5493 u127 127),Z1756,Z1756⟩,⟨Z2722,Z6152,Z2722,Z2722⟩,⟨Z3862,Z7267,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4312 u127 127),Z7834,(R u1 Z45 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5032 u109 109) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R (R Z5654 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6612,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1302 28),Z5296,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2272,Z5769,Z2272,Z2272⟩,⟨Z3372,Z6803,Z3372,Z3372⟩⟩,⟨⟨Z519,(R (R Z4801 u36 36) u100 100),Z519,Z519⟩,⟨(R u62 Z1519 62),(R Z5399 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u114 Z2589 114),Z5942,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3690,(R Z6934 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z683,(R Z4929 u109 109),Z683,Z683⟩,⟨Z1873,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1873,Z1873⟩,⟨(R u62 Z2786 62),(R Z6236 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3884,(R Z7304 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z2171,(R (R Z5673 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6689,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4668,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,(R Z5335 u93 93),Z1378,Z1378⟩,⟨Z2313,(R Z5794 u109 109),Z2313,Z2313⟩,⟨Z3428,Z6850,Z3428,Z3428⟩⟩,⟨⟨Z548,Z4833,Z548,Z548⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5429 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2629,Z6016,Z2629,Z2629⟩,⟨Z3739,Z7054,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z723 7),Z4950,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R (R Z5559 u93 93) u109 109),Z1925,Z1925⟩,⟨Z2839,(R Z6316 u80 80),Z2839,Z2839⟩,⟨(R Z4020 u109 109),(R Z7420 u80 80),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,Z7560,(R u1 Z16 1)⟩,⟨(R u1 Z828 1),Z4981,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1984 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u88 Z2911 88),Z6416,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z247,(R (R Z4476 u36 36) u100 100),Z247,Z247⟩,⟨(R u88 Z1115 88),(R Z5246 u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2219,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2219,Z2219⟩,⟨(R u126 Z3207 126),Z6744,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z467,Z4746,Z467,Z467⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5358 u36 36) u100 100),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2434,(R (R Z5832 u109 109) u117 117),Z2434,Z2434⟩,⟨Z3524,Z6882,Z3524,Z3524⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4866,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1698 65),(R Z5460 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z6095,Z2664,Z2664⟩,⟨Z3828,Z7175,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u93 93),Z7629,(R u65 Z32 65)⟩,⟨(R u114 Z908 114),Z5010,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2070,(R Z5624 u127 127),Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4528,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 (R (R Z1233 u84 84) u87 87) 88),Z5266,(R u88 (R (R Z1233 u84 84) u87 87) 88),(R u88 (R (R Z1233 u84 84) u87 87) 88)⟩,⟨Z2243,(R Z5734 u117 117),Z2243,Z2243⟩,⟨Z3323,(R Z6779 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z487,(R (R Z4787 u36 36) u100 100),Z487,Z487⟩,⟨Z1464,Z5379,Z1464,Z1464⟩,⟨Z2491,Z5866,Z2491,Z2491⟩,⟨Z3633,Z6900,Z3633,Z3633⟩⟩,⟨⟨Z625,(R Z4898 u117 117),Z625,Z625⟩,⟨Z1765,(R Z5502 u127 127),Z1765,Z1765⟩,⟨Z2732,(R Z6176 u80 80),Z2732,Z2732⟩,⟨Z3868,Z7284,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4322 u36 36) u100 100),Z7844,(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5040,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u121 Z2123 121),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z6640,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4616,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5310,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2280,Z5780,Z2280,Z2280⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨Z526,(R Z4812 u127 127),Z526,Z526⟩,⟨Z1555,(R (R Z5414 u117 117) u127 127),Z1555,Z1555⟩,⟨(R u114 Z2599 114),Z5964,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3708,Z6953,Z3708,Z3708⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4936 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1885,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6260,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3976,Z7326,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z141,(R Z4393 u93 93),Z141,Z141⟩,⟨Z1038,Z5206,Z1038,Z1038⟩,⟨Z2180,(R (R (R Z5679 u36 36) u100 100) u127 127),Z2180,Z2180⟩,⟨(R u28 Z3091 28),Z6708,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R (R Z5339 u93 93) u127 127),Z1385,Z1385⟩,⟨(R u126 Z2386 126),Z5799,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z6859,Z3445,Z3445⟩⟩,⟨⟨Z553,(R Z4837 u127 127),Z553,Z553⟩,⟨Z1606,(R Z5435 u109 109),Z1606,Z1606⟩,⟨Z2642,Z6032,Z2642,Z2642⟩,⟨Z3759,Z7064,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4954 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1937,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1937,Z1937⟩,⟨Z2850,(R Z6332 u80 80),Z2850,Z2850⟩,⟨(R Z4036 u117 117),(R Z7483 u80 80),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4118 u127 127),Z7574,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4993 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u88 Z2920 88),Z6432,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z269,(R (R Z4486 u36 36) u100 100),Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2224,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2224,Z2224⟩,⟨Z3230,Z6750,Z3230,Z3230⟩⟩,⟨⟨Z473,(R Z4750 u127 127),Z473,Z473⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5837 u109 109) u127 127),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3581,(R Z6886 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4871,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1704 65),(R Z5480 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2673 20),(R Z6112 u80 80),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3833,(R Z7198 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,Z7683,(R u1 Z36 1)⟩,⟨Z917,Z5016,Z917,Z917⟩,⟨(R (R Z2077 u100 100) u103 103),Z5636,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2959 121),Z6576,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5276 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,(R Z5748 u117 117),Z2249,Z2249⟩,⟨Z3335,(R Z6790 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z491,(R Z4791 u109 109),Z491,Z491⟩,⟨(R u62 Z1504 62),(R Z5386 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5871 u117 117) u127 127),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3647,(R Z6917 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4902 u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1790 u36 36),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2741,Z6200,Z2741,Z2741⟩,⟨Z3876,(R Z7293 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,Z7851,(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5051 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2151,(R (R Z5663 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z6656,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4632 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1346 28),(R (R Z5315 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2289 u100 100),(R Z5784 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3388,Z6815,Z3388,Z3388⟩⟩,⟨⟨Z538,(R (R Z4822 u93 93) u117 117),Z538,Z538⟩,⟨Z1566,(R Z5418 u93 93),Z1566,Z1566⟩,⟨(R (R u114 Z2608 114) u122 122),Z5977,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3715,Z7010,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z4941,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1895,(R (R Z5538 u93 93) u117 117),Z1895,Z1895⟩,⟨Z2825,Z6276,Z2825,Z2825⟩,⟨Z3990,Z7396,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4405 u93 93) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1049,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1049,Z1049⟩,⟨(R Z2187 u122 122),(R (R (R Z5684 u36 36) u100 100) u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6715,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4712 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1389 u92 92),(R Z5344 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),(R Z5812 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z6866,Z3469,Z3469⟩⟩,⟨⟨Z557,(R (R Z4842 u36 36) u100 100),Z557,Z557⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2647,Z6045,Z2647,Z2647⟩,⟨Z3763,(R Z7070 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R Z754 u80 80),(R Z4962 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1954,(R (R Z5571 u93 93) u127 127),Z1954,Z1954⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6344 u80 80),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4046 u127 127),Z7494,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4076 u36 36) u100 100),Z7500,(R u1 Z5 1)⟩,⟨Z779,(R Z4972 u93 93),Z779,Z779⟩,⟨Z1971,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1971,Z1971⟩,⟨(R Z2899 u64 64),Z6376,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4420 u93 93) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5232 u93 93),Z1076,Z1076⟩,⟨Z2198,(R (R Z5690 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6725,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z452,Z4734,Z452,Z452⟩,⟨(R u28 Z1395 28),Z5350,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2404,(R (R Z5819 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3503,Z6872,Z3503,Z3503⟩⟩,⟨⟨Z564,(R (R (R Z4848 u36 36) u100 100) u127 127),Z564,Z564⟩,⟨(R u1 Z1675 1),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,Z6068,Z2657,Z2657⟩,⟨Z3805,Z7112,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4216,Z7616,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z4999 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,(R Z5609 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6460,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R (R Z4504 u36 36) u100 100),Z293,Z293⟩,⟨(R u88 Z1222 88),(R (R Z5256 u36 36) u100 100),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2236,Z5715,Z2236,Z2236⟩,⟨(R Z3235 u64 64),Z6760,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z480,Z4779,Z480,Z480⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5371,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2463,(R Z5848 u117 117),Z2463,Z2463⟩,⟨Z3596,Z6893,Z3596,Z3596⟩⟩,⟨⟨Z606,(R Z4880 u109 109),Z606,Z606⟩,⟨(R u114 Z1744 114),(R (R Z5487 u109 109) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2697,Z6140,Z2697,Z2697⟩,⟨Z3859,Z7225,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4304,Z7824,(R u1 Z41 1)⟩,⟨Z943,Z5022,Z943,Z943⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u122 122),Z6596,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4590 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5288 u109 109) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z5759,Z2261,Z2261⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩,⟨⟨Z515,Z4797,Z515,Z515⟩,⟨(R u62 Z1515 62),(R Z5395 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2547 121),Z5906,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z6928,Z3672,Z3672⟩⟩,⟨⟨Z657,(R (R Z4925 u36 36) u100 100),Z657,Z657⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5519 u93 93),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u62 Z2774 62),Z6224,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3881,(R Z7301 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z5196 u36 36) u100 100),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2164,(R (R Z5670 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u121 Z3047 121),Z6680,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4648 u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R (R Z5328 u36 36) u93 93) u100 100),Z1358,Z1358⟩,⟨(R Z2294 u100 100),(R Z5791 u109 109),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3424,Z6825,Z3424,Z3424⟩⟩,⟨⟨Z545,Z4829,Z545,Z545⟩,⟨Z1579,(R Z5426 u93 93),Z1579,Z1579⟩,⟨Z2619,Z6004,Z2619,Z2619⟩,⟨Z3735,Z7031,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z719 7),Z4947,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5552 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2834,(R Z6296 u80 80),Z2834,Z2834⟩,⟨(R (R Z4004 u36 36) u100 100),(R Z7416 u80 80),(R (R Z4004 u36 36) u100 100),(R (R Z4004 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4086,Z7553,(R u1 Z13 1)⟩,⟨Z811,(R Z4977 u93 93),Z811,Z811⟩,⟨Z1975,(R (R Z5588 u36 36) u100 100),Z1975,Z1975⟩,⟨(R (R Z2904 u24 24) u64 64),Z6396,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1103 88),Z5237,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2210,(R (R Z5699 u36 36) u100 100),Z2210,Z2210⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6731,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z461,Z4738,Z461,Z461⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R Z5354 u36 36) u100 100),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2425,(R (R Z5828 u109 109) u117 117),Z2425,Z2425⟩,⟨Z3519,Z6879,Z3519,Z3519⟩⟩,⟨⟨Z576,Z4863,Z576,Z576⟩,⟨(R u65 Z1692 65),(R (R Z5451 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6084,Z2661,Z2661⟩,⟨Z3824,Z7163,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,Z7625,(R u65 Z29 65)⟩,⟨(R u20 Z875 20),Z5007,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z2053 u36 36),(R Z5617 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2947 57),Z6476,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R (R (R Z4512 u36 36) u100 100) u127 127),Z297,Z297⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z5261,(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2240,(R (R Z5728 u109 109) u117 117),Z2240,Z2240⟩,⟨Z3320,Z6765,Z3320,Z3320⟩⟩,⟨⟨Z484,Z4784,Z484,Z484⟩,⟨Z1455,Z5375,Z1455,Z1455⟩,⟨Z2481,(R Z5852 u127 127),Z2481,Z2481⟩,⟨Z3613,Z6897,Z3613,Z3613⟩⟩,⟨⟨Z620,(R Z4894 u117 117),Z620,Z620⟩,⟨(R u114 Z1757 114),(R Z5499 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2723,Z6160,Z2723,Z2723⟩,⟨Z3863,Z7275,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4313 u93 93),Z7836,(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5034 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2112 121),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z4602,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1313,(R Z5307 u117 117),Z1313,Z1313⟩,⟨Z2274,Z5771,Z2274,Z2274⟩,⟨Z3373,Z6804,Z3373,Z3373⟩⟩,⟨⟨Z522,Z4802,Z522,Z522⟩,⟨(R u62 Z1520 62),Z5401,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u114 Z2590 114),Z5950,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3691,(R Z6940 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z696,Z4932,Z696,Z696⟩,⟨Z1876,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z1876,Z1876⟩,⟨(R u62 Z2787 62),Z6240,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3885,(R Z7306 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4382 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,Z5203,Z1027,Z1027⟩,⟨Z2173,(R (R (R Z5676 u36 36) u100 100) u117 117),Z2173,Z2173⟩,⟨(R u121 Z3060 121),Z6692,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4672 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,(R (R Z5336 u93 93) u117 117),Z1379,Z1379⟩,⟨(R Z2316 u46 46),(R (R Z5795 u109 109) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3430,Z6855,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z549 28),(R Z4834 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5430 u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2632,Z6020,Z2632,Z2632⟩,⟨Z3754,Z7055,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R Z4951 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1927,(R (R Z5561 u93 93) u109 109),Z1927,Z1927⟩,⟨Z2840,(R Z6320 u80 80),Z2840,Z2840⟩,⟨Z4022,(R Z7421 u80 80),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4104,Z7562,(R u1 Z17 1)⟩,⟨(R u1 Z830 1),Z4989,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1986 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u88 Z2914 88),Z6420,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z259,(R (R Z4478 u36 36) u100 100),Z259,Z259⟩,⟨(R u88 Z1118 88),(R (R Z5247 u36 36) u100 100),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2220,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2220,Z2220⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6747,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z469,(R Z4747 u117 117),Z469,Z469⟩,⟨(R u28 Z1406 28),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R Z5833 u109 109) u117 117),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3531,Z6883,Z3531,Z3531⟩⟩,⟨⟨(R Z594 u80 80),(R Z4867 u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6100,Z2665,Z2665⟩,⟨Z3829,Z7187,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4264,Z7630,(R u65 Z33 65)⟩,⟨(R u114 Z909 114),(R Z5011 u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z2071,(R Z5630 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6488,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4536,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R Z5267 u127 127),Z1235,Z1235⟩,⟨Z2245,Z5736,Z2245,Z2245⟩,⟨Z3325,(R Z6780 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z488,Z4788,Z488,Z488⟩,⟨Z1469,Z5380,Z1469,Z1469⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5867 u127 127),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3642,Z6909,Z3642,Z3642⟩⟩,⟨⟨(R Z646 u93 93),(R Z4899 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1779,(R Z5504 u117 117),Z1779,Z1779⟩,⟨Z2735,Z6180,Z2735,Z2735⟩,⟨Z3873,Z7287,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,Z7846,(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R Z5041 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2125 121),(R (R Z5660 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z6644,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4618 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5312 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2281,Z5781,Z2281,Z2281⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩,⟨⟨Z529,(R (R (R Z4814 u36 36) u93 93) u100 100),Z529,Z529⟩,⟨Z1557,Z5415,Z1557,Z1557⟩,⟨(R u114 Z2602 114),Z5968,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3710,Z6963,Z3710,Z3710⟩⟩,⟨⟨(R Z703 u94 94),(R Z4938 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1888,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1888,Z1888⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6264,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3984,Z7327,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4396 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1044,(R Z5207 u127 127),Z1044,Z1044⟩,⟨(R Z2183 u122 122),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3092 u64 64),Z6712,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4706 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R (R Z5340 u36 36) u100 100),Z1386,Z1386⟩,⟨(R u126 Z2388 126),Z5800,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z6860,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4838 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1609,Z5436,Z1609,Z1609⟩,⟨Z2643,Z6036,Z2643,Z2643⟩,⟨Z3760,Z7067,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z748 71),Z4955,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1949 u46 46),(R Z5567 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2851,(R Z6333 u80 80),Z2851,Z2851⟩,⟨Z4038,(R Z7487 u80 80),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u127 127),Z7576,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),(R (R (R Z5597 u36 36) u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u88 Z2923 88),Z6436,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z270,(R (R Z4488 u36 36) u100 100),Z270,Z270⟩,⟨(R u7 Z1145 7),(R (R Z5251 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2226,Z2226⟩,⟨Z3231,Z6751,Z3231,Z3231⟩⟩,⟨⟨Z476,Z4768,Z476,Z476⟩,⟨(R u28 Z1410 28),Z5363,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z5843 u117 117),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3583,Z6887,Z3583,Z3583⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4872 u117 117),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1706,(R Z5483 u109 109),Z1706,Z1706⟩,⟨(R u20 Z2675 20),Z6116,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3837,(R Z7199 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4280,Z7791,(R u1 Z37 1)⟩,⟨(R u20 Z919 20),Z5018,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5645,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2960 121),Z6580,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4556,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R Z5277 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R (R Z5749 u117 117) u127 127),Z2252,Z2252⟩,⟨Z3337,(R Z6791 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z492,Z4792,Z492,Z492⟩,⟨(R u62 Z1507 62),Z5388,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2518 57),(R Z5872 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z6918,Z3651,Z3651⟩⟩,⟨⟨Z652,(R Z4903 u127 127),Z652,Z652⟩,⟨Z1791,(R Z5511 u93 93),Z1791,Z1791⟩,⟨Z2743,Z6208,Z2743,Z2743⟩,⟨Z3877,(R Z7294 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4352,Z7852,(R u65 Z70 65)⟩,⟨(R u20 Z980 20),(R Z5052 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2157 u46 46),(R (R Z5665 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3032 57),Z6660,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4633 u109 109) u117 117),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u28 Z1347 28),Z5316,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2290 u100 100),(R (R Z5785 u117 117) u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3390,Z6816,Z3390,Z3390⟩⟩,⟨⟨Z540,(R Z4824 u93 93),Z540,Z540⟩,⟨Z1568,(R (R (R Z5419 u36 36) u93 93) u100 100),Z1568,Z1568⟩,⟨(R (R u114 Z2610 114) u122 122),Z5980,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3716,Z7015,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),Z4942,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,(R Z5544 u93 93),Z1897,Z1897⟩,⟨Z2826,Z6280,Z2826,Z2826⟩,⟨(R Z3996 u93 93),(R Z7398 u80 80),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4406 u93 93) u117 117),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5224 u93 93),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2188 u122 122),(R (R (R Z5685 u36 36) u100 100) u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6716 u80 80),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1390 u92 92),Z5345,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2394 126),(R (R Z5813 u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,Z6867,Z3470,Z3470⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4844 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),(R Z5442 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6048,Z2649,Z2649⟩,⟨Z3787,(R Z7076 u80 80),Z3787,Z3787⟩⟩,⟨⟨Z770,(R Z4965 u127 127),Z770,Z770⟩,⟨Z1957,(R (R Z5577 u93 93) u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6348 u80 80),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4056,Z7495,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4077,Z7508,(R u1 Z6 1)⟩,⟨Z780,(R Z4974 u93 93),Z780,Z780⟩,⟨Z1972,(R (R Z5585 u93 93) u127 127),Z1972,Z1972⟩,⟨(R (R Z2900 u24 24) u64 64),Z6380,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4422 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5233 u93 93),Z1082,Z1082⟩,⟨Z2200,(R (R Z5691 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6726,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z453,Z4735,Z453,Z453⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5351 u127 127),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2407,(R Z5820 u109 109),Z2407,Z2407⟩,⟨Z3505,Z6874,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z565 28),Z4854,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1677 1),(R (R Z5447 u36 36) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2658,Z6072,Z2658,Z2658⟩,⟨Z3806,Z7146,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4224 u109 109),Z7621,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5000 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2044,Z5610,Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z6464,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,(R (R Z4506 u36 36) u100 100),Z294,Z294⟩,⟨(R u88 Z1223 88),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2237,(R Z5716 u127 127),Z2237,Z2237⟩,⟨Z3317,Z6761,Z3317,Z3317⟩⟩,⟨⟨Z481,(R Z4780 u117 117),Z481,Z481⟩,⟨(R u28 Z1417 28),(R Z5372 u127 127),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2472,(R (R Z5849 u117 117) u127 127),Z2472,Z2472⟩,⟨Z3609,Z6894,Z3609,Z3609⟩⟩,⟨⟨Z609,(R (R Z4882 u109 109) u127 127),Z609,Z609⟩,⟨(R u114 Z1746 114),(R Z5490 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2703 114),Z6144,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3860,Z7262,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4306,Z7830,(R u1 Z42 1)⟩,⟨Z958,(R Z5029 u109 109),Z958,Z958⟩,⟨(R u57 Z2086 57),(R Z5652 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6600,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4592 u109 109),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1288,(R (R Z5291 u109 109) u127 127),Z1288,Z1288⟩,⟨Z2269,(R Z5761 u109 109),Z2269,Z2269⟩,⟨Z3355,Z6799,Z3355,Z3355⟩⟩,⟨⟨Z517,(R Z4798 u127 127),Z517,Z517⟩,⟨(R u62 Z1516 62),(R (R Z5396 u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2548 121),Z5918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z6932 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨(R Z1817 u103 103),(R (R Z5520 u93 93) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2780 62),Z6228,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3882,(R Z7302 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z993 20) u24 24),Z5197,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2166,(R (R (R Z5671 u36 36) u100 100) u127 127),Z2166,Z2166⟩,⟨(R u121 Z3048 121),Z6684,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4656,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5329 u93 93),Z1359,Z1359⟩,⟨Z2308,(R (R Z5792 u109 109) u117 117),Z2308,Z2308⟩,⟨Z3425,Z6827,Z3425,Z3425⟩⟩,⟨⟨Z546,(R Z4830 u109 109),Z546,Z546⟩,⟨Z1585,(R (R Z5427 u93 93) u117 117),Z1585,Z1585⟩,⟨Z2620,Z6008,Z2620,Z2620⟩,⟨Z3737,Z7035,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z720 7),(R Z4948 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5555 u93 93) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2836,(R Z6300 u80 80),Z2836,Z2836⟩,⟨Z4008,(R Z7417 u80 80),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u109 109),Z7557,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z4978 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1976,(R (R Z5589 u36 36) u100 100),Z1976,Z1976⟩,⟨(R u88 Z2908 88),Z6400,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4472 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1105 88),Z5240,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2212,(R (R Z5700 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u126 Z3197 126),Z6732,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z462,(R (R Z4739 u36 36) u100 100),Z462,Z462⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2426,(R Z5829 u109 109),Z2426,Z2426⟩,⟨Z3521,Z6880,Z3521,Z3521⟩⟩,⟨⟨Z581,(R Z4864 u117 117),Z581,Z581⟩,⟨(R u65 Z1694 65),(R (R Z5452 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z6092,Z2662,Z2662⟩,⟨Z3826,Z7167,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4252 u127 127),Z7627,(R u65 Z30 65)⟩,⟨(R u114 Z897 114),(R Z5008 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2054,Z5620,Z2054,Z2054⟩,⟨(R u57 Z2948 57),Z6477,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z298,Z4516,Z298,Z298⟩,⟨(R u88 (R (R Z1230 u84 84) u87 87) 88),(R Z5264 u117 117),(R u88 (R (R Z1230 u84 84) u87 87) 88),(R u88 (R (R Z1230 u84 84) u87 87) 88)⟩,⟨Z2241,(R Z5729 u109 109),Z2241,Z2241⟩,⟨Z3321,Z6766,Z3321,Z3321⟩⟩,⟨⟨Z485,(R Z4785 u93 93),Z485,Z485⟩,⟨Z1459,Z5377,Z1459,Z1459⟩,⟨Z2482,(R Z5864 u117 117),Z2482,Z2482⟩,⟨Z3620,Z6898,Z3620,Z3620⟩⟩,⟨⟨Z621,Z4896,Z621,Z621⟩,⟨(R u114 Z1758 114),Z5500,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2729,Z6168,Z2729,Z2729⟩,⟨Z3864,Z7278,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4316 u93 93),Z7839,(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5035 u109 109) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2117 121),(R (R Z5656 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6632,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4604,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1322,(R Z5308 u117 117),Z1322,Z1322⟩,⟨Z2275,Z5772,Z2275,Z2275⟩,⟨Z3375,Z6805,Z3375,Z3375⟩⟩,⟨⟨Z523,(R Z4809 u117 117),Z523,Z523⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨(R u114 Z2593 114),Z5956,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3696,(R Z6942 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4933 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1877,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1877,Z1877⟩,⟨(R u62 Z2792 62),Z6244,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3886,Z7320,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z5204 u117 117),Z1032,Z1032⟩,⟨Z2175,(R (R Z5677 u36 36) u100 100),Z2175,Z2175⟩,⟨(R Z3069 u127 127),Z6700,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4696 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5337 u93 93),Z1381,Z1381⟩,⟨(R Z2318 u46 46),Z5797,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3441,Z6857,Z3441,Z3441⟩⟩,⟨⟨Z551,Z4835,Z551,Z551⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5431 u36 36) u100 100),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2634,Z6024,Z2634,Z2634⟩,⟨Z3756,Z7056,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),(R Z4952 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1928,Z1928⟩,⟨Z2842,(R Z6324 u80 80),Z2842,Z2842⟩,⟨Z4030,(R Z7422 u80 80),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),Z7563,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z4991 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2916,Z6424,Z2916,Z2916⟩⟩,⟨⟨Z267,(R (R Z4480 u36 36) u100 100),Z267,Z267⟩,⟨(R Z1127 u94 94),(R (R Z5248 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2222,(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),Z2222,Z2222⟩,⟨Z3228,Z6748,Z3228,Z3228⟩⟩,⟨⟨Z470,Z4748,Z470,Z470⟩,⟨(R u28 Z1407 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3564,Z6884,Z3564,Z3564⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4868 u109 109),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1701 65),Z5474,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z6104,Z2666,Z2666⟩,⟨Z3830,(R Z7189 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4266 u36 36) u100 100),Z7632,(R u65 Z34 65)⟩,⟨(R u114 Z910 114),Z5012,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2072,(R (R Z5631 u109 109) u127 127),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z6492,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4540 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),(R Z5273 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,(R Z5746 u127 127),Z2246,Z2246⟩,⟨Z3326,(R Z6788 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z489,Z4789,Z489,Z489⟩,⟨Z1470,(R Z5381 u127 127),Z1470,Z1470⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5868 u127 127),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3644,Z6911,Z3644,Z3644⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4900 u117 117) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1787 u36 36),(R (R Z5505 u117 117) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2738,Z6184,Z2738,Z2738⟩,⟨Z3874,Z7288,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,Z7847,(R u65 Z67 65)⟩,⟨(R u20 Z974 20),(R Z5047 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2131 u109 109),(R (R Z5661 u36 36) u100 100),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3029 57),Z6648,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4624 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5313 u93 93),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2284,(R Z5782 u127 127),Z2284,Z2284⟩,⟨Z3385,Z6813,Z3385,Z3385⟩⟩,⟨⟨Z531,(R Z4816 u93 93),Z531,Z531⟩,⟨Z1558,(R Z5416 u127 127),Z1558,Z1558⟩,⟨(R u114 Z2605 114),(R Z5972 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3712,Z6974,Z3712,Z3712⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4939,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1893,(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),Z1893,Z1893⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6268,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3986,Z7331,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4402 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1046,(R Z5208 u93 93),Z1046,Z1046⟩,⟨(R Z2185 u122 122),(R (R (R Z5682 u36 36) u100 100) u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3105,Z6713,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R Z4707 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z5342,Z1387,Z1387⟩,⟨(R u126 Z2390 126),(R Z5801 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z6863,Z3447,Z3447⟩⟩,⟨⟨Z555,(R (R Z4839 u36 36) u100 100),Z555,Z555⟩,⟨(R u28 Z1612 28),Z5438,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2645,Z6040,Z2645,Z2645⟩,⟨Z3761,(R Z7068 u80 80),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z749 71),(R Z4958 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1950 u46 46),(R (R Z5568 u93 93) u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6336 u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4040,(R Z7488 u80 80),Z4040,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,Z7602,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z4995 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z5598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2925 u128 128),Z6440,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z288,(R (R Z4494 u36 36) u100 100),Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5253 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z5710,Z2230,Z2230⟩,⟨(R Z3232 u64 64),Z6757,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z477,Z4769,Z477,Z477⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5366,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2454,Z5845,Z2454,Z2454⟩,⟨Z3589,Z6888,Z3589,Z3589⟩⟩,⟨⟨Z599,Z4874,Z599,Z599⟩,⟨Z1712,(R (R Z5484 u109 109) u117 117),Z1712,Z1712⟩,⟨(R u20 Z2684 20),Z6120,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3839,(R Z7201 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4284 u109 109),Z7818,(R u1 Z38 1)⟩,⟨(R u20 Z921 20),Z5019,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5646 u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4564,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z5283,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z5753 u109 109),Z2254,Z2254⟩,⟨Z3341,(R Z6792 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z493,Z4794,Z493,Z493⟩,⟨(R u62 Z1509 62),(R Z5389 u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5878,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3661,Z6919,Z3661,Z3661⟩⟩,⟨⟨Z653,Z4921,Z653,Z653⟩,⟨Z1805,(R (R Z5513 u93 93) u109 109),Z1805,Z1805⟩,⟨Z2744,Z6212,Z2744,Z2744⟩,⟨Z3878,(R Z7295 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4354 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5053 u117 117) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z2159 u46 46),(R (R Z5667 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3033 57),Z6664,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4636 u109 109) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1349 28),Z5320,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2291,Z5786,Z2291,Z2291⟩,⟨Z3413,Z6817,Z3413,Z3413⟩⟩,⟨⟨Z541,(R (R Z4826 u36 36) u100 100),Z541,Z541⟩,⟨Z1574,(R Z5420 u93 93),Z1574,Z1574⟩,⟨(R (R u114 Z2611 114) u122 122),Z5984,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3719,Z7022,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z713 7),Z4943,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R Z5549 u93 93),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2827,Z6284,Z2827,Z2827⟩,⟨Z3998,(R Z7410 u80 80),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4408 u93 93) u117 117),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5228 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2189,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z2189,Z2189⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6717,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4720 u117 117) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1391 u92 92),Z5347,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2396 u109 109),(R Z5815 u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3471,Z6868,Z3471,Z3471⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),(R (R Z5443 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6052,Z2652,Z2652⟩,⟨Z3789,(R Z7078 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z771,(R Z4966 u93 93),Z771,Z771⟩,⟨Z1962,(R Z5578 u93 93),Z1962,Z1962⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6352,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z4060,Z7496,Z4060,Z4060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36358 ok36358)
