import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33035 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85770966892568) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1035920280117788712) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1026932872340865100) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 1130525565817438282) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552966797) (lf 954862082686615576) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046766629) (lf 9150620983040286703660) (lf 7046766629) (lf 7046766629)) (node (lf 1974479) (lf 1117015860944044122) (lf 1974479) (lf 1974479)) (node (lf 2007221) (lf 7969786154746709934100) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 125351439925272) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 8265096208204882935862) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 1130493675550572552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 7969903271426765963326) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521691) (lf 8412670146501176623132) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064422427) (lf 131955086458956) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051105) (lf 1130493677161185312) (lf 53332690051105) (lf 53332690051105)) (lf 3244363))) (node (node (node (lf 1597603) (lf 126452897726522) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1116985075021316136) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630405) (lf 1008922871206723668) (lf 1630405) (lf 1630405)) (node (lf 7315497005) (lf 5903633718300100444168) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 100064014286872) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1035951066711900256) (lf 14430150867) (lf 14430150867)) (node (lf 140754200461528) (lf 8191210135125922136086) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10256777044239291965458) (lf 7822176177757792567324) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 132503030800529) (lf 9150620988537844842550) (lf 132503030800529) (lf 132503030800529)) (node (lf 51133398212635) (lf 1130493675819008012) (lf 51133398212635) (lf 51133398212635)) (lf 3195163)) (node (node (lf 8117414157133615890572) (lf 1035913684658733084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 131955757547606) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 1130500274499485732) (lf 15504023779) (lf 15504023779)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 1008892084880637976) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 9150621005030519259220) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523702351) (lf 792708308187611144) (lf 8523702351) (lf 8523702351))) (node (node (lf 3288604689) (lf 15435874328) (lf 3288604689) (lf 3288604689)) (node (lf 59926672416811) (lf 963869284760207412) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307415701) (lf 125352782151780) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105533) (lf 6272631663363885400096) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346057) (lf 8264961085922410414108) (lf 48929945346057) (lf 48929945346057)) (node (lf 134153036538020) (lf 16643981370) (lf 134153036538020) (lf 134153036538020)) (node (lf 6510321741) (lf 1130496974890811412) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 10671579287) (lf 819747499614322728) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1130500274902138922) (lf 125909316706469) (lf 125909316706469)) (lf 3457387))) (node (node (node (lf 1188972293469110281) (lf 1116985074618007576) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8486322024707362447494) (lf 918828890439909420) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854107422429315212) (lf 1008923971389489238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 7231979437793722482700) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1008923970718318616) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 1035927976698921014) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748119) (lf 137998776573974) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 855774096133701668) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183446) (lf 125352782102586) (lf 12752183446) (lf 12752183446)) (node (lf 69825498701911) (lf 1130514567211335702) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 123705863954589) (lf 131952670539816) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 8265096220299510841420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008761233574) (lf 1130511271360757822) (lf 127008761233574) (lf 127008761233574)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 92367433187368) (lf 1351717) (lf 1351717)) (node (lf 1468220762757849154) (lf 8855473095452583051340) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7181262891) (lf 118755511042136) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828892453732493) (lf 1035926877187244056) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128457) (lf 94566456573996) (lf 57727649128457) (lf 57727649128457)) (node (lf 16175079629) (lf 125352782102618) (lf 16175079629) (lf 16175079629)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 126450951569432) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695672361) (lf 963870384271835190) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769369) (lf 1130507969201946632) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 8191327257303536304202) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280084) (lf 9150539909450900865052) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401323098144) (lf 855771897982861344) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 1032203) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 7822230229749414133804) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630345) (lf 116556688998484) (lf 1630345) (lf 1630345)) (node (lf 15906676941) (lf 7969687068957837836296) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 6040272920) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 136351522422836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 1080987063388291168) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 94568469331996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961229026295952) (lf 100064014712886) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 50033349713947) (lf 855760902866583564) (lf 50033349713947) (lf 50033349713947)) (lf 3490077)) (node (node (lf 4228128799) (lf 6715389554328785485864) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 15301640282) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1130522264732368932) (lf 15504007331) (lf 15504007331)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 1080949679992307736) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 126455380754476) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 99740291233317385788735498) (lf 116556689129556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584173789402480686) (lf 8191327221019652587528) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 1187981) (lf 1032216) (lf 1187981) (lf 1187981)) (node (lf 90673421238057828838834188) (lf 8855446060660679245876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9003002017000365523092) (lf 1080990361923174502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 7231979448788838760480) (lf 1810621) (lf 1810621))) (node (node (lf 1677893641) (lf 918820090991296540) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 1008922871206674490) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 1130514567077117972) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 14966579351) (lf 1035920280117526568) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 15301853284) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 1130512369530224682) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457393))) (node (node (node (lf 106507) (lf 94561892663320) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 9150539918246993887276) (lf 2751782949) (lf 2751782949)) (node (lf 647243) (lf 8855464093750886432854) (lf 647243) (lf 647243)) (node (lf 2056437) (lf 5903633724897170210836) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 1117010363385823256) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (node (lf 999917878962176198) (lf 137999850315814) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260675) (lf 7969849217236121141290) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 10470015004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691421721) (lf 126452293746746) (lf 3691421721) (lf 3691421721)) (node (lf 69825364418639) (lf 1130491477735243802) (lf 69825364418639) (lf 69825364418639)) (lf 3522875)) (node (node (lf 1008894837821505680) (lf 7896125290236420390952) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940561512599404548) (lf 8855392030659290234956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 999903578733396030) (lf 66527500755045) (lf 66527500755045)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1035920280117379083) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 8855464068462118993960) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 1117004865827848268) (lf 14430036163) (lf 14430036163)) (node (lf 7315742821) (lf 6272523563778688778248) (lf 7315742821) (lf 7315742821))) (node (node (lf 385041) (lf 12214255640) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 12080070708) (lf 97318121824393) (lf 97318121824393)) (node (lf 1843345) (lf 131948912394330) (lf 1843345) (lf 1843345)) (node (lf 7986798679) (lf 972858890352525332) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 131948912394264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11216124826914795126800) (lf 100064014581814) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930391) (lf 1130525561388253192) (lf 136904298930391) (lf 136904298930391)) (lf 3293455)) (node (node (lf 88521223397517) (lf 85770363420700) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178115550791936065562) (lf 131955623329876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961569) (lf 1130512368859136032) (lf 123709890961569) (lf 123709890961569)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 126452897923174) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8412535047308448284716) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564237449) (lf 8855446078252865290324) (lf 14564237449) (lf 14564237449)) (node (lf 7584178279) (lf 6125057697579801018376) (lf 7584178279) (lf 7584178279))) (node (node (lf 1695919) (lf 136347495383064) (lf 1695919) (lf 1695919)) (node (lf 95669055742114) (lf 954862083089530932) (lf 95669055742114) (lf 95669055742114)) (node (lf 46734814781461) (lf 1080987064327864416) (lf 46734814781461) (lf 46734814781461)) (node (lf 761917) (lf 7969786158045244817434) (lf 761917) (lf 761917))) (node (node (lf 7896026205551422750854) (lf 9150359765465805717532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 14227767354) (lf 3959840803) (lf 3959840803)) (node (lf 104576584816600607743361050) (lf 1130512367516958732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244321)) (node (node (lf 6375596059) (lf 8855211866882985787432) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070832476190) (lf 16643981402) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 59930162520101) (lf 1130500274633703462) (lf 59930162520101) (lf 59930162520101)) (lf 3375461))) (node (node (node (lf 1237127) (lf 11274616856) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 11543756844) (lf 127004935774371) (lf 127004935774371)) (node (lf 13691871426) (lf 1026938369496268886) (lf 13691871426) (lf 13691871426)) (node (lf 1657386792527921200) (lf 7010456379322219577356) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11879587985) (lf 116554273030168) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1035926877456089140) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 1080990362862747750) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826975096895) (lf 7969903254934091546656) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48930482233353) (lf 1116978477548388380) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307680295) (lf 123151745499194) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804045) (lf 1130491477466808342) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 18144022470681) (lf 112161460944936) (lf 18144022470681) (lf 18144022470681)) (node (lf 13624713411) (lf 15436071014) (lf 13624713411) (lf 13624713411)) (node (lf 7047274535) (lf 138000118644778) (lf 7047274535) (lf 7047274535)) (lf 3424627))) (node (node (node (lf 1155085) (lf 94564040146968) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 94566456442924) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695947) (lf 1117010363385987158) (lf 1695947) (lf 1695947)) (node (lf 137455329886418) (lf 7010456383720266088468) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 15944596496403) (lf 7114276888) (lf 15944596496403) (lf 15944596496403)) (node (lf 385067) (lf 125356540198966) (lf 385067) (lf 385067)) (node (lf 999917878962077846) (lf 138001997799494) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3482023) (lf 972874283515314224) (lf 3482023) (lf 3482023))) (node (node (lf 86871888846994) (lf 8412634117704157593628) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120623129) (lf 131949851967546) (lf 8120623129) (lf 8120623129)) (node (lf 123710025162911) (lf 1130500273828397082) (lf 123710025162911) (lf 123710025162911)) (lf 3178821)) (node (node (lf 2617548835) (lf 8855392010868080934952) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 112157300310092) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500754985) (lf 1130522266879852612) (lf 66527500754985) (lf 66527500754985)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 1116985074618548264) (lf 99517145063587) (lf 99517145063587)) (node (lf 15503909063) (lf 8265105231896812109908) (lf 15503909063) (lf 15503909063)) (node (lf 7584194637) (lf 5903624711100845686792) (lf 7584194637) (lf 7584194637))) (node (node (lf 647199) (lf 1035927976698888216) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 116560312827956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 136347898544218) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 8191075027137100775446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256632915856673923090) (lf 131949851967512) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 132503030849705) (lf 8855464076158700388406) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950553) (lf 1130488178260787212) (lf 16711950553) (lf 16711950553)) (lf 3162391)) (node (node (lf 8117288054694580748428) (lf 9150611967044938924060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124061) (lf 123159664394326) (lf 4094124061) (lf 4094124061)) (node (lf 1859683) (lf 1130525562998865952) (lf 1859683) (lf 1859683)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 819740897712504856) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 11543199788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 50032947060803) (lf 8855464092651374805076) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523751527) (lf 6494001586253917896712) (lf 8523751527) (lf 8523751527))) (node (node (lf 2214731789) (lf 14362001432) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 954862085505450036) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 9150621013826612281444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 7969885237237047148570) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768329) (lf 100066027552796) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074901) (lf 15301640250) (lf 4094074901) (lf 4094074901)) (node (lf 6241869909) (lf 1130488178797658132) (lf 6241869909) (lf 6241869909)) (lf 3227941)) (node (node (lf 10805829787) (lf 819747495050919976) (lf 10805829787) (lf 10805829787)) (node (lf 12819284126) (lf 15033253984) (lf 12819284126) (lf 12819284126)) (node (lf 107598678076773038304280612) (lf 1130514568285077542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506533))) (node (node (node (lf 9740061028098951421956) (lf 1008898681950502936) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005875298467) (lf 8412634126500250615852) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 1117010363385856086) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 7969714092754625363980) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1080980466318344216) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 98964503085108) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 136347898544234) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 765702103586127908) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437673631771) (lf 117658213859356) (lf 32437673631771) (lf 32437673631771)) (node (lf 65425170161687) (lf 123153758814266) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690034775) (lf 1130500273559961622) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 10625473221738958618640) (lf 123156577386536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 1130514568956166192) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408249))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641295896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 8855464070661142249516) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1117010363788755030) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 8191075026037589147668) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 1035951066443415576) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1130484879457419272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 8191237178713918963774) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 8120508441) (lf 123158993305676) (lf 8120508441) (lf 8120508441)) (node (lf 123160269275294) (lf 1130514567479771162) (lf 123160269275294) (lf 123160269275294)) (lf 3260743)) (node (node (lf 3422904355) (lf 963862686348263464) (lf 3422904355) (lf 3422904355)) (node (lf 15369609413) (lf 1008918473831350348) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 1130522267014070342) (lf 66528037642281) (lf 66528037642281)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 98965106622488) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 92366091010088) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 8855464088253328293964) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930565173291) (lf 138002266128458) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 774704907479523460) (lf 963869282075574296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112224777) (lf 1035922480751755308) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843405) (lf 123153758814298) (lf 1843405) (lf 1843405)) (node (lf 8523817079) (lf 7231979442191768993812) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626117) (lf 1080989262411497496) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 8191327250706466537534) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576115755) (lf 136353133035596) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 1130494776672829472) (lf 53332690018337) (lf 53332690018337)) (lf 3293515))) (node (node (node (lf 873787397950718084) (lf 9060565050) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 6715425585324827770924) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564253893) (lf 1026937269984641108) (lf 14564253893) (lf 14564253893)) (node (lf 16175177957) (lf 7010438362724686807048) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 475160) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 126455917625396) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 8855473106447699329120) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 855766399552307222) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488019) (lf 7895963154052764991516) (lf 100615985488019) (lf 100615985488019)) (node (lf 797232803100295312) (lf 1035927978309894198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232909905995) (lf 1130494775330652172) (lf 52232909905995) (lf 52232909905995)) (lf 3244315)) (node (node (lf 1302559) (lf 1116978477548781596) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 136353804124246) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 1130507971080994852) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1026906483658555416) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546787) (lf 11543461932) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 1035944470984310868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523702319) (lf 7969849198544423469064) (lf 8523702319) (lf 8523702319))) (node (node (lf 9731940489) (lf 868376) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 1008905279020679220) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 9150666049822886068324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 7969759139746015428640) (lf 2007229) (lf 2007229))) (node (node (lf 5972893719) (lf 8486322014807327686684) (lf 5972893719) (lf 5972893719)) (node (lf 134153036538004) (lf 1032250) (lf 134153036538004) (lf 134153036538004)) (node (lf 6510321693) (lf 1130500273425743892) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 12819095707) (lf 11274764328) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 15301689444) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 855777395541000234) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244399))) (node (node (node (lf 11342520453) (lf 92367432777752) (lf 11342520453) (lf 11342520453)) (node (lf 8486322024707295297670) (lf 8265096202707324796972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1026938369496236056) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 100062672142390) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 137999045009434) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 792724800862027814) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 10469851164) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282282134) (lf 126450951569466) (lf 12282282134) (lf 12282282134)) (node (lf 69825364451415) (lf 1130522263792844822) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 123705863938193) (lf 136350717116456) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 15503769766) (lf 1130512370872401982) (lf 15503769766) (lf 15503769766)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 810733703893778460) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 9150593959243499175976) (lf 55528088969251) (lf 55528088969251)) (node (lf 1468229558850871362) (lf 9150621000632472748108) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 58830516477995) (lf 138003205652568) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 918828892453707908) (lf 98963160465432) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7046766601) (lf 9150666019036560490540) (lf 7046766601) (lf 7046766601)) (node (lf 15101173905) (lf 126450951569498) (lf 15101173905) (lf 15101173905)) (node (lf 8523800679) (lf 7969885233938512265236) (lf 8523800679) (lf 8523800679))) (node (node (lf 810733704834072708) (lf 1080990361923141656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62125695672337) (lf 1008906378532306998) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709622509781) (lf 1130512367248523272) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 999917871512141912) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663780156267462668) (lf 954848891365916700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 125358553464916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321433) (lf 855771898385514528) (lf 15101321433) (lf 15101321433)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 1035945568885194763) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 810742498040643628) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564253833) (lf 8412724220483030745172) (lf 14564253833) (lf 14564253833)) (node (lf 15906676909) (lf 7010483398720960593928) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 123151745237016) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 12080627764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 963886882651390098) (lf 1117015860944126048) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007675) (lf 7969714100451206758426) (lf 1007675) (lf 1007675))) (node (node (lf 963857191810515078) (lf 7822194192156302082076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961228892078224) (lf 9150666024534118629430) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 104576584825608357357961290) (lf 1130507969470382092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522845)) (node (node (lf 6375612447) (lf 94569274638376) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705583) (lf 15435874394) (lf 69823216705583) (lf 69823216705583)) (node (lf 1035953273856082082) (lf 1130525563267301412) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1116978477548142616) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109426215) (lf 11543593004) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 113263389532354) (lf 9150666041026793046100) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 972852293282758664) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 1026932871938015256) (lf 10805715081) (lf 10805715081)) (node (lf 90673421238059478307602444) (lf 9150593965840568942644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9003002018649834291348) (lf 1117019159479009382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445858999802391134396) (lf 7969849211738563002400) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 48929945329673) (lf 954848888547131420) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309031) (lf 1026937269984591930) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 1130525562193559572) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 14966841503) (lf 92366090747944) (lf 14966841503) (lf 14966841503)) (node (lf 5570650179) (lf 15435907174) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820014244) (lf 1130514568553513002) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3482023))) (node (node (node (lf 221195) (lf 11543085080) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 963864886713696300) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1026938371241181270) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7010438369321756573716) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 117656200593432) (lf 14161240211) (lf 14161240211)) (node (lf 401455) (lf 117659958689846) (lf 401455) (lf 401455)) (node (lf 8191327264458147414166) (lf 138000118751274) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 8191210146121038413866) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897477251082) (lf 7822338307344378200092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623157) (lf 136347495776314) (lf 8120623157) (lf 8120623157)) (node (lf 105785658228184424664121374) (lf 1130493676758532122) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244351)) (node (node (lf 123156108132496) (lf 8855355982071061905448) (lf 123156108132496) (lf 123156108132496)) (node (lf 13758931139) (lf 9150539935839179931724) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498665) (lf 1130525565012131902) (lf 57731273498665) (lf 57731273498665)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 12080701492) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 9150611973642008690728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 9150666036628746534988) (lf 15503777987) (lf 15503777987)) (node (lf 7315742797) (lf 6493884492663606050824) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 954863182198259736) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 954862082686664756) (lf 97318121808009) (lf 97318121808009)) (node (lf 1974417) (lf 136347495776346) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 7969687076654419230742) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248516) (lf 136347495776280) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11216124826914795094032) (lf 1008906379203444790) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711885015) (lf 137997836943368) (lf 16711885015) (lf 16711885015)) (lf 3326223)) (node (node (lf 86322065875085) (lf 8412724189696705167388) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 1130514567882424352) (lf 15101272225) (lf 15101272225)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 126452293746699) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 819749697295401004) (lf 125906229436549) (lf 125906229436549)) (node (lf 1777801) (lf 9150593983432754987092) (lf 1777801) (lf 1777801)) (node (lf 8523751531) (lf 6272631650169745866760) (lf 8523751531) (lf 8523751531))) (node (node (lf 927837191354318982) (lf 8456192024) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11678351531) (lf 8486457135990288580660) (lf 11678351531) (lf 11678351531)) (node (lf 48933972254741) (lf 1117015861346893920) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020074998952721350716) (lf 7969849208440028119066) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 14362001466) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825607806998102042) (lf 1130514566540247052) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277089)) (node (node (lf 4228112407) (lf 9150359772062875484200) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070564040734) (lf 1032282) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (lf 3391845))) (node (node (node (lf 1368199) (lf 954855485616750616) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 7822338316140471222316) (lf 100617059377319) (lf 100617059377319)) (node (lf 13826089154) (lf 1035945568885227606) (lf 13826089154) (lf 13826089154)) (node (lf 140753663525040) (lf 7453178237092054122508) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1319057) (lf 1008922871206674456) (lf 1319057) (lf 1319057)) (node (lf 103915460059277) (lf 8855473082258443518004) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470535) (lf 1117019159881777254) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523604031) (lf 8191327234213792120864) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972959257) (lf 85770363158556) (lf 5972959257) (lf 5972959257)) (node (lf 34638307680279) (lf 126450683035706) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832803997) (lf 1130493676490096662) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 18143888220177) (lf 116559507521576) (lf 18143888220177) (lf 18143888220177)) (node (lf 14161584323) (lf 16107044970) (lf 14161584323) (lf 14161584323)) (node (lf 6913024039) (lf 1130507971886301232) (lf 6913024039) (lf 6913024039)) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 1008900880973791256) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128487) (lf 1008900881645305900) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695943) (lf 117656200757334) (lf 1695943) (lf 1695943)) (node (lf 991349) (lf 7969687075554907602964) (lf 991349) (lf 991349))) (node (node (lf 29139004497941) (lf 136347495645208) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 999917328870719638) (lf 138002266234954) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 999895881279586352) (lf 3514795) (lf 3514795))) (node (node (lf 10604478619) (lf 8486421093999130017820) (lf 10604478619) (lf 10604478619)) (node (lf 3557105689) (lf 136347898544186) (lf 3557105689) (lf 3557105689)) (node (lf 123160269340878) (lf 1130507970409906202) (lf 123160269340878) (lf 123160269340878)) (lf 3162439)) (node (node (lf 2885984291) (lf 9150539916047970631720) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1117004865827717196) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 1130525565414785092) (lf 66528037642341) (lf 66528037642341)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 100064014286859) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 92367433318440) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044291) (lf 8486466160781729382484) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 7010429355525432049672) (lf 7584194605) (lf 7584194605))) (node (node (lf 647215) (lf 100062672109592) (lf 647215) (lf 647215)) (node (lf 92919873962120) (lf 117659824472116) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 140754200461528) (lf 720658410730946582) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10256777031044749778962) (lf 136347898544152) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 97318390276241) (lf 9150611981338590085174) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117015867454570708) (lf 720652914045222924) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227927)) (node (node (lf 8117414157133615939732) (lf 1026906485403975708) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094074925) (lf 125358687682646) (lf 4094074925) (lf 4094074925)) (node (lf 6913040483) (lf 137999447556128) (lf 6913040483) (lf 6913040483)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 85765799510040) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 1116987273641410604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829040083011) (lf 9150611997831264501844) (lf 58829040083011) (lf 58829040083011)) (node (lf 8523751503) (lf 747672311913824264) (lf 8523751503) (lf 8523751503))) (node (node (lf 3288473613) (lf 737304) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 963869282344288308) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 1035953267077333092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056381) (lf 7969903251635556663322) (lf 2056381) (lf 2056381))) (node (node (lf 2214797335) (lf 7527091322972686172188) (lf 2214797335) (lf 2214797335)) (node (lf 3557072917) (lf 15435874362) (lf 3557072917) (lf 3557072917)) (node (lf 6241869901) (lf 1130491477332590612) (lf 6241869901) (lf 6241869901)) (lf 3162407)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (node (lf 12819218590) (lf 131956428636256) (lf 12819218590) (lf 12819218590)) (node (lf 107598678076771388835266596) (lf 1130522264866586662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079))) (node (node (node (lf 1188963496839159812) (lf 1035920280117379096) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 127005875364007) (lf 918828889097732140) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 117656200626262) (lf 13758980293) (lf 13758980293)) (node (lf 974931) (lf 738667311682322444) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1117009263874179096) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 1080962875072053300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65427317907479) (lf 1117024657439916144) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248952545) (lf 792723701350400036) (lf 17248952545) (lf 17248952545))) (node (node (lf 50029859676187) (lf 10469720092) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642742935) (lf 1035953265466703930) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 1130507970141470742) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 87046200935750735069642768) (lf 125355600674856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 16107159664) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 1130522265537675312) (lf 127008828350631) (lf 127008828350631)) (lf 3424633))) (node (node (node (lf 81000834017453136398098442) (lf 94566456066072) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288670245) (lf 9150611975841031946284) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 1026943867054456922) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7969732111551181389844) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 1080987063388209176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 12214845494) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 1130485978969063432) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 882809987549134910) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 918820094346887196) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405152774043533336) (lf 125358016593996) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1008928926440472734) (lf 1130522264061280282) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511)) (node (node (lf 6644129827) (lf 8855401018067335692328) (lf 6644129827) (lf 6644129827)) (node (lf 15369674949) (lf 8855446073854818779212) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 1130525565549002822) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 1105944) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1080956277062582312) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 9150611993433217990732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930564976683) (lf 1130525566756962392) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 918820095555379332) (lf 98962086723608) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288670217) (lf 1080958476085968940) (lf 3288670217) (lf 3288670217)) (node (lf 1974477) (lf 125351439925338) (lf 1974477) (lf 1974477)) (node (lf 8121147495) (lf 7969849205141493235732) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 1117018059967332376) (lf 117108525670533) (lf 117108525670533)) (node (lf 855780697969082534) (lf 8486466144289054965814) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 53332287332377) (lf 1130496974085505032) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 972881980096708670) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 954848890023739420) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457348696) (lf 1130496975696117792) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375445))) (node (node (node (lf 872488965) (lf 9060728890) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 98967589650476) (lf 95119098552453) (lf 95119098552453)) (node (lf 13356277897) (lf 116555346821204) (lf 13356277897) (lf 13356277897)) (node (lf 16175177933) (lf 7969669054559328321544) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 116553870163992) (lf 1695889) (lf 1695889)) (node (lf 58827026571307) (lf 12080463924) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 8191327228716233981974) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145171) (lf 9150341751067296202780) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328744) (lf 1080963973644107830) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232909905947) (lf 1130496974353940492) (lf 52232909905947) (lf 52232909905947)) (lf 3391773)) (node (node (lf 2214846491) (lf 9150666010240467468316) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 14362329174) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1130512369127571492) (lf 15369789603) (lf 15369789603)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 1035913683047514136) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 123156845821996) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1080980466318524500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521123394619293742) (lf 8191210127429340741640) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 10805715085) (lf 16107044888) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 1080962874132348980) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1080989263351119972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 765699904562872352) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 819740901202378780) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152566636692) (lf 112157300195386) (lf 134152566636692) (lf 134152566636692)) (node (lf 6241820749) (lf 1130507970007253012) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 14966579355) (lf 963862685005856808) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 131956697071716) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 1130507971483648042) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391))) (node (node (node (lf 11342585993) (lf 810742494416699416) (lf 11342585993) (lf 11342585993)) (node (lf 1384489) (lf 8412670155297269645356) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 855760901994168332) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1035945568885194776) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 100064014319670) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 137999447662624) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 7969849215037097885734) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 131951865233436) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465886920854) (lf 1080990361923141690) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825364451407) (lf 1130525562327777302) (lf 69825364451407) (lf 69825364451407)) (lf 3440955)) (node (node (lf 88521290514576) (lf 11275321384) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042086981) (lf 8486457149184428113996) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008761233574) (lf 1130514569895690302) (lf 127008761233574) (lf 127008761233574)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 954848891969896476) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 1008898683964227624) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468229559387799623) (lf 1035940072937799756) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 109412288167125515646877738) (lf 138003608305758) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139275) (lf 1080962874132037656) (lf 139275) (lf 139275)) (node (lf 97318121824421) (lf 1116987274044571692) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174915729) (lf 1080990361923141722) (lf 16174915729) (lf 16174915729)) (node (lf 8523800663) (lf 7969903248337021779988) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 1117019159478976536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11215841098488869093392) (lf 1035927976699183158) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384981) (lf 1130514566271811592) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 85837127663781805736230924) (lf 1026906483659063324) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 126458065109076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025179297) (lf 1130507970812559392) (lf 123710025179297) (lf 123710025179297)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 126452897726554) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 8855247897879028072492) (lf 125905424130181) (lf 125905424130181)) (node (lf 1777861) (lf 8486511196778003169364) (lf 1777861) (lf 1777861)) (node (lf 15906480301) (lf 7969714090555602108424) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 125351036928024) (lf 1433759) (lf 1433759)) (node (lf 90068884532267570048622602) (lf 918833287144243252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 123153758896224) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 7969732114849716273178) (lf 1007709) (lf 1007709))) (node (node (lf 963870385950048390) (lf 8412490002516081475612) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959857203) (lf 1080963974583681078) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 882782501033508876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178785)) (node (node (lf 2080595991) (lf 7527046293573482151976) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 868442) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 137999715991588) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 85770362912792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109418018) (lf 131952938975276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113263389532354) (lf 1080980467258097748) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584194609) (lf 7010429357724455305228) (lf 7584194609) (lf 7584194609))) (node (node (lf 11879456905) (lf 1080976068271767576) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 1008905281033994292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 126452293779558) (lf 1761367) (lf 1761367)) (node (lf 8523800671) (lf 8191210140623480274976) (lf 8523800671) (lf 8523800671))) (node (node (lf 5972893717) (lf 85767947239452) (lf 5972893717) (lf 5972893717)) (node (lf 4228309015) (lf 116555346772026) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 1130488178931875862) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 1116985074618155048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644392003) (lf 131956831289446) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 1130522265135022122) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 352267) (lf 918828887084204056) (lf 352267) (lf 352267)) (node (lf 57727112241189) (lf 1035922479141044268) (lf 57727112241189) (lf 57727112241189)) (node (lf 647239) (lf 9150621006130030886998) (lf 647239) (lf 647239)) (node (lf 2056403) (lf 7969669061156398088212) (lf 2056403) (lf 2056403))) (node (node (lf 945840594210685075) (lf 123151745499160) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3154468903) (lf 12214550582) (lf 3154468903) (lf 3154468903)) (node (lf 999917878962176150) (lf 138000521404464) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3318163) (lf 855777394668585002) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 918820091930968092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691323417) (lf 8456585274) (lf 3691323417) (lf 3691323417)) (node (lf 105785658223678075989245982) (lf 1130494776270176282) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277119)) (node (node (lf 123156108116112) (lf 7896161319033439420456) (lf 123156108116112) (lf 123156108116112)) (node (lf 14295802051) (lf 954875279644983372) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 138001460822078) (lf 66528037642343) (lf 66528037642343)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 954862086109429812) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 8855473075661373751336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430101703) (lf 1117004866230616140) (lf 14430101703) (lf 14430101703)) (node (lf 7315742765) (lf 7969624018563054534664) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 1008906378532012056) (lf 385035) (lf 385035)) (node (lf 792726454291169416) (lf 1080962874132086836) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069697327248) (lf 8456585306) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 8456585240) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 9150593966940080570422) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101272277) (lf 1130484879725854732) (lf 15101272277) (lf 15101272277)) (lf 3178773)) (node (node (lf 88521223348365) (lf 9150593952646429409308) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124085) (lf 14228111444) (lf 4094124085) (lf 4094124085)) (node (lf 141302345441441) (lf 1130522264463933472) (lf 141302345441441) (lf 141302345441441)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 756690501989793816) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 8855256905078282829868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118760544960648) (lf 1008922873220038740) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584178255) (lf 6493992579054663139336) (lf 7584178255) (lf 7584178255))) (node (node (lf 1187857) (lf 13690830872) (lf 1187857) (lf 1187857)) (node (lf 11544125602) (lf 8855392017465150701620) (lf 11544125602) (lf 11544125602)) (node (lf 102762974726248130400632900) (lf 1035953265735155812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105595) (lf 8191210137324945391642) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 810733700873879580) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 737338) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 1130525561656688652) (lf 1810525) (lf 1810525)) (lf 3293473)) (node (node (lf 6375596055) (lf 774711503340535848) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 125359358771296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930162274341) (lf 1130511269750145062) (lf 59930162274341) (lf 59930162274341)) (lf 3424613))) (node (node (node (lf 1630343) (lf 963862685005709336) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 918828888023990316) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 117654858448982) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 7969687071156861091852) (lf 974965) (lf 974965))) (node (node (lf 1450129) (lf 1035944469373550616) (lf 1450129) (lf 1450129)) (node (lf 97318390243469) (lf 1035926878798266420) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470487) (lf 1117024657037197418) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902398014) (lf 972865487422292000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893705) (lf 112160655638556) (lf 5972893705) (lf 5972893705)) (node (lf 34638307581975) (lf 7114276922) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130494776001740822) (lf 14832738461) (lf 14832738461)) (lf 3244337)) (node (node (lf 53328528777241) (lf 117659019165736) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 16643981418) (lf 15235326147) (lf 15235326147)) (node (lf 7986798631) (lf 1130511270421233712) (lf 7986798631) (lf 7986798631)) (lf 3252619))) (node (node (node (lf 80999653353768227677749252) (lf 1026915279751708696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 9150593961442522431532) (lf 2751782921) (lf 2751782921)) (node (lf 1827023) (lf 9150666042126304673878) (lf 1827023) (lf 1827023)) (node (lf 958565) (lf 7010483405318030360596) (lf 958565) (lf 958565))) (node (node (lf 46731190542357) (lf 8456454168) (lf 46731190542357) (lf 46731190542357)) (node (lf 385063) (lf 12214681654) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 138003608412254) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7305793463174249873470) (lf 3178761) (lf 3178761))) (node (node (lf 10470252690) (lf 918820093004709916) (lf 10470252690) (lf 10470252690)) (node (lf 8120606761) (lf 116561923440716) (lf 8120606761) (lf 8120606761)) (node (lf 1008928926440472734) (lf 1130511268944838682) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211591)) (node (node (lf 2886000675) (lf 963862685274521640) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 112158642487372) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 138001863475268) (lf 62129454227497) (lf 62129454227497)) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 475147) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 9150666016837537234984) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 8855401042256591503444) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 7969660047360073564168) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593105864873607178) (lf 1080963973643681816) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 96768366002312) (lf 12080332852) (lf 96768366002312) (lf 96768366002312)) (node (lf 5704933395) (lf 9150612004428334268512) (lf 5704933395) (lf 5704933395)) (node (lf 17181909236) (lf 7969741119849947774998) (lf 17181909236) (lf 17181909236))) (node (node (lf 10256777044238889312274) (lf 92369446043676) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 132503030833321) (lf 1035927976967716918) (lf 132503030833321) (lf 132503030833321)) (node (lf 52233044189259) (lf 720652914447876108) (lf 52233044189259) (lf 52233044189259)) (lf 3277079)) (node (node (lf 8117414157133615939724) (lf 1035913683316555804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094074909) (lf 126458199326806) (lf 4094074909) (lf 4094074909)) (node (lf 7181475939) (lf 1130494776941264932) (lf 7181475939) (lf 7181475939)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 10469212184) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1035944469642133588) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523702375) (lf 6494019600652427411464) (lf 8523702375) (lf 8523702375))) (node (node (lf 2214731785) (lf 15033171992) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 8265105214304626065460) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 1080989262411546724) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 8191327230915257237530) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233367) (lf 7822239228152575868956) (lf 48930482233367) (lf 48930482233367)) (node (lf 93091568025196665124454420) (lf 868410) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241869853) (lf 1130493676355878932) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 12819112095) (lf 7822239234749645635624) (lf 12819112095) (lf 12819112095)) (node (lf 105015575691422) (lf 136354475212896) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304034852) (lf 1130525563401519142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178857))) (node (node (node (lf 1188972292932182020) (lf 92366090600472) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 6715398561535624495238) (lf 8855355984270085161004) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980237) (lf 8412724221582542372950) (lf 13758980237) (lf 13758980237)) (node (lf 1007715) (lf 765688909446594572) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 116556688949272) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 12214288438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151174) (lf 137997837049864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303889133792) (lf 7969849213937586257956) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 32437539397651) (lf 123155772080156) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465886920854) (lf 1080989262411497530) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825498701915) (lf 1130511268676403222) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 10625756950164884652048) (lf 126455112319016) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 16644030584) (lf 14161633475) (lf 14161633475)) (node (lf 15503999174) (lf 1130525564072607792) (lf 15503999174) (lf 15503999174)) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 98959939239960) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 1035922479409578028) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695949) (lf 1035951066443415642) (lf 1695949) (lf 1695949)) (node (lf 2007269) (lf 7969741118750436147220) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 1117015860944044056) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 8265060179407863906358) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1130488177992351752) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 7969885257028256448574) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 954848888949997596) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399019) (lf 126457528238156) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609909481630) (lf 1130525562596212762) (lf 122609909481630) (lf 122609909481630)) (lf 3342663)) (node (node (lf 11208532131) (lf 9150548923247225389096) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 9150593979034708475980) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044840) (lf 138001997692998) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506559))))) (node (node (node (node (node (lf 286731) (lf 196619) (lf 286731) (lf 286731)) (node (lf 1017906985415508131) (lf 1116985074618417192) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1630279) (lf 1035940071595622476) (lf 1630279) (lf 1630279)) (node (lf 7181459531) (lf 134704670769240) (lf 7181459531) (lf 7181459531))) (node (node (lf 918828891648401540) (lf 1008905279020367896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046832169) (lf 1116987273641803820) (lf 7046832169) (lf 7046832169)) (node (lf 1679505) (lf 1117018059967332442) (lf 1679505) (lf 1679505)) (node (lf 8121147479) (lf 855765300040679444) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 125352782102552) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 9150548930943806783542) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 1130500272620437512) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 999903577860980798) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477269) (lf 8855392004271011168284) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576050203) (lf 14227816532) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 1130500274231050272) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 16644104312) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 7527082324569524437036) (lf 125905692598437) (lf 125905692598437)) (node (lf 1777863) (lf 1117009263874228308) (lf 1777863) (lf 1777863)) (node (lf 16175177901) (lf 675614717875765256) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 117653516009496) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 131953475846196) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1035951068054077536) (lf 14430134467) (lf 14430134467)) (node (lf 1007723) (lf 972859989864153110) (lf 1007723) (lf 1007723))) (node (node (lf 118209782210711) (lf 6641602571436743295004) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 1116992771199942710) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (lf 3440925)) (node (node (lf 2214846487) (lf 1116978477951549468) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 15033172058) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 85769020735512) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012546469922) (lf 125355869110316) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 99740291233317385855918090) (lf 1117009263874359380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584177087937364014) (lf 855758702970912776) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 11879456909) (lf 16643981336) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 98964502954036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9002984002601856041108) (lf 1117018060370149476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941693) (lf 792721502327144480) (lf 1941693) (lf 1941693))) (node (node (lf 2214797333) (lf 10469457948) (lf 2214797333) (lf 2214797333)) (node (lf 1098981675319459988) (lf 116554273030202) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241820701) (lf 1130512368053829652) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 12819095703) (lf 92365017006120) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 136354743648356) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 1130511270018580522) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935))) (node (node (node (lf 756683911430455428) (lf 819749693805658136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 954857686116761644) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1008923972731666518) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 8191327223218675843084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1080981565829988376) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 112162400469046) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 137999716098084) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 792726999885283370) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 136349911810076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421737) (lf 1117019159478976570) (lf 3691421737) (lf 3691421737)) (node (lf 69825364451359) (lf 137998776467478) (lf 69825364451359) (lf 69825364451359)) (lf 3506491)) (node (node (lf 123156108132508) (lf 7822338313941447966760) (lf 123156108132508) (lf 123156108132508)) (node (lf 11953868503918561476612) (lf 954875278302806092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 1130522266477199422) (lf 62129454243941) (lf 62129454243941)) (lf 3375485)))) (node (node (node (node (lf 9518817198302440800260) (lf 11275395112) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528894308389) (lf 8486529186987256873000) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504854511682) (lf 1080976068272013388) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584194667) (lf 6051162634893771505672) (lf 7584194667) (lf 7584194667))) (node (node (lf 253969) (lf 98964502642712) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 100067638165556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1974497) (lf 126452293746778) (lf 1974497) (lf 1974497)) (node (lf 8523800631) (lf 8191327227616722354196) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248530) (lf 126452293746712) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 91882494582086001678942224) (lf 100062672404534) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272279) (lf 1130522262853320712) (lf 15101272279) (lf 15101272279)) (lf 3260687)) (node (node (lf 88521223397525) (lf 1035913683048022044) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550600218) (lf 14227947604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321377) (lf 1130511269347491872) (lf 15101321377) (lf 15101321377)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 9060728922) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613961) (lf 1008922871877861460) (lf 1613961) (lf 1613961)) (node (lf 1080994217999302828) (lf 720650714149552136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695903) (lf 7114014744) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 8855355988668131672116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369477) (lf 9150666047623862812768) (lf 48933972369477) (lf 48933972369477)) (node (lf 893021) (lf 7969759136447480545306) (lf 893021) (lf 893021))) (node (node (lf 963870386419851398) (lf 774704904928591900) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959873587) (lf 13690830906) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 1130511268005314572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211553)) (node (node (lf 4228112411) (lf 774711501998358568) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 16107044954) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139264581) (lf 1130496976098770982) (lf 57731139264581) (lf 57731139264581)) (lf 3539297))) (node (node (node (lf 1122439) (lf 819747494782369816) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 136350985551916) (lf 100616656707747) (lf 100616656707747)) (node (lf 13826097355) (lf 1117009264277127252) (lf 13826097355) (lf 13826097355)) (node (lf 7584161841) (lf 7969660049559096819724) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187977) (lf 963886874261880856) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 1026919678201331764) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 9150666050922397696102) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800639) (lf 855771897110446112) (lf 8523800639) (lf 8523800639))) (node (node (lf 2214797321) (lf 85769020981276) (lf 2214797321) (lf 2214797321)) (node (lf 3691307031) (lf 117656200593466) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 720658412006014998) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 1318945) (lf 92367432925224) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 136354877866086) (lf 13356277955) (lf 13356277955)) (node (lf 7047274567) (lf 1130525563669954602) (lf 7047274567) (lf 7047274567)) (lf 3391859))) (node (node (node (lf 614411) (lf 954857684640038936) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 94565114265644) (lf 3288670247) (lf 3288670247)) (node (lf 778319) (lf 1035945570495938646) (lf 778319) (lf 778319)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 125351037190168) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (node (lf 972895731106496662) (lf 138001460928574) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3350935) (lf 8191327239711350259754) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 8265060165114212745244) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120623145) (lf 1117024657037197370) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162959) (lf 1130496975293464602) (lf 123710025162959) (lf 123710025162959)) (lf 3547567)) (node (node (lf 1335331) (lf 8265096200508301541416) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 1008918473160212556) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 1130514570298343492) (lf 62129454243881) (lf 62129454243881)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 9150620980841263448104) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503843527) (lf 963886874530332756) (lf 15503843527) (lf 15503843527)) (node (lf 7584194661) (lf 5534689829625983565832) (lf 7584194661) (lf 7584194661))) (node (node (lf 385055) (lf 1026920777309929496) (lf 385055) (lf 385055)) (node (lf 96768366002340) (lf 112162266251316) (lf 96768366002340) (lf 96768366002340)) (node (lf 1728595) (lf 131949851967578) (lf 1728595) (lf 1728595)) (node (lf 8121032793) (lf 7969714098252183502870) (lf 8121032793) (lf 8121032793))) (node (node (lf 47832447000599) (lf 1117024657037197336) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 1026920777712959542) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885013) (lf 1130485979237498892) (lf 16711885013) (lf 16711885013)) (lf 3195157)) (node (node (lf 6936696433977169445004) (lf 1026906484061798428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124077) (lf 14362034262) (lf 4094124077) (lf 4094124077)) (node (lf 9445746397716005191840) (lf 999887086058979360) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 774704900767711256) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 819749698637578284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 1026937270387376212) (lf 1663051) (lf 1663051)) (node (lf 7584178223) (lf 738665112659066888) (lf 7584178223) (lf 7584178223))) (node (node (lf 1140957193) (lf 14227767320) (lf 1140957193) (lf 1140957193)) (node (lf 11678343330) (lf 9150539922645040398388) (lf 11678343330) (lf 11678343330)) (node (lf 102762974726248130400632852) (lf 8855473108646722584676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056429) (lf 855768598575562778) (lf 2056429) (lf 2056429))) (node (node (lf 1677910037) (lf 8855247889082935050268) (lf 1677910037) (lf 1677910037)) (node (lf 3557187605) (lf 15033172026) (lf 3557187605) (lf 3557187605)) (node (lf 6510321755) (lf 1130485979774369812) (lf 6510321755) (lf 6510321755)) (lf 3195173)) (node (node (lf 6375858207) (lf 98967321215016) (lf 6375858207) (lf 6375858207)) (node (lf 12819284142) (lf 126458870415456) (lf 12819284142) (lf 12819284142)) (node (lf 107598678076773038304280644) (lf 1130512369261789222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457381))) (node (node (node (lf 1122313) (lf 92365016858648) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 8265060173910305767468) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 1080981565830021206) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 7010483400919983849484) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 116555346771992) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 1116991671688314932) (lf 103915728511117) (lf 103915728511117)) (node (lf 65427317907527) (lf 131949851967594) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018097) (lf 747687705076613156) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 65425170161703) (lf 8456454202) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 1130496975025029142) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 53328528777233) (lf 11275026472) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 1032298) (lf 13624729795) (lf 13624729795)) (node (lf 6912794663) (lf 1130512369932877872) (lf 6912794663) (lf 6912794663)) (lf 3375481))) (node (node (node (lf 81000833945388945089052676) (lf 1080958476085461016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766631) (lf 1026915280154820652) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 1080981566769725526) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7969714097152671875092) (lf 958549) (lf 958549))) (node (node (lf 46732801155093) (lf 1026943867054456856) (lf 46732801155093) (lf 46732801155093)) (node (lf 516143) (lf 131953610063926) (lf 516143) (lf 516143)) (node (lf 53332287348821) (lf 1130480481410842632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 7969876249829001691198) (lf 3211529) (lf 3211529))) (node (node (lf 10604470418) (lf 8855355975473992138780) (lf 10604470418) (lf 10604470418)) (node (lf 8120606745) (lf 13690945612) (lf 8120606745) (lf 8120606745)) (node (lf 123160269340830) (lf 1130512368456482842) (lf 123160269340830) (lf 123160269340830)) (lf 3227975)) (node (node (lf 6644097059) (lf 8265105207707556298792) (lf 6644097059) (lf 6644097059)) (node (lf 14295867589) (lf 8486511192379956658252) (lf 14295867589) (lf 14295867589)) (node (lf 66527500738601) (lf 1130514570432561222) (lf 66527500738601) (lf 66527500738601)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 9060433978) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1080956278002286632) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 9150548947436481200212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 5682272789415183171592) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 1116992771199516696) (lf 1187975) (lf 1187975)) (node (lf 96768365985928) (lf 123157382692916) (lf 96768365985928) (lf 96768365985928)) (node (lf 6107619411) (lf 1026943868799320160) (lf 6107619411) (lf 6107619411)) (node (lf 16712106200) (lf 7969849206241004863510) (lf 16712106200) (lf 16712106200))) (node (node (lf 10256777044239291973655) (lf 7527028272577902870556) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 132503030833297) (lf 8855473083357955145782) (lf 132503030833297) (lf 132503030833297)) (node (lf 52233044189211) (lf 1130491476795719692) (lf 52233044189211) (lf 52233044189211)) (lf 3293463)) (node (node (lf 8117414155484147122316) (lf 9150620974244193681436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 14362165334) (lf 4094009373) (lf 4094009373)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 954848888546885656) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855876) (lf 116559775957036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 58829979639883) (lf 8855473099850629562452) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181492303) (lf 7969786148149640167432) (lf 7181492303) (lf 7181492303))) (node (node (lf 3288473609) (lf 15301640216) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 9150548929844295155764) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 1117018059967381604) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 972862188887408666) (lf 2105565) (lf 2105565))) (node (node (lf 1677910025) (lf 819740900128636956) (lf 1677910025) (lf 1677910025)) (node (lf 103915996881045) (lf 16107044922) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 14966595743) (lf 819747498272145448) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 15033417824) (lf 1597507) (lf 1597507)) (node (lf 130307497681093) (lf 137999850209318) (lf 130307497681093) (lf 130307497681093)) (lf 3359083))) (node (node (node (lf 1188972293469052932) (lf 1080956277062172696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8486285992611741450374) (lf 9150503889449974857772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931085) (lf 8486511197877514797142) (lf 13758931085) (lf 13758931085)) (node (lf 1007699) (lf 792710507210866700) (lf 1007699) (lf 1007699))) (node (node (lf 5570256915) (lf 117653784674328) (lf 5570256915) (lf 5570256915)) (node (lf 8707709974640019669132) (lf 1026920777309962294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 137998105485324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 8191210142822503530532) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 125354795368476) (lf 50029725442067) (lf 50029725442067)) (node (lf 12752183462) (lf 1117018059967332410) (lf 12752183462) (lf 12752183462)) (node (lf 53332690034719) (lf 1130512368188047382) (lf 53332690034719) (lf 53332690034719)) (lf 3178809)) (node (node (lf 10625756950164884619280) (lf 11275157544) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235375299) (lf 954875277229064268) (lf 15235375299) (lf 15235375299)) (node (lf 15503999142) (lf 138000521297968) (lf 15503999142) (lf 15503999142)) (lf 3473785))) (node (node (node (lf 95118293049477) (lf 12080021528) (lf 95118293049477) (lf 95118293049477)) (node (lf 2751766537) (lf 8855473077860397006892) (lf 2751766537) (lf 2751766537)) (node (lf 1843407) (lf 123152416637018) (lf 1843407) (lf 1843407)) (node (lf 2007253) (lf 7969759133148945661972) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 123153758814232) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 954863182601158710) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 1130491476527284232) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 8191246185913173721150) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477275) (lf 8265096193911231774748) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638710399003) (lf 13691076684) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 137999044902938) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 11476967587) (lf 963862687690440744) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 8486529206778466173004) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 1130522267282505802) (lf 7315742795) (lf 7315742795)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p33035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40360d183ba9fb709ec7e0823f06063f6c69290050ead402606b80dd1f5235ba3abcdc1017601a417583031b0a0edc1dd835b0346072c0e18d571b9e1d5c6b74fdb84f63f0418180530d761ae403682f1201a40441db83bb06920d6c05081a30396070c0ce9013057e405423780bb057e3f6c6a890091a9940566cc8d7d201305f44944fdb85e201b404e870d0dce1c6c80481191fb603746be5009826e04ec69d8ffb20113f6e08c811f0012037426c8fdb1aee11dc6bc50139a3e345c69a8d19018204ec2378ff581ba3fd2808c3032009403e02c800102310c46188809ca01b09ec1818d271f6640160de83ba9ff700ec0334fd988e202ca7d9c2f100da0c0c6c383b7077602e41ad81a30396070c6ac8ddd1ae21d5e09d846f02fa3eaa13dc27b00860c0c7eb86b70d6a3f647d681a30396071c0e181bd076e0d243ab8ffb051e095c3298fb31ab2400c6b34fb3a00a11bc7f38fb31b0e35c46e08d070276037417880bd1fe9402e7fb809c9f673f9c175900902763ff480082b90c9e020c6e881791f6540266b48cff01ba02fc09f8ff59fea0272803c7d50e3540166ee8e0d2007193c800cbdb1fff2f4c31e8bcc9ff71d5c7fd4ffd81823e0a7fdc6b50d6e194c4ef89e50c6627827fcc6b70d6a194a7fbc71b1fe71f5438647579fae07f4021805304ca097c7f987569feb1c3c7a481189fe709940338ff1850a0a1c68947579fce19ac6c38d711b8235646ee82f101ba04ec23781190e361b9c386809d017a341c21485dc86231c4418886ed0ead3fbe7f78d7d036a35327f7c1ad036235927f6c00508153fae1758f829fd318246b04fe780d601b46b7427b860609ec1dd4fe59ae206b46ac4fe39ade06b46ab4fc9832a3dea3afc33b026e0dee1bd81190e8a1d7a6eac77f08891d163f1871884f71aec35b83031fae0b6c02980a10346072c0e381c3037a3f2403682f11baa1d14132827b1fc300e40334dd59b42354c6b58d811b5603042378c8502763eaa642c17902f6020c0208d3c8e8b0c0c7eb8fc905e201b40de81c3038e072c0d180a10d761adc16d866b0cd21d146c38d711ab237742378fdd1a0e00e4043845d08be37642e48dd50c12149c64285b31bbd3f7601480bd0272016404e8f7d9efa1bd23a2c3031fae3f240f981bd0386072c0d180af0d761adc16d82bb0e8a03047ed8f971b251d16178806d1fba1d4c36f87090e8a0aac5288fdf8c8202727eec2f106193f260de81c3038e072c0d18dc11ade355c6e78d8505d601ac06e846f0182027438686e70e363f241db4fdb85e201b4234860914de0aac3a386e30e1602740608d690a4e366213dc27b04fe341a7ecc0a107753f5e10182b69fab17342074fd383860eea7e8c30107753f3e173809d0e1a1b9c1db873f0692091a7e6cf871f970d241db4fc9869204ec08c4fc7835a04627e2c19102e5105e20b85dc9f87013c0334fc18d761adc16e82e106023ef27b8c0a11ee13efe1708fbd83fe0ada7ddc7e30ee53ee63f2870a9f6f06f47dac2fd07753ece03682e501823eca7c9cf930e213ece0ec8fb1813a3ebe7be872c9f5b0c0c1dd4f7980a2014c1b18f789f57037404e87090e161c3436f86e30dce1cb4390871b03b605a42ac811a9f53070c0bb4fa781c204a27d2c2471f471c743e287409f43046402c8f9f8e321f8c37a4f9d885213a27cdc363076d3e663fb87cc9f2f11742274f958e3e07d47c9c2470dda1d0a7c8c177003e114c7c7c0b107753e3623b84f29f170c0c1b14f898e8602743768710847f0c041594237846e004c11f4f8783ea091a7c2c0e702ed3e0e1868f81813a3dfe3a98f7d8fc61c227bdc04101053de605380a907793dde05080a307793dd60fe825c9ee71ad4334869c8f93014c18181fd04bd1bc637887c89ee3028c1dd4f6f947e13e452043b98196019a1dbc3b9015a0eda7b6c67f07ee15442614f6b840a19c27b4c67b0a2e1a6a379c6f30fc13d9e2a181d50b0d3d960b081889ec71a0c7a14f618d020d0a7afc1cb077602c42bd4f5d8b0e19dc24c87a90f1212da7adc68f0da93d0e35286d48eb31acc7a187588fa31f4433347278e4e1e263ee87889eb319ec34e4f578f3a1eb43b347978fee1e5a7aac4dd0f0a1e3e3fb878e9ea71f743ac4f51803a007c2d54f4f8b0a1f6c3ee87a89e9b013c066829300cd3cd61eb8f3488ef11dc1eb8452981303840854bff97fe30242f385f31815302660985e918112ffe6028c030bda2ffa7a5c30f0e761f8c3a94f498f8a1c727a3c6750b7a3d1635987b51e871f743f64f41840219c279fc47908a53cf606581bb03c93cee07284aa8d433cc479941ed81c204320f3c1ed0142079a28cc5190d413ce633d86a09e6f03441934f3588ee112a799cd0d0a4e3442796c6810456172a275c42109d515de1e88f2c8ae715dc05785729e6306fc2c78f2f88ea15e2796c45b08e2112a795c2330442008a794c555074a1b2a793c5550d953c9629d86a9087a184c791c52b1e431acc3cb8f1f8fee1f9a158c20305613c763ec87b38fd61eca3a7c6b30e9e1f2c3f7454d8a9a1b2a299c6a90aca11a42994f1b8a6e14b278cc0e501d6066a23fc47f092202ca78bc7f70fe93c561cf8a4c9e27128c25280228c6f18d431b809c9e23080c17f82629e1f14dc3548559093e14aa786c9d509fa276234cc6730d31) (ReplayFast.packedGroup 6 0x99413d84cf08ee3f6c1858dd51b5e373c6b78dcb08de3fce0378f97038e3f6c6e781b1013a1c3437383b70e7e0d241254f97817e10a46824f77857201bc385870d0dc61b9c390877f0e7e092c1248349001200347bb8169088605e422a8073011234926eac30105660adc10b82968617071c2678fdb1f0a0234175826504f60c2c32486091f2e35b46ea8dbc9f2f01b40fa8fb305561cf43f287469bab09ec132808d099e192430485271759192603681c71fb611dc7c28d791b7238040d881f508de3f3c05f864588523432185c06d1fb611dc7c282eb04ca0ae415d82bf0c8a193c18586491af236e470081b11f6611bc7c447c39fe61cfa324c26508d218246ea806d0c921b9c39f8fb31b7d192638687c3013a19242b38bac9bab01b469a8dab1b7a010c06480871f66115422f873d1be61b8c1e18dd48c8b3f6c7c282eb04ca3e5c23486090c8a1f0c373873f203e3ecc6de501f84ca1adc35a865319223ecc2938d6c9f2f0afc15d82b900da3f6c23b82eb1a6636e46d38e011f66010c237873d0e7e1b8c37387210e1a1f0c32282a71f2d3f6e23d8fda9f2f11dc7c28d7905d6032423980831fb605e4700846f036202740b380c101b6364c7e48d489e9718cc6474df59b7234347d980bf1e9536a60d2817d013a01dc53fc7090fc61bfa485c03901051df65b4863316c51bb635d86b9007200ec0cf44cf84f619ac2f2808d05d609943be8fc1047e133c6928daf1b9202ec23686ed1a0a1ae435b86b50cda19a421784330ca6374434d8dcd0986193c61f890b0a0e333a376c0251c0a017412486f5001a1b7c3b9840a899f071c7c2877d1f8208fc7f3827b0cd6179404682eb04ca133c6d486ed08e2113c2428df5057e29f4541863314fd37d66918d3119ee3ecc2368e049b5309946fa44cf84ca030405f80bb1a3e33dc79884ce8efb09ec33585e5038e3e1404682651b52409c7f390330dda1c4e2388f968ddb0bac37786ed018202fc67f8cfd1a1a1a843048c8a8ddf11a42368df68ddb1bb46db8d771bee3ecc304873f16c6322c3738163205d1bb63778fb30e8638143768d0d0ef6407a377cd6d1b7218241e28b631916102c0b1877d013a1bbc3894e058e761d0c36f86ed0dea1dec702503384f6409c04682eb04ca36bc6e48d0508da02fc064903301623e5c6e583c508161dcc3bd86df0dda1bd43a1805d00060922819c1c71f0a35bc7f38051077a02cc1a484750496373c39f81b120631b9c817c70d0139409e18082b305a20a527f6c09d0e121c3436f86e70dea1ddc702cfed00b936a613d866b0bca02341328e051bea36a27cec09d08161c343ea87769be3071c1dd4da9811a09ec35b86b5085e10cc3298da90c9e409c6e84da98d6a19a434d86b90cda130c35b866b0b86242c65b8c3f199e141c6e68e0b1be20c0415985b305a236a26fac66b0bca0bac35c86b70d6a19b4334842f0866194c261869b1bea193c4858f9d187e333c3a985070dbe36ec39d8fb29beb37f46fa8dbf08da0f047d9840b201b1d0c3d1877a9f3b33245b282a7061d3816061827b0cd6179404680c11c0a3e7435b86b508ea3cc43298f971b36364c327860919913e760e3805108ea3cc405983011b0938161758265099e38147ce900ca05b07bc15b500d8072071c02882650d761adc336866b0cd210bc21985c309d204bc0958349003a03841258297068636bc168823c9c0b409c6e744cf85d6133c6de8fb308661cec7028e0d0dbe1a5c32787bd0bf9133e17586b50cda19a47ce8fb31b6e10cc6df869d1b7613a434b84cf18d93ece0fa82489f3b024c39d87430dbe1bb43de877b1f3a10cc6fc8dfd0d2e193c2fe4f9d881610341e084cf085e10cc6f8408d84ca09ec6d88f9d1f66023405a901d204e3704806829ca03f0f14205500d807207d40e38f851ae20bd480f873d0e861b8c376900d0ef63774815c475202a3e5c6ec857d1fb61334814cdd72047175c1e2840ea03f0bd4814500da02a1d1c3bf900d1f2e376430485270556111c15c8455010d407613d8f9a9fcb0f1426c840e9f67405413d8db105ea09947d981a3038e070c6ac8d7100d640727d9cf9d04f636c481190271b823ecc7f2901e9f6707d417a82651f6640a612490178ba2377a7d9cf851ae2405417a873f0dce1c3404e901703623eca813c30105660b4414b50258bae102a811c06b00da35c46e081770602408600e82b6a03f356480a82f504ca407604e870d0dce1cfc1a782471f0e07bc6e0901b86020ada7f2d0171fca40667e28d869f3b3e741db5017834a069c6b88f851ab13f6e273857c9f3b09ec6d88fc1047e37040fa8d27202a0bd41328349048e1cfc373870d1f3a01a40d181bd013a02e46c34f9d9b623f0411f8dc103ea0bd41328349048e1cfc373870d1a4e01a480a8fdb013a02e46c38f9d06c54056234846d2027376423b8dd69f3b349c0348f311bba11bc04e80b71a0e034c7988f8500a21aec35c866d1e7a07ac0cf859301c23e74095500d88de11c42398dd91bae3fae30483c50a4e11227edc3631f0a35c40d881a51f6737743abcf311b0d09ee181900d0eae3f6c13d8303200a3f0418183b707760d241ad81cb03863fac7d98d269fd71aec35c819d05e201b41329013057e4054237806d057e02ec7f5501188ee37ea3abc27b1f8208fc69290110ead)) (q (ReplayFast.packedGroup 6 0x1f8c0e587191afa15a408f46d59f6e35a46a6813b1f02031c351871f0e6a416c08f8041010605e42b281db017a0edc67e829106c5159634685610da90dee15c838f047e35bc1518fe720f21c5c6b58df120f20eec6a681a3039606f46be8d69027615941bd8b0e8acb158c2b2811f0e3a1f143878741013a3e1c05e8d6d051e33f21c7c3310e2e0e3c6b9471786621e0c38b8349210e3e141a78d5aa0ff11a46f247179f0a0d248438d5b057219a435a8db32112368c14781fd051a342415a869d1ba641f409f8dc5017e0afc02c8d2b0dee064c3f28d450e2e036483f836b17a942267c28349210e356c15c86bb0cd208241a0908902ee02b40dc82b31b1a371409d82c31a56064c6a2833b1115422635d866904120d041a4908701c6351419d8aa4a10f41e4842c1c307791e0e1988fcb1ae50cc682a83308e2b0ad4159801d015a05da198c715074e0e3c15c8d6f0f0607bc15a4191872e1a8c0c883a70e2a0e44198832f071e1e0a567c0e302ed1e0e15c8d6f056a0acc009802103fe080c05180b105c60be42298d6b1ada35c46bc82c5048e01bc2348d190e86021c3d184550f0611141e1845f1ae91c561d3871520aa2b3a568c02b00b92b3e5678ad105722b3c84283350cd219ac35a86b71ae20afc57a8d1906be010c127823d0d3a35fc2e18bd50d2e10b46bd50858cd21ad45528af504560d7c5e1825717961a746bf90838bd22f52568c28d06be2bd2567c6bb0cd219ac35a86b71ad60d0457a835f04ae1a746bf85c521062b3c56885e915ad420e1088bc295b32b642e2821119811c5638a905587522f5a38ac3a7071f3e141b08af4866706e47e24191872e1a8c1c6838f06660cbc19682a303210dee1b1828d04f5064615c9055032241ec67e837b0e2a346416182bf1ad60a4c6b8437b9f92068c0e3837b1a993f2683c83ba8e2b41e438a8df11a991c5609b8d391f9204ec6b44191857235cc6848f851ab6420469580c31216064c0c88d451b1a04cc7c28d5b0186242c0c88d8d034e064c6a281190e321c743f187c50e2a1d0483f8f87006636cc1478da2a1030b0c15f8da30526374a82ad0551ae63e146ad90831b1a06e40bb8fc501c634ac6a280b7026a4202841cf851ab602f409c90809f0b07047c25081a0fa0ae402c86f50dee1f8c3f2873b0e2e3e1c6d9907f1a560b0c15f8da3051a374a83fc1931a8a03ec0bc817302ea02840088082a0fb00940138d2b1a8a064e071819302e94156036907920f60eec05781a3038e072c0de8d4d1afa35a405e813902321c6438e87e30f8a1bd4387809d08d6119c82a8d78a0f73f4c83cc2fd01193fe619783a907193f260628fc89a2b04e409a8d3b1f8a3452799c45f010d1fd63fb87f51ec526d638b87e50ded26be183906f1e6626d44d786331ff226c283bcd6f0c1235e2799c30704f609bc1438dbe95133ccc67e4a7184de36f2535c1630ace35f2530ca8914e229ac53084d9087a37da83ac2871c1941ce6f88362a0e3000c02e506f860e0232836cd050272018281bc46b08ce40da835c27d1b3941a6061890a9f53038c7d4506781423dea832d06520ce34540bd8d18a0cf06140be8d38a0cb34ec6b481831a3d34f669e81331aa5418e0279061819e019a82fcd93034e35827c0cf811a9a06946a8505d834636140d281a71ade3e146ab505b8232037406c8d38a0870aac04e8fb90e8d37f68218dfd1a4941660618066a0af11b4231901f08521bba82ac477203e357c012813900b1414e6e584771b913f3e0fa8fcea0a30c0415b81ef1f9d413e227901f08aa009403b504d83ea175c126504b9f0e092c2eb8dc8a093355c6a08d05208f04d408c5045817e02ec67b5043858a0afc6cf50418faa1be281fcd0d08ee342a324c2710c9140f63048db8a07704e40ec503988d211b481bcdb908ee36da81ac09d1fee0482819c4cd09b215f46de4dd58d6e1ad433586530bbe375470147618fee1d82817c59303d5409e1a78b1ca03f11dc227845d1a6133262e78cc8a03b030405f8cfe9f2f2f2c800863917ad3e060d381ad1ad13c7e2688c549bfb0aec6904dd58c9e174458f4b2596522c9431c8b1c811b023480e4649804e0162185c1bd06c60ef2046c1c71fa2023215ecdb90bae37da046c30b04f60af404686491b7133c67c0830e8c9309ec23b85d4899f1c4c691408d84f60c2c15e84cf011a099432486e78bae17446fe46e39ada35e42eb84771aed0af60e38f85061609ec15e8d6d0ba235fa15ec4cf0c12071c185827b057a37546de8fdb0bab36dc2e9c5cf1b7d0af62678609038e3e147f3830b011a0e9c2ea85d30bae3e5c37182c1057a1b9c294852119e21a8c7e687cd07122db2678ccf11fb633d23e6c6670d663c7c3e64fcd8daa1acc78f87f48dcf1adc35a86e68e7b34c47ed8d348dc707d430482eb04ca0aac3a386e30e7a3f327ccc5b90cce3e643d84f978616133c3048dd58d6e1ad429386e7992a18e43298c90899f071c7c28fe706160234175826504f636bc6b785d71b9211dc7ed8f971b96373c23481b10a4e0274385870d0dc61b9c390877f0e7e133c6ea8fcb048d375615c85d71b9211dc6e58469001200340f881690886367c0bc80731a4a032436fc0430105133e23482eb013a1c2c371877f0e121b7c3a98fcf061e003431884488617071c7c2808d05d6) (ReplayFast.packedGroup 6 0x92a86dcae50e2a28dc1538d84a18b02547c281c304820d9457646fb812a3e140e1824106ca06e40e281a320fa36346f580bd0272016437a86f90df61f8c3ea87c50e321cc486b8119023e2c4406b8561218943666c984771b21435e399871d034604e408c811f01ae1564862c17502f2076a7d7c1b904d609e48628faf21a7434c6d650d58da60eca869c2cd1ba1434604e83b30e1e1f143b650cf9b0a0b346c050c5817a366a7d7c09502ae423c0dc81a3217e1f1438e87331b36090e0d181390232076406b90c4812b070c1218355012a09e46f6481d813a3ebc0ef424382ae423c0dc81c31f0a35446ad80bd05e6090c8608271210620741d48828a1073e140e18d5b038a359486181a31f060ae438a8d57054e420c5a142439f0a07146b290c30386356c17981b91aa202f40ab908f034602bc05690c9013a1c243f186ff0fb6345c01282431b2a34dc071817502f201dc03a84550572113c38a90cd9ac2432e3048d5684873e143ed8d17004a07146b290c30386356c17981b91aa202f40d180ad2192027438587e50dc21c243f186f50dfe055c84780a100b20994121843b02ea05e403a82b9064510ee7c281b91aa202bc00f80d701c6114c0078d371ac210ec0c280768fb73e140e28d652186070c6ad82f30372354405e81a3015a432404e87090fc61bd40c98d37004e051402c826504d6354c3ed86dea19301b40348d57218f0b3c68b50c388ce11ac6b084771abd02560dc81c3015a0d5483e8d8d017a04e402c86f50dee1f8c3f287090e321c04861809505ce0bb46e98dc50e2a0b3c15b82b91a56007403a90c582f205d2861c1c30372363409c80bd038a37ac0d190c31a8a036408d84d91bc611dc6f2806f08ce0272861c1c30372363405e81c51bd6068c057819301c634ac0ba806902f20274233846b209e3792860cdd306aa35623edcf850fb6354a85fc2ed03ea01b43878741013a18fc126508585fa42127dcc00f013a3ee4370474d8f461d3285ec1c706bd42ee6d08fbd1b810b360ff82cca1731ddc20450b788a6376285ac2f91b5d0b3e16782b294ff29fc04e49b5804e02f40bd805b01f726d407d4333817a02dc6c183331a4542ce06d80d91ada3e146aa50999b820e1c6e942cd859a0ad26cac1352131358e6ca8d62a163011c0fe8234a15f0e1c0b350ab816e42aa856c0a1064542ae03a805b20821c0a854c0dd0231429e0298c60a14b01b41544fd79fae027220bc66b082d428e35d86b905f60c8c05080c702e605dc07181a0a1430bec191509f8d761adc17082df213b0be415b509b8e221c1c04e846708d6413c6c947638fd61d8a803c0bd034e076408c90070e61345635d81730d7205dc07181a100e23e1468a8d37213305146a8508f871e3e1456c8ad786c20d8c0e18fac871f2b5c6b8838f050e35fa56bcad71a720e3c132908f009e00ec06680668fff1ae435a866d0ffd423e8478cfca12f1f5484ac7770815423e8478d7ea12735ac848c0c705aa0c8a847c28b071d1b7e06382d50dbd42367db8d7095af03bc35d8669211a0d0c56b508d871e0dcc461420384060bfc15b508ba11603cc07b8984a117235c07c884695af0e3c33486b511160de434e8ad6a1131d3400790878f461baa841cf85038a1b4c6b2507b85f6097283cc6b30fb21fac3f4506f813a3df67be805aa0b7004401c81a102e941567d881dc9faf1f143874d959b2a35440a88cfa9b2b050409e8cfe9ac7358c6ca81391a1d3dd605080a71ff537c628785968de71bcc3c54c6185f63dd23edc6bb0d7202b405081b90fb60c8a56ccaf5071e0db446147ff8b0613442ab84ed0b2e31823edc2d503411e663f587988f0f1f743ed47838e22027238bcd731f0a356a36ac7eb0f0d0e3e4ef819183220a8c1c786d51f0a1c5c6e98d5b0f0636340d387ff015a02bc0e28deb15b2371415b8fd7004236cc22982e71bca01bc2338ffc95b311bc56c47ff9f0a1c5c6ad87831b1a069c6e986bb0d7205dc0b9801d003e038c0d087ff1b8a2b6423184691653114c6f24ad985ca01b47fe47ff9f0a356c0d38715056e020405882e3089e379403784691ff91e0e38b8f851ab6374c0dc817702e63f1400e801f01c605e46958d4500d202ec01680750e021f943858783056e02c417184531bca11a404e8f31036a37aa3c1c6bb0d6e0b745254735856e371238bcf8506c20cc236ac38f1ae60cc436a838f04a60d7a36ac38f0546064436a8fd70e2e095c52586bb0cd21ad435b82db044e1a746bf8bc321062f2a38bcd7306630cc459e46d5967a0e3c6b9835f066115a67c38247205a35ba1c7c2a320f641bc6b842a383220a8c83c8fd303220a8c1db8191054641e41dd81c706c641e41dd81cb1afa071c6a681a31f6e35a414682911fae35ac67e8d6f1fce11bc1788fdc85472cf41518d7314960cc418e8f9706f7095c1af4331a0aa2bd2151cf8505460c7452542a386c22cf4334866b0d6a1adc57a8bd317ae0ea46ad834f1b660a3434e85c51bda2f542f98bc283232cf41c790791fa6064438b8b29071e41e483986bb0cd219ac35b808d051a35ac1a08ad883230ae41c7823f1ade0a8c7f38f7920f21c5c19881910ed21dbc3ff837b05760b0c6b88d191f6e031c6b48df11a9a3e0409d86d50f461d0c7c38d6d052233f405e80291fba016423186f50166))) (q (q (ReplayFast.packedGroup 6 0x1d2e035835505e604540d180a1015a015c0df90b31ac642a438e87c50e821d2c7d0826504e209ac6c390cf064607d41c390bf85720aa2859c1bf01ba068c2c58573099a048438e87c50e823e8413c8d9aa12735f40df8d688e0b090c6c181bf1b7a02b408a830b1b660d9404a8d6d015e1c146d782b70042114c6dc85271f1b2bb45d983a916691c161218d83037e36f40568115061636cc04a8d6d0cda0e1c5a18b350a4e158c6dc8f8d1665090e12181151f351bee135802900b1090e38286fb04851c1637d81cf022a02540e68139017a068c0568d6d1b6603748548705200e1c6c691817902f61f5469f876b20ce424c6d782ef21570e1c1d746fb869e1bea849c2b9059e0b446d88d9d05d209f4014830d00b2410682087548e0b02546b6806b027202f40d180ad02fa076483e8733070e1f146d7870505660ae40128074a0fb0374035872f02cd1cd605681ef03ea1cd2805c45f01091cbe39187210faa1f9438d872f023636560ed84cd0afe15ca37dc34d1b650cce014827f00b10a0e0128d94848704e405e8095034636b41218d71050635ac1668d6f05da1bf413c8d7e850704e405e81a304d60a0a121c1a31b5a090c09c80bd00d642a438c871d0fc61f1437a870f0666349c37d802504d601626d6c139017a09c417386fc866704e40d180bd06660a0c135827921a536560be8074866704e40d190a90e3a1f143a5806b017a028405681f505da1bf41328323057242fc1554243827202f40d180ad048601ac854871d0f8a1c3c199826504e209ac13c86fb212236b237dc1a3015a42ec176901501390cce09c80bd03460a0e17a86fc848704e405e8095034602b412186fd05ce0bb46b882cf1add090e04a80ad04ca09c413590931ae102560d180af015a07140dc80950df60a0c1218dbd1b0643146d78715056e0ae400e802102ea114c0bc8db900de04e484d833303b2401c39990b30f8a34fc382819300ea348a121c20321b6365423782429b2b01b4034806f1a4a0a963898dca8487080c0dc81c303460a946e28d85017a0bdc04e86fb0372080c6c280bd0506090a152c6fb027e365414186fb0386068c152800120fa0464177900a854b365414186fb03460a940ba80d702321c743e2870f21c1365605b90dc854b06e402b82a51b2a070c15290e302f2436c14186fb02ae423c0dc81a3013a1c24386870f21ae1f8c3ea87c521561cb438d876d057e0a9c08f8d871ba6076c2b083b4a1c70bbc1728dd2854b05e486d81a3054a437486b90e185e2027286bc2830df606e40e18f8503461c24386870f0fc61f543e2872d0e36046408f80d921be435c0ed856106c22c4286fcd1f032634ea86ec157211e06e405e8d1f0e2618246c942a582f2055c84781b9034602dc85582b9054a027438487e30dea016413290a2a1b7080c14186fb037207140e181a31bd636646e780bd00da0bbc86d809d04871c2438687e30faa1cb438d8242a1b70714864c4691c0211dc2368dfa85071bec0e281c305060d346f550378c123802141c6fb012a06e40e181a3015e02b414183331b66360c09c9037213643146d78715056e0ae400e802103fe05d42298d9d02f236e403790c90fca1c0403a8d23059e36c4174827d1f05432639781d8a18b025484d90370df606e46c18139038636cc19981a300da0bbc837509b804a009c69181931a7d2066015805a850711bc37d81b9038620643b987e30dea426c01490c51b1a02f409c8059050637b2862c34d0df5426e37d81c321360d346d1509b83861bec10187db0692055c84780ad014e07f4131909b0c12403a84dc66b08ee1772807c34d1bc920661a486fb038620641a68fae9fab02bc6d3847708a636941df84d908113ebe05780ad014e379423b84531bc600841df84d91faa098a7d1c4d9169d206610186fb02ae423c0e186090fb70d346e246fb812a055c84781b9038a070c7c281a31aaa35446ad8d65040602f48618d5700da0bbc04e870d0faa1ddc37d83491fd202bc05680a708ee114c6af8021077e098c2e6840a8df73e140e28d652186070c6ad80951aaa080c6ab82ef0372354405e81a300da027438787c50eda435221dc5cd04bd02560ab908f037207140e18f85034602b41208365012a1bec6a88d5b1aca02f417990c3103243243ed809d1a2e1c24385870d004a1f8c3f287d50dfe1b8439f881b04d6354c1668d5703ea10ec0ba817900ea0a9c3698ae4903702b47c38247205a355a40ccf8503861bec6ad82f30372354405e809504820d940ab908f1ab209c440c90828df706e402b881b0df6365605e901d1b0d1bee40d809502ae423c0dc81a3015a1bec138826b1b0e42ec85f87c50e3a1ccc12146fb812a06e40e28f85034602bc37d82f30dfa365409c8d3b1b32064c0718d1f02ea01a40bc8fa10e861e8c84d4fa1815a3e1c123902d1b091bf637e87a30e86091c00480031f41206e04a81b9038a068c0568faf0df60bcc7d1881b1b3204e437e87a30e863e1c123902d1b9d1bf637e871f201d3e8e7d786fb05e602540dc81a3015a02f405b8d1f03260b3c69d8d85026a03647c389c19f46046240dcfaf0df60bcc04a81a310361f143878741048e001c237809c90373ebc37d82f3012a3e140e1824106ca055c84781b90346431486b86d31382206c86d831d165a18c431b87c38f86) (ReplayFast.packedGroup 6 0x9ec7ca82850c6d3e5687182e91b893dfe7f38d6f03ea1daa383c0ad03de07d486e4637813a3dfc189430f88ce11ac6f2824388ee378a0c0c243038e0604141c2f505ee36ca0c0c7070486071c31b8095030236f46f58d7d0506373c1c390c9061d1d2e8088e00861f0a0c6e781f5012a35f403581a3015e0274385870d0fca1f543a38777055e1824700847708a637ec1df9024850702546be806b034602bc05682b7004207fc2298dab1c0209ac0148469218d06063838243038e068c237828303021d2c035809d0e1a1f543bb8f95061e36cc6dc88298da620a2187c0ad21a60c3c138826b2175434e0e380ad03de1cd415b86d31b9620a62938bb2861f11bc0d1806b013a1c3c3e287a10e121f8c3a981c70ed6175c41485cd08de068c05780ad014e37946f18dc51ba6149c15b82b300420ae420f830f099a18e42b648298da601ac2378bb321ca149c6ec474b8486071c2378095034602b46b68d731ae235bc3698271056e20a40f790e483030a0c2378095034601b40c08d6d1ae207d413890e4850711bc3838095034602bc141908f1ada434c7f38d6f20ee0274304847708a61c34371874b1aed434e04a81a3015a0b3c1668d191ad601a4012826b218f0274861c7090fc61bd402e428388de1c1c12181bb038e068c05680a700d60274386870f0faa1f143bb873f0f4206047ca82831b0636346c98d85219e1b4c29382b704d615b400e8fa1099a0d24096428388de1c1c0d1806b013a1c343ea877703023e5438787c50f421c243f186f50dfe090c0dd81c7012a02b486190c721b21b4c86985271b960acc16782b9050634ca86cc06b015a371415982cf05720a0c69550d38e0e090c0dd81a30ad6160c8698dc921af109c6e650d3812a02b435d86b9059e0b340ce899103aa05f437d8d20a18f1aec35c8db31b7236bc3698527059e0674691817d1321430e2378707034601ac04e870d0faa1ddc0c08f950e1e1f143d0870b0fca1dfc12181c70cd61a8c20385e5218633a46d98db90da6149c1e2844916ae15b42b58c8f0b3e17fc862c38506fe135c26985810f99430e23781a300d6027438687d50e7e1c243f186ff015a175c84b82b705660b3c16681ef0572092413582831a41425e6e28dcb0da6149c6474f95815e02b421b845300420efc15b8daf204a414a0c0c46f0e0e068c035809d0e1e1f143b6870d0faa1ddc38587e50efe1d1c39087090fc61bfc12181bb038e02bc0c08477089e114c22a83bf07a21c4c7ca8fdf204a34c40be904e9fbf01ac6da8d23005605f403b4f959b0640946c8418180d611bc0d186a306163e246d9873519de3794293860916aa0aac64a844708920e041c486cd03013e26369838707610c2e1858d8c903718245aa4707848606ec0e38637012a02b405e80bf016e35a46c68d991b0e347c16787131b0a0c2e6c983870c12149c5aa42438c6e090c04a81a3015a35346aa8d6500d61c1c861830b1aae0adc0ff8d5304d60bd440d876b017e02dc8638d58903717446b3476b9f120922185c2431aaa0bb431b8d6521861c1c04a8d4d00d633840d180ad0d461dac6b085270c1232545aa86cd0da60e041c48d5b0616354405e809d0e161f9439087470efe0aac22384490303188400583cb079a1f340c081688ed71c1c057847708a6357c1df85d708161dec3d1874304ea092231bc2430392355431b82791acd1d2e1df90968c6f090c0e48d550e0e02546a6806b0396356c17981bf1aa202f41b281a30c6e09243a58d590bae357c23b8d6108d20274384870b0fc61f9437f87471036355c1c38609055d1d2e38380951a9a01ac6ad81a3066218fc8724707815a07bc0fa82b71aad18de12181c90396356c04a8d4d1aaa06fc6a880bd0e9601ac179836503461d0c39d87a30fc61c443a9870721820c4c31b83308e0f072412181bf1aa202f404a8d4d00d635540e58d5b05e6068c3a187a30e22027439f87d50ed61d24383881b1aae07d41c383b10c820aba40dc0950392353403581bf1aa202f405682b3059e0ae41418d168e9701ac17981a3015e02b440d87430e7e1e8c3ea87110ed602741d783871aae0adc01084530e0b11a46b04243822a090c38290c5074e0d541b2827521a63f7c86b80b70e960d5417981a3015a43646ee8d35027e0b3c8548f951b9d43661aa86d315f5435e1aa827505e6068c09f86fca1a311a423690d89fbf090c38290c506aa04541d3836504ea434c05f90d11fbe1d2e1aa82750e96434a7efc06b05e6435c6e7838715ca3f7c57150d7834602bc05682b70566008415c84531f0611a470050d185e60d5413a80bf21a601ac0d186d308de434286ac2b90565434e1798095034602b484985690e7e1f543b590d4a18b1c1413a809521a635cc1218d8d0e0a04541b280ad21b6435c86250e585ea02fc04e87090e1a1f8c3ea87530e7e0c4c124864b0c6217347cb50d3815a045412190db218a1c1404a830b1ad209d486950dd856e361286dc1bf0396363286bc34f21ad1f3e3f587cf0ccd435e39a80dd03460bd412387430f461c7c8548121028213646f38de308ee37942938b110ac2164c58550d38e0a090c08a80ad06160edc1a482f501ba04540d180571f421d0c3d1871f215204846b184d9084e3642862cdeb061636627efc1a30c7a092c3a187a30e223f7a859c13f2151)) (q (ReplayFast.packedGroup 6 0xecc83e8387012a06041018fe708da068c17b809d0e161f9439087090fc61bd414480a1015a0c8c132828d00ba0004012802902ce36046428d2082ff0ecc83e8387012a06041018fe708da068c17b809d0e161f943bf87470e4202840dd81bf02fe42dc6f98d651c020f0c06e860902ce0ab422281790572115403980891a6905fe0df81bb076641f41c380950302080c7f3846d03460bdc04e870b0fca1c840bf8049008a42dc6b28d4b1a6a03740c1816682ff06fc0dd83b320fa0e1c04a818104063f9c23681a305ee027438587e50e8e05fc0f782af206e0e1c85b417f837e06ec1d9907d070e42dc1d9907d070e068c04a818104063f9c23682f7013a1c2c3f28721014e05fc01180d702ce05e47d1877f0e8e380469a83c5218905fe1d9907d012a06041018fe708da068c17b809d0e161f943bf87470e42101c33586a30cda00541df83e117ea0e1c4a9817f037606fc6b28cf51c020374304816702da2db415782ad088a14f41cf85290d9e33860fd81f909b718843e6417f870e02540c082031fce068c04e870b0fca1dfc3a387210d46136c0e48cf51c0205fc6cc44db870e02540c082031fce068c04e870b0fca1dfc3a387210d46136c6b08d5119c205fe3048b6d16aa0abc15684450d9e1484294800903f607e4310816702fe1f3226dc387012a06041018fe70346027438687d50e361c2c3f2877f0e8e1c8406e816702f23e8c26d8d1f1b26431630482ad00e6111226dc1a309b5254e1c38953037642de369866d0aae101c2798b57169e149c26c8d60a0fb06041018095207741dc8474953874e068c050895302f23e8c81d817d061540ee6998527201718242244fa38142402a4a9c3870d761ae40b3800905521b4c15c89531e6606725fac66b080e0ecc33683e1002a02540c082031fce11b40d182f7013a1c3c3e287a10e121f8c39680a10d4635bc6758dcb08b63614697845f010a05e44c88dcf0da6149c64a856d17ea15ac5ab86070c2643127cbc38506fe1f324c8c1810406068c4c84d2f8302080c6c280951ade068c35d86b91a4a06740be88191b9e26460e4903b1aad206636985271321116e0d181bb037e355c6e784d90da6149c2b643b388da02540c082031fce068c05780ad014e10dc227845308b61c4c22a83b31b8e0bdc21d809c87670efc00a801f004211b404a818104063f9c0d180ad014e0bbc04e83b3087635d469786d3070e009440c8da90376363a40cc557080e19b42798fa31ab910ee38687d50eee1c243f186f5077e0084015805d0816099421d43b3812a06041018fe708da068c177809d0e1a1f543bb87090fc61bd405680a7076606fc6f98f970056173402e826504bd0ece04a818104063f9c23681a305de027438487e30ee21bfc35d86b9033a0ecc6c78d1f00560f9c03b84ad021a41921d9c2ef08da02540c082031fce0ecc0e48d7d1be6206469a43b385de11b404a818104063f9c1d98d5d1a2e353440cc02b1b510ece04a818104063f9c23681a305de027438687d50e361c243f186f502720ecc40c8d74a0db04e483e5041827e046a7d7d0db1bd606f46cc428983020a247d7827b1ba53ebe14490150302080c1448dc105de02546b8838719da3f9c0d186a3013a1c2c3f287210e8e1dfc7d78dd708ee3764803860916da2d5415782ad088a1b3c2908529001207ec0fc862102ce0e7c3e6500785de0e1c005800d02da11041574faf812a06041018fe70512370417781a3013a1c343ea8777015e377c2e7840b077e0f1485b44db82720ece06e834d02310ebe36983b0858313643698b4e85130a2404a818104063f9c0d186a304f63e541d790db1b1a35cc6778dc51bd606ec1ac8d5b013a0374385830f0fca182429387210e8e1dfc0b68169088e3254224838907021524366800d079a0f2c16082aa875f0604101827b1f2a0a2404a8fe703460d6404e83af0e1a35a46c287d5070e2d0c59e87770c12136a1acc46906b10ebe0df81bb0512060413d82031f2a02547f381a3013a1c3c3e2876d07661b4c8498dcf1aca0e1c1a683ae876702540c082031fce09ec7ca81a3013a1c3c3e2876d03760ec41d98d57070e35321d9c0950302080c7f3827b1f2a068c04e870f0f8a1db41a683b289b70d6405786d30c7a3e5c0df8d9308ee114c26d8d909f2f02bc700847708a637ec26dc3bf08150d66868846f1f2d0d4e1ac83530f99135636980dd0a4e181c2ff816d02d215ac2b683850a86136c26a87cc9f2f11b40df874a965311dc70042c185821f32187c1a3061e027438687d50eee37947d784770692378c26c90348c7706041018dc5012a3f9c057802903e6003c15583bf0c122ca2144c289030209ec8038f9704063e5404a818104063f9c0d1863b050a3e0a31dc6350c762f5a7cbcf970c9e37b27cbc309030241044ef833104ae3e5a820d0410c662d0a820c18104060a9c3278dd0a00f0604144827b040602548208bdb175e2cfc5e982a71ade3714369816502c20ea46e781c91aae04e480350418302080c144827b1f2a02540d18fe706222f6c3208bd29fe304e485447559bd607246ad4289829e015c7f8806105120b9432586f90faa1d5418950118e263792144c1812022192c10180571b9e37440e581c905123e546ab8313208241b2864c38714714046237864b012a06041018fe70346) (q (ReplayFast.packedGroup 6 0xe1c04e870b0e1e1f943e287210e8e1dfc3b6816508ee0d6439780dd02cd1cbe1c383b3075e38021d9c53d070e1a8c30485270a52401c5b682ad055e111467a86cf073e33821accd650a4e35820b2c2030c760e1c6fd8d5f0da60d341da400181be06040d18001039607241d98c8502ca357437c847720fe0e1c382906d06b11be60e481cb01be02540c082031fce068c6c88d5f0df2037409c872e9abb080c5fa4c8585e2080c17b8dc482cb0ecc00081c90396037c04a818104063f9c0d1809d0e161f9439087470df211dc4c8816502ce002406e8fe9055d059600083b313221c343ea871b0e121f8c39681cb0aae068c0b283871b2a36324c8c7090fc61cb40c082031322361237ccd5f1b92378c06e90ae876700040e483b306b2060410180df17ea026c0b08179051202547f380af02f605f4234901f1ac2352469981390dbe419c6d382b9005207cc15487490faa1be402d46e58faa1b925fac46920a50ece00081cb0302080c1d987db85ee43121d9c001039607240b0817901be0a2404a818104063f9c0d180a1013a1c24385870d0fc61f943ea872d0e421d1c3bf871b039a082c23b83b321b6364c8038609088a0ab422a80730572022468f43b382be05840bc81c9051202540c082031fce068c0bd817d076604e40bf84cd0ae615fc0ef43b39a6e345c36f83b2841705e46c8817b02fa351c69886df20ce082c6d241cd812a06041018fe70346027438687d50e3636146ab81390fb642a2000c0df012a06041018fe7034618ec6a58001039a0bc404e870d0faa1c6c5fa8d65217e36625facbf50302080c06f863b012a00041788d4b1fce068c2938d5d08ee364c6428d609abb037c04a818104063f9c0d18d911abe321609c8faa97eb02540c082031fce037c6a581a30c760bc404e870b0fca1d1c0bc8161190a05840bc80950302080c7f3828901be352c0d1863b00020bc404e870d0faa1ddc38587e50e8e149c5fa84771b2635840bd817d1a9234cc36f9067057237ca5fac527015e36446fb877982fa407a000c18101be352c101863b012a3f9c0d181c70c860e1c177809d0ef21c2c3f287210e8e059c000800905520ae404a818104063f9c0d1809d0e121f8c37a8289014202b45fa83229a9711bc6fd846916511de60bc81810406037c31d81c70c860bbc1c380951fce068c04e870b0e1e1f943e287470eda1de4642cdfb1b3211dc0bd817d1c02352c69a860920ce0ae415647798c860bbc7c446439bc637ac23b85271bc918ee82985271b9d037e04a818104063f9c0d1846d01be35bc64290e0861f18246f240df8c860c3c06f8b5516ae101c335863d0bba2d4a06fc643061e3fac06f81a30c761de40e590db20da356a3bcc6431fd611b404a818104063f9c0d18d5d013a0bc43bc8fa381ba355a6aec63b0c863e8c06e8d5c8c77190c7f5846d02be18ec0e587791fb9190e7f580df080e0604101866d039e06f40df8faf1b8a41046ad84f309b23794304852718a90c3e1878feb01be11b404a818104063f9c0d190d921ba027486984070cda13cc32150dd9fd602540c082031fce068c384870b0fc61f9437a872102d2000406e8d51029e016a86cc30f1fd6037c23680950302080c7f381a302ca3e8c04e877921a7072c862c2f11b891de60c08203034602bc1788d851aae373c26c852702fe372c38e84530f8a0efc3bc84089f47037c0d187090e1a1f8c3ea872d0e363e8c2ab81cb21b636563aa81391b2a05fa7d1c70d0faa1c6c7f580df012a068c0e68fa31aba42fe09c8fcb9f9642a26aecfeb08da060405780ad014e35942938d6108a610ec1e88d5c9fd7037c23680950302080c7f381a3022a071c3aa8dc505e2027438587e50efe41047f58de4a08302540c082031fce11b40d180df1b8a0bc404e80af015a029c229843b07a23782187c0df080e02540c082031fce19b40b0815d2082073c0dd81bd037e3ebc6ad84f31b8a13641788c550c120c3a820c63b039618ec0e384070302080c33684f31fba190e1788d571b9e136462a864318b53f7631d81c7051206040bc80df08da02541018fe703460274384870d0fc61f5437a871b1f4605f4199817f09b234d436f8dab1fab09fc7ee43339a2e053c36f83331aa53e8e0d18faf1aa21364820463b82f2037c2368289012a06041018fe7034637146c682f102f605f404e8d451a561c2c36f90670fca368c15c86e10e8e18ea6f9c0950302080c7f382a9055a07cc6d586091fa934be146836118c132162368181012a02bc05680a720fa114c21d83d11ae9160622a844e88b704d402d4449826a046a1d9cd571a2e354c833820b83e642fa0bfc1390235037e04a818104063f9c23681a305ee027438787c50f421c2c3f2877f0e421c243f1872d0d460ecc83e817f19d6372c1e2845b1b0a34bc10589911b9e1b4c29384490ad62d5c0b4856d0c0e17fc2c0838506fe037c4a9c4d70f99082e1e2870b0fca1dfc37087090fc61dc437a846d051202540c082031fce02840bc817b0dbe35046cf804100523e8c0428dc708aa110c1f4805d02be082c007417f876641f404a818104063f9c23681a305ee027438587e50e8e0e1c4a982a9057205fa4a9c0950302080c7f3846d03460bdc04e87090fc61bd420380ad014e07bc001895317eb099402e49538cd6177412f417f82fe) (ReplayFast.packedGroup 6 0x1ac0d880a705c6149c17c8dd9017e080c6dc8271060237943698cf30a3e1494351838506fe07dc326c5d11c0507de04e87110f461f1c38687d50e7e1dac125864703ee0d5c32687cc814f149c23781b100d600040538dcb05e2315437c8de5077a0d24397809d0e1a1c3c3ea87c50e361cfc3b68d4b1a5d1cbe05e80bf0e5e364a37ccdcb070e1b4c41280b301aa1be262ac527014e372c178846f036201ac62a809d017a02fc6c98dd91f6e37941c386d308e637dc20b8e030b9e2da262ac527014e372c17881b100021c343ea871b0e7e32146f283bd069231546dc8d4b9a9609ea642c70f0f8a1db46424d8f8cd6363a053c52708de06c403580a7017e02dc6ec82cf1a65367e6dc8dd91b2b09c47e74d8f8bca0af45b44d4b86b63edc1ac8ff11b2534be17880011b7232146f283bd06923152642c2f103623e22053c203056e36e40ff82f5014d315613a8f86968b0d2c6dc409584060adc6de81ff05e602546d5446b88d63e724c8c0bf016e349a40dc527036201ac0b58dc120a636bc05b802508d609c4863477984e21daa397cfb71bb1037e15b801901bd1be66ec8dcb0d761adc06484db9a660b7426ac2bf2191037e35d86b705660adc05981ff01bd12362048333899a04aa187c64b06250b062278453091a073600d80b2830307d413a8f930139037e06482e0814f369c04ac09d04d600a48614001812a000405b80a71a321c4c83e40a7800202dc05780a7037a06fc06f901f039a06041608deb061738041c3881a858306040e68001016e02bc06f901f014e06f41608b5516ae1b4c18742c1830202bc00080df039a02dc80f80a7037e06f40dd866d070e356c6f28609058213b478f8de68583029c0de80df03020e1c2138de28303060406f81cd014e06fc0de81bb040637146e48d571b9e1b4c1608c5b09a2435a160c18101be080c05381bf03763724336842709d9073600080b7015e037c80f80a7037e06f40dd8181040619b4321863b039a0e1c1608e010da60c2c2768dff09a22d3a185c0df015e000405b901f0582109c6fb42c181be029c0df8181040618ec0de864305130e1c3048b3c81bf029c0df81bd0376000405b8181040619b420384f301be0c2c199838716aa2d5c30486d305120b046b243338cda101c2798deb1ab634ac26c8713061e3152185c66d080e13cc6e28d571b9e13643698c5a81bf19b405381bf0376101c27981bd000202dc05f8181040605ac0e6820b070e0b04144852701be3772160c2c1054b1c4c69a4289a16e380206fc1810406000405b80a7037e05ac0de820b070e06ec0e680dd012202547f380ad078a149c69a860901be36ac1469090841737ac6958527202107361ac87131a2d05ae6e78d250a4e0a92053c001016e02f40c082031b0a347c3898d930c12029c1d381c71f5e3544293813f11e1029e00080bd016e347c3898d930302080c6c286091b1a029c1c383c316aa363c21c845f1689029e00080bd016e347c3898d930302080c6c28609017e361c04880951fce029c6c6830b070e36640e48d5101ba037c6978d8081bf00a40f99089055d000604a80df000235dc23b907c8003037c04a818104063f9c0d18001039a06ec0de81bf190a352c04e870b0e1e1f943e287210e8e1dfc3d0820b02d205ac7d1420b841611dc35182890e5e03740b68399070e0e246778deb1bca18248058447192a00341e583cd0a921b3426d82aa85131a8c6758dc520a6355c6e780dd0da605b464a839909a9082e6af8dc91bc603741c3816c839b000404a818104063f9c0d183330396072464281cd0df211dc105816b0e421f943858779013905ae0b4816b01ba0e1c6ad420b8302037c0e58c85012a080c7f381a317ea264404e41cd8666072c00080df015e0734105828908ee1de683f838716ae19045aa42899b221de4377420b839a060406f8333039632140e48001051202541018fe703460274384870b0fc61f9437a87210e8e1dfc10584770e5e03740b683871b1a379409c8faa8e5f356c6b08723a00e402a105cde3070e082a0e6c18101be0ccc0e58c850392080c5fa81cc8667000404a818104063f9c0d18333190a071c1788d851aae402409c872f02d21c8c3ea871b1f951cbe0c08203066632141788d85038e355c09c8289034605e40be8d250dbe367c014827f00b21bd43f187191f950cce0c0828901be352c000809504063f9c0d1809d0e161f94390877f0e5e071c1998169001603746af8d5708ee402c6b043339be611dc1448d95012a06041018fe70346027438587e50efe1c243f186f500020ccc6a88d93027e3eae7d5900a866711dc0bc80950302080c7f381a3013a1c2c3f2877f0e121f8c37a8001051205f419981391f56402c69986df1faa369a7d5c00500b537ce0bc80df051202540c082031fce068c6c88d5f02fa34c436f8fd51b4936560bc80950302080c7f381a31b0a355c0be8d250dbe3f546cf472f8e161f943bf87470e423f9c0d1872f02d605a40058d5d070e378c23b900b1bc9357638787c50f4237146e48d851b9e1b4c2b5858321ad1cbe05081790e5e35746f18d8d08ee05ec0be8de51a8a34ac3048041088e11540424d5d870e082c5ab8b5508ee338636990368e5f37146e781658da62eca000c0df012a06041018fe7034600040dd81bd037e190c642863b1a96))))) (q (q (q (ReplayFast.packedGroup 6 0x29c6dc82bd1bb209c4124824b03de00341a48355056e103c6b080a9099a04ba053c06b013a1c343ea877700020f140538db104fa02c4152c57d099a102213ec7090fc61bd415b81ff1b3a00a413e805c814f0f1404e870d0faa1ddc00082a480f701ac04e801b00020be4166820b05660adc15c801903de01ec21c80a71bed10e623d82c181aa02ca053c70b0fca1b8438487e30dfe01ac6d28d310052029a03dc06b013a1c2c3f286e10e121f8c37f82c100520ecc6dc8d23078a01ea1d9c5d704d61daa160c70b0fca1b8438487e30dfe01ac6d38d21078a009403dc07b00e9060617b806b035e027438687d50eee00046e58daf058237247ed847b0302355a160c001078a0a962eb840f099a11d42be41818afa03741aa84cd2069057e17482f31b61025606e83552069006e335801b02be11dc6fd8095054a07dc6f58181034a058c6cc8fb71bba09ec0468a711b7a17942eb89c883030bc4236806b0002027438687d50e3606046de830304f60ef47db834906b636647f88d6483030bc4236806b03ea06042eb83b30ed507de152806b035e0e1c0fb42a5816e0a920fbc2f108ee37ec236809d0e121f8c37f81f71bba1c4c23882c11a6907de23b8dfb08da0bc404e870d0faa1ddc39f843b05e237ec23680010cd636f42f281f50bae0934410840d06920d54266812f1ac9025600d815f08ee37ec236806b1b9e080c6de82f50bae10e40fb8deb035e025221cc01b1b9e057c05f882505f2377204ac2031b7a11dc6fd80951fda0ece1388ddc812b0be404a415f803600043358e0102be02d405e80bf016e36646ee8d351f6e37ac1058dcf0c120e1c41183b305f602cc2398dfb0bba38341e4c5cf16c50ece6de83b30ba238321d9c66b0bbe2d8a1d8cdbd0cd637ec2f282cf8bae2d8a105c2f9059d057e00d8e0108d201ac0ab800102be37ac0fb8dcf05e218241058dbd060609ec1de8fb706920d6c6cc814f1fde3fd41ac420b803607dc6e782f100d6055c0c08ddd011a09c450d8fcf14d6272a0c0c06b00020bf47db83bd1b320d240d2818083ef00047e8415f803611a403581af05ee027438587e50e421d1c3bf815f0406373c304838707660abc004816682bf006c234806b035e0bdc04e870b0fca1d1c6de815f1b9e18241c381f5055d057e00d8dbd08d201ac0d782f7013a057c6ee827103ee193c70641f785ee18da0afc70b0fca1b8438487e30dfe006c03582f9059e0acc15b8d35057207bc01280a7879201d421c807b82be003a00dc001014e01ec00d81f7076202dc1058303039a09ea1d8c07b014e006c0fb82f108de06c4035809d0e121f8c37f846b04f6374c1d8820a85830afc160446b814e006c21dc001075f0bec0e641f7836201ac1c3843b05f607dc1d7443b875e000402980b51fb10ebe177846f013a1c3c3e2876d075d0ed624380b287630afc23882c18b020f22122c02900b9006e03d80a70036091416080b704160bf40fb42c1814e01ec00d82450162114c1e883bf05c611dc23781b100d60274384870d0fc61f5437a877705820bf421d846b0bae36c46da802b050a0172160c643204a36ca122c0b105c611dc33585e5054211bc0d8806b074e0e1c1828245013a02dc80f86d316d2175c267424585c619ac2f281b10e1e1f143b686d3076a2da45b6863116e20c644e782450ba9006e0538001003607340fb401b80f60b0417880a708ee11bc0d8806b00020274384870d0fc61f5437f83b108761c4c2bb8471089e114c22a801b077e02cc84a80d30bae3f7c6c1443b9bc636dc6ca8dd687630ec405342c1814e11dc33585e500f600041c386d316d22db43188b7108e20b021d8c001039b11c406a81cd08a501ee000807b0762080c7d68dc4876301ec23781b100d60ec421d82e306020be43218db31ba6175c05f82711fd910ee1d886f9014d0ec603d80a708ee11bc0d8806b1b5e371417a843b104a40c41d8443b9b5e0bd403d8dc505fa206a1d8c73f05ea00041de834904ea412a03dc0a708de06c403586bb0d6e10ec05882e3089e114c22a8021002a0efc1e8807b04060bec6e38dc1005602fc0b5809d00e21c2416e87e30dfe1bd43b8807900ba0fa46fe82650b5a08e203dc0a7087602c4229802105c602a41d882f9056a01ec0fbc713132101ee15c80a708ee19ac2f28453003e113c28f852508de06c403580010cda027438787c50eda1b4c389807b16da0ed45b483490c622dc42448b590ab22d3c09484f280f701ac04e87090fc61bfc22784550d4605841c2837f00f6413c6918cdf1a4e175c13881f687630ec405b816a8877029c23781b100d620943e38053040618ec17b809d0aee11c46e3843b08a5209600080b5016e05ac15b80191fb11f1e05383b10df30adc010864788e2114a1e4c02500f10ec6369846f00d606c41d38283013a1c443d187c70e1a1f543bb80a708ee19ac2f2851f0a4a1a8c31d8ceb1b5e175c6668b690c8e0e141bf860f081610341e48952814f149c23781b100d6029c37c8dcb0762379418182fd0e5e367a1d8c5270df2372c05382e308de06c403583870da6209417d8dd9017e027438787c50eda0ec2412c5270da61be46e583871b720d2c1d3835f15c91be605382e30a4e11bc0d8806b0602080c17c8de51b72376436980bf013a1c3c3e2876d0df20d2c1da46f988de) (ReplayFast.packedGroup 6 0x33bc6d9800500d6000435181b103b60a0c04e870b0fca1c843a3877f075e378c02a84771bca02cc17c8dc503ea18248058b55192a0aac223800b07960f341c483810d9a18840b485490f990ebe6d9866b080e175c2f2882d19162d4c64780b30c660be46468dc5062e0a9c53641db828236cc035847108e637946f18283078a175c7ce4141800a00040a081db03fe11dc7ed83650e0a40e41aa8b110c822c3a0ffc463000215e40ff86ee83b7118c237846d08d22ca42354141835e01ac0a084750506027438687d50eee1c6c053824b028211d40d7806b00020a0c04e870d0faa1ddc05387090fc61cb437a85790afe15f42668057012a3cc42c581db1fb635446b181de83b736446fc815103b61bec0bc817d1b4a1b7c6984141800a00040a083af1b7a1b4c06a8b57105e02cc1c390b4875f06bc03581410506027438787c50f4200141d784770ba60e1c5aa8ce116ad174e02a80010ba6133e6e780d5099d174e02a81af000a000436981fb0ad6035405982f9000a1ad42138dcd1e7213f464c456d82fa20621d7c005000219ac2f2846b0bae20b46458b53191e0e1c36986331b9e0ebc6464141850615b423981408adb001433584070bca15b42c0cdbd0da6174c647456d835e01ac04e870d0faa1cfc05880050bae2d4c647838707521b4c6e7902d0499147e3f2877e899f0be4059448786960932235c66b1bf617943698c8f16ae32544178631070e325c6e483af85f20c7a001c09d0e121f8c37a805d00061daa18fc2b3063e02ca178c045010907ee369856c828302c4002866b1bf636dc2f286d316ae325464783870c62372464b82cd05660c746d2826b141101de6d7820b1a45006e695820b1b8900361af812e800b000400d800d000a02d405e80bf02ce1d5c17e847508d5001600081411f5a07ec0a08203000a00346f18dd308ee3e5483f807683f7050400081fb01aa0a920a0c005003600040fd857902820bc4798858b075e3f6c7cd417f81ba05fa1d7c08d1b6e36446eb8df902a209c442842f1828200040fd82fd090d0506002800d1bc6050423b907e85d7143c2774141850601de002801b000207ec2be84cd001a01ac6f18fdb09c6356c6f380dd035a050402dc09d1fee046a002c01b000207ec2be84cd0af200340358077075e09ec2368dd305e2059c17581a502a20274384870d0fc61f5437a877700b6001420443af80ee101c0fd800d003601ac33585e508da029c0fc87770faa1c3404e81a502c61d5c0b3808d1e62360c2eb827113910bc62c58de682cf3cc46c64077880e006c00081fb0af215f4006806b0cda01dc1d782fb1e621bbc26782f10aee027428f81671bc915de0ab81a51f023634292c35b0779147e1e284cd0e1a1f5485c44cf840615e42be866d1b8a059e2c583bd06b613ba03bc1fb001a006c035800108da133c05387770faa1c3404e81a500ee3cc46c98d8d02b70bf40e6407783f611b40358001099e006c05387770faa1c3404e815b02c606943b987e30dfe055c35d86b9086e059c03d8071004a01dc21e894f1e620672053c46d080e00042be84cd014e0efc1e28453057a1032267c2e30506121e06a846b9ef202ca053c46d014d10ee3258b6d0c720f1e3be8b6483f30bac17a8db0801b006c00083a7001a02d405e80bf016e1d5c03d838703f211d4152901f1e62364c6c88d831fb60d946a882af86aa0ab63048ae283f3006c00680bd016e07e405f875700f60e1c05a800103f60a943898166854b014c17d80b283f33cc468f4167880e19ac2f28f311b26360c30482ce80f73cc46c2820b1a3d003600682a5003500360d7801b00020034231857d0af213342bf816700f637dc7ed84e31ac237fc06e814102361c643f1872d1e62077c6c9407b80f600341c3843f1679059e20386ee801b01ec17781af003601ac000809d0e161c343f287d50e421d1c3bf871b001a07e46fb8fdb08f635842be80dd099a138c08d81411bfd02560d7806b0129003603d82ef00d606bc04e870d0faa1ddc38587e50efe1d1c39083870036155c00086a303f233cc0fd857d099a10243a3872100d6002c00683c702ce0abc154853d073e180479141fb88ea006a0fcc38705de06bc03586a30a5214848038609088a0abc1568b6d08aa188400481f303f607e415c86cf02ce05e41cf80730f9a337c673830d8086022a03dc01b00f60a9623c80010af207fe241844e80f706bc00d800100f611b4377846917ea01547ed82030e0a3cc481c83551b2636b46ec82f9087101ee17b81af003601ac000809d0e1a1f543bb871b00f6080c6e581ff1b923f6c23d8d570afa037426684e3023605046e641ff878a11d4053c001054901ee17b81af0036060403d80a7003606bc17b806b013a1c343ea871b03fe092e0008db71fb611ec6aa857d01ba1334271811b028236ea0ffc2f7013a1c343ea871b0e121f8c3a983a70002092c05480b10afa133421d8fdb09c6047c13881ff048b0ad415c830c83ff1c343ea873f0e121f8c37a81ef03fe091c1aa82451aa5047e8608ddb1ab2050408f443b8e1a1f5439f87090fc61d4c17b80011bae09c421d82b9056a00740f7824706920d540948d5e88770bdc186424b80020acc15c824b08f6037a125c7090fc61d4c17b8dd704e20c32053c2f700d606bc04e870d0faa1cfc3bb8001080e)) (q (ReplayFast.packedGroup 6 0xadc04880bd016e06043048d931f8a34ca0c0c66b080e17946e781f90301092e23180b1000a423c6b68d7920ee01bc166820b056e35ac68c81ef016e0eca048c463000a423c048806d013a1c343ea871b0c1236e46b081fb1a91024623180b100ae02446d78d5700de0d5404e8ff7209109166b08d4900da009c09a906e84870d8483d41ff836643320fdc355208d07e62eb8dae830336bc6ab817f8da60d54591416d89b211220a0c36104c5047e1798dae81bf05cc0bb801701c602cc06380d1034102d620480939f761bd203dc005000235cc03d8dc4812300140008d791b9601ee8108176801306cc0db8d651f0a35f2002c001000a002405f807b01222644389872f04f6023408f8db109ae375a048c07b001202dc05e8093011e024405a800500d6000417e8fb702b60ef46c98d1f0692082c7bc80b31b0a11cc6c883810f021f5438d873f0486360c1ad90b31aa101ee00480bf017a001403d80df0eae05fc6ee40df80f60004002866b01be014c17d81cd02820b046f2847303f618246f685dd0b9e322a0a0c001000a002406f82fb039a01ec05a838716aa0a9423a83cb206d037e03d8005001202dc0c08d2b0e2637943048bac814f36cc33585e51bc6175c645407b800a002405f80bd00f61d5c6e98dc11bba080c3698db1014e405c64740a7801202fc03d8dc10406091203dc001000a002405b80bd0cd601ec00d818100a6080c17d8dcf039a0b0423983cd1ba217742e79096813719ac20385d70bca20b464786d3099d0026002800102820024231809b014e09ec046901508da40e406f8bf504e205b2053c005014e138c004846f20fe37ac23b81fe8303001400540a780120014000846f08da11a45fa82030e9607fc23b8fdb06ca3e346f2400b86be3e32004c141000a002c004827b011a07e4053828502db015c33589c71412280c31e82a70c1218cc5008df508ee1792053c141001209ec0fc808d001600140358157000219ac05380df1b5e09c45048a030c7a18cc50085e5080e414c7f98fe3013a3ddc67840a780023e3c004c56b00d6002c0a0800904063e5404e87090fc61d4c0028f95050a2eb45d98633062500262b5800b000a01ac141809d0e121c2c38687e30fca1f543a987210e8e1dfc39f80a7030200246f184771bca402c1e184211bc1002600282a1079a0a0c2b5806b070e2d540b6800905520afc80f903d000a0e1c5ab827106163eca0c0c0a70ad601ac141809d0e121f8c37a800b030215da122c66b0bbd0606053856b00d60a0c04e870d0faa1c6c0a080050d6a1adc0c0824b066636f20c0c56b00d60a0c04e87090fc61d4c0058141000a1ad435b8271030209141858c950c62194c64b430b8c720c4a0c0c0a7000a414c21b818102ca0c2a122c09d0e121f8c3a9876b03de0912053c56b00d60a0c04e870d0faa1cfc0058407014e110c1c38db304e2175c7d944438cd617940028b5516ae18f45a9430f8192020a053c66b080e1794141856b0016001403580a71b66371413885d719161dac64781ef0c6609f615a82b919e1029e002866b080e17942b5806b0506027438687d50eee002c1878daf04fa029c2c0427d816209f2187c56b00d60a0c04e87090fc61d4c0058271061e19ac20385e5000a175c23584428aef378c6d9827108422b446f0456b835e06940b381b089c70e1c59a400b82820014000800b04f602346d8811f1bae404c26bc47301be370430482751405037e18080de823f09ec6d8808d0d7619ac35b84070bae17946458b53140209ac08f82a10c120a9c6ec8a6d0e260b7208fcdc1060242ea005c141000a01ac6e981af05ee0274385870d0fca1f5439087470efe1c6c0058dd72026047c10187231b81047e2398dd3035e001435a86b71b62047c6ee83338da6194c64a866b192e18c42ef8c8e801705046e981af00d60bdc04e870d0faa1ddc00283330406002a199c33308ea029a005c00b1b81134e1388f82823f00042be84e7099a138c08f446b9e96322a199c4070cd617946e98db11bba1b4c2eb8c8e801701ac0a090e3013a1c343ea87770e161f9439082a1000a000484c881f02da035c00580dd08120ccc6ac44479bba13646ac4443992e324431e8c8c82ff0f2c6e941418002050402982fb02fe118c160417f82820bec000817f035e15dc7db8f31036105fe0a082fb00020eec0bf814105f6080c029800500020b041e6c47503ee07ec1e5830a83f711cc6f141f788e637220bfc14105f605fc0a082fb03ee014c00082c083ef0504101806b03f61f6c04e81f708ea37aa0fbc70b0fca1dfc0a0820308ea07da0fdc14105f6080c002806b00021f6c04e870b0fca1dfc0fd8dc5039a0e046f241fb80d6027400281fb07970e1c3698b5683f71c3c3e287a10e161f943bf814105f6080c002806b00021a8c67586d303f607345ab8c950ad6135c2698dcb070a0dfc30385ff078a110c2a087cc871315f41758578861737ec6e78477061507de002806b1b9e07dc7008381878a402a0d8c1af036237aa121c00105fa0ef41a48fb704ea091c7c381f1219d076e17e817f80020eea0a0c0011f6a05020b4c7c3013905060028001028203540b4846320fe0ebc121416982820354002806b000205a46f5816708ea06942be8283075e133404e8de30e1a3f6c3ea8d5b0e3605fa0b4c14101aa) (ReplayFast.packedGroup 6 0x1c24173806f01ae027408d846308ce13342be8dea800701ec0028001012211dc00180530406073400381a9001211e42bc82a91f0a163c6b4400788ee001400080b5000e35da05ac001016a001c00280011ae235347f380bf08da027438687d50eee11c422983bf0812133426c857d1af902d600280011f0a35c47f380bf08da027438687d50eee11c4229801f077e1232001c09108ee01ec00280010006023c04c800908f215f422982a9099a0efc1e88f851aea35c46bb8d6d005609c405a805c800701ec0af809108ee10dc00280010006404c6bb8db7017e3e140bb827101c60b02001c07b01220004001800782ee007c323400382be10dc0028d711ada1b8c23680bf04e2000c702800704910246002908f0122080c0a08f8503fe02441018141000205dc071807b054a3e14002908f05ee04746b08d491b96009c09a806d1efa027432088c8823b02441018141000205dc071807b054a3e1417b806f023a11a404e411d800a423c10190cb0e121f8c37a8609023a3502048c09100f60014141814b1f0a05a40d981a900123cc46a8416980f60244141814b000205dc07182a51f0a05a4175901282d30a0c03d8091029609e42348715057201bc000817701c6035c0b98179054a3e1404e87090e1a1f8c3ea86ff0dea1c6c0b4816d2136355469f8075026a348c02c82d120d505b6037835682d335646a181fb1b61052e0028001028235c46bc8d771ada01bc234814b036600247ed8d4c829709c405f8005211e0274384870d0fc61f5437a873f029635341aa8169048e18c40f7827c829709c405f8005000205b400e80e1056e34e40518649028a052c6b4902f1af505b6000805502520d248388246812301ec002908f0122080c0a08f85054a07fc0a0800102ee038c7c282f7080e1bbc0b6826b048a372a135c00102ee035c7c282f7080e0014847866d00de432c04e870d0faa1c6c23a857d0af21334277858d1a2a046a0b6c141000205dc07180d71f0a101c3778005211e09ac037809d0e1a1f5438d90cb0c1235040b68dce84d7372c6b08d491c0201b409a84d900b5092e6ec86091b810246203807b000a0a0c1258f850122002423a82a8812301ec141824b000205dc07180d7003a3e1415284070cda02441c4828300f6092c7c282a5000205dc00e80d701c6024420386ef06a2027438687d50e3609ec03d828304963e141a8800102ee035c1b282a5080e1bbc13583330e2a0d5e15c84d286a319b420384f30cd617940378d611c020af426c882a866737648608d59088e01bc81a426b84963e14152800102ee007406b80e30122101c377826b0302376403681f5057a1de2048c0b1056e0242125c4070dde00146bc8d6d0496175c03780051ae209c405f834b02d10c7e21f8f8c8583357c1608d468617148c28e87cc85d736e46b08d4904e20b061aa81350df90aa600280010cda06cc0d480091aa215f42bc858d09dd0a9600080bd017e40644c8426b878a1194037815f000205dc07180d71f0a0274384870b0e1a1f8c3f287d50dea1b8438d873f015609ac13dcd551a7e40cc224426b800205dc07180d71f0a07d400780271a8634dc13883551f0d02ae000817701c63e146e08d411aae02ac6d7424b835200247988d68839b438c7ca8dc0823b009c22d40ab826a192203dc005211e00040558d7302ee007c03d860901bf191c6f2407b815601ec17c8dc481570004055811d04060bec06f81cc823b02ac00280010496047423b84531aee007c0bb411d84960a0c0558005211e00041358f8502ee037c1b280d701c60be413d857d099a0a943048db91ac235240fa8355026a047438e87c50e82193412642a59f0a372c6ab81b304f109ee17c800102ee038c06b8f85000a423c004827920a61d2c6dc8d611a9207d43698355026a2b9408c82a70e3a28dc3e283170e822cb4318824c84f300040bb80e301ae3e14002908f00de11a43048daf1a82355c09a835502321c743e2870f013a02f405b8d851f8a3492135c005211e00046bb8d6d1af2050402a806f08d20b3410582f905660c7c21c8d6b1a3202cc0048d7d03e209ac05b831b0da61dac3188a1e84970a0c05580050002092c2be84cd04f610dc227845308aa008400f83bf07a205dc6ba8d6d0dc600ac236840f0ee61dd43bd87e30fca1e8c3b886e10e860fa41f3909d000a423c308859d19c61a8c7f38d6f03ea3ecc826800f04f209ac1ab8351093a3e6213dc0ab0002092c2be84cd0af2101c141866d04f63e14175427b880e1bbc0028d6d1af205042eb83c5059a103c6b5877b03e209ac3d187430491092e33584070bca0a0c055800500020024125843708a6007c1df81771afa1b8c23686d3081620cc3bb87d50e1a027405b87131a31092e33584070bca02ac002908f000219b41258f8501be0d9427982f90302182415e8e011ac21b4c13d424b8cd6101c2f28005000235b46be814101aa1b4c2eb82f9106202ca06fc6bb0d72037a0a0c005207502ae002908f000202c41258203055202c40558203039a3e140008177003a050433584070bb90736002908f0002073483b424b800a11d4058908f0002092c1528177003a0adc154c1f70c1207342398df6854b11cc6bb424b816200040e6824a84f71364637424b800a002414180b1211e00041258f8502ee0d9400e80d701c6))) (q (q (ReplayFast.packedGroup 6 0x344467f83cb1a0a082c0ce856d19ed0066035800303461bbc14180191bca36cc6f18735078a175c0308d5b01ba01dc3048dc500360b346d1802f001e1b843f2870b0eea02747f280b91f5d01de0308d5b06ca36cc6f185d70cd6179481340619b66378c2eb866b0bca1aec35c811503761d546c68527014e18246e2801b041605f40ce898e8033000c33585e5003236e415e8079057a19ac2f286bb0d7206ec0e48e010da6363c647838702c2372c4d0820b0339006600182830cd61794377806b034602b435d86b901360d9405581bf00320a84166820b05660adc0ce82b903de018408e8db71aaa360c03b8d9d078a03740be802f0172003c04b8074823b0d546af8d511aa6345c2eb80b91ace09b43b5406180c21754373806195c22c340b08942803319ac2f2801900c236dc6d78dbf070e18241e440ab823a026e001866b0bca07241af8f8d0a4e36f41a5812080f30d946b0835515e501861aa80ab070e355a00cc0fb00c100260008d05070e026a001c00305f20adc00c814b00060be415b80190002002467e80cd016635b46b9866b0bca35dc2eb807906ca35341aa8b230da611d46be400980060be415b80190296000c150814100360b346d1802f1b6641fc6f2806b05060be415b81ef1bc60f142eb80791ab603740d6800f0dc21f943858775013a3f9405c80088283000c17c82b7003205040a5c0d508e602ca0a0c00305f20adc00c80df00f20d9433585e5028236e46b082bd02fe38020a0c079023b0d940a0811d1f19050633585e5028236dc6de8dbf0a4e173c586414182421b9c58641218d46149c294852119ea1b9c58e8ae11646181c2ff811f870a0dfc36787cc81bf035404cc475016501e600182f900f20ada04bc6e50e0501e600e8019012d001e53f8078800719ac001903b035e06b40d88de51b6637146ad8fdb0c1217946f180a70bae058c5b140038006001c1b2903b0132037c08f8de51b66356c304834f024104d600084291a11048606e81f5080e2c3c321847b0afa1334090871d0f8a1d0412685d11bd9047e1b28003070e047c6dc8d6103ea03741aa8ae515c61b4c31e8e01049a11ec2be8743099a1e8c38f8120823f0d9407d80bf869602fa08ec52706b20d546de40fb870e0ab206fc099000e0d9433585e501be37946d98de31ab6175c304902681bf19ac2f280992076001c1b2838701be36e46b082bd06aa2b8206fc0992076001c1b28387055a19ac2f280ab017f0d346aa40ab86aa357c86582ce8137000468182af19f5026681d800706ca00046828dc51b9636bc6ab835508520182047c6d316210186675866b0d4637242f281f915c22c345918b1d00af0e141bf85290a421b3c013c6070bfe1f32006c6d106fa0e0c1854007800e40ec047800d0852015a006c057019a19b4030800d004e3cc427440618cd6179402b80cd00a21aec35c80991bca36cc6f183af0bae18242938b631bd602cc0b08579133a1bb4030819c813319ac2f28387013236e46fb8d8f0bae1b4c1e38e01091e15e204cc3870cd617943048b630dce1752047c00708ea023a04bc35f0251023e239808f1bca38041c386d31b1d023e0478deb070e18241d8408f8a4e0f2c30480a680af00043358d031a1234341c3860916aa2a247ed85e5059e342a013c50f03d50036028800c800f009c7988d6f1b96001c6e240279b9611a46d780011a0a03346b7805100063f9c3358d85004e015c04e80b91a4a00e405984290bbe1b9c84b8dcf0af201862418087062a019a02bc4690e1a1f543bb80571fb615f46e484cd078a07e4207405788d236bc6e28dcf0a4e026c6ae40278cd607dc23a847303f2373c2f29096800f373c002c5270015000e00182ef05da36ca001c11f1b89000600080031f5a000c00080271f22000c0028001000e3f446b7400780ae00146b88d6d04e2009c23b8d77086e001c04c808f012e1b8c7028fb2804f000c000806102ee007480d8061000205dc008801d1f0a015c0018005211e023412580bf1f8a3f044d78dfd046a0cd40138609057e34ca013c00102ee035c0b9817900063ea47c28057000e023c6a080ab1aae009c09a80fa817f001c002908f20ba182482f4061800600047e8814080af001c0478060800f000c0038057017e00047d640578006000402b815b054902fe0038001017e05dc00f84530162047205fc00700c211dc00180050cd635b46bb8d7104e20b9c04685e508da175c7bf881120a10186001800500020bf47db83bd06920d8c7c28d6d1ad209d40a780610dea1f8c39d82f50ad1001e00180011f5a000c00380571f0a0a941b1908480af02fc05e8003000a42346b440078006000400382e3077a015c7c2836280af001417a8d6c800f000c00080df02ee007480d814b000e000c002908f00ae0234125846d08d240e431f86350c82414c13889cf054e37d20a5c003023a0c040a5806d00de372a0a5c005211e001c00180df023a0c04125809d0e121f8c37a80ab0c1236546dc411d80020eec00140df800e00146b88d791ada11a413880051af201bc00190510281001e0ed8003800a00040018d7302ee007c06f80050006423c00380b59b660246101807b8c123712003c00500061c5c00381b5034e00260b38dea800f01ec0018dd3000a1c5c6b9800102ee038c6a28135054a192437a87e30e32) (ReplayFast.packedGroup 6 0xe1c00c805320b100fe1c381af04063f9c335807904ca0a3c2ee803e80f3014c830405783fa08e2013c203039a10a41018dc11b0a20a46e78475018211a40d78fe70cda372404e87090fc61cb403c802700ad01e62348fe7035e37046c280c1013a1c343ea8777078a20a46e786bb0d720674692807902fa15fc4b189690ae618f4266840e812b038404a403f807e182421d403f807e01dc6c380bb1a3d01de06080b91a4d00fe04e87090fc61bfc01f8d871b42349c0be802f058601d201fcdfd19e1006635c86b7007600e4376803f20ca11844a6894f087a2522004c0030406014c00086690cd61adc17d80091a1237946e282910c1210a46f185dd1bda097c2e781fd085e368c2e28de10b6632d2004c00305f6080c02980010cd219ac35b80091a1a372c1488387085237dc2ee8e0304be173c0fe842f1b4e17146f785b316b5002600c800305f6014c3368071085201dc06f8433091e002204ac4ef0ae5023e20c84ee80ef033414882fb065101c600082030241006600182031fce014c00081b1003234246f28dc51b1a37ac14880cd08ce149c3ed81351bc60e043bf87e50e16027405c8fe11a5500660018203003238046e583870da62d0a00cc0030406001641482891b9d000e0018f31000a35b46b98d7d0da60d7c00c4003800a35b46bc806f000635cc0af8d71071e35a40d480c1207611a404e87090fc61d4c0388f8306260ae431882b503de1daa038c2731afd001600280031ba619ac35a86b70ca6177c8018dec80af10cc2bc80098ae60724277400580123cc4002401986962bea005cb1f0c7a2c92002c0051c021b4c1af8b4515f500160028dbd19ea0d7c1a580708013000c0af81af00d60024056800b1b7237646c980c100ae38040e483651ac20cc41aa8add15f60e1c32086331b964354188400b801202b4001800b03920d9400c82b3012e0b4403b8d8319ca35441aa807080ef0ae41b28f8d0a4214a40af81af00d61a8c03b80c1066210fc30385ff011e33a46aa8071062218cc1a9837f1685023e19883111f0618cc1338afb06aa354a03bc3651b6233b486080719f1a148429486a3023e0cc200cc36502be047400c8d831b0a35441aa80fa80333e3429085290d460304198843f2196182430385ff19d636bc1aa809515ba2bec3468f968017000c005808e8013000c0af81af00d600040048d0d1bb2364c060801900ae380403b807108ea15e401387330f8a1c3c82b809c80ef37646c980c100d61aec35c8d33033a025c0be80b112d2258c2bc86410afe415202bc0011a1a364c0d7806b08de1b4c04e8bb316861c240b087e30e5a07742c184331bfd00660008d0d009e0c146e5809b070e030c04c80aa8013000c00481410016006403b8ce51b061a8c02b8fdb06ca35447c6833106aa14a4290811f8c0e17fc56e811f15f5015e6728d830cd61a8c2f28d910bae2eac59d8bd100ae2f2a03bc15f035e01ac00080c100ee340c81c84750af23ec40134077818206bc0358469013a1c243f1872d00ee11d4013857880ef06bc03580c108d2027438687d50eee000423a857d099a025467d8fdb2046342a013c57f018600e40ee81790906021200cc55702be06bc03586bb0d72067404b80b10af215f42bf84cd0032360c8688d1f0176027404a870d1aa21f547ed87772046364200cc1af00d6030400c8d2302fa01da00cc1af00d601dc0be8469012a027468b870d0e7a1f541e285d70eee103a005c00302c6056c00c800b035e01ac060815f08d2027438687d50eee001421485210a5233d4234866b0d4617946fd83c50bae103c59d8bd117961a341c2837f004d058e0008a8902ca34420adc0051b3105060af80011a0e36c46c39015000a37740a084750af215f4287815b085219b46eb84ef0bae40ac806848682b707bc0f882b505a236820a0c1af00d6349c05c809d0e1a1f543bb8097016215f426680951ab23f6c81440978d761adc7df82b28013000c18280090282013c04b80c30131025e004800302be11d42bc857f012d050600081218512341208ec24b21322cf2004c009003102ae59a8b430d721ad470085630aba2ccc6f88b368137372c6ec86bb0d6e136a04bc6bb0d721adc16e819d00f2025c04d8387166a1ae435b8b3d087a2cbc053c42f08c1026e00084d519ed025e1c38d871a4e05f44a34079835e01ac6e08d251b0a05f405d807783ba258c4ad8733087e3f5a004c00302be06bc035807700f20e1c047800b0a4e36640608b3d087e027438787c50eda0022047c0051bb901e6038816b001501de35d86b90d6e0b740ce8077070e01e459a852709aa34d203ccd871a4e37740be8527129901de6928d851b9e05f4293895a80c300046828a8909c500660028dbc80130d2c8554003800219b400180ad034600246b98d7919fa35b403782f320760b3410582b308d235ac68c82b9005e006400380b9212635a42ab86d3037610cc1b28d4d1af613b41aa84d1161100660008cfd08ae10bc6ba4009801204d400c40098032000432282830032000c35d86b900c20d9403b81bf00120b34105819d085201ac0008d0319f633fc6808cf706aa11a4017817d017225146d4843d127d00260308365003210a4004407780c20d9400c84290002340c67d8a891a220d5404740618032000c0dd81c90852000435d86b91512)) (q (ReplayFast.packedGroup 6 0x2ec15f8a5114720eb4003400d8006055c7c2836115b20014004807503723f1435c86b7017e029c01f40098006055c7c2836115b200140338265001236346e980b502ae1c5c0d3806f15b20d3c1738aed15ba10fc7fe82b9054e1c546e2400980ce09940018005001a01bc0ab8f8506c22b6435d86b71f1a10fc21e800904060a3c0e682db00f202540bb80ad00e2006c6c08d85069a0aec517401b836607340ab8f8506c22b6403b8193003501c66e0834d00e102560d981cd02ae3e141b08ad901ae038c04c801b1b02025469d401b83660d3400d4099836636846a18095869a1d7a03cc06f0155002600181571f0a0d8456c80051f1a10fc0338265001a01bc05f815f001201e41048095015a068c0e280990136033404e8fbd003502760d18d831a763e8406c81371381006e0608f83013a2b7438682a70faa350438d801a819b000c35c86b70326029a04dcf8d0d4633b485d8ddd0c0a182c291851d15ba2bec1be83830da21f3204ccf851aa235640609082812b3e140ab8ad90012026c35d86b90cd219ac35b817302ee007407181a10686020411e83f90b85019e0018005001a026c027809502ee028403340978d721adc053409581c60252006cf8506c200046848d0719f60264174834d001a26ec101826f1a0501e67c28365013201bc13281570322057c7c6843f088210f405581b301be02b405080971b0e360c6c083550e0e3e843a187a30e221bac04e80bb21be036403c40978366057c7c2807703260334060809d1f061c2415c87e30e2a242c396817901a101de03b809701f637f47c140fb9a4e36846e082c3005e001a06fc15f015605dc06b80e301be360c6c08d3b06aa07c40198247001e421c3a140df82ee038c0b981790366057c7c280cd018202747c1870905721f8c38a872d01a307640998d3d05763502066cdb11a86368486081f11f4a006a055cf851aa235646a981a901823e0c15c82bb0e2a355a04cc06f04ca055c0c88f85000234246838cfb00ea0ba40d9901d001a1c5410182b906ca0c7c7c1407580de06e40b9818f02f23f147c280011a0e33ec8228cf719f20ba40d9802d013201d438087e50e1602742338f311a21026600082b9057e1c54682400d80de3e140008d07203a33ec67f81b3001a33e406c8133013207146888467013a1c2438687e30faa1cb438d81df0232046c1a485591f1902660008f8519f601bc0b9817903b21cc439987d50f8a1c6c387811b013a133423184670afa3442006c0011a0a341c66e86bb0d461adc0c980e319ee0b740bb82bf1496290c0e28a5114721814305800d1a21025604d804f0d761ae403390590142025200dc0d902660462002c00302ae001404c826505460a4400d4099800a014c0018f85013206e40bb801d04850266002820300a6000c7c281570d761adc1b090a315b2318483d82df0036004c82c401b800a080c00d407b803e101203cc033001d00160018f8502ae000435d866906ca00140dc8fc502e605dc0c7801d213a01ec03c87171a1236cc6958d451b8a0a4c84083431b46427c1a780aa80f306e40bb801d213a3f140ab8ad91f0a1ae435b866d00360a4c84f8f31086610a42768099085e118403c8d611a66369c70082c30da62982055c33b144501ee00180051f0a0d940dc81770022005c068815715b2019c00d403f807e3e3200dc0011a1a1824682400580063e140ab836515b2000400287171a1237946d98d8d034e01bc05582650526368c6f681f100f60a8400d80b9050641fc2e8876a815700040558d08800b000c7c283650d761ae4334800501360334149834101be082c17c82b7003a05d407d81a0801300247c640df8cd2000c7c28365000a033435d82930682099406f809b01c603ee35c86690cda10bc08884330985037e33582070136013c0ab8ad91f0a19b4217842908660f84277802301ae037c82f8da71ac22d143af8d4881bf01e424185730c120262066c0031f0a0d9400280ab809e0334033809b80761aec35c905a813306046e440799f1a432c21e807915cd02560d0817280f30d543048dae80e32b741538a2e801310f4004834d15cd00fe21e8ae6803300f47a640099aaa0d2c573400582ae2b647c280011a06343467f8cfb05e601bc0d4835508d218246828715059a082c17c82b70572340467b801d017200bc0038177087a071458886d31a21000e0018203207600fc00180050012080c00c400980023424065820300a61aec35b8008807f000c35d866900e20e1c01f8079051e0d0435a86690d3a2d04548806186ee228a01fc071070e0184002800300a601e401f8f3d0dda0ee201fc3611f1a3cc41ac803f201e2b7201fc527007e377483a89b880f301c41c38005166a000435040718006080c0028dcb10523cc46e74061800a000c10180530d761adc068806100130a4400480711fc20b7a038c29101a24282030c2031e62018201fc34d06b1009e010840480130a44029803d0771001600182030012001400ccde51b8a18246e980011a1219ac35a86b70852194c6f685dd1bc6193c66440058d6a002400182030d6e00146e5838716862cf43198653167d001600180710852000c00486bb00e2009c1c38019019e080c0e686b90cd21adc33686ef007e01e4147800506820b6c043890b08be066c219848309860254088407980e2) (q (ReplayFast.packedGroup 6 0x140461945778c3a07da1d7c539093607ea0d3c3af0b11016e0d380c100b50f2e852874d079515b625586708ad706140bd8e548ad3154c19e456581be0d5633780aa84fb0d5413e4091805e001a002c0050121110629c84408a63167430881f48a5f16840a0452d8cde13ba26bc68109ad07e6108861f03f114ae31180de8a5314dc1484525893207ea291c1431c41148609d8e168a3b388409b8e188a33053c0a4813f1cd11446029805106c5135e1d18f2689ab135426b44e384620272057c5a10bc1029605780a503d5136e181852489b30f7c33840558a1e015423f42eb874a067456782ea89af200440480f91005135626a880b01ee203226ac0f501e62052269c6850d31134625086708013002421a44cf8a2e3db2265c59d03ed1326341869889631984258826686ff14fc1bf44c78b42037a262c5370aba09aa261c3ef07fe008a03dc01100f512ee022808a89731e1425bc78f09bd12d629f8677065e0ea41ec42718c2609c224ec59b0cea1f32246c3c51f71121e1d7858688df144479c416382c611ae0cc81fa88c7188c365445b83221d6a22bc54b0a160cf2224ce6505863b82223c1770362062a222c59d03e9110e28284418936092a21fc49909f6092a138c59d054e10f413843e982ce06440fb405d88ca01721ecc6ab072e0f621f3c3e707d110ee74281831cc50f9e1f38e750306395a1f4c3e91d5110e60cc824a886f1bcc12543138626059220fc35703f5103e33986990fb210263d9816b0cba07d21f4ce71030a39421f3c17b02fa39321edc1831cb10f6630a82a702d21d8412443cd8f4e161a1e5c06d05ca1e0a1e4c58d0af50a1600f83911e260432137c26f1c8209d4771426f850e09bc1428e3a878f185c1c443bf8fea1f5a1dec41100450156028805485db153c28584a105d90ee62ce826680ab015427843b3808e04421d8c43d1ca509863048260875f06bc0b643ad8096008a1c8c5a70ce10e3e23685cf08150cae1d18f60864b0cac0518324871b1ac427b8f5c87170d3474e43898b3607d21c1c49909ee092a1bfc49906fd0e060d787fc86ff13dc0af824b0f121fea1bec54b0169044e36b8f58821f044c008810e83b307643d34365816a19bc06f43598192021a1abc19902d90d4e2ae83518a6e161a1a3c6d50f6607dc33081fa868b0fec1a1c4a101750d061fd80be867b1284094433b8aae3d8a199c51501690cc620080cc863f065c0b6426d8aba09b2189c78904950c461f181f6861716942d18022846b14e411a41e383c60784059430581f2062a180c22b0139082e0b4832d0ec2082a17bd0790d310bd6196820a85e7041c05342ed820e04a211ac49b048d024e008823480bb0f14205809300b90bae2a781a082e30704073817085d30f6c1ec867085cf0e8c04e42d18eb2097a167c1c90241098e0088fc2842b154436541cd83e6098c0e68214859b027408942c18a1a12847b6415b807a056a08ec0e102390af67a08238855f03f410c8022855b3d0411e400988e60022155cf4504cd0aa600e8f6104790a960648f3285470f541e98670818701647cf80c285431b5c79c41cd839a1d22034c0cb00763f0a003c069000d0a463528fcc850713d43ff40db81b626d20a5c055029509f60d38dac84f71aac7fc42798d4a3d6a139c67b0a3109c6353860c84db1aa4297426b8d5214aa133c6750b75098e03682aa84c301bc222425f8cf20cf212ec6770975093633b84b8849719dc25b42498d560e2a123c6a90a610916354852c84871aa478d420b8d560e420ffc6ab071907ee33b84b483f319d42de41f78cea16da0fac6750b71002e33d800a83e301447fd41df8fba1f420eec7dd0f25076e3ee87b482d71fac0b541d98fd61c920e6c7d50e7107163b78768836b1dbc3ae41b38ede1d420d8c76f0e5506be3d687aa83531eb43ce41a38f5a1e520ccc7ad0f15065e3d6872883271f2c3e041918f961eda0c7c7f70f7d06063fb87ba82ff1f9439b41778fe61aca0b6c7f10d6505ae3f486b282d31f9c35941678fde1aca0b2c7ed0d65058e3e98666801f1ba400740c381ba3f1a01cc0c300723f0a0afc6a50ac9056e02783b8828319f42e241358d020d12098c05304b904be0298262825b014c12f412b80a60982094c67f098904860288128823f0144097411d80a204c208cc051025903ee028812a81bf19f42e140d78cfa172a068c67d0b8d033633e85c8817f19fc26540bb8cfe131a05ac67f098502ae33f84c8814f1a041a3409d8d020d0204dc67b0d3d001621b80048003000481f409980a63c4204bc0011a2102560008d0e8123000468640798002341a03bc0011a0901d60008cfe80e3000467d4067800233da01fc0011a1100b60008d12803701447d3400d83321b240cb400b8a261a6a004c055083d001600183b700060bf4839400380021aec35b800302ae3e14002836115b200246868dd91ac2403c56e800b0406372c1538a2f05b60a3c4dd82871c05002e0018f8506c200140048d61201e37646ea8db88013000c0ab8f8506c22b640048091000600240ab8717000a374c7c283610cd61ad435b8db3069e194c2ef8ded0c9e002c596400980063e14002800903723f140b9818f02ae0d8456c8f8d087e10f40068203039a006c03a8097069a00fa00dc6bb0d6e080c16e806f1ab234dc68b8d57005a) (ReplayFast.packedGroup 6 0x1c9439447098cea1c222bcc499172d11ee27684ef08f615e251ac19b033a01040884a2b893212e2349c69309bd288e3078615149928262538f2a94070dbc5174a0193a20de445a49cf86de22424e5c507117926860cc89a093930c244eb49c7845603424e0c4a70ce126d63c489a19322092a4cec7970489265e0818233014d26460778f60931f1e6c3c483ae92ff0f8c06b496f8a8a2fea4b6c631194d254e289809a8daf1b5c005494d8b4225321e4c0f70791253e2d080d0929b10642ee49498c4614ba410c4190bc11d0e3a189448e5f1cbc310861314cd1cbe5f3861514a5067e39788211455031624d8242810f066c0cf80c5010d25164a285410a6e2f7a4a2cbe10a7630824a1c65b083d24fe33e85a10ce124be49786130c2a295a497cbf90c4229ca496c22d01ad1ede3db8aa888ef11dc274490b8a7e14e464048cf8d0a310a419c37506d626ea418c37513a520be29b8c26905b121436e482b8d061a243428b22905320a45638559158120a62b0855d1575209609d84de904706f40cd48218c422ab240fc5a5040d0d9e1b3836906e626ea1b3c89106ce214240dc6890d0e2baa40cc4fd0a1222e240ac19b033e03140f548118d521a9c649480d8d521a9c5d6480b8f562be41b488c68c8f191c230480995de0da445e46018942154c3004803894218023e9c7d30c2618543078a5c8fc71f8c30a860f1515200640086130c2a297a400ca870c4230423ffc6150c1e28d23fdc2570fef16842ef47f38fe6184c30a8a3c8fe7292c3108b7e8fe315845cb47ef8a2e026a3f6cbbd06d62bba3f5c3fb0ef91b6631486d88fd318a43f3c40101bd1d2e354874a8fcb2f4c30d8a4a8fc7335430d8a868fc314fc29b8c248fbb15847b347d38fa6303c3108a848fb7075424347d587a211423e9c6190c36296a3e8c7d10c36185c53b47d1997a187c54247cb8d0a0bda3e3c39b14951f1631180d68f87265c30f892e8e03157438047c18dae3da23dfc2fb0ca51eee3dd853b0a6e2ff23ddcc810a822fca3dbc39b149d1ed62d486708f5b158c2ae8c648f570dac1bb88908f4707d43d0cf1d0d311e765d4853717691e564ad853712b90bde33982f68f27158c62e478b86ea0ddc42847838a7a150c5d3478187c602aa3b9c77317791dfe2d2821b02811df631184c68ef71a0c3428c0c8ef3184430a892c8e77184439d477786e22a3a3b9c54312cd1dc63b889790a8226523b8c5490a862ff23b7c76d16f215244ae476d8a82150c4aa476b95fe14dc58047699e9e13223afc31d05c11d7630f816a88d711ac3dc475b89361d6624c8c588eaf084410789aa8e5b1cb44994735873a1cd2399c5470e651d5630f8a4a8ea714e429f8c7e8ea303bc12f46fb8df62f723a6c5390a7e2e9a3a5c49b083d1d261f283468e7f0e6c39f4747866e1f323a1c5390a8a14fc5f747418a7214fc641473f84221c2239ec37710d51cee30a8a468e7311c422747158e2a1ee239bc53f1281107e33b841e89b319dc26c816c80b7036402d4735873624a2399c53f12b91cc61b9886a89b3066430344478c4201cc22343dd87ba1362392c6110e491cbe30a8613144d1cb61cf8a248e57076c26847298e52187c30e8a5a8e5329dc3108c008e4b18543098a588e4705dc03981b103190b263a782c88e432e242a189568e3f1c7c390896b0a8225fa390c5430a922f8238fc5450a7e151c4b7471b8ad61c6a38ec9890a922faa38dcb750a92255a377cb930dde2a6238cc31d044e0b6a38bc0c901091c560cc825c8e271a1c5d2471186d62bea387ca8f06de26da1abc35704b91c362b084868e17126c24c8c508e131a9c2ce86110e0f3d140fa470586ee22f2381c59901bd18d631a895e8e03158462846ff872a2cc237ec395167d1bee1ba89e48df30e545a146f386ee22da377c36b15d11bb61bb88c48dd70dac57646e986ee230a373c4a700451b961bb88be8dc70ddc45d460d84ae178a2dcc5b90c191b860cc87b88dbf19bc27446d987f2131a366c6a50d991b4618f818c8d9f089c06b46cd9e421312359cc450c7230f2350c6330c7a328a34fc6330c7a30fa34ec55d0ac2305a34dc0f901ee2132334c6330c7a2b4a262c49b0989199e25486708c9f158c62f464d89520494279464981f203dc41e46459956157464942f5872a0bd2321c631188519060cc87e1099118fe3398677156d06e60dc81e48c771a940b587d9099118de3ec86988c6b075445f460d95220e64499460b884e178a2e8c4fd119d082e1ca86ab041516e61ca839d128d111e33b839d01f2111a175c54f05d50abe11482ae855303841544283822a0a0a268c6110ba1110e1cc85b8879314e4221426d8cfe13420dfc1bf0791051629b826c81b7051406d43338a960cca26dc1bb01f50ee630883b888df071c26d43c78bce0f1a1c1c53f070509ce36c827285ff1b6423742b185fe0ac223cc479089d181e07b843e8c03143405a45ff8c2e07da2ebc28d214d17561ca887e8ba70e644ac456b8a7215aa2e8c3e5077115ae2a3854512d910ee21d8eb287b715ac1ed8eaa8b97146471281371c3917262a581288b8f1a44343868d19a517160a68e168b8716842ee45bd98820f9460545bb807607b22dcc53d1ec916de2d4802280b3053c05e805889c70e84271458d83fa04ba2c5ce1d027e39b22c0c4fb09fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c0114bcb94922f2c1538b3a98ff154c63f4c17982e0f440014ce588ae152c28580490169338e29284991ea9338631480d699bf154c0554cc38d023d8435d8670943b18e448d42cf819e07c4070828f143a0d7c1674a1d819e10a421981f1051e038450e835f02312876070805112a60d7c50e4cb797a22cec1d48af2943b1ddc55d84a709d128562a880be9427034c2cb4a118cee151c0b54a0f8be61cfa2f7ce4f1ce605f473b440b8bde102c5098a1d0bce285a2f7c5ef142a28442f68a0e942b17a42f98a148bdf17c42fb85f9196d102e2058cc30bde32e2205c5eb0bea333a09ec13b029e054c712411b81ba046a09cc13d1c5204e47494151878a1194205413d82a204f470f4cdd8a2a172240ac32f03fd14860a381cf0a3214820e0c1c91e5d066e40a81bb0335039e07381c0822300ec0884cc98ac232d645c81d512b1180e5df88c903aa25a22ecc5e90bb116c630185b09963038408c436b95ce0dac54b43518ab20d42013c04b004e08f2651c22b192f027464ac6c11eb10a662128298992308ac646c5a1190b027436381409907169c20d85e0990317cc30b840f8cea103c32c86570e0d29d6083832a94c7298c439850310dd29a65348a750a0a21e2531c5090a0e298a1c8c681072131fe78980b498ef1b240944c7381320a5a23bc39902d511c679f847688bb3d5c12241a78d5607541cc81a6801f0f0c01b800e88970324238845d010a005422540b7900a0da440b405d816e01722d8c5b10399009605b802501853186196839503fd317e1fd852a886f10dc34c499787f6131a39ac3a11ec10a0e0e782828e670e8c4cb47218e661c82396c7350e59317631586ce8997184426543318c520cc210fc62b043d136e07084da850b0084142475d8cea1d721c0c58507023d0a204c6750811315e29d816498ab1a1c280869898a30e843e6c22301391c9e06f877f09851b2e1d086ca8e0714f424d80f504961c9c221433782ca1e24125841f066e0f8c38187cc877f0efc2644c458aba09e261fc1250a5930d612b8c29824a0d8a560cc73195a156464a480b851e0d8a1fac5a307ea037a3f6c7ed153d1dde560880b0eed1d2e29c874a984f3edc00148e183960eea10fc5a5043e05023d6c7ad11c23202419c5a5184d171e2e38832862f0b7c1708317056d2d8e3c58b6297fb263c4e7c9bb135f0dc4428498f86f2273a262c98f09890b1e15382c680cf01e44d7806696af1aa43558b56957f057c55f4beb97fa30cc2a08bea97fb14fc2a28bfc984f188c0a04c258d82194a611ca3f0a7e2912159c2f9056507060e080fa984302b485643239ee20bf419149af847e26bc15f80768b17162c0a481371c4904860e080e70241024e00e809281b3036408d4c1788a6000a608c36306be303e0e380fa941319f4338867d0cce2822476cf4304f223b231fc6790c7d2fd61d18bf4981b12ac0728f6095c70c0c096478b8f1621fc1bc89b68eb32b8c3ac8c2680b701bc234805a98170e5c5a14bf597ea3caa600cb43054e2f5a5f0cbe11375296e54d837513a920c64188a988e83296c3a04bfb86c62fe6074867097eb03f47b04bef8282168c2d280a705e703f401142a587460bca022c04505491386270867097c30ea44e14ba796820ea457c48e18ac2316234ec69d11c12dd657a863d15e52dc65b5863d16cd2c965968b248df71bec5554b6d8aa63c4c01180ff02512d964648bdd06ee2aaa105c679041523b63458b20905720ac34c48e19832158c61048df91be23b42b188e091eb23d42ac88ea96c72aa44f18373118d29b657c8a6d13c52d6e59883a915d12d665d8855d177909be137828b050e09dc71c468f81ca19c21aec6830d1d0bae1b988c8801b07ac00641e383920d7203ec1e3016601f41754b558ae22d4e09384f2969f2a742b18a9a90671a14637470f90661c3a596cb2d09f22cb428388b8968b140446c4b2d970a140445b4b29893614e44ce4b2597262e8c27d88c6964713bc16784e88e2713243898698963f17cc3764b1d8d061a1c63b47ab8f561dda3e3c7c71549235e1b888d69623126c24c8c568e7b1cf45124b0f952e0ddc45a4b0d8832143c21a46f38de62a62585c6a50d4e3122584cabb01392c1e57b8371118915e624d85788c5f18bc365499d933a05a2347c68d0d1e2c1a57fcaff0a7214ec5f54aff984e15145f94ae38936127c60f48f791ee140462e4ad989fa2b62570c6e515412b6628488e295a714e45854ad18ce216de2d385b6959f16a412885e08f6b1ed401148598a0e2162563c50111fd1f5e33282448eef1ddc43f46e38dc62a7225bc4b70fad2b064058aa8888b1844222433d8a1a0cf255dc2190452008a55bc2570b4e104c2f047118e222aaa556c3e50e2a1342544c4a707212a1e30f8611150d2a165788a7f86e222fa375c6eb153929de57a8a7186e2230a536c36d118d0f2e17283ca94d70dc445b472b8cea1a9c39544458d323c742224a678a0e13e44704a538f661b542228a53049529860ee84de8dc31b84268496d86da27623a0c74118691a86350896d1961296e29f85371851295e2ab829094a703bc10480a69487082404e47d18fa2183c30a861114f1237e2ae856111bd1fc62ae87f0946f0e6c523473f8d4e3d14265447d8a7e14dc61143b588fa0ed2395c72b02c91ca633a873e8e4b) (ReplayFast.packedGroup 6 0x116404840079a861a9431f839306ee22ec45b88a30a72058424d80f904960c4c3c2878d0f2e1d840d881b5048e09142998c6108860c143e785670756116401780b9000d06e61d286c90d82284c0dc85969a8f19dc33c8a989a8b32bc2828c4a9a8724cc41e837712cd350669f861718f934fe4f08aa706e623124a5c0f9116d2446488894b01ee20ea488c0f901e62292481cbc50c222f4a480c9011206184448849018c2e183c48046518ca22ee269ec42d19cb10842964c998d82002a63ecaa1117e0dcc4ed4bef95c22f1a3b6c76d1791137624f856309b9242e3d68c988e9318743a44189873a06222f7c5390bdd0b1e30a82c68bb31a142ec43058a8e0c122e3c10918f911be1d0890a80cf3f0403343458a1a0d12227c6950b8d0bc62508ce48507032417840018cd6177435b86b50852177c20b8485089e000c237848f083215cc04b8653184e01d42038001040601dc3048427012a0a0c0384aad87462fba0b1c67702c523b67b188ec862f189c18b472b8c3a1caa31dc6730c751c662a28aac860b0e7418242a980220aa22e3c6830b8d06b63158718823706b408d4651918607544b143478a820f942818346860f0c1c32843818ac20e0269dc1371d3134e61f185768baf194c2eb84210bc5118e33e84629a6f1a142f4861f05ed34d612c82069a6719dc18944b7896e1a624cec53d02c22672698c22719c11d262a28748926b19dc49a4d2f81ea10da695c33f021d062607c85470311116e0fa845b0f9d333e6958ccf0c7a3352695c6330c72332a388c71117b91d566698cdb0c62336200dc1c706b6006a3a7c6110ea91a6e34d8b9485970e7c03985490e9e0b2a690c48f0a352ca62a880b480db01b482147db89de038459147cf865a0e5412f43518a861f6a181c36106c60c0c69041d9888607641a844f78d560cbc3e742d18cf214fc28280f709ee19e429f80f705a113de332831284eb13dc594426984ea09a2693c3790bee0dbc44b44e981e603dc4ab43bd89da13a409283bc8faf3d8c3fc87630f321f5c0ff4d1392520e5c4a34a3b873e0e6451d43578cee0d5a13ece851d0239b470e8e7704fa39f2130c46904c1004e009801d021911de08180fd0b6d0576355847680df01bc0ae47b582ca19740fb46e781ca1b9a1c8c3910f690c7e1cc831f08851c5e020871684ef1eb4659427584ee344a134cd1304ea09a471b4d2580420ad2496c50305ed189600e80110471153631286db0a991d7e31382250ebd1c9e393877f0616130c4964d238742029a68ec0d70d8e029a68dc3e50aed31f633782330806029c36380cc983f02741b0822f024a008a60cc4190c192ac632d86570a8e0c4a533c5a70836177249bc683176524d62a380f5062523fe47f80f501ee24da47fc98701e62ad247cc8f912fa03cc55848f981ea03dc49a45818b02299c28385091831222e47c88fe857f422c44542bb857e397c72d82bb1cb9299e2c08c650b02141460f48d398a6158463e45d18ba223f446d84f711d117462e88a6711a5174628185d0986702b409646d19a363474368452380a6348a09ec13d0a450b261cf862100e6152416446cb8d021b2a50ac3f714290926153832f07520e5c1244b2989320f942a281fa921708bc08480a68f2b1e542a38543186520be485882f1865171635f86bd061e11822c5c6a90cee2ca21e1c62b044e14ba162c58b028605542e242c3912223241d488a2857f0afc77382c31db50afe16282bf1db109861e182609a4707f41d64d219ed604b268fc5db0ce10eb615183ac8393072407d43218642033c14f4d19813a3d8468bc04702191be637c8aaa952f22d454b8377170532e65ca8b4317661c0c4b44a69997229a45124cf98c4e0c7467c4ba7976a140c5c54a6999720e5c548476d95e20ea459c458d945e28e41d48a50888f21ac45a887f117a20f445b876d088d04ae2c6812a8a47148c716813f1d2d148e0aa852294c705547154a2985ce043409a492b974e2f722ecc59b0bb116362c6829e924f2e4c4b380f9155121be5318a6890cb2194437892b01ee249a437c0f301ea28a2432c86f106e03e44324cb987360e5451c45d58baa228a1e0c1c906c10e3e1e0838e8b7b16f465c4d1580961012689cd131dae0a2c7184d1384fe0a0471d452190a227640ea891c8a3b26dc3ab89da8a331464290851c9a23151c2a48be49a1f108406f4d059a0a0a72686c3f919f533861fc8ce0866f126419b4d0b893213e412545ef893603d412543db87b617ba684c3fb10050d062a585150681341e1f188029a0b088c1934d038c5a3ca2246c25705390576232848c82b305640ae8fb899fb33f46818e0f0576384a681c2bf058638d2680c4a10a1613ba67fc76118c133f67088e33058a38f267dc62901bd0d562a8840106aa0cc24cac6a70c2615240b547a18f42132a3cac9890a7e26523c1c5430a7e2602063c7830f29021616f80c7010933e61d0822305b533de1cf854302d533d61f284ca99e717cc462445f837a0d82178c45f05e10fa630b859b07d11cfe308873e80ab15bc02a48ff985a142446a48f98a06141c47c48f58a06141c47d43198632094c14e48df91be23d447f4575839615d2678c67f06be0d8c0e38bfb04da03ea163c397058d0d1e1a3863699df01040454ced8c5608c42974ceb844e33a6315814099cf)) (q (ReplayFast.packedGroup 6 0x166c5a080c508b6082410789e302730c74078c42f053d032e003806d19322e4c0308bcf0d920e94354800f018e031433c839301962f1c2f38d0707d1032e364800700da32646848b9280db1b0403684f51e72141400388c680db0314003800f074a0e8415c806d19322d040b0896680db031c360800b093612b433c83931682259c49380f10882032c63082f50f0a1e341778797036206d4122823503121f3c2ad855f0c0a075c0f9806c8267075409940c599320312099c5050e05046e33a873e818b0e840038aa880c3001c1d08c9900c22aa2048c7630f3207fc332824280c3003c00383a519321dcc03083a10d8e0e4c33c8b4117622ef435581610122249c5c9849b023603143cd81a91ea61e243e7824d041214bc0b685b5178d046e5ac8bdc81e31d943b38789032e06a422081890b060312065c49b02c21aac2c583130b060c7a048c00719322d040308bb102c2003c5de83a50ee61b1c5ee809116821aac33c8393041605b40d481450c122f52060c2c1170502465ea86110c262f1c5c185a10fcd018636083a5000e3d644b3402f83a61f62003c02f001e0e9403080f10d2a0e843648393000e1ddc1608803067a0ff41bb80c70d561a543398d430dca22ec0858a9702c2038430e8361012205a2003c13301e20ddc45b80f1074a1a541d082b90a06001c5b2402f801e0e94063813300c21aac07880cb0d921b1c1c983751a1200bc5c389d70a061b3c6988bad07c62ddc3098356805f1b240788d0906ea003c1d280c70266018419686ab01960e4c15c80c102c200ba060c3a50d8e255c060891d0936089c09c402f86ee00bc3b28789023622da017c37706ea16b419686ab0ce607fc17a82ef116e126c281811b06261e343c481b10f3608d40da818b0c0a1f3c01781cc826703c4007870480c30184078c0f10742003c065813315222a7c54e850903aa110c0d887af06a62aaa099c3a110fd046e281844081e30e841d289328197003c1d283a101e2046c09980cb126504ce0a688870a062202065c0cb028e0e84078887e8197046c1d080f10266032a0acc17f042504e606b852f02820f8c4b085990d0a058a078c3a50c9203c408dc6c901de0cf2078c3a501bb13a445b40cb874a0e844a38a9101e6228a060c95d0a06255a018c53d1175003e35d86c307420e94018800f08ae0bc4333810a801f115c17883a50742302400784f519ca18fa018c00f09ea00c436486c10b2e0e941d08467037606f417f83610eed01be57d836f13c900c600783a507421b0415c8557006222ec5c3850700d7002c5d8403180622a6445b82ff06ee2e4a018c80d09ea1b0422c86c1072601ac01888a30a0e002c5a04031893614e433b8161048a1e6c3cf8f530f1206c40e282ff00de1a0c28387d70b1621fc1d5832d01f20c1417a825f03be093401883750b6101be49388c702a6110a035c8c90a0e0bfc5ee405b8a8e058424d845d102900ce019894680a3085c1128022806700cc4b440379f160d82019c3a91271003e1d283a10a1e003c31f842108ae0bc408580e11a01003e275850f074a0e8415c810f001e15c42b7817300b6014427380331ce63a2c035858f07b639dc22582d305b20b5c14181a51d1a39fc73d8e811d1211941e282e503e600dc0608159079500ce1d281730742046c06581611d7200cc0e7813880670e841d2811b019605840b9810f07b6112c16982d905ae032405982e31d563aec7588eaf1d5a030401981f301ba0744078806e81bb252c43f40cb91f2234407c888480b70e94007857102e60e8408784eb0a1e133406583b71ee20eec7e882fd0692079417183db0896037408d805b02c205ec47c88f11d86182476840dd9cee39cc7368e811d1a01ac0d280dd018211a481a40cb801e15c42b784eb0a1e032a09cc11b026603cc4a54133953a21fc3818a988237091c488887c81970e940b983a1021e133479883db08960b4c16b80c9019602cc171811b1ce63a1474682891cfd046e02d817b1d963b4476183870c12091c457405b9d563a4c75d8eb10266016a065c10f009e014c26a827c801f0e841d2810f019613ac28784cd0d921b0415c81b90b2e119c0dd81bd0272149c03581831d3e10ec06e811b08960b4c16c82831e923c047748edd1dee07cc00741838a1e032c0dc86c10d920e942cb8467037a0ae41d084eb0272149c08786d31d1e060c733844b05a63c247778609057d149e75e86d31d6504e636486c10b2e119c0dd810f02723a4c09b8e7282731b24360859708ce06ec278810f0272058454e8f39000d04e612381391669091e07980f5152504e674785271d1a120c79a40cb8a1e0e9436486c10196165c23381cf037623241238cb88197159c275850f074a0e842b881731686032c09c88c88c7f12841be413981e62ecc0b08e73021e12841be82f1085e042c070813881972d0c28780cb074a15c40b984eb1d5605845d940cb874a15c42b384eb0a1e0e840f280cb168615c40e78173176623240b080f3197238a473982f1181204fc749456787422aaa275c50f074a0e84360845888cf284c0f2859688b33ce46a14247894213ac1be41d38daa1102048c3a719fd001e6a186a50c7e0e4c0038bb11726249c5a088c70a72058424d85ef0e060c4c3c2878d03a2074c3cb8761036206d4123824518c20c143e784670756) (ReplayFast.packedGroup 6 0x5fc63d42df883a1772059c8df06ee060a000c6c301660f0412c8001084e10b42ee866f0b4e18fc16f80aa800305e405986c30782096424680010bba169c369863f05bf1b247b040018782096c0f482590002104c21085db0c7e0abc05f846f18420b7a1e0c5df0bc619bc2d485a70c7e0f02002c00500cd0f06305842101750abe33f844b0ce107a624081e883c7104c2558d1e816705e4240871d0e92078c12d82af02f2124c2ba83c101651d260f1825b055e05e424980b3024e072c1b041e3855e1c7439f857503c615ea157c6c30e921d5434082af02f2123400085dd0ce2104c3c68f3b0e691e360c48c0c8eab177c3a4c6c302f2124c242871d0d2a0abc28d848d0b52169c3b385db0eaa13543a481891ec20bcc68c476786be0d8c0e38fb50e061d963638c248eab004403d8fc308691d261d0822f014e010418b42af82f2120439f82af02f11cfe20c85e2855f096c20c85dd0cde0aba393c61f0d390a1600a82848e3b123c0bc471586c61c0e07d80e11ec11b9e4f285f717911b4e33785a7025218fe084863e83131b1c0c446d18a7214fc5a841a185e6068205bc995016e25f2361c48d0f1517fe179832a85bf1b1435f8652855f2d4c0f4c4930165075e0eb8c670a1223aa0ebc4fd158d05e60bc85ff0be617a45e641798bfe17cc34a81d7183217fc2f485f3179a1b442ff85f317421b0c12b817903d20d7c1b181c701f603840748cdc83d307a415785ff0be62a9c62887d1167e3c543558b9109320b7a361ccf30bfd090e071817483d32c7c2ff41798bfe17a42f98bcd0bfe090c2ff85f30d861b4c0bc86ed03d22a9a369c2af0da1156e355855a8da3090c2ff42af8bfe0abc2f98964855f0abc2ff85f303991b0e3618c630a0223ea361c50909fa239a26ec6870f1e173c26e42cb8c420b2a31fc101004517fe5e2863f0bfd1a7624c89348c7f17e44ed848d84ae0d7c1b181c71f6a1234214860c855f0e8c1958017013a095c157835f06c6320c60746378d4a1a9c6604629978618cc5e441e9956e095c628835f06c63dc40b881c703d23ed424682970c1a41a421584650c0b03841ed45ff8bda2f022e8cbfb182116de12b88208b6b093c10c829a8b631e0c2a389928b1f151c69945838d8a02d22b7c0e30219159e22583868acb141c697409187320ea4622855d02c202443fc455f8a1618fa2adc3970eb914a62ae852884f7058429e827a89af1b7426b427b82d21d8413d455180e61b4225ec4bd1e7114b625084c28a4f3d8409a822904321b24225812886370c5418d80b28a2306ec08f44eb9c9604fc7534081874a02020cdc0e7033508ee12780228387070c411404f809e08ea123c04f048d08d60278234818b013c0624051809e0142274c04f183d139e02786e689ab013c2db44c3809e2b4223bc04f08ed0ef602783bc8723013c1c843ad809e0eb2185c04f061512fe0278c7e895b013c393447f809e2ab2236c04f17e911ae0278a0888d3013c5b6407d809e01f21dac04f076911960278aba88bb013c2614285809e0a12157c04f055d116e0278f2a8167013c0594459809e11fa011c04f0045112e0278f12888717cc35883e5086e196432d846b0bfd027e2a283e5013e196432d846b0aed10de3a48636881b08241f8c0ef02690b7e2838934810318b404082de87d30e4c20f43cb809e2c221e2c1171a9d0e1e1f88b2885e7013c08182f286eb09642ef436581c203ea1a9cbf901f50d1e09f8e48865b389c0a78e9a865304fc09d8e2e860b195c32f843685ff126469942fd893213da172c50701ea01b2134c49909bd02de3548c5681530e94040862d05c1027e30e834680a7151c172404f85fe02dc17e80a9013e014c0278d0504d102de28880b710250bfe17e80a9013e014c027880f065209ba134c053009e0a6c134880e85fb0bf4288881685fb0bf41b8880485fb044c41342f58c22294a177c53d02b90b9627c852485c70e5c1cc893085b318a420085510ac9021e075808685af0fec28b8f390d7a1afc1b242d38a8e03d468542bf8b4a07f40a04017803e005c19582af0139060e414818315850ae631d86fa851f2ebc5dd855917410a2634e8b9484ff17d44f1403d807a0a3c831427d88da1032123c4ef0a5a19b411a42458cea19dc61d420b8416261a121c6950be6075a11fc5150a9602fa11dcf13015508d64e08ce6842f16042e84215893e2e1a109c53d170d083e48e893906de259a105c56b0a922fa20f9c1fd00ae1cd411d41df9376270c1d489e483af2f145ec85f713c1074e0708f7501f5016613f805883a312fc79d41cd918a0ddc55341bd827e04dc70d41b99cd6052471141b58d4232a20d2c2b1047e0d7a0cbc4f916890626360865301aa42820c1cacd0ac62af20bfc793193d05ee33f821482c71c742a3854512f103e647f884901f222320a2ccd319b6179c66340cb989e141465940c58ce23d8407283ac8183333c3aa406d8a8a0f9438a8d1a80d701ac602862114f501ae30f861d14bd01865438a7b0c2a32fa007c7a50b09002e36086c70289001e003800f0d8201840058bbc80c30184360800700d501860038c9900da2e4c3648d09000e32645e3806d1726018430e80c080c3326400380cb17b201b45c986c10d9201845e786c7067a200c07780c50bd6278c0a2c31d0ca503160308007179e))) (q (q (ReplayFast.packedGroup 6 0x74c1b140df800203142d080df0d6e03b449f85c7068a0aba076c001018a014c06f862b06820fec4a790b10fed037e4cb800081a7152c6848000818b003406280ed031103163c58001018a1adc363893f129a170c2098c0c818b05442fc89d3001a00043c5852f04660884409894d02a217e406985a101be0fbc3d286d919da0c64406846d0ad612ec22887d3018a000c6138066818b0f8c11085a10cfa24fc062849707d10546000800d0f1614bc4a685a101be0fbc36c83e319da17342d68151041219cc143837908da246443b88cd10921a941654151963a281450f89f10bf6034c4fd849b0a720ebc3de85630f0a3eec671879702a209aa1a2c2590fed034e06989ed0a02214a069c4f90a0e034a18cc3e3063210b404a431980021684006867d0ce20c6434780e906c214641d3886310a6215c06983af0ac61fd43c243198b4219f420c823504b202ba18bc9e70a922482141c545123d014e006805301da0a0a181c0d101ae19bc2c142e19ec21b240274283801a014c0c4c18913c107a60688d1d0343168c2d2863e833f19ac337867d0606038407d80ad038e1f9a0c4c5ed13b905be22e80d682831a9c50d40ed8bf217c45e640a3814602c424a40d391ce17e442a40c98b42100c1574053800203b42d0800d0d2a1b6402986b70d8a1b1c24a80d3019e03242e183750832104c213842101a21e2c22d823303420abc2e540ed88e6170a029c5a11a1e170a006c48f001900960cf86130dd10036000862303121dfc2568011001a0fec225802501fe337a012c00d0002188c0c484ad00221dfc22583fb004a3cb43cf80bb024610cc18c81e8804b003400081890c4612b400f87eb07f600443bf844b06c200940a084f5089e0e9c79686cf090a203439686951a862d9454b80b30a920d147a140258a1a11ec276400d8002188c0c4800d0d9e0c7411380f0801b014c00081890c4612b4008848501da009407380e10246124c1ac800c804b062400086230efe12b400f80530bfe03b40008623031212b400f8695090a014c2b983170a36050410b801104ca0d24059842f004a0c640b781e8804b3a941ac842f068e0092076c0010312188c256812506c2004401b84a90efe0eec4708b53084e0ef2029c1890002188c02980e38d9e0c74005822705060b82029c6970002188c0c484ad00221a54242808b03ce09941a480ed0a36014c796822b026a038407183611ebe10bc0abc13d11be0092029c0ed062e00043118189095a121434a851b0022022c0f3801f00a618146a140538e5a043c34a851b03ce1c7c5b28d43152e1a941ed815702820f8c2238a9900a6188451240538ce605943c4835700a603d4441444786ee111a0a0c7c510160022076c0010312188c256812501da3cb41158d3d028103b60008623031212b4092810f09522b5c07640259cce392475280251d790d1633987f90ffa05ac0d7892f0fe2161218bc0010c4606242d082570463343c05741898002188c3e7831718be16941fd83f50f1618fc3e2823304620d140c447179cce3af40be8ed2862f00043c58623062e08cc1108813003e11b43c58001062e08c41198695090a022c3e781e70e2e146c311822110261f5c3c9879b0c0b039c30247938ece20d42f888448e2f0004311878b062e08cc11088130f9e1e6218bc78b0002188c06b83ff08fe121441987931a460e8438b83168f2700043e7878b100a188c06b83ff0282062631181890f25201600087cf1009204e22e830b01bd201631187991009203e09283028f7f1efc09648058c46035c419845c8faf222c2f888050fae142442948058a06216223dc1cb08f51f9e2d2812d06bd1f5e61685f113dd1f3e0008623098e25241f7878b08da1a5400084850c46131c4a4878b07de116c67687a50fd612ec4a6851b0b97085c0f385a10cfa025449f868f01d203ac2e583db10791ebe12d85de8f4b109401e80ae8f3f0384085804701ae0504201830a8ecf0de448e4189861603847b081890ecd1e6e31187928f3304943c9c36306c20afc571478d9ea21a3a3aac8c106ee2a8a3a4c843119601cc43a473b8e76306c28088d48e77141c27c88e482f315144b9400182f2123c00046e587ca0d5a333c03d086915d652383971671137629f854117c90d46524839716750c4e28484fd11c904ce68c8f510ccd00061a88bb506a22f24099800106a215d445f8b3906262e6c26e86e514ea2a8226ec5610a12257c7b387a509ba2ea2189c3130aa60cf40838ae086270b045bd8541117e1424339895f06ee2a846288a470c42069a099c351174e0d445da835117921a942ba8673117e2ce45c583770a7e2a846288a47072e04cc19580ef1752126c18986c38e762f0a099cb39171622fc4af8133175100061a88001178111a61f6846886770e9c19d43518bd200045db85e900021b0c1a88bd08e3b187c67b43518d4a17a42ba80010ce6230459d85090e3a2e742b083771546314453a8a4912c212ac30f83508e3b2304284867305822df430e854106ee2a8c53a81a712c11b0e2f4800111162f4435285e90aea000433988c116762e3429f86c312c20ddc5518c5106562924077861f072e0c4c24d8baa8d8717a40008133175515d6000841d883a2f042f889da8957344c1cc839f147111be0108015047110762f485f713b90f062a48be282ff) (ReplayFast.packedGroup 6 0x158c4ce46278c4e2e520cbc197183a141c47345f78bee140c284889282f314f45ef40df81be34440bc43e987d226142a2897487d3151c2a48be684170fa410541418d4a050213dc39904f51b9e3198cba80bb3bf47218edd1cc63c0401485cf00b91b3633785dc883b18fc7b0431987fa011c05f406f86321b34223841d00dd0c66037844719da0c64366c06f088e1b0e18e822319f2080c14b46978e0205fa332c4290c9f00f42f1447d874a01fc3af441d89c61072095c12b05390ec60398161076105ce23e8bb4826305cc09844938d0a124a2fbc8950a0e2c022f8c8d30aba193a2ebc1070679172e44585e9174d171e2f48cb680df123c03743c1971a141c46041318782260206fcd11130501be06f813100de0fec06b844680df01bc2d8c0010b6217a454245b1800211ec57940df80de00042d885f108a2037a1bac375123916c64ee836f15e504c6000852d068a01bc0008b7480cf10bc033406f826201bc53a84468b4b0e5c59b45838832143425087db067901be247806e898b1b34448443d98022942037c4850e8601ba1b5c2e7043217fa037c48f00dd0d1e451839710d50c660008d27139d01be34b806f090a0c643be894907c608ac34a80010dde1fcc38887ed06d61bac1a384c5087a1f1a18cc00106320d14276431982621214223806f063208642ff857b8b4e104c2ee431980020c62296c34515f50c66392880d0746029c1a280ef15e22b9c3728ae880df04c418c83a300de1df44a483ef08d901be00085f700dd13b656e8397145d0d161b888bd11862324451886b096a22da037c34500de0dbc2e589d313be276425a89aa868b2034000867309da160c2d8852d0cfe0f641cb81650cca1a5c4da4131891e04c4242876e85bf16942a1854915f90a26144898b0a8a25ea144c5470a922fb2118c20f06e220f42a388b6841f24e42a38ae8834f0d145808543127905ce2a3854512e104c622381a7129208ac0008695041e01bc0988375073e280a098c1310d4a05ca098c1a70262111a0b9c001088e069c4a4822b0d2a083c34b82df09021b643be84bb07c61fac311848f0bae15ec36081731ec2146c0f380ef0fe61c5c1ab8288826325241158001044202b409886230b4208c2124c3711271069e25581a70b8e00043398963125224e44b486a702d21d8412489468c4f189c51f41a7891e12ac4068697000219cc30281690ec2069c1b888c310d61b0c46441a78c0a2b7457781a711211b3e1b882c28d9b230c43586c38492228a344c48515cd19fe33f8a310c2228ca33fc6150c3e2c5a313cb3104922e3a302c74f0d8517de37380010bee2f822fdc09d1ec2189468b45f78bee1db22e5c36f1385171e3bc87c28b6300044dc85f715bd169649d854112810c5e7a283b885070c5c2a382828b1f1e0c2d88c2a8b07000451885f7135114b60008b030bee26f2276c001162e17dc4df44dd99f2088c18e8c7289271a1c3448b0488f70dc446040e38c4e038a0bdc62d02f511ce33f852c88b732242ac8c6a88a30dc44dd444780021eaa201ca4717860a9c59c43f3949a0e5c59f43e98a8e15144bb42df929208843be85a10cfa0b7c1db8c170ce212a41d641fb8cbe07ea1bac39f13550d1e3a586ea868b151c39b43418a722ea218cc0010e1d06b60fe812c81ab0354193400b801606b2157c3f319f509ae347810c845b0e544e1421b89ea10d2076c0e906c1037e42885f11181014e031829a801b222c2f680ec80030004029800d045a0fec06b87fb055e0004029800d07f6086c06bc22b03d1034e22580b4801b08b40298001001a17b406980d719222e3206bc7fb1565034e00685ed01a60004029850701ae08ac62882e71922203425580df19c20d1206bc22d001a17b406b8aa2801b00340008053043608ac628813505ce0c043638f2d00920434070836106c63dc412980f1864e03c210dc00d045a2a9a069c00d01ae034c46c85ed11a9034e06b800100a608b4069821b0bda074c444873b121223941158c51026a0b9c307849901de2114255858e845b0ddc11680d70bda230210dc00d118905465e986131701035e02987fb0001034e029800101a6086c18c85ed04d6035c1c9830102a109ae000805301a60c642f68b8c81af000402980d301ae086c18c85ed0682074c283848304d62a8c1a2c22b026a0b9c18080ef0ad61b1c4bf83568683243c3198908863300345ed800100a600340698ffe81af0004029800d01a6035c115821b154e0abe2f68aa2843708b4000805301a60aba06fc60f0c3629f206bc00100a6034c67080df0bda222c0e9821b04d60c640a8809d026a0e4c36380ef01ae0f8c1ab8c430c6630f218cc00100a6034c06f82af8bda0ddc460426b8c1e1864603421b89ba2fdc2a28c2c83a71a943538ccc81bf0004670800d00a619cc0c481d301da037c628809d026a1f4c1c986c701de05b406b819907c609745c840df801a0004670821b0c56035c1f1822d156a2b2456d8ac501be1312116c00d0dd9086e00680010ce61bb456d8ac9145a2ad467087d303a62a5456280df072e1b320e9c1d3186215045f441d38a7e25ba0c4c6a50d4e335a0a8caa50c662b52076c8f51862142446c40df955e2a9421e8ac481a716842db40c5845a086c01140538002014c06280d301be0d041fd851506660c0c2518009007a)) (q (ReplayFast.packedGroup 6 0x23fc46c43558f5602ec1b8847b0c7a23221a3ca3d072e2cba169c2d315ea0b4c538433184563382097c2fb025d0bbe3118f2c85a7206c177806f0d321f6436a87b3103601bc3d582a5068e2ba44488aeb15e60b4c19882e718a20824115867f07122bc21a3c67308f60dc42cf88b71172126427b88a285fb1ccc23f42ef868e124c03786990fb20bf43d580d715ea1eac53a83310ce62bc43088add05de2bb217ec347092601bc34c87870fb219cc3d5837108f6230c2cf82fd01ae29fa17ec6a714ea20f43d9861109960f8c17e88a302ca13dc2a18497066622f2198c2491079068619881a106a90f4e31a8bb4813f140c04f40178746005a0e8c3d303a101660148058855f168c15742458ce60912332c6ab1339195633a87b4863f1aac18f44e9874213a22efc655156115a629f892c87231a041c8446d8a8a1caa21cc46d05cd0d1e05d87aa820f24e40ea8aee817702ec34a82a518a20d1c21c84f50956041c43785d3072e140c59b4107820e15a221ccc5101761ac41c9806f0cca123453a85d3060202747b08575041203bc29884450f72196c21c434798a20a9405d85df0cca0bb42e98507068d199662884ab0175177e62882a501761ac41c9806f0956123417685d30bbe082411585750a6211143dc865b1341177e05d83930139174e51f839716610a9605d839300de31441524315862a14041cfc83d073e21aa261c939073e28ba18aca41073e256217ec83d0732228a17acbb9171e0e0c5cf42a58956123417a831505490bd612b8f6106be0d8c07e8c0e854b12ac358881b0d321f6436a82f50aea168411589c707c60a9417e83971662149459942fd947e149452042f590361a643ec84ed09561ac41c984450b3a082415282fd072e2cc417a8b3285fb19cc51f8a4105fa28e217ac49905e91236525839716791196525839f12c50c5634a831514ea2c9218ac3150732174c280883c862b228c2808b32856f2cf41cc8962810302040548315056d0f8645e853f116d0d161518049080902ee6288c91091a02ea1a1c4a50946119409a41f78eda187c2c6419785be0cca05fc6810942115c1788101098502ee05f848f017502fe0cb80bf03ed081e5ad8b9483ef0d143324197817e0d0c34a8ba710de187c10340bf817e29d406340bf832e02ec0378673101a0d0c27a873703ee12140b3852d03222bd429884cb04120f8c05f810902020f8426a85de832f065c1a1c60500de14b431d8afa832f02ec0cb81f7890a1c920cbc80d09ea01bc33981670a5a064457a8af109960f8c1a140bb8da2095c1af8363038e02ec3e8868100de3f243818c1901f6174400e80e101d2166409a820903ee065c58e87a3178907de29a86d309ea2c7434c87d90f6607dc5e247038da2095c1af8363038e3f2405d87d10d0201bc3818717032e03ec2e880e10b32062409a82090ce60bdc0b38687032207d4634471798321b42381c6d104ae0d7c1b181c71f9202ec3e8806f19e216a460c870301f61b2400880e10da60624027813509ea0f8c10482f71e8e1a1c63446d181762c1a367c25706c61a040928a8908c91b361d180a68c5332b429f8c4883ef16642d385a903ee18fc3c046278a6e150c4c6460d8c7e119405340bb891a02ea128cebf1d223b5406d8e4a817702ec128860d15ea18cc57d460d94e2206c0378673165a1a643ec87630c4e18a43198ba50b3a0bf45a142518176094436680bb04a2183428783b700de1b443678f048da3106456782b500de1b4446b85070a7223c2368c3b714d6141c29c82c3115221c41538eec8c1b106456782b5076e01bc3a086650c1a3bb41d486331679094605d87d1040e143c24182508d9b2ba429c8aec8c1b308c3068753054e1b42306c60d054e2d1c29b8b488ccb1dac29f8ad28c1b1f8461745f78e2e22da10ac215170914b6339880d02d21d841b88353898a2322128c41904a22c3436687db0533199409a4251883201ec3668b22840f19cc406816b0fb201bc1a285f7099214b205dca750176081c199823f0cde129425181090bbe008a103c2df0b5208641288299040d0b7e1fe83ed0c7e112c66e40bb8d0202ec12b82df06be0d8c28681c70e063f241a980fb0d9219bc08080ab0846183205dc06f101a02ec3e886ef1036031c17b471189aa0aca05dc4f505be02ea2efc2510bbd0b7e12b835f06c6071c7e48cf10b52306438186c90da502ee3e880bb0b52086415940bb89ea1c4416f83e307c202ec05f822908950f8608081090c7e112c26a84130e720f8205fc0bf0d92029a3a5c371118622d4451886b04e222ea39dc535016a1bf405f4343883212843ed834285bf13d438882df0dde1cda16fc6730e760b7c5078b130a12226a39dc67306e21dbc50788c28e233db450a86fd894618fa2fcc9b7073626aa043c6c50d6e19c4347808685f30e5459d42b384a20a5c14d820705f20194193429985660a642f14451946e2a82223c6fd154d01be22380010e2201bc2f68af3000201bc2fc87110e761144427473b9922000403785f30e222bc22c1c54b0b051cde56c88f68baf154c2eb471180de1c442f98a7e8e2f140c4e54711888e1c4403785ed192211ea388c06f0bf226ba2f4ccc50bd23342387c42d0b2d035e1fd80d680df01bc0008af706e201bc46246ef894214342c184190d921f6c7b046eb893e) (q (ReplayFast.packedGroup 6 0x41c1968ae9127228bc575876d06aa1c9a24ac09d0056146c20c864f0929199e21484f08be707545de400d80560274111822b001a069e06b87950be5003604e8223076e08ac01581e7092a00f40d3843303da19542ef8107001a15e406586390a59041e19681071d95195649582070a0e12ac019858d0eda24ac0a182070c3e151c324c0f5032d069e04e803d044612ac1db822b041200ac21981ed0916085c19681a715ee2be4306cc8115e1171e0568327025512560f3802b076e07b40aa85f089270f9c12444898cea0f4c6c443c5915622cc453837f11490d560f386a50d56180c5d283c515c90b3e5d2869d172906265d081890d3a2e42144c1e70d4a180c6c54243877e23220cbc305091100ae04e8219045200ac05ec44b032d00ae04e802b0432088c1148f610456090c22580bc8487027401582191ec2040430684a10c91050e3b685c71255030e2cd85ec80573d84219850d1962027428b802b090a08ac11183b703ce035c2fb892b0be100ae04e82290432112c04e822304560a247b082191eda00ac05ec10102323db41db81e70c7e0fb405a85730d7e3ce406b85f7125609dc2498ecd1e0613fc65a402b876e0274144802b1ec2040410c860d00ca10441678355092900ae144809d045208ac111821904ca3d8408081e7076e12ac31f844b070e0fb4186845b0e76090c4068649023215cc09e82c30122237c0a1875d1df23ad47668e451d421fe430180bd005609e4061464988221f6a144c4330a1a3d84658851703ce027411183b7095615cc06b87e3125609dc3b985f11bd20a2448d46358ae620340f383b701ae1c942fb892b04ee177c6f48ef91dbe16cc13d44938ae6319413b84931d41182644e88990c722282302cf010c123ba20aac0d71255050e406874911c6210c456890711de34a4375413f82863a7c09f8e428287050c0aa8e228bff0edc0f382c301220f9c41f8841109a211c41d84b5107117de06b87710be722c444f832f01ae0b0c43c88b1120a244c33a83d88be317c40a7813b1c4517c674a813f1c5517b633a87068bd3241453f88968bc322ec2ae88bc864f02b40508326849309244b345df9d4604ec76745db8eb634ca2ebc633051232ac2b08c708b3f18e465042938bd217b42f98cba82ff05fc147408d811a000a144c35d0521082e10580df0c720a2202dc2e310960d2c479889f11b6016c458404f8a36167c027408d811a0a4c01645a58c621b9a2cfc4310539160e20982a30cce17822bcc90d1882141465245698196246a296cd45122d14761f28c4a88b7116c30d86190c2e296222dc45b14f21884601445b8c3a187c52e427b84f6331a0bfc17f0a06179c380845a8a0717c4647855918dd05fe27b85e702fd13de2f88ca684ef1eb413b890b0ab231e2276ca8b19aa2dbc6578b2b189612d466d409190ce20dc434887310e2024443d44eb85d213ba26ec2e7043a17fa265ca7919362c646628c39197a12d45ae42e385c628ec4a8427b9332321c5af827b1635131666c8b2708ca191426241798d0209ac0f68178833f16840cf43d19e121824777438b89d605540a18e26869f0f4420e434b91d223cc2b1891a817302e440e432d865a0d3c1a58e9e865b0e2c772432986520cb2262c9a3188e2dac02d8c92859b0e643754015803e005408640a7859a029a24bcb4b054e2992249c8fd022e2c520f6c09d1ec2011c0f6448b883213bc04e8f610952345a0bcc5db06c501b62f3859b00d902de35880b702f225aa183c30716ee14f44aa42138426255a1a0c341171512262ef82f688f31a1c27e82f688eb17dc2848507171108b611689b688c7122c041436f8fb21e1c3d9865486ab11d427842a58a8e0a9205bc613016d0c1e2a4853b12b506862e9850303410b4e17b89450ce605ac2b4854516f10a9629c895a842b15e410a41a18b4a291206bca7701ae224406b81a10a0e2ba40d085090a02035c5758aef0b06124a06bc2a506e2035c183886b116e20f41cf86150a8e14b2152c371060e01bc46487ab05a60b9c104822b117e0d5429841938c2a184c43640d783261eac06b82d283270dc4183806f117e18140c982a50abe0f8c46484cb06ab1ec43b084c4854b064c1b887ab05a60a944608631091e2c1a0c9c30706e221ac35381a100de19cc45e84fd11720b0445a85410e5221fc53a839f02ce064c3a543078f56314416942fd88f2000a0d0c2fd11220bf40d0837913750bf60d082d281bb192406e42ed820a03fc18542d386de26ba107c7570a3a083451241a186aa068457a40a9860e02a20d0c35500de0b4c17682fd0ffe118c3d580bb04561a9c261849715e60684342820f05ed0bf616982fd05da12241aa806f0f5602ec24bc6731272130c5738af3132a1f64269446386aa0bb416986a70f5602ec5178af11272130c5798d370a7a2bb217ec2d306aa01bc17687ab01761a9c5178aef1272130c57986150a861f2a176c4dd092d0b4e24b82fd0a9e1eac1d182d300de1b6c17684630a1e382a176c35505a61eac17e82ed15d202ec579868515e201bc21b868885fb0bf424bc3550f5602ec57b863115e50bf63d584970c4608ac17e449786aa137427684970f5602ec3538a2f15de2ba45798af10a7e34da26ec7ab0176137224bc7ab0bae0b4a249cb7515f50d561aa8a7088ff1e3408640f981f2) (ReplayFast.packedGroup 6 0x35c3e8892b020e020408e805b20d200f4463873f049213d40a2405b801a047411486c71e5a1b241d081070102035c06a83a3161a24ac1db82310242047c05081bb092a016a08ec135020f003406b83a10d8e3cb43e880d507461b241c9833f03c2047403185bb021a039412a8189020d0956287808e823b035c49583b7161a0a6c14f8255064e3cdc08e85f1020d078628a81e084932c94742813704923a7c090843a846308241db803f0461098614d829f04aa0c9c22c40d581aa0f12111c033040e07dc1528143032e24aa0dec6550585035600686c71e5a0e841d186c90726035406b87d11256020427682450f2a09842eb8419037a0a6421a41bd801a0e8c36480d5074202043638f2d037a08a4219822284c3035c5ee422381ae24ac1db81e7034e0c3c01f812107ce259a0c2c185107906f609a80d5801a1b1c79683a107461b241c9833f01ae1f440de81e101aa018c2dd81a7021a039404782170289078608481010e22034a0dec00d07420cfc21980d5853e0a6c12a80d481a7042406941b987ba008a051c121092502061a180aa80572d7c1538a7a8043203418b802a801b008424780d7004209cc00680c0807f06f40dc400d801a0dac209802104e6003406b892b05ce31440408c9105260edc01f85e3020e00f409f403f98a2003417380a3010200841398c910526035c49583b70d0210cc01f417f872e2d0201fc54f007e0a7412a81070be207842ca83b50c5d028e14685e281030034533836a804300341b580810d86020405181130041028e1f782ee8043003404080d714ea0edc1678021056a098424283b704ea0d4c048880d17d605fc0ca82230b36028c0b3819117060f94521826684c3035c53a801f14ce104c1d485e305ce00f410b81190a360982167c00d0102035c53a892b040e328c24282a112a607dc27a82fb05ce3d8410480ef065a203427a874305fd09e61118b6684c304fc302891284472a046658cd3194a12d45904195988e310431e8c4e82ff2dc45b940a3891a18f46058a8c8103028c1f580a3001a008404082af0af629d40bf814b099505fe051880d001a008404082af0fa20edc53a8d25044609d42bd83d9036a05a43cb80d70182254c2aa801f02fe0d5c2138f390d7a11847b081950852046409e827882ff29d40da82af08aa15cc1678eff1e0e3be4775838f0b9e16cc2d7877502fe147c6478c6f194e098478742cf851e0b3c31886391581088e0068a750146008404082af0fa215ec40680d71256081c4a982fb083e0f640da899105fd06d6095853f036a1a842cf8628829716945e1412b85b61a7c359408184460202051c7cd07ae0f7c21485c70146052c095441f89f60b0a1efc41307ad0f661f9848d0c620d421ebc3d7078a026c62883d70866028c06a812a87af169c2ee43c581ae03021d4c3df0bb90d5e1eb836a81232d7c6638b1b14f630ec0488c9c86ab059c1ab841f032212c21a9c6af150e00aa1a3c42d01350cbe723814f1d9d0cb62ba85d3091a1c641a342758cea09d217dcba515d60ea459942db989a190c62442cf8a0613da042c08505b50aa630b861d170100ae06b892b00550a960198547040d084e152821284eb19dc6e18497186d04be14f812f0535082e6598c79182a09d4627402b96be2c6c65f832f0055024625a8cbe80572d7c1ec8a7a801b00341398c51005501962ca85910d9500ae006848f001a00ac0488209045601941058231855208c446d854710950aa625588c7164a231464085e88417143c0f6848b0416245c50e890c84171824583847b03cb18e4464406580ca003401582310906058a0c4cb25028b204415482cf0c6631c44d1869d188d0196048822b00ca0a4c0158209028a12ac1db8189027e00f459283b7065a079457c4189805600340488065041208ac0c484ab09ea082c0f2803d0856204415485e3059e18e4636899f0d3a3102167cc7518961a744d242a998f2313c34e89a685270aa408c420b812208241158065005600340a283b70b26193a0f2c3710c1a2c1a0c4c22b06a5051625580330b1a1db4495861f164a0514356854716b60b3a0a2cc81031101960158091045608241db800d0a1e07b424582fb027e01940a2848304150516287848b048a12ac1a983b70a1e04fc406816b0ff20d542ab857111da07942ef829302890d56287866686a7120c22d42fb848a12ac019858d0eda24ac65b81430c3e1a141c4819106e208c40b38ae90cbe1592083c913122e029e319891a812300ac0538063001a0a7c14d832705f61162006cf61013a041c1618223001a254c10c802b01de0f1415a82c3076e079c2b988df01223b3477582a70ca109e60bb81c506a5090e0f3848882ff19d435285ed02d605fc3fc829104f21a343458b04820f00344a9809d0056026c0898f6104460edc11584f503ce03bc6588107086617c2083c80d09561f44019876d059e19d4019880d0e4205b40c481990c660bd2006c02b013a088c115800d034d032e46385b1048500361aa809d044612ac1db800d045600ac12281e70caa193c01e81ed0bbe19fc08382170b961e542bc80cb0d1610a424284f100d6295a33fc3b703ce00ac04e822304560d5432a84330c9f07b42f844958106124a1aac09d0456088c01581a7013a088c25583b70456079c015849503da122c09e8217007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec53a880d09561c94000876f013101ee06b807b0412024419580ef00ba123c00081428123035c406807b04121c94000805d0956123c048871f0185024609783e90262024406f408d8d8e02320a1c80d0e4a1d0c0a181a10185050e392832d025f04bc17b40c39116030c5d3412f8cb21a142f68bc080f71c9406b800100ba1a0409a809d05ce0e4c35d805f068a090423f803b101a19cc247871f00f605a427a888b174e060421a84070bb1036e009847f002a00442d5856c81a73d8468c81ed01960d84470842709e502361468652811715cc0ab405f85ce0d8c85e808a80bb02ec06b805d01a6017c27a80db09ea1284094833f0432040400086810c7e04bc1a7808d075904be25084f50d02157c05a86b904da13ac17481c10dbd036e250809d0d761b2413680b507aa036c2d540d381a608a410c805f00ba13d42258129006a017406982290432112c02f84f501ae04a431f838708b6082453a831500020df439d873703ae1a942f6859b010104a663b8f6081a7035c06980db849e036c14b40d380be13d402e8135013a1b2401a80d282430404084868100460a8c069405d81760172045c35f026a3ed4045405d80ba017a08ec8e106c1041e2338597024e117a06dc3271f6a0d7a02ec3c101b618e402e40db9192141c5ca40d989ca119a065c01101ca04941de8361006e2382045c3630b760a5202fc0bb01ae017c53a84ab000220343e8808b00f6120c063407b80f60bda045c4ab00020c1c3e8880d0ce60bdc0b4863b0d0a1dec0c7808b199a2da464782711505028e0fa81910fbe113c34c4099889e0bda02fc0bb00bd022e65d8cc50c62330202fc7d101ae017c17382090002022c1a080990d0a24dc29c8b8c81331a6422287d90f660e2464585391879022e000808b0fb2134c34c8bc106a2074c32c85ec81171ecc04583f30aea0f1c1a8405f81761f4402f407b8c761a145e8405f81ae12ac10980010ce601ec3ec84d30d32195c0b2878900bd0246342844480f71ecc36a816b0cba1aac31b81f5081a01ea045c0010ce61ecc0b5865d0d561a9c31b81f5169a08241f8830481130b4c3ec408186262eda03dc6a90cbe092c5a3405f97562e3446085ef12c1017646285071721016e220825d07ca2fca02cc8c70be6259a01ac3ed0c7d00a63198c70804305fc527400d80b600a40108485001900ce0198e1b029e39d2019c149028e38aa010c22b0269003602d800d07420e8c01984bb005200d403d802104e61b5c15081e7023210c428c81750bfd008602d848f006a00341d180210742047201ac02100b61f0400686c900520cf41d1848f02aa079c01983a109760edc1a1812909ea017c46f80ca8067016c242811300b2016c1778029004200341d083a30726020401a848f076e00cc0f3805d0b62231c0f3805f8146035202ecf051d0e3994767814d030900d600683a307420e4c010802900b60bbc02c808104ca123c19a84330a3613341db803303ce017427a80350b62017a040c30d0642022202fc06b03ce0edc02f85f1118d017e1db828903ce091409083e704f62e4c1f28978806b079c1db8efb1d0e3b3c723832f006a036c02f80cb1d6e1bd40d581710e8a036475140338066081c49582c30a0e03d4111405d9cc23a0c764814703090166014800d0d920202014c021001a1b1c19f808b00521dfc0834029801a0e8c045833f004200a400981068053022c217800d07260e8c1d0802101160f8c64a83f700b6123c0a181e707da1304024833f0642020c1db833504ca0a6c097809903de00a42408421089a17dc048805c8053391c7678ee11dda0164014844902b21bda0a1c1f7028502460a98a628117016c247800d0746022c009833f00b61f1401083a1025e024408ec0d7037a2f740ca82790c7a1312048c4330541022e02d848f001a0cfc02d87c507420e8c3648803090a1f0408e402180b6123c0a2800d0d823d641d083a30726022c1f180d7101a1e540c48209045609140d3809106a600846558c470a0a0d520c4c135011600340a2805b0746012400a8c91090a1012045c00d0746079c3608f59028a016c1db83a107260bbc122818901ae20340d38353125602443ca80d502ca04840ed8135041208a424280d701162e0c1f389a309a226220c4c145001a1b047ac805b05de0e841d18393067e035c0d380910312018c2dd810d090a0394122880d01ae0d4c3ca809101de2e0c31a808f09ea1b945c9418981ae24ac0f385cd0c960edc13285f1065e32c42fe84cd08321ef42428fbb170609f45c983e51de9051600686c11eb2016c1db83a107460e4c3f586ef01ae2034495848f048605141a983f70ee205ac5ee87f906ba09dc7a14145801a1b24040800d0d820e8402d86ef0fd63d641d1833f090a04766588634820f10bc097405b80b6047413983c480b7003402d811d085e0e8435d8681020e098410c822b075a120c03d410780b600341d083ed05be16a410c8106823b003464a811d0789050e0a1892b05861dbc3b6836f06e220ac2848aee823b047400683a301ae0e84276815517ba035c31984c4823b016c00683b707420e8c1c983f707f61bbc22d80d712561dc41218bdd0bae2f62083c135056618fa02dc00d192a016a06ac0d5028e04ec73540d59cea04dc74a405b878a00343638f2d076e0e841d186c90726) (ReplayFast.packedGroup 6 0xbda0c4c6950571060638d8180830b20c427c8a5a83031a544188a5b0df6190429240878cfa021c22e412b8cde0bb466f405d825618e4318805c82b3080c10f815882eb093c40f41718406056680d835e829f2ae431c8ab48197032c5168621155d05161f187c48197186430d8a26816f13d40a2408d83f605aa015c4e305ce00aa02ec507122900ae646802b0f8a02dc046402b80ba02340ba869507fe00ac27a80b71066053c09a80cb0219053e247821680570fe41f184ab02ea01bc40681670d0613243ec86d5005502de0bf8166805702dc015872f075e29543098a6e811b00340ba806f011a1f140c08159029e141c4e9414f90ba216c318885e811b0174006817500de0ffc1fc84bb03021a0c0b884f5029e04d4009810d0ade032c3ea808c829f053c3974181801a27920b8c683095600340a0828302e20bda0acc4ab001a050426487d902b2274c508891c82ff0de44618633118905d61fd81e882e300340ac4167801a27941bc88c8829f141c0a7416389fe1f7206dc0db13c505664d5861513bd055e34384b6829f064c42e414989c20d8a098c9d313b621444e882e5123904be43585011481041e0068681057903c63848bd48073000442540198072006416e40e597fa29b206dc0db17b101764c7805c81bf083438440db8612293a069c27f17b102c61d0809d043a107200bc017136218844f5408d80de20341ba80b71ede023428084f910a502364fa892313f227a41d889c480bf12447e1405d801a273a015c72f0c4218541d78bf0802f186c30c89ac801b003402e80170056095c1af8363024e3f2409286cf00be0206084847280bb00ac00b800d04ae0d7c1b181271f921b3c09a40178056005c7ac86c1001a095c1b18f61009f03846084017802e00ac02e800d0ae609dc12b836306be30440e38fb5003a004400f80e10e2a0eec7e886c90162114c0278527042e0f445ea40178056003412b835f06c6071c6088715002e1b0436483bb016215f4305846680db259c1cc8b408057020404d80810a260204651802b18a229d4089832b01de09cc04d84f5101a1f441ec81b502560bfc699849b1622316c31c8c5280570034046802b0102328c3408f590d6a036a015c08118a200ac3408101021230441278f5901361ad4260806c811b0204045cc951ec102060978485005501b60dc85c480b714f418f402b80b6026c01583a3001a3144195810301fa016c2898c1104a63d6435f835900da0d8407384db033901b67e990050339016e0068c5100560e8c04e82190656040c07783010e4a29d4406805d00420914036808117d605b40cc805b06d6139c20883bd038213ba02dc4f51726016c5e3408180420824392848f010101b60158a7507460c0402e88c718a20cac077806d0b02022a036c05d00560e8c1808a750656123c036408b80421c944068aff0bb62e4a040c80d15fe03c2036c0ef00d900d628c88c6805700ac4a9800d0056023401a80130292094c069800d005600d4046814904a6037c040805d18a201ac67780ef013a1b04045850f020e15c422c40d384520cfc08680e501a5037e0468035001a00ac115830100be1b1c3bf8f2d04a612b409280cb06c2108c470864c811b00d402e8163001a00ac4068c5109561a047b081350d821aec1048219045608a40358bc7046a166406f85ed026202341b1835f024e3ed43b24149801a017c1b1833f03d900d6006802b0d02128428681290202042401a88030abe1ae4364809d0796086427581c1077900d6286800d094200d4094414587f60c0a015c6810056051465181491eb21ad4360847f002234620a4c7ef028b00ac02e8c51100233bc0778145025d00ae7b086c11eb2314409a822b0e4a082440684ab00ba04bc0a7824502c6123c0a4802b02da16f40cc820b02ab18f45ea40df8e4a12ac06f414f826a04bc02e8c5104561c941148219041212ac17083e3091e05263b880df901a2f1c33a80de825f017406040f1848a059c0c88bc701e204ba0a2c48f0115050e33a82aa82672e0c2368b92826316f45ff85e70a3904be0b681670332064413386610b360934620402b902230144cc8a7b00560b22078c5bd078e335460984d1189500ae0158cbe81bf3d1413383b90b36332a036c06d17b1022e0f3877105c6022c527406d978e2c945e78b8300da2e4a045c967170601642a8405d98a20174198808a8177191c020830e8117017418086c701163cb205bc67305ee1a641f4856b0fb21e1c05b408b80ba08ac06b813500920b9c67783490d2a099405d856f021a0384642836106c63dc4129900501e2123c216842f1a7a085c04540bb87f6017605d805c81233dc41af40818d021ae4364813280f704242b3863e80bb017424280d700f629d404084a100ba1c94255848f012213d409481a5101a000409780df0a6a200c01ac035085e16d206fc67302ce064406f412f83ce0f4c2018ec481bf000434080df013a082438483891212142465040df89421aec36486711006030e2cc831080073f24001409194ea00040f3850d1daa180c1e986510d0618ec3d085351a0d020602e848f01ae01ec04884f5101a29d4255872500021cdc040859b0186082410c82290bda1cec22580350251030e06b809d0d7601ec09a81010122304427a80d7049e04d404e86c90241024602e848f01ae)) (q (ReplayFast.packedGroup 6 0x672003c04d02ce1a0c1d0809d04120034000806300f602140038190810b079c34a82170a3611143288ed480f7079c34a83a1013a08741048735000201ec27a84450ca2366c416817a80c701340b383a1013a0824006800114020674026800d025e059c1d0809d043a082439a80530186023a029c5490c3a1a0c0008445056e103a028c2c101690136026869516c6018c12b8ab70b6e0d8c09284d500a2014a031c7550d2a05645b2404d8d2a018c000848f039a01343798b2d0152185c2a28084809b1a545b1818500c6145404f804d02c1027e04f80630d2a2d8c55b818504ae145424180b5044a0144225836301c21722063c4370153120c54b409f813e1d52051c18502c1027e0318695091e04140e64063800206340d380630d2a2d8c12b80c7039a185c054851b0de6381c705809f152e028c36e8d0281470634379853f034e1a5428d8e0903ce350c08780a31daa3a440c38478818f1a545b1831d052e2d9404382090d061112054c69516c6018c07f80a9039a185c0c68d430a86069c0008b650c760e4c06340ff956e061412b83a50aa60134011836301fe066a054c18d0d2a2a5c2a08b6300c6095c0d380011a8602d4104819306be0e741d38aab00de2a6a051c1e7196a3b52031c18d00021a5403186f3013e2a5c242818d0de614fc0d386950a36382422781cd0152185c0f38d43021e0bdc76a81871d21018e34a8b6303120c7424287550002069c26987d90f66166c34a8b63152e18742bb80a307c6082414b829f016a093c0318433097d069e40c818c818f1a5436e85b902f61a8c063401b8a1e10641d0809d043a1a04117873509ce02f41238007024a11dc2418391003617920d0cb25032d06763418a0108ea065e2228437171d06461d0809d043a1cd400a81ed09d21f241b140c38a1a128404e80470d0210741de84110382091a047cf0d06f2064445e401b89ce091c1de801b05f9001e003809d043a08bc39a84e70832000468c801503da1934274808f0aae0e9c0614195826e09a208ec125023a19320c9c2a9081d031e33a87130316031c83c418b8b5a185c48141898d2a07343aa81058c722d92054c695089e1bcc0e68755165a10dc30b86990b36028c54b87df04121bc405440dd81ba0e740cb407f8c62021a026c07f044a018c1fe81050099061600e824f1821058623484be81730ccc11f866d0cde12942518105047633c2046cb870a6e2e22042c4430119016e352816d035205dc0e281b102c2021402d81ff0a66062c0db83ab0171030e27a83be80bb2efc5ca805d07062e9205ac025016a030c00680d793b60de445f40c3804a2b8405ac0b5072602742dc80b5816a030c0068a00818702d4587402f805e132205ac0c30ede030c30e80d700020614006809d02ce1aec36486a50c761874339816503b613d40008475016a3c341bc8189117902d6250826d016a166469c419189fa22e20c2c695030a2d92098c13105ed06363828a9e830b187406b80010c761a94061814d06ee22f40c2818988f222e20c2c0d70d2a2d8c60c81818eaa056631e8086829b21fc2848a9e82631aa437140c381861a540b38b648187056400680c30a9204be3b3883c8187035c000861d02b2027435d81310d4a19cc0b281db018605dc0d8863b07420034097814d06f2083445c88a3107a0b2c16689c9091e2eba0a6c91d10a201cc0a640c38abe030c13641318e360564352861d0ce605940ed800d01ae00040988379118633d445b413181ae000401289df0b3a04c20bac3e5049905660438633091e07320a6c153029a06320a8c211081d02361f2808c828b08440fc85ed07c6198c3a8823e8273141c31d41078d5a0c12068c5a91a69032e20c81e2816f13ec34e4089820e0ab2042c3990cc901be3468380804b009406b802b0d2a1fec5b1402580de0094042812b01a1021e3748aa4810b0fec037c06f010a00ac37987550f8a141c0438aa50c622a9a043c1e50dd901be042802b0d2a2d8c3798a970f8a054462e802b0eaa1a140378545101a29a417b408581ae00ac34a80850c56021c27a8b6307fe12b4674821f0cde2cb40928c3f077a0d8420a842503960c6c14f4087810a0f8c015806f0d2a1bcc54b87550a8a1a1404381510d3202343ec86d504ba0ebc19c8a9c810f00ac34a813916c50216015880d0ce61fcc0428a6907fe1bcc34a8a970a8a05ac3fc80d716c613d40128b2d16ca064c0d286c70b7e05d4043408581120f8c015806f14d20212044c02b0fe60f8c4068a69091e1d0c23a806f0c76022404688ce810b1a54042408981121a62042c6f3152e032c2a2808c804b009405b802b0d2a350c54b854916c601bc5b28683010a054407187f281971a5454b80cb0c321bb2042c5b905ee18ec5ab4025805605140a88085089e1c6c012806f165a16e40c482f7030a2c2a0a2c02b004a038c042806f028a0602042c025000e00ac06b878b0c5631741ff8159010905460a886190c1e2dfa0c2c08d07c63172046c673011a1f6434c86571285023636a808c830306140c0405d8d362aaa012c02b004a1bcc34a81910a0e2d940ca86ed00ba0f020cacaa50c7a22220c9c4ad0efe00442548125077a0cec1b04191805601bc39680250fa61bcc34a8d430a8e063e31d8b64804b00ac396806f0d2a123c38f8a9716ca1a9423a8683004a) (q (ReplayFast.packedGroup 6 0x37e043808d026a037631280ad98221f240d68361015a03ea063c09b0b5a144c0438c950bf5021e173832b020603f404340b9802202cc2d68237064a34fc05c80b50bea0c2476d40b98bf226ac4f28851136e274c30f86a505a102d63988a248167276454f8373117902ae2c485851992180a031c2090022325c031408d802600c60188ae3009d00c61b0835f18660d92013c55d13fd0046003800d0022009c0898030804f00440068007004e00c65a083951551009e1398011001a175422385b907261be405a83a71ee2009c31c80b31eb21afc3f78953006202347af81c3030607ac0554027801a0e5419c8b370fde254c013837f166502d600686f9088e0dec00d863905f102ce0068aa28063095c00680310766044414d40ab8156051c69d40ab9cde04ec73c40a38cb216743228f42805f15cc13b8f0a802300444a9801104e60044089800d0b5a1fbc04d84f500f6028c480802e8147203433a818b011e05b40cc80a3015618cc5dd40ab8c6605ac3c88bdb17420a3c5d7868d093e209438640a997322e2426c8a9e81472a9404fcb8f01ee0bd2047cb9515562f5c5d286a709b10236073800d033600c426d8a34805f19d445b88c3119222e443f86a70b3a1a34017408591d6243c44788dd0d2200ba039c55d172d016e37081748023001c006801117aa123c5b2863317b1014624d855d0d161aac33a85290b160e1424e4011800e0034008804d979e05545b24029979e04145ec401198320034003867517aa1844353837b16ca0e9c026837b074e00345b2800700522f543088675002209dc14884850cb61a3454b8f2518b100a600680070cea2f6430b837b16ca0e9c3528029009b20bc0b48f17009a014455f8aca80a32e4c26c8ba2809b23f40af88e88053004413b82910d1a00a2008cab7030a14d4008844b004600c405583f70f75004612b8011182100c6070801c805f12643a382fe804f1bfc54c401d84ae0d8a003c007000200740068167005e04bc018837913560dd430f802713a6151c09c4027800e0074006802f00620de41ba812f004e0004026855f07c6275c03989de809b001c00e800d00620de44d5861f005e0dd409781670d061a9400089d50a020bdc29e89d680630074006802f025e009c2bf81670d4a001c000867510d6201c428839f0c3e08340268031116e151c451863b1e8e17b425984af0cc6016c45d40318abe0f8c0188f46809b001c435861f001a04bc0b386830d2a0144592804c80a300341cf85ad0a96021427a80510c4a0c64043c05718210216435861f0d061a94000803105ed01ce29e811a80a3120c05a402f804e00740b3800d000e00042d68a7505ce0cac237862501de011c179805704023044028837913a6275c283802e80a3059c45b88bb005e123c46288210c720f02013c01d02ce1a9400680070002009c09780510fb2132403983790a122762039c86b117a21441cf88c30a86037a028c67500a20de44d5871d13b1014633a886b0e3a22f2013c01d02ce003400380010b5a29d4173832b01de011c02b835f074e11d426483bf0fb2178436a837913a611044eb401d800e00042d68085010e0234047801d0e7a120c30f86f30d2a350c39685ad016a2a5c1048027061a01cc1f28d2d1e8d007617884570216007411e8050811f1a546a185490a8e2a5c16086f2811b1a540438d43000e1cb404280010e7a187c046808f0de62c9406e887f153603d408380b6811f001c39e861f0e5a000433a808f0dc61aa40b28f5303b60514054408f800e1cf430f872d0002027c54d86870261023634a80871a8614f4371404f809e0d8a043c00700021a5433a873d0c3e02343798087011e141c43f8b650736084435281650bda3d1c7a986630966097a047c08d0de60214000869516ca1a0c063408d811e001c34a86e305822a5c29d808c811f001c39e80010d2a021c04786f3164a027c43f8a9b18aa12643ec86d5087e04dc0ab8b4f16c9023e04380850d2a2d8c04784f501720ff405140a990fe140454d408f800e1cf4000809f10fe2a6c62a87d90ab62a42043c0870de614e43714087810a1a545b180b907ee2a5c29d86e2810b001c0008695031a0214047872d1a86150c39e861f010e1bcc23a80dd0c9221fa043c0070e7a063434a8d430a860004054814d0e52021a054c0070e7a187c34a8d430a861cb4000840f04120142047c18d000e023c37984750a7e29a4003873d0c3e1a54000818e811f023c0428007011b29a4046409f8c3e0e6c0a8408f810a063434a854105822a5a046c0010c020f8c08d8086810b063434a8b650002069c04280b30ed102160c685370dc501ee3a6808c809b003400380010d321f6403d8213009901ee4e98375123a27943528a10809b013433a820d1472057449440638b5a083a026c44508ca103a00dc6691549001e00d8483000d006e026800d1402001c03d848f009a0e8404e81670d06018c0038209001a000400d819702fe0f0431c89e080f701340068a01009a059c34180630742027410480010d2a0682031c007009a014e1d0809d043a1cd402380bc800f013400680070c5a280436286b702ce0e8404e821d04121cd40318a75025e014c27a8120800f01341d0809d043a1a540068001000e29d4031848509ae006601681710031018e026816707420274104800d0002) (ReplayFast.packedGroup 6 0x4d401080410092278c3238bd5041a04ca010c02f01fe00442d68013002a00140d28058800b02fc25082f10a161aec02f809d08de015c238835f000a118c1864015802603fc0318007002a29d4173832b041203bc3ac8bd509062e4c57f805a802b00bc00980ff00c6004400380510e6a0e84027809d04b600f403081ed06c2278c5ea801500e240144708075012e04ec1a54015800e018c5c980ff074207b439a8015013a08bc104804f007a03bc2d68179004234545c1821b0e3100861d086810a9a18b45ec85f50042029a030c0ff00a20e8404e822f005e1cd40278259017a004a028c063000e204400980110b5a293c171806100a200645ea820d1726120c032406b97262f54323806588da2e0a02dc05b1705006643080191249016607f81350022001c0318a4f145203841b08f7106463f0c7bd89e319fa0a2c15d405181fe00442d680511ec20274027810900ad01460098011005e03fc34085ad0d760694028833f0c4a3044291823e80a31a0409a80d1050a18fa01ac66f0d02049c27080d880430e2c0328328803327f405b89f2802703fc00983a1013a087439a8019005e008453382f28043008407f801900260e8404e822f005e1cd408681ed006e106408e402f80c6001c5ea8bdd0c7a2f3a010c0ff00260e8404e821d0e6a030c00cc01901fe004c1d0809d043a08bc39a80630d020044003804f007a00bc28d821713c60254010828b050e38fc16a8e15006a0bcc23b8582806b079c0f6856f1c5a04f4714817d109500be53a806c80330064010c063000e00bc07f8013074202741048063000e29d45ea85310f7206bc4638bbd17ba2e8c0b189668033001c00880630031004e07f80630022001c2d6801308de00d402c8a7506560bcc10081fd06be0d8c09380210f5e0eea010c36306be20bc01080511ee20c8c0f8826e80b3028c0098063000e0b8c1048011149e187c40886750ee605dc0d980f113c500d600880ff0b5a021c02c401993c617ac5e74013800e00440318a4f0146006407f86750b5a027409a82e707261aec408803501620ac4009808100c21e540bb81b300d6034c078c28716820b1c5ea40d383ce14844e68a19054e3b02035c28113c5004e00880ff00c60064003809d05ce00d405886c90d761b043638393026a01ac00987be816302741af83230ec901ae00880a300c616b4003881104da0b0440185990ee201ac1f189e30502050a028ca0b144226cc4f98a17140e273430f80508147018c07f8011000e16b40588a7505ce0cac104810300ae0d7c1d38811105e01840108709081217b466c87f9014502c603180070162082417181368163018c00382e3016203fc008809d026a1aec06980810f2a278c527820d01e1034e07f813501de018c003881105c60044069879513c6293c30f820d0bda19842cd811a81a7018c00380ff1022027435d82e3016200442d6826d0b3201844f18a4f041a1dcc2f640b180c603fc003811100b3018c003803585c619d44088a4f0c3e231c5de8bdd174601643b984ff0e19006607f80630d02004400385ad006a02c453a82e70656011c06984dd0032299c20540198d020b9c26e821d0746030454486b70031034e2d680570472080406988210815034e1b1832501b620846ef84e11de214b42bc86390ad102c60318011000e034c01a806301fe001c08287350742027410e80c3016102060808080820b00440038063064a036c090406d813a013c01e86810c7e15cc13b8097050900d601a80630022041201ac0ff00c6001c088813101fe00d439a8063000e01b402740b1820e231a036c3a1013a00f410487350d0201b4016828501621e540838709122504de3b980f0806b018c008800701b60c9409b80110b5a1894031800703ce304401e8057008e04e41ad80348273018c0038361039209dc779413780220c94003806301b603fc0988135013a1aec0278681050a096431f851b042e3bc2098c063000e0302090c1e700b23b1a08dc5791a663102088ca75005f085c28d802e820b001c06940ff80c600445b140e78a7e1264346856101fd018e139806281bf037c39a83a10062087404e406380c601ec073406381ce0414031873507420274023821d089629d4267876e820b041400880b2820b026c073853f0022145c4e98a9906e60f82073c06300221fbc07387350742027410e81130236254c0188121117a0414088412181ce018c1d087ef00221cd404e821d12a600c408581ed06c20e9c089811b01de048409885f517420dfc5ed41319eb21ad41d0809d045e1cd433d810b04d616640898953041203bc2d68111120207d43dc8199070622e2090c0e700c60e8404e87350fde004410e89530062044c08d8b910bea044445b411b8022039c03187350742027410e80ef0fde254c018810b13b200444e981ed06c20e9c4f2837f13a904461d08107021715ec26e4107813a079c0f68363007a0ca2082c5f51775039e3f780110b5a044c0598d4101ce2a6406386750136254c27a8a9b09321a342b0887f01f603fe07f8147027612e41c140ff8932161c1c687a9026e298207dc6a50e1a051c17f40e781ce0dcc00881131a7e031c07bc6331185039e00881130b5a35044e980c70d4a254c4ea8851045a1362063c9e505d62aaa05cc8c106e62a8a031c0630fde044c05c8011018d)))) (q (q (ReplayFast.packedGroup 6 0x44a4877d009608843d784e30226003449f83ad054603240e880e917f6007407584391ec200f47b8900511c21b0436480830a3234842cb821707b604bc42540018022000c006800b09c60c9400485a1009e321401e80150d6a00b403c8f59000100562d0868104b224fc34786fd0196170a000c00101b500460018f610d921aec36086c7001604d411080090b421a042e8825b0022131c22e801d200a23843874011800604d43408f610d76002400585a10ba200f43608f59198608cc110844b0d8e0cac27183350a36085c0f386d9098e0c3422e80e901d60b1412883db0071002e001800b00120034085808680170014001800d0026002c0778011171609cc2c7809b09ea1c2c12586d50f4e02ac5da40118012000c0278259000a003400986810c7e0a1435a8f6880170014001800d0116004a004c003001a0024173832b01fa02b2004c003001600440048221001a00c2008c0090006002c008800d0119004604e86c7001a0fec00840098012000c00581350466088400a8023004a123c09a84e3001a00640b384830d4a2c9450084ab003e005c30c862106f221da00cc20909060062012c44b0251008e00480030016005427a80228033293c40880db17062e4c33b82cb12cd005e2558141002e007c00c402389c612ac006880d0906123c3e980c1003f000409780990a922802004c00300160054012851b026a08cc00680ad0046007c2e0800900533f0c01e80908047003409a80ad1ec21aec3408022804b04d4119822107f60b8200ac00b0006005400682d70119008e2e887c90039005604580028017000c00680050016004e06b8bc68017003434080df001600c408080ad1822027410286c10d7612f4338400b801a04d439a80dc800f004c22e40038006002c315800716c60054263809b0846170a00ac00716c6044c69f80150c72031a00dc67d0cde19ac2d1880f0045004e0928c29006e04b2005c007000a31f2003c00300160c74003801b08fa004c1138ceb18ba0c2c14f8431084a30fa00dc0030016038c009c00b022600ba005c0030016004c00d800b8006001c00583c312a600a2005c005178e254c003c0070006002c009c2270049002e00d80078026001c001831d044e0a5c101800a8027001c0898012804b338401240078006001c1398035044e0f0c6988025005100d60038273005f00145f7401d81da19c2003c003000e089c1e1801d005e0094060402f800634c4003401d8006001c1a38c5c800f00145f780050fde05cc0028695176a2e6c0038bc5179201bc31c83a706f62f02003c4f509fe026c48240038006123c003800515c21a545b181cd0ff601fc3aa4007800e000c1398b62802b02e44ee4007800e123c0014007800e1fec00182730051001e001800504e62f1a001c003000e2d8a001c00716ca005401780350c4612b40c0801f0cfa120436c82570b4200742268bfb0246000a01ac00716ca005401787fb039a18e43aa402f802a006e0028ae0802b00d40178007002a006c0264035800e2aa40178007002a1edc3118ba316ca293c352868d006a1df40aa8bce806b2e8c33c83f907f62a5c10b8b93105e188419b402187f60082017c015000e2f645b286390ff62f3a010c12b0fd1006e4a48257190630d40624015800e004e0028bc6800f19ec002801318fa254c7ac86bd0d6a001c2d084c7004214ba003c005002631f44a98f590d6a1af453486c10d7e026c27a82d7022634fc017861b0166001c33d8015182202b415f816e8027254c089800700261fbc04d84f51eb21b0435f86bd006a3dcc33d84ad14d2006c00a8bb7177618e45df401580f6005200dca230fc900564068015039e3c64338859900362aac33c808f0109006e00d880d0cf201044628b9101f62e82020c67902da06640208633013d010631c88c0802b0054555867902da121c0cc88df172a0f245d940158d4a01040c184870cee0052020c6a50cf21c3403984868027044c00284510fa2004c4a9800517922e6c1bd86970f3a1a341d382910cf22a82009c0050226052c5e240078cf6001c00985a101363d6435e86b50a5e131c01a80930a4605242e840359eb21af4263852f0d6a168433d8257015e2fec1e780c48027254c0098bbb177e1a9439687ef0e4200d405488bc806b186c3078a72805f02d44d540218126148c2e8401392a6001c39681e700260084087802f006a288c32840358ae639e4147861b0fe22942017c8650c3603e2010cf590d7e1af41fa87d3080202ec16c4013813613d43f78721101a004c3018cb51992351c346816d0522068c1d38361022a085426f4013802619dc33c8015829e2e32009c16d090e06643f8805c800f1cb43e88953000a18dc04d84f5176a189c1e981e70ae6001c6cb84868023067c06640078d2e060c46f899b01e6266c5b08c9f1912241c63581d503b1001600980ff002216b40178015000a0cac23b800709ba129c20d8b550042096c2f2402180aa01f2003c32b08ee040c17380571041001600a802f002603fc002873507420274117821d09ce014c0f68254800b0054017801301fe018c3408011000e16b400285fb07261b1c36086bb0d922a2401082091a5600d4021804b00d500d634081f3011200d41b14021800e004403180ff0b5a004c0178015000a17ec52786810d762a2436486c70726) (ReplayFast.packedGroup 4 0x6c0088001003219dc33c8ae914ea2a3a00dc00115cd006600280170026000400c813b02a6009400d8001151e00142b0868d00520b5c57440299456181a012c001002600640a98011002e138c53a8a2f15d2188400f8aeb0047039c07d401f92a6001200cc019003b0014000801b92a62baa00cc005002e004c00084ff0ac21a342c387a70f521b540ee82d715d2065421f4011800a0b5c00d8017002600045738ae912722bec33b80f503aa1a9400884e3151e0d9c00c8cea802324e42618011145d006e686801980022bec2d08b74802f14dc0008aec802b0004578401380022242005c273000b002c00240118c421c8a005c00d00150026004800b80020392004c1cf0002054c0a380cf1f8600ec06a8e850a26001e08f81190142098a002c0010eed000e4dd811713a900060008003129a0012001c0030002001400484e3001a002c33586bb034a0274023822100520044003852a802301dc21e8bcb0c724002005c003000a138c000800d0016027400886c70d8220cc3df80b0801700240068047001500460018005005603044a980008017088400d846a8013003434081351ec2088411986bb003608d2002c00100060034002895300250006001800d0012000400584e30efa004420b8c170646011403340118012002c2d080030d02)) (q (ReplayFast.packedGroup 3 0x342ac85631419008e011815e802f22e400d8017003900a600d81de804b009400e88ba804b003400d89d680470d3434940218042007445b4021801a274c00dc001004200441b6801b01ee2322010c11300090076002811300220da45538aab0c662a9200dc8c506da2bda00cc09b0009005e00689d4802b145c002401380160004404801300162a7a009c00b117a0034008800b12d90046005800115de004400a801d000a044c002809b0036004c27f8675002e000457b86170046145c5744011802e004c000801100360064157802108722ba45478505003e2bac2b0868d0c0e00a436a813b0799006e0008afa8033) (q (ReplayFast.packedGroup 2 0x8a000c001000a254c1db8003003600a400688511962001c015400380360034428801b001a000c014800b001a00940048e9500d2056c36681e6804b00a4005801b027e17c405281bf1d42009c0124029800200340144007805a001c2888032805b00fc0ad80d4805732c409a4027801a00ac01389f68057) (ReplayFast.packedGroup 1 0x400e8019002a002c03d80130032005400f88c9003213d40088017004212640018561001d000e3c78f170ac2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33035 : (runProg 6 (evenMask 217) (s33035,get4 s33035 0) p33035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h3 h28 h32 h55 h64 h69 h76 h89 h93 h96 h100 h104 h109 h116 h117 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33035 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5167 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5739 u117 117),Z1755,Z1755⟩,⟨(R u55 Z2723 55),Z6664,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨Z293,(R Z4789 u76 76),Z293,Z293⟩,⟨(R u28 Z985 28),Z5305,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5821 u109 109),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7124,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R (R Z4890 u76 76) u117 117),Z476,Z476⟩,⟨(R u71 Z1169 71),Z5466,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,Z5976,Z2252,Z2252⟩,⟨Z3373,Z7783,Z3373,Z3373⟩⟩,⟨⟨Z656,Z5015,Z656,Z656⟩,⟨Z1455,(R (R Z5605 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2458,Z6296,Z2458,Z2458⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4402 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z5192 u127 127),Z899,Z899⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5761 u109 109),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u62 Z2792 62),Z6749,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4812 u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R (R Z5346 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z5843 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7262,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z519 u3 3),Z4911,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1227,Z5501,Z1227,Z1227⟩,⟨Z2304,Z6048,Z2304,Z2304⟩,Z3443⟩,⟨⟨Z704,(R Z5050 u127 127),Z704,Z704⟩,⟨(R u126 Z1544 126),(R (R Z5622 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),Z6360,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4744 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5238 u32 32) u96 96),Z917,Z917⟩,⟨Z1888,Z5781,Z1888,Z1888⟩,⟨(R u55 Z2839 55),(R Z6837 u116 116),(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1080,(R Z5389 u127 127),Z1080,Z1080⟩,⟨Z2177,(R (R Z5859 u117 117) u127 127),Z2177,Z2177⟩,⟨(R u126 Z3203 126),Z7399,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z555,Z4959,Z555,Z555⟩,⟨(R (R Z1336 u89 89) u92 92),(R (R (R Z5519 u32 32) u93 93) u96 96),(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨(R u62 Z2362 62),Z6124,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R Z5101 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6452,Z2596,Z2596⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R Z4766 u76 76),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z968,(R Z5267 u127 127),Z968,Z968⟩,⟨Z1975,(R Z5798 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z7001,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4869 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1128,(R Z5426 u93 93),Z1128,Z1128⟩,⟨Z2219,Z5886,Z2219,Z2219⟩,⟨Z3319,(R Z7537 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4986 u32 32) u96 96),Z609,Z609⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z5576 u93 93) u127 127),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2407,Z6212,Z2407,Z2407⟩,Z3589⟩,⟨⟨Z788,(R (R Z5124 u32 32) u96 96),Z788,Z788⟩,⟨Z1706,Z5710,Z1706,Z1706⟩,⟨(R (R Z2663 u116 116) u123 123),Z6572,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5171 u109 109) u127 127),Z864,Z864⟩,⟨(R (R Z1787 u3 3) u36 36),Z5744,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u55 Z2735 55),(R Z6695 u116 116),(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4794 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,(R (R Z5309 u117 117) u127 127),Z989,Z989⟩,⟨(R u104 Z2070 104),(R (R Z5827 u109 109) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3022 57),Z7148,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R (R Z4894 u76 76) u117 117),Z486,Z486⟩,⟨Z1195,(R Z5480 u127 127),Z1195,Z1195⟩,⟨Z2261,Z5996,Z2261,Z2261⟩,⟨Z3382,Z7837,Z3382,Z3382⟩⟩,⟨⟨Z675,Z5019,Z675,Z675⟩,⟨Z1464,(R (R Z5610 u32 32) u96 96),Z1464,Z1464⟩,⟨(R (R Z2480 u40 40) u64 64),Z6313,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z5198,Z904,Z904⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5767 u109 109) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u126 Z2815 126),Z6775,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,(R (R Z5350 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u121 Z2125 121),(R Z5847 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4924 u32 32) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1233 u96 96),(R (R Z5505 u117 117) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2313,Z6065,Z2313,Z2313⟩,Z3456⟩,⟨⟨(R u7 Z713 7),Z5058,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6388,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4748 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u3 3),(R (R Z5242 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1897,(R (R Z5785 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u55 Z2851 55),Z6878,(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1101,Z5400,Z1101,Z1101⟩,⟨Z2187,(R Z5863 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z7453,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4968 u93 93),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1341,(R Z5544 u93 93),Z1341,Z1341⟩,⟨(R u62 Z2368 62),Z6148,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R Z5110 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,Z6468,Z2611,Z2611⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4770 u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z972 28),Z5275,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5804,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2950 121),Z7038,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4874 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2236 u123 123),Z5902,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3323,Z7656,Z3323,Z3323⟩⟩,⟨⟨Z621,(R (R (R Z4990 u32 32) u96 96) u127 127),Z621,Z621⟩,⟨(R u28 Z1397 28),(R (R Z5580 u93 93) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2418,Z6236,Z2418,Z2418⟩,Z3596⟩,⟨⟨(R Z808 u96 96),Z5139,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1735 u36 36),Z5714,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,Z6589,Z2668,Z2668⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4171,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z5180,Z882,Z882⟩,⟨(R u100 Z1793 100),(R Z5748 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u62 Z2777 62),Z6719,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1002,(R (R (R Z5327 u32 32) u93 93) u96 96),Z1002,Z1002⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5832 u109 109) u117 117),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z3032 57),(R Z7168 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4898 u76 76) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1206 u32 32),(R (R Z5487 u109 109) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2274,Z6020,Z2274,Z2274⟩,Z3388⟩,⟨⟨Z680,(R (R Z5035 u109 109) u127 127),Z680,Z680⟩,⟨Z1472,(R (R Z5614 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2493,Z6324,Z2493,Z2493⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4706 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z5216,Z908,Z908⟩,⟨(R u100 Z1859 100),Z5771,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u55 Z2826 55),Z6793,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4824 u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5374 u109 109),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2145,(R Z5851 u127 127),Z2145,Z2145⟩,⟨(R u62 Z3193 62),Z7349,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z545,Z4935,Z545,Z545⟩,⟨(R u57 Z1253 57),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2320,Z6076,Z2320,Z2320⟩,Z3471⟩,⟨⟨(R u7 Z720 7),Z5070,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u32 32),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2567,Z6408,Z2567,Z2567⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4755 u32 32) u76 76) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,(R (R (R Z5246 u32 32) u96 96) u127 127),Z947,Z947⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5790 u109 109),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6923,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4860 u76 76) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R Z5408 u117 117),Z1108,Z1108⟩,⟨Z2196,(R Z5867 u127 127),Z2196,Z2196⟩,⟨Z3230,Z7475,Z3230,Z3230⟩⟩,⟨⟨Z564,(R Z4977 u93 93),Z564,Z564⟩,⟨Z1352,(R (R Z5559 u93 93) u109 109),Z1352,Z1352⟩,⟨(R u126 Z2391 126),Z6176,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨Z759,(R (R Z5116 u32 32) u96 96),Z759,Z759⟩,⟨(R u65 Z1692 65),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u55 Z2620 55),(R Z6488 u116 116),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3837⟩⟩,⟨⟨⟨Z247,(R (R Z4776 u76 76) u109 109),Z247,Z247⟩,⟨Z976,(R (R Z5291 u109 109) u127 127),Z976,Z976⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5812 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z7059,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨Z441,(R (R (R Z4879 u76 76) u109 109) u117 117),Z441,Z441⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5437 u32 32) u96 96),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R Z2240 u123 123),Z5926,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3335,(R Z7728 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5006,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u28 Z1404 28),(R (R Z5585 u93 93) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2434,Z6252,Z2434,Z2434⟩,Z3632⟩,⟨⟨(R u1 Z814 1),Z5154,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R (R Z5728 u109 109) u117 117),Z1743,Z1743⟩,⟨Z2675,Z6616,Z2675,Z2675⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4319 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R Z5188 u117 117),Z892,Z892⟩,⟨(R u100 Z1799 100),Z5754,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2786 62),Z6733,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4808 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1019 u116 116),(R (R Z5342 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2086 57),(R (R Z5837 u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z7199,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4902 u76 76) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1215,Z5496,Z1215,Z1215⟩,⟨(R u100 Z2285 100),Z6040,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3422⟩,⟨⟨Z700,Z5045,Z700,Z700⟩,⟨(R u62 Z1510 62),(R (R Z5618 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2507,Z6340,Z2507,Z2507⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4736 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z913,(R (R (R Z5222 u32 32) u93 93) u96 96),Z913,Z913⟩,⟨Z1876,Z5776,Z1876,Z1876⟩,⟨(R u55 Z2830 55),Z6807,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R Z5381 u127 127),Z1076,Z1076⟩,⟨Z2161,Z5855,Z2161,Z2161⟩,⟨(R u126 Z3198 126),Z7379,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z551,(R (R Z4953 u32 32) u96 96),Z551,Z551⟩,⟨(R u28 Z1300 28),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2354 62),Z6108,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3491⟩,⟨⟨(R u71 Z733 71),(R Z5088 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2582,Z6428,Z2582,Z2582⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4761 u76 76),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z958,Z5262,Z958,Z958⟩,⟨Z1934,(R Z5794 u109 109),Z1934,Z1934⟩,⟨(R u57 Z2939 57),Z6942,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4865 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1119,(R (R Z5414 u117 117) u127 127),Z1119,Z1119⟩,⟨Z2207,(R (R Z5871 u117 117) u127 127),Z2207,Z2207⟩,⟨(R u126 Z3302 126),(R Z7510 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z602,(R (R Z4982 u32 32) u96 96),Z602,Z602⟩,⟨Z1360,(R (R Z5571 u93 93) u127 127),Z1360,Z1360⟩,⟨Z2402,Z6192,Z2402,Z2402⟩,Z3566⟩,⟨⟨(R Z779 u32 32),(R (R Z5120 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z6512,Z2637,Z2637⟩,Z3859⟩⟩,⟨⟨⟨Z270,(R Z4782 u76 76),Z270,Z270⟩,⟨Z980,Z5300,Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z5816 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7079,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z459,(R Z4884 u76 76),Z459,Z459⟩,⟨(R u71 Z1158 71),(R (R Z5441 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z5960,Z2245,Z2245⟩,⟨Z3353,Z7773,Z3353,Z3353⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨(R u28 Z1414 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6272,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3647⟩,⟨⟨(R u1 Z828 1),(R Z5161 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1750 100),(R Z5734 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2684,Z6640,Z2684,Z2684⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3986 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z5168 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5740,Z1758,Z1758⟩,⟨Z2726,(R Z6668 u116 116),Z2726,Z2726⟩⟩,⟨⟨(R Z294 u69 69),(R Z4790 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z986,(R Z5306 u127 127),Z986,Z986⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z5822 u109 109) u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3019 57),Z7137,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z483,(R Z4891 u76 76),Z483,Z483⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3375,Z7791,Z3375,Z3375⟩⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨Z1458,(R (R Z5606 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2461,Z6300,Z2461,Z2461⟩,Z3668⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4406 u93 93) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z901,Z5193,Z901,Z901⟩,⟨(R u100 Z1846 100),(R Z5762 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2809 126),Z6755,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4813 u32 32) u76 76) u93 93) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,(R (R Z5347 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u121 Z2117 121),Z5844,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,(R Z7263 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z531,Z4912,Z531,Z531⟩,⟨(R Z1229 u96 96),(R Z5502 u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2306,Z6052,Z2306,Z2306⟩,Z3445⟩,⟨⟨Z705,(R Z5052 u117 117),Z705,Z705⟩,⟨(R u126 Z1545 126),(R (R Z5623 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),Z6368,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4745 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z919,(R (R (R Z5239 u32 32) u96 96) u109 109),Z919,Z919⟩,⟨Z1893,(R Z5782 u127 127),Z1893,Z1893⟩,⟨(R u55 Z2840 55),Z6852,(R u55 Z2840 55),(R u55 Z2840 55)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,(R Z5390 u109 109),Z1082,Z1082⟩,⟨Z2183,Z5860,Z2183,Z2183⟩,⟨(R u126 Z3206 126),Z7430,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4961,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u62 Z2364 62),Z6128,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3505⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5102 u32 32) u93 93) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z6457,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4767 u76 76) u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z969,Z5270,Z969,Z969⟩,⟨Z1977,Z5799,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7005,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4870 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R (R Z5427 u93 93) u117 117),Z1129,Z1129⟩,⟨Z2220,Z5890,Z2220,Z2220⟩,⟨Z3320,(R Z7586 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z615,(R (R (R Z4987 u32 32) u96 96) u117 117),Z615,Z615⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z5577 u93 93) u117 117),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2413,Z6220,Z2413,Z2413⟩,Z3591⟩,⟨⟨Z799,(R (R Z5125 u32 32) u96 96),Z799,Z799⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨(R (R (R Z2664 u116 116) u119 119) u123 123),Z6576,(R (R (R Z2664 u116 116) u119 119) u123 123),(R (R (R Z2664 u116 116) u119 119) u123 123)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4058,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z5176,Z868,Z868⟩,⟨(R (R Z1788 u3 3) u36 36),Z5745,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2738,(R Z6696 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4795 u76 76) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z990 28),Z5310,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u104 Z2071 104),(R (R Z5828 u109 109) u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3029 57),Z7154,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4895 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1198,(R Z5481 u109 109),Z1198,Z1198⟩,⟨Z2269,Z6004,Z2269,Z2269⟩,⟨Z3384,(R Z7849 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z677,(R Z5020 u127 127),Z677,Z677⟩,⟨Z1469,(R (R Z5611 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u104 Z2485 104),Z6315,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4603,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,(R Z5204 u117 117),Z905,Z905⟩,⟨(R u100 Z1853 100),Z5768,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2816 126),Z6784,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4819 u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1046,Z1046⟩,⟨(R Z2131 u109 109),(R Z5848 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7303,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4927,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1234 u96 96),Z5506,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2316,Z6068,Z2316,Z2316⟩,Z3458⟩,⟨⟨(R u7 Z714 7),(R (R Z5060 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1568,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1568,Z1568⟩,⟨(R Z2556 u117 117),Z6392,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4749 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u3 3),(R (R (R Z5243 u32 32) u96 96) u117 117),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5786,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2878,(R Z6879 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R Z4853 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1102,Z5401,Z1102,Z1102⟩,⟨Z2188,(R Z5864 u117 117),Z2188,Z2188⟩,⟨(R u126 Z3210 126),Z7457,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z561,(R Z4969 u93 93),Z561,Z561⟩,⟨(R u28 Z1346 28),(R Z5545 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),Z6160,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R (R Z5111 u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1677 1),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2612 u116 116),Z6472,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z5284 u127 127),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z5806 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7044,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5434 u32 32) u96 96),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2237,Z5906,Z2237,Z2237⟩,⟨Z3325,Z7657,Z3325,Z3325⟩⟩,⟨⟨Z623,Z5002,Z623,Z623⟩,⟨(R u28 Z1398 28),(R (R Z5582 u93 93) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2425,Z6240,Z2425,Z2425⟩,Z3609⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5145,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1739 100),Z5715,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2670,Z6592,Z2670,Z2670⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4262 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5181,Z885,Z885⟩,⟨(R u100 Z1794 100),Z5750,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2780 62),Z6720,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4803 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1008,(R Z5330 u93 93),Z1008,Z1008⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5833 u109 109) u117 117),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z3034 57),Z7184,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4899 u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1207 u32 32),(R Z5490 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u100 Z2276 100),(R Z6024 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3390⟩,⟨⟨Z683,Z5036,Z683,Z683⟩,⟨Z1500,(R (R Z5615 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u104 Z2498 104),Z6328,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4707 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R Z5218 u117 117),Z910,Z910⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5772,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u55 Z2827 55),Z6794,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5377,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2151,(R Z5852 u127 127),Z2151,Z2151⟩,⟨(R (R u62 Z3194 62) u64 64),Z7366,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4939 u32 32) u96 96),Z547,Z547⟩,⟨(R u57 Z1254 57),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2321,Z6080,Z2321,Z2321⟩,Z3472⟩,⟨⟨(R u7 Z722 7),Z5071,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u32 32),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4758 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,Z5258,Z948,Z948⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5791 u109 109),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2926 u116 116) u119 119),Z6926,(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4861 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1110,Z5409,Z1110,Z1110⟩,⟨Z2200,(R Z5868 u127 127),Z2200,Z2200⟩,⟨(R u55 Z3231 55),Z7483,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4978 u93 93) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1353,(R (R Z5561 u93 93) u109 109),Z1353,Z1353⟩,⟨(R u126 Z2393 126),Z6180,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨Z769,(R (R Z5117 u32 32) u96 96),Z769,Z769⟩,⟨(R u65 Z1694 65),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u55 Z2626 55),Z6500,(R u55 Z2626 55),(R u55 Z2626 55)⟩,Z3840⟩⟩,⟨⟨⟨Z267,(R Z4777 u76 76),Z267,Z267⟩,⟨Z977,(R Z5294 u117 117),Z977,Z977⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5813 u117 117) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7064,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z452,(R (R Z4881 u76 76) u109 109),Z452,Z452⟩,⟨(R u7 Z1146 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u123 123),Z5930,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3337,(R Z7730 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z5007,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1408 28),(R (R Z5586 u93 93) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6260,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),Z5155,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z5730 u109 109),Z1744,Z1744⟩,⟨Z2677,Z6620,Z2677,Z2677⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4367 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R (R Z5189 u117 117) u127 127),Z894,Z894⟩,⟨Z1805,Z5756,Z1805,Z1805⟩,⟨(R u62 Z2787 62),Z6739,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4809 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5343 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2089 57),Z5840,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u123 123),(R Z7200 u116 116),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4903 u76 76) u127 127),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1220,Z5497,Z1220,Z1220⟩,⟨(R Z2291 u76 76),Z6041,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3425⟩,⟨⟨Z701,(R Z5046 u127 127),Z701,Z701⟩,⟨(R u62 Z1518 62),(R (R Z5619 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2509 57),(R Z6344 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4737 u76 76) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z914,(R Z5233 u93 93),Z914,Z914⟩,⟨Z1877,Z5777,Z1877,Z1877⟩,⟨(R u55 Z2833 55),(R Z6816 u116 116),(R u55 Z2833 55),(R u55 Z2833 55)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R Z5382 u109 109),Z1077,Z1077⟩,⟨Z2162,(R Z5856 u127 127),Z2162,Z2162⟩,⟨(R u126 Z3199 126),Z7384,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u28 Z552 28),Z4955,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1302 28),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2356 62),Z6112,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3498⟩,⟨⟨(R u71 Z736 71),(R (R Z5089 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5635 u32 32) u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2585,Z6436,Z2585,Z2585⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z4763 u76 76),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z961,(R Z5264 u117 117),Z961,Z961⟩,⟨(R u104 Z1951 104),(R (R Z5795 u109 109) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2940 57),(R Z6957 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4866 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1124,(R Z5416 u127 127),Z1124,Z1124⟩,⟨Z2208,(R Z5872 u127 127),Z2208,Z2208⟩,⟨(R u126 Z3304 126),(R Z7520 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z603,(R (R (R Z4983 u32 32) u96 96) u109 109),Z603,Z603⟩,⟨Z1384,(R Z5572 u93 93),Z1384,Z1384⟩,⟨Z2403,Z6200,Z2403,Z2403⟩,Z3568⟩,⟨⟨Z780,(R (R Z5121 u32 32) u96 96),Z780,Z780⟩,⟨(R u65 Z1701 65),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6520,Z2655,Z2655⟩,Z3860⟩⟩,⟨⟨⟨Z271,(R (R Z4783 u76 76) u127 127),Z271,Z271⟩,⟨(R u28 Z981 28),Z5301,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2021 71),(R Z5817 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7091,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,(R Z4886 u76 76),Z461,Z461⟩,⟨(R u71 Z1161 71),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z5964,Z2246,Z2246⟩,⟨Z3355,(R Z7774 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z653,(R Z5011 u127 127),Z653,Z653⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5602 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2452 u127 127),Z6280,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩,⟨⟨(R u1 Z830 1),Z5162,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1752 100),Z5735,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2689 u36 36),Z6644,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5169 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨Z2729,Z6692,Z2729,Z2729⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4791 u76 76) u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z987 28),(R Z5307 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z5824 u109 109) u117 117),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z3020 57),Z7141,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4892 u76 76),Z484,Z484⟩,⟨(R Z1177 u119 119),Z5476,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2255,Z5984,Z2255,Z2255⟩,⟨Z3376,(R Z7792 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z663,(R Z5017 u117 117),Z663,Z663⟩,⟨Z1459,(R (R Z5608 u32 32) u96 96),Z1459,Z1459⟩,⟨(R (R Z2475 u40 40) u64 64),Z6304,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4418 u93 93) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,(R (R Z5195 u32 32) u96 96),Z902,Z902⟩,⟨(R u100 Z1848 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2812 126),Z6760,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4816 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1027,(R (R (R Z5348 u32 32) u96 96) u117 117),Z1027,Z1027⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7287,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z535,Z4919,Z535,Z535⟩,⟨(R Z1230 u96 96),(R Z5503 u117 117),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2308,Z6056,Z2308,Z2308⟩,Z3452⟩,⟨⟨(R u7 Z707 7),Z5054,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6376,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4746 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z5240 u32 32) u96 96),Z926,Z926⟩,⟨Z1894,(R Z5783 u117 117),Z1894,Z1894⟩,⟨(R u55 Z2848 55),Z6853,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,(R Z5394 u109 109),Z1088,Z1088⟩,⟨Z2185,(R Z5861 u127 127),Z2185,Z2185⟩,⟨(R u126 Z3207 126),(R Z7432 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,(R Z4962 u117 117),Z557,Z557⟩,⟨(R (R Z1338 u89 89) u92 92),(R (R Z5538 u93 93) u117 117),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨(R u62 Z2365 62),Z6136,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R Z5106 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5640 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z6460,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4768 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z970,Z5271,Z970,Z970⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z7007 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4871 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z5894,Z2228,Z2228⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩,⟨⟨Z618,(R (R Z4988 u32 32) u96 96),Z618,Z618⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5578 u93 93),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2415,Z6224,Z2415,Z2415⟩,Z3593⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5126 u32 32) u96 96) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨(R (R Z2665 u119 119) u123 123),Z6580,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4082,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R Z5177 u127 127),Z877,Z877⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5746 u127 127),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2744,(R Z6704 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z302 7),(R Z4796 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z997,(R Z5312 u127 127),Z997,Z997⟩,⟨(R u104 Z2072 104),(R Z5829 u109 109),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3030 57),Z7159,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4896 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1203 u32 32),(R Z5483 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 Z2270 100),Z6008,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3385⟩,⟨⟨Z678,(R Z5030 u109 109),Z678,Z678⟩,⟨Z1470,(R (R Z5612 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2487,Z6316,Z2487,Z2487⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4630 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z5205,Z906,Z906⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5769,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2818 126),Z6789,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4820 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1047,(R Z5369 u117 117),Z1047,Z1047⟩,⟨Z2136,(R (R Z5849 u117 117) u127 127),Z2136,Z2136⟩,⟨(R u62 Z3182 62),Z7316,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z543 u76 76),Z4931,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5507 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,Z6071,Z2318,Z2318⟩,Z3469⟩,⟨⟨(R u7 Z716 7),Z5062,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1569,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1569,Z1569⟩,⟨Z2560,(R Z6396 u116 116),Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨Z87,(R (R Z4750 u76 76) u127 127),Z87,Z87⟩,⟨(R Z943 u3 3),(R (R Z5244 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5787 u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2882 55),Z6892,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4856 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R Z5402 u127 127),Z1103,Z1103⟩,⟨Z2189,(R (R Z5865 u117 117) u127 127),Z2189,Z2189⟩,⟨(R u55 Z3228 55),Z7458,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4971 u93 93) u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1347 28),(R (R Z5547 u93 93) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),Z6172,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨Z754,(R Z5113 u93 93),Z754,Z754⟩,⟨(R u1 Z1678 1),(R (R Z5644 u32 32) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z6480,Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z974,(R Z5287 u109 109),Z974,Z974⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5809,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z2959 121),Z7049,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4876 u76 76) u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1141 7),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u123 123),Z5910,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3326,(R Z7658 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z625,(R Z5004 u109 109),Z625,Z625⟩,⟨(R u28 Z1402 28),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2427,Z6244,Z2427,Z2427⟩,Z3610⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5148,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1740 100),(R Z5716 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2671,(R Z6596 u116 116),Z2671,Z2671⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4274,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z5184,Z887,Z887⟩,⟨(R u100 Z1796 100),(R Z5752 u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u62 Z2781 62),Z6727,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4806 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1017 u92 92),(R Z5337 u93 93),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z2080 104),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3071,Z7193,Z3071,Z3071⟩⟩,⟨⟨Z493,(R (R (R Z4900 u76 76) u117 117) u127 127),Z493,Z493⟩,⟨Z1209,Z5492,Z1209,Z1209⟩,⟨(R u100 Z2279 100),Z6032,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3412⟩,⟨⟨Z689,Z5040,Z689,Z689⟩,⟨(R u62 Z1507 62),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2499,Z6336,Z2499,Z2499⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4733 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z911,Z5219,Z911,Z911⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5773 u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u55 Z2828 55),Z6795,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨Z334,(R (R (R Z4827 u32 32) u76 76) u96 96),Z334,Z334⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5379,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2157,(R Z5853 u117 117),Z2157,Z2157⟩,⟨(R u126 Z3195 126),Z7367,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z548,(R Z4944 u109 109),Z548,Z548⟩,⟨Z1288,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1288,Z1288⟩,⟨Z2348,Z6092,Z2348,Z2348⟩,Z3473⟩,⟨⟨(R u7 Z723 7),(R Z5072 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R (R Z5632 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2579,Z6420,Z2579,Z2579⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4759 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,(R Z5260 u109 109),Z950,Z950⟩,⟨Z1924,(R (R Z5792 u109 109) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2933 57),Z6928,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4863 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1114,(R Z5411 u127 127),Z1114,Z1114⟩,⟨Z2202,(R Z5869 u117 117),Z2202,Z2202⟩,⟨(R Z3234 u64 64),(R Z7484 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4980 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1358,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6184,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩,⟨⟨Z771,(R (R Z5118 u32 32) u96 96),Z771,Z771⟩,⟨(R u65 Z1695 65),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2631 55),Z6504,(R u55 Z2631 55),(R u55 Z2631 55)⟩,Z3854⟩⟩,⟨⟨⟨Z268,(R Z4778 u76 76),Z268,Z268⟩,⟨(R u28 Z978 28),Z5296,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5814,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7073,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z453,(R (R (R Z4882 u76 76) u109 109) u127 127),Z453,Z453⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2242,Z5942,Z2242,Z2242⟩,⟨Z3351,Z7769,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5008 u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1409 28),(R (R Z5598 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2449 u109 109),Z6264,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R Z5157 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5731 u109 109) u127 127),Z1746,Z1746⟩,⟨Z2679,(R Z6624 u116 116),Z2679,Z2679⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z5190,Z895,Z895⟩,⟨Z1808,Z5758,Z1808,Z1808⟩,⟨(R u62 Z2789 62),Z6744,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4810 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2093 57),Z5841,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),Z7223,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4908 u32 32) u96 96),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1221,(R Z5499 u117 117),Z1221,Z1221⟩,⟨Z2297,Z6043,Z2297,Z2297⟩,Z3427⟩,⟨⟨Z702,(R Z5047 u117 117),Z702,Z702⟩,⟨(R u62 Z1519 62),(R (R Z5620 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2512 57),Z6352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R (R Z5236 u32 32) u96 96),Z915,Z915⟩,⟨Z1879,(R Z5779 u117 117),Z1879,Z1879⟩,⟨(R u55 Z2836 55),Z6818,(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,Z5383,Z1078,Z1078⟩,⟨Z2166,(R Z5857 u117 117),Z2166,Z2166⟩,⟨(R u126 Z3201 126),Z7392,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z553,Z4956,Z553,Z553⟩,⟨Z1313,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1313,Z1313⟩,⟨(R u62 Z2358 62),Z6116,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3500⟩,⟨⟨(R u71 Z739 71),Z5092,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5636 u32 32) u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2586,Z6440,Z2586,Z2586⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4764 u76 76) u117 117),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z964,Z5265,Z964,Z964⟩,⟨(R u104 Z1954 104),Z5796,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2942 57),(R Z6980 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4867 u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1126,(R (R (R Z5418 u32 32) u93 93) u96 96),Z1126,Z1126⟩,⟨Z2210,Z5874,Z2210,Z2210⟩,⟨(R (R Z3315 u96 96) u127 127),Z7535,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z605,(R (R Z4984 u32 32) u96 96),Z605,Z605⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5574 u93 93),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2404,Z6204,Z2404,Z2404⟩,Z3570⟩,⟨⟨(R Z782 u32 32),(R (R Z5122 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1703 65),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2660 u116 116) u119 119) u123 123),Z6524,(R (R (R Z2660 u116 116) u119 119) u123 123),(R (R (R Z2660 u116 116) u119 119) u123 123)⟩,Z3861⟩⟩,⟨⟨⟨Z287,(R (R Z4785 u76 76) u93 93),Z287,Z287⟩,⟨Z982,(R Z5303 u117 117),Z982,Z982⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5818 u109 109),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7103,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,(R Z4887 u76 76),Z472,Z472⟩,⟨(R u71 Z1163 71),Z5457,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z5968,Z2248,Z2248⟩,⟨Z3357,Z7778,Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z5013 u109 109),Z654,Z654⟩,⟨Z1449,(R (R Z5603 u32 32) u96 96),Z1449,Z1449⟩,⟨(R (R Z2453 u109 109) u127 127),Z6284,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z5163,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z5736,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2691 u36 36),(R Z6648 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z859 u89 89),(R Z5170 u109 109),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1765,(R Z5743 u117 117),Z1765,Z1765⟩,⟨(R u55 Z2731 55),(R Z6694 u116 116),(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4792 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z988 28),(R Z5308 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5826 u109 109),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3021 57),(R Z7143 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,(R (R Z4893 u76 76) u127 127),Z485,Z485⟩,⟨Z1182,Z5479,Z1182,Z1182⟩,⟨Z2258,Z5988,Z2258,Z2258⟩,⟨Z3378,(R Z7794 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z664,Z5018,Z664,Z664⟩,⟨Z1461,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1461,Z1461⟩,⟨(R Z2477 u64 64),Z6308,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4462 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z903,Z5197,Z903,Z903⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5766 u109 109),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 Z2813 126),(R Z6762 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4817 u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,(R (R Z5349 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u121 Z2123 121),(R Z5846 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7288 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z538,Z4921,Z538,Z538⟩,⟨(R Z1232 u96 96),(R Z5504 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,Z3454⟩,⟨⟨(R u7 Z710 7),(R Z5056 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4747 u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u3 3),(R (R Z5241 u32 32) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1895,(R Z5784 u117 117),Z1895,Z1895⟩,⟨(R u55 Z2850 55),(R Z6854 u116 116),(R u55 Z2850 55),(R u55 Z2850 55)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1098,(R (R Z5396 u109 109) u127 127),Z1098,Z1098⟩,⟨Z2186,(R Z5862 u127 127),Z2186,Z2186⟩,⟨(R u126 Z3208 126),(R Z7442 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1340 u92 92),(R (R Z5543 u93 93) u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 Z2367 62),Z6144,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z5107 u93 93) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R (R Z5641 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2610 u116 116),Z6464,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4769 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z971,(R Z5273 u117 117),Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z5801 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),Z7031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4873 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,Z5898,Z2233,Z2233⟩,⟨Z3322,(R Z7641 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z620,(R (R Z4989 u32 32) u96 96),Z620,Z620⟩,⟨(R u28 Z1396 28),(R Z5579 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2417,(R Z6228 u116 116),Z2417,Z2417⟩,Z3595⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5138,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1734 u36 36),(R Z5713 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,Z6588,Z2667,Z2667⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4138 u32 32) u96 96),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z879,Z5178,Z879,Z879⟩,⟨(R Z1791 u3 3),(R Z5747 u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u62 Z2774 62),Z6717,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4798 u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z999,(R (R Z5314 u32 32) u96 96),Z999,Z999⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5831 u109 109) u127 127),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z3031 57),Z7167,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4897 u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1205,(R (R Z5484 u109 109) u117 117),Z1205,Z1205⟩,⟨(R u100 Z2273 100),Z6016,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3386⟩,⟨⟨Z679,(R Z5031 u109 109),Z679,Z679⟩,⟨Z1471,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1471,Z1471⟩,⟨(R u104 Z2489 104),Z6320,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4646 u109 109) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R (R Z5209 u32 32) u96 96),Z907,Z907⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5770 u117 117),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2821 u117 117),(R Z6791 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,Z5370,Z1049,Z1049⟩,⟨Z2138,Z5850,Z2138,Z2138⟩,⟨(R u62 Z3191 62),Z7339,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4933 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z6072,Z2319,Z2319⟩,Z3470⟩,⟨⟨(R u7 Z719 7),(R Z5069 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u32 32),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2563,Z6404,Z2563,Z2563⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4753 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,(R (R Z5245 u32 32) u96 96),Z945,Z945⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5788 u127 127),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u55 Z2885 55),Z6897,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4859 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1105,(R Z5404 u117 117),Z1105,Z1105⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u55 Z3229 55),(R Z7459 u116 116),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4975 u93 93) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1349 28),(R (R Z5558 u93 93) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),Z6175,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨Z758,(R (R Z5114 u93 93) u127 127),Z758,Z758⟩,⟨(R u65 Z1689 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u55 Z2619 55),Z6484,(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5288 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5810 u127 127),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z2961 121),Z7050,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R (R Z4877 u76 76) u109 109),Z440,Z440⟩,⟨(R u7 Z1143 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2239 u123 123),Z5918,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3328,Z7682,Z3328,Z3328⟩⟩,⟨⟨Z626,Z5005,Z626,Z626⟩,⟨(R u28 Z1403 28),(R Z5584 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2432,Z6248,Z2432,Z2432⟩,Z3620⟩,⟨⟨Z811,Z5150,Z811,Z811⟩,⟨(R u100 Z1741 100),(R Z5725 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2673,Z6608,Z2673,Z2673⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4318 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z891,Z5185,Z891,Z891⟩,⟨(R u100 Z1797 100),(R Z5753 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2783 62),Z6731,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4807 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5341 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2083,(R (R Z5836 u109 109) u127 127),Z2083,Z2083⟩,⟨(R u28 Z3091 28),Z7198,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z503,(R Z4901 u76 76),Z503,Z503⟩,⟨Z1212,(R Z5495 u117 117),Z1212,Z1212⟩,⟨(R u100 Z2282 100),Z6036,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3413⟩,⟨⟨Z699,(R Z5043 u117 117),Z699,Z699⟩,⟨(R u62 Z1509 62),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2503,Z6337,Z2503,Z2503⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4734 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z912,(R Z5221 u127 127),Z912,Z912⟩,⟨Z1871,(R Z5775 u117 117),Z1871,Z1871⟩,⟨(R u55 Z2829 55),(R Z6804 u116 116),(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5380,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2159,Z5854,Z2159,Z2159⟩,⟨(R u126 Z3197 126),(R Z7368 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4949,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1291 28),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2351 62),Z6104,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3489⟩,⟨⟨(R u7 Z725 7),(R (R Z5075 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5633 u32 32) u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2581,Z6424,Z2581,Z2581⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R (R Z4760 u76 76) u109 109),Z141,Z141⟩,⟨Z952,Z5261,Z952,Z952⟩,⟨Z1931,(R Z5793 u109 109),Z1931,Z1931⟩,⟨(R u57 Z2938 57),Z6937,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R (R Z4864 u76 76) u117 117),Z387,Z387⟩,⟨Z1116,(R Z5413 u117 117),Z1116,Z1116⟩,⟨Z2206,(R (R Z5870 u117 117) u127 127),Z2206,Z2206⟩,⟨(R u126 Z3301 126),(R Z7499 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z599,(R (R Z4981 u32 32) u96 96),Z599,Z599⟩,⟨Z1359,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1359,Z1359⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,Z3550⟩,⟨⟨Z773,(R (R (R Z5119 u32 32) u96 96) u109 109),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2632 55),Z6508,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3858⟩⟩,⟨⟨⟨Z269,(R Z4781 u76 76),Z269,Z269⟩,⟨(R u28 Z979 28),(R Z5299 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),(R Z5815 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7078,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z456,(R Z4883 u76 76),Z456,Z456⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5440 u32 32) u96 96),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2243,Z5956,Z2243,Z2243⟩,⟨Z3352,Z7772,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z5009,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1410 28),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6268,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3645⟩,⟨⟨(R u1 Z827 1),Z5158,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1749 100),Z5733,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2681,Z6632,Z2681,Z2681⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4390 u93 93) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5191 u127 127),Z897,Z897⟩,⟨Z1817,Z5759,Z1817,Z1817⟩,⟨(R u62 Z2790 62),Z6748,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4811 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5345 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5842 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z7261,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z518 u3 3),Z4910,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1224,Z5500,Z1224,Z1224⟩,⟨Z2299,Z6044,Z2299,Z2299⟩,Z3428⟩,⟨⟨Z703,Z5049,Z703,Z703⟩,⟨(R u62 Z1520 62),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4741 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z916,(R (R Z5237 u32 32) u96 96),Z916,Z916⟩,⟨Z1885,Z5780,Z1885,Z1885⟩,⟨(R u55 Z2837 55),Z6835,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z5388,Z1079,Z1079⟩,⟨Z2171,(R Z5858 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R Z7393 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4958 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1331,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1331,Z1331⟩,⟨(R u62 Z2360 62),Z6120,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z5098 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1659,Z1659⟩,⟨Z2592,(R Z6444 u116 116),Z2592,Z2592⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R Z4765 u76 76),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z966,Z5266,Z966,Z966⟩,⟨(R u104 Z1963 104),Z5797,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2943 57),(R Z6990 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4868 u76 76) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1127,(R Z5425 u93 93),Z1127,Z1127⟩,⟨Z2212,Z5878,Z2212,Z2212⟩,⟨Z3318,Z7536,Z3318,Z3318⟩⟩,⟨⟨Z606,(R (R Z4985 u32 32) u96 96),Z606,Z606⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z5575 u93 93),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2405,Z6208,Z2405,Z2405⟩,Z3581⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5123 u32 32) u96 96) u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1704 65),(R Z5709 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2661 u116 116) u119 119) u123 123),(R Z6528 u116 116),(R (R (R Z2661 u116 116) u119 119) u123 123),(R (R (R Z2661 u116 116) u119 119) u123 123)⟩,Z3862⟩⟩,⟨⟨⟨Z290,(R (R (R Z4786 u32 32) u76 76) u96 96),Z290,Z290⟩,⟨(R u28 Z984 28),Z5304,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5819 u109 109) u117 117),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4888 u76 76) u127 127),Z473,Z473⟩,⟨(R u71 Z1167 71),(R Z5465 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2249,Z5972,Z2249,Z2249⟩,⟨Z3372,Z7779,Z3372,Z3372⟩⟩,⟨⟨Z655,Z5014,Z655,Z655⟩,⟨Z1450,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1450,Z1450⟩,⟨Z2454,(R Z6288 u116 116),Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R Z5164 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z5738,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u55 Z2722 55),Z6660,(R u55 Z2722 55),(R u55 Z2722 55)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33035 ok33035)
