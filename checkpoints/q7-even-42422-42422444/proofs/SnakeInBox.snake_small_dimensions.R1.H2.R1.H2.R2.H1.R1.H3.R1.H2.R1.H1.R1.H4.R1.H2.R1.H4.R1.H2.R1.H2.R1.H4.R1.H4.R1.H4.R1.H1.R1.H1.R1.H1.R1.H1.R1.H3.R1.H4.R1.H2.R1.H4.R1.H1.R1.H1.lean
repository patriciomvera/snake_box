import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s30437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053942377691824182) (lf 7453367402570055188518) (lf 155653)) (node (lf 125355399856260) (lf 7822284278442500816950) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839151123) (lf 1130534359763107882) (lf 5839151123) (lf 5839151123)) (node (lf 137455329837244) (lf 6124994653782087483412) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 352267) (lf 819740899860201500) (lf 972885284000301124) (lf 352267)) (node (lf 7449485359) (lf 1117021358502264904) (lf 7449485359) (lf 7449485359)) (node (lf 761885) (lf 6493884492663606050824) (lf 761885) (lf 761885)) (node (lf 3260711) (lf 7453178242589612261398) (lf 3260711) (lf 3260711))) (node (node (lf 14295474325) (lf 126456051843126) (lf 14295474325) (lf 14295474325)) (node (lf 172627285327898) (lf 1103489670241091596) (lf 172627285327898) (lf 172627285327898)) (node (lf 108203214782563847118798918) (lf 7231916385199915925512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 7453223280784909303834) (lf 3424599) (lf 3424599))) (node (node (lf 103914386186389) (lf 1116987273641525292) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 1103473178908606496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 679987) (lf 7231817308207136849932) (lf 679987) (lf 679987)) (node (lf 10470088732) (lf 7453376406470775062560) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1597575) (lf 1035944471588290644) (lf 828759099868315690) (lf 1597575)) (node (lf 1035927981531652230) (lf 1053942375477067830) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530389) (lf 134704671424600) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 855771900062990356) (lf 3514795) (lf 3514795))) (node (node (lf 139275) (lf 954848888547246108) (lf 130856783380590) (lf 139275)) (node (lf 35737416622125) (lf 9150639028225121796196) (lf 35737416622125) (lf 35737416622125)) (node (lf 23623073824) (lf 6272568599774962565128) (lf 23623073824) (lf 23623073824)) (node (lf 3391797) (lf 7231871356900223533078) (lf 3391797) (lf 3391797))) (node (node (lf 12416458903) (lf 126456722931776) (lf 12416458903) (lf 12416458903)) (node (lf 21475368992) (lf 1130496974890811412) (lf 21475368992) (lf 21475368992)) (node (lf 57731273498697) (lf 972881982244192264) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 909828290133966874) (lf 3391845) (lf 3391845))) (node (node (lf 2080595991) (lf 954863182198259764) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1103473179177041956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 828752500785184780) (lf 1728691) (lf 1728691)) (node (lf 1116978478555529244) (lf 828759099465662500) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483200005) (lf 1053968765970890854) (lf 999917875941277738) (lf 2483200005)) (node (lf 1053937981860438154) (lf 1026940568519524410) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1777753) (lf 1103490773510832196) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 828755799856988180) (lf 3260687) (lf 3260687))) (node (node (lf 2214731789) (lf 8486484144393913319452) (lf 1071975471321563224) (lf 2214731789)) (node (lf 100067571941522) (lf 1130500272620437512) (lf 100067571941522) (lf 100067571941522)) (node (lf 15504007331) (lf 7969687068957837836296) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 909828289865531414) (lf 3350935) (lf 3350935))) (node (node (lf 972865490509791368) (lf 14630469718) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869298094524989600) (lf 134702926315542) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13355938164705535475754) (lf 999917873659576328) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359091) (lf 6493992592248802672672) (lf 3359091) (lf 3359091))) (node (node (lf 10805829789) (lf 1053947873035026484) (lf 10805829789) (lf 10805829789)) (node (lf 12101532535098123534344) (lf 138003608797220) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 974903) (lf 855777397084340236) (lf 974903) (lf 974903)) (node (lf 14228217940) (lf 7969876235535350530084) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 319495) (lf 774704901707366428) (lf 7969885249331675054128) (lf 319495)) (node (lf 97318390292621) (lf 8634031095177303195712) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558296054712647754) (lf 138003609108554) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3244315) (lf 909831588266197012) (lf 3244315) (lf 3244315))) (node (node (lf 12013723795) (lf 475188) (lf 1071978770393317446) (lf 12013723795)) (node (lf 105015642742935) (lf 1103512759717183496) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076773038304034852) (lf 6494001586253917896712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342663) (lf 999917874599100438) (lf 3342663) (lf 3342663))) (node (node (lf 711654513434574986) (lf 94562832252972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1130500273828397082) (lf 1613893) (lf 1613893)) (node (lf 7449927727) (lf 8781316788803793485836) (lf 7449927727) (lf 7449927727)) (node (lf 3375485) (lf 7453277327278972731424) (lf 3375485) (lf 3375485))) (node (node (lf 11476983971) (lf 1026940568519524404) (lf 11476983971) (lf 11476983971)) (node (lf 13624713357) (lf 138003608813606) (lf 13624713357) (lf 13624713357)) (node (lf 136904835801273) (lf 891817189219811340) (lf 136904835801273) (lf 136904835801273)) (node (lf 819749699509993516) (lf 7453277330577507614758) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 286731) (lf 125353654517818) (lf 7453376409769309945894) (lf 286731)) (node (lf 30239724199971) (lf 8633941017687197483062) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (node (lf 3129454) (lf 8781325800401094754324) (lf 3129454) (lf 3129454))) (node (node (lf 1400971) (lf 8633895967397272535068) (lf 909835988728627270) (lf 1400971)) (node (lf 11879702699) (lf 8412697198885266473044) (lf 11879702699) (lf 11879702699)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 7231844335302459260950) (lf 3195179) (lf 3195179))) (node (node (lf 1237015) (lf 14227767354) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 909804098395127820) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777063) (lf 8560081958509419560968) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 7305658335394219212826) (lf 3391835) (lf 3391835))) (node (node (lf 121506840682637) (lf 9150539918246993887276) (lf 121506840682637) (lf 121506840682637)) (node (lf 56629748359235) (lf 134702523744288) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 6051252709085342334988) (lf 2007267) (lf 2007267)) (node (lf 85771235524636) (lf 7969903254934091546656) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1335443) (lf 119855827861590) (lf 909828291207708714) (lf 1335443)) (node (lf 58827831877675) (lf 8486529194683838267446) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 134705745166440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529))) (node (node (lf 253963) (lf 954848888681562140) (lf 972885284402954308) (lf 253963)) (node (lf 106114751783085) (lf 1103464381204840456) (lf 106114751783085) (lf 106114751783085)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8560036930209727168534) (lf 3522869) (lf 3522869))) (node (node (lf 14564139159) (lf 704584) (lf 14564139159) (lf 14564139159)) (node (lf 106115691421857) (lf 138001461182484) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835916005) (lf 7305793433487435923464) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 7305793443383040573466) (lf 3539301) (lf 3539301))) (node (node (lf 14966595743) (lf 1035927976698888244) (lf 14966595743) (lf 14966595743)) (node (lf 126457193447558) (lf 1130500274499485732) (lf 126457193447558) (lf 126457193447558)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549)) (node (lf 11543085067) (lf 104465954013220) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 909828291610361904) (lf 10000343173)) (node (lf 26941055131685) (lf 1117019159478976570) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973401673) (lf 1103500669115629636) (lf 5973401673) (lf 5973401673)) (node (lf 3195157) (lf 7969759133148945661972) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 100067101294636) (lf 8560181070686570725444) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 1103489669972656136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 59930430972003) (lf 7231844327605877866504) (lf 59930430972003) (lf 59930430972003)) (node (lf 3506497) (lf 891817189890899990) (lf 3506497) (lf 3506497))) (node (node (lf 972878685320413320) (lf 16643981398) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5570601027) (lf 1103492969447112726) (lf 5570601027) (lf 5570601027)) (node (lf 1126030764498763946) (lf 5534689831825006821388) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3506547) (lf 8560027928508030550048) (lf 3506547) (lf 3506547))) (node (node (lf 105563922088092) (lf 119852807815220) (lf 105563922088092) (lf 105563922088092)) (node (lf 12175256455500754599946) (lf 1130496976098770982) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130791) (lf 828759097855049740) (lf 16712130791) (lf 16712130791)) (node (lf 14630871130) (lf 8560181053094384680996) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1368199) (lf 9150359765465805717532) (lf 999917876343930928) (lf 1368199)) (node (lf 103915728511141) (lf 1116998268757917760) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610379350171) (lf 1130534361910591562) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 8781532965983954173972) (lf 3440925) (lf 3440925))) (node (node (lf 1220629) (lf 704564) (lf 1071984269562069096) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1103466580496564236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474179749) (lf 7305658325498614562824) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195211) (lf 6051252716781923729434) (lf 3195211) (lf 3195211))) (node (node (lf 981871590588432522) (lf 7084369473998944649260) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 1103489671180615706) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 828744804203675660) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 891813892027105312) (lf 3473789) (lf 3473789))) (node (node (lf 15235113123) (lf 1117018059967332404) (lf 15235113123) (lf 15235113123)) (node (lf 14832672909) (lf 134702523826218) (lf 14832672909) (lf 14832672909)) (node (lf 9187586568371679461560) (lf 7453367388276404027404) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 1053936880133685292) (lf 891813892429758502) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1106053) (lf 1035933476740448320) (lf 7969903258232626429990) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1053942375476953142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 16443228344) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 855768601528057876) (lf 3219847) (lf 3219847))) (node (node (lf 9887580933094851559428) (lf 1116978477548388380) (lf 1071965575314260038) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 9150621005030519259220) (lf 11745452199) (lf 11745452199)) (node (lf 1827034) (lf 8559919828922833928200) (lf 1827034) (lf 1827034)) (node (lf 3326251) (lf 6125057705276382412822) (lf 3326251) (lf 3326251))) (node (node (lf 10671546515) (lf 15435874362) (lf 10671546515) (lf 10671546515)) (node (lf 864796144030826654) (lf 1103509461450686476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266394310) (lf 909828288926007304) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539291) (lf 855777398023864346) (lf 3539291) (lf 3539291))) (node (node (lf 8117288054694580748428) (lf 9150566939844758159404) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990211) (lf 1103489671583268896) (lf 47834057990211) (lf 47834057990211)) (node (lf 2023651) (lf 828750301761896460) (lf 2023651) (lf 2023651)) (node (lf 954848888546885643) (lf 855775199671664676) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1089541) (lf 136348502523990) (lf 909831589742592042) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 116553870278714) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834291348) (lf 138001998397510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 6272640663966070390804) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 8634031075386093895708) (lf 122059079794758) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 1103469878763061256) (lf 105564995961004) (lf 105564995961004)) (node (lf 6913024067) (lf 8559964864919107715080) (lf 6913024067) (lf 6913024067)) (node (lf 3473719) (lf 828759098526138390) (lf 3473719) (lf 3473719))) (node (node (lf 12416360585) (lf 15704342600) (lf 12416360585) (lf 12416360585)) (node (lf 106115557171377) (lf 138003608666132) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 7969885237237047148570) (lf 3359083) (lf 3359083))) (node (node (lf 12819095703) (lf 126450682773556) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 138001461313572) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007253) (lf 855775198061051916) (lf 2007253) (lf 2007253)) (node (lf 12214951990) (lf 972878685588357156) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 11074117765) (lf 10469687324) (lf 909831590145245232) (lf 11074117765)) (node (lf 59926403964965) (lf 1026926274868215872) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120901717) (lf 1130514570432561222) (lf 8120901717) (lf 8120901717)) (node (lf 3162391) (lf 7969786154746709934100) (lf 3162391) (lf 3162391))) (node (node (lf 5570207763) (lf 116559775957036) (lf 8781623064364780814404) (lf 5570207763)) (node (lf 65424633159703) (lf 1103492968507588616) (lf 65424633159703) (lf 65424633159703)) (node (lf 59930430971973) (lf 999887087333539848) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178821) (lf 7453367393773962166294) (lf 3178821) (lf 3178821))) (node (node (lf 50029725442067) (lf 136354072559706) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 1103509462121775126) (lf 13356277955) (lf 13356277955)) (node (lf 7315742765) (lf 6493920523659648335884) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 7305658338692754096160) (lf 3408249) (lf 3408249))) (node (node (lf 2886000675) (lf 981901273039798324) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 138001461329958) (lf 14698504387) (lf 14698504387)) (node (lf 2039929) (lf 7453277316283856453644) (lf 2039929) (lf 2039929)) (node (lf 15435874311) (lf 828755801064947750) (lf 15435874311) (lf 15435874311)))) (node (node (node (lf 9740205138888510980100) (lf 85767678754844) (lf 108864403341382) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 1026937269984591944) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9224371956933029609626) (lf 138004280361064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 7969903248337021779988) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122309) (lf 15704342580) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526455) (lf 1103472078054785036) (lf 12953526455) (lf 12953526455)) (node (lf 1099005867796758692) (lf 8781397851398063046664) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440975) (lf 855771900465643546) (lf 3440975) (lf 3440975))) (node (node (lf 15944730714125) (lf 8486322023603420708908) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 1103492969715548186) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958065) (lf 7969669056758351577100) (lf 1958065) (lf 1958065)) (node (lf 3383707) (lf 909831589071503392) (lf 3383707) (lf 3383707))) (node (node (lf 55528894275589) (lf 100060390441014) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 1103490771766001706) (lf 7449731143) (lf 7449731143)) (node (lf 958557) (lf 7969885229540465754124) (lf 958557) (lf 958557)) (node (lf 119855827861556) (lf 1044936279760633894) (lf 119855827861556) (lf 119855827861556))))) (node (node (node (node (lf 1597573) (lf 136348502523976) (lf 999917875672842278) (lf 1597573)) (node (lf 127005875364007) (lf 8486457137089800208438) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400632852) (lf 138001998348358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3285391) (lf 7969687075554907602964) (lf 3285391) (lf 3285391))) (node (node (lf 10537246853) (lf 8412580074508629049372) (lf 122060287705176) (lf 10537246853)) (node (lf 16040452263) (lf 1035953265466703958) (lf 16040452263) (lf 16040452263)) (node (lf 14967062686) (lf 999880490263674888) (lf 14967062686) (lf 14967062686)) (node (lf 3244337) (lf 7969732112650693017622) (lf 3244337) (lf 3244337))) (node (node (lf 10805764245) (lf 116561118134336) (lf 10805764245) (lf 10805764245)) (node (lf 864796144030826654) (lf 1103469879568367636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266164902) (lf 1071957875511640072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 7305703371390492999706) (lf 3440993) (lf 3440993))) (node (node (lf 8117414157133615890572) (lf 9150638997438796218412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 1130514567882424352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056403) (lf 7453205258689818394636) (lf 2056403) (lf 2056403)) (node (lf 1026906486007955484) (lf 855777398694952996) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 4630585349) (lf 1053962168901124186) (lf 7453376411968333201450) (lf 4630585349)) (node (lf 129204361732267) (lf 1026937269984591930) (lf 129204361732267) (lf 129204361732267)) (node (lf 65426780905495) (lf 134704671473752) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 7305658332095684329492) (lf 3293453) (lf 3293453))) (node (node (lf 1433735) (lf 1035913683047989276) (lf 1044946176975896650) (lf 1433735)) (node (lf 3959873587) (lf 1103473177297993736) (lf 3959873587) (lf 3959873587)) (node (lf 15369789635) (lf 855768600722751496) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7969786155846221561878) (lf 3440955) (lf 3440955))) (node (node (lf 14563942537) (lf 125358553464916) (lf 14563942537) (lf 14563942537)) (node (lf 869299194305118384) (lf 1103472078725873686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930565173323) (lf 999907978054778888) (lf 59930565173323) (lf 59930565173323)) (node (lf 3285391) (lf 8560199061995336056858) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 105558888153140) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 1130512369127571492) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 999890386136907788) (lf 8121147479) (lf 8121147479)) (node (lf 12886040640) (lf 909831589339938852) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 13221798021) (lf 128653330300956) (lf 7969876242132420296752) (lf 13221798021)) (node (lf 59926403915789) (lf 954868679890862144) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711885013) (lf 1130531063107223622) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 891813891221798932) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 126455380754476) (lf 999917877820325958) (lf 10403094675)) (node (lf 105015777091751) (lf 134705073684488) (lf 105015777091751) (lf 105015777091751)) (node (lf 107598678076773038304280644) (lf 828752500516749320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 7453376400973216923670) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 128658296356966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 1130493676758532122) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833871) (lf 7305577262904345001996) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 7453250305681208459296) (lf 3506553) (lf 3506553))) (node (node (lf 11208532131) (lf 119852807929908) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173196812426) (lf 909818392046288934) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1693419988130267224) (lf 891813890684928012) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 15704580202) (lf 8781415882289246978086) (lf 15704580202) (lf 15704580202)))) (node (node (node (lf 9195012228) (lf 819740897981153308) (lf 127556101013608) (lf 9195012228)) (node (lf 846773498580074636) (lf 136347495612488) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 761947) (lf 5682227753418909384712) (lf 761947) (lf 761947)) (node (lf 3309861) (lf 8781623037976501747732) (lf 3309861) (lf 3309861))) (node (node (lf 10537312403) (lf 116560447045686) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 134702523580428) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029942616103) (lf 7305676339897124077576) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 7969714100451206758426) (lf 3424597) (lf 3424597))) (node (node (lf 10478164982626875768844) (lf 7822284272944942678060) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15369674949) (lf 1103509462390210586) (lf 15369674949) (lf 15369674949)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 7453367399271520305184) (lf 3506559) (lf 3506559))) (node (node (lf 125905692565637) (lf 1035927976698921014) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 999910177346502668) (lf 2056381) (lf 2056381)) (node (lf 100064886964278) (lf 972881984257458214) (lf 100064886964278) (lf 100064886964278)))))) (node (node (node (node (node (lf 286725) (lf 116557561364538) (lf 7969876236634862157862) (lf 286725)) (node (lf 1026915284114751620) (lf 864791189785149494) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107586627) (lf 138001058758704) (lf 6107586627) (lf 6107586627)) (node (lf 25636552814) (lf 6272568606372032331796) (lf 25636552814) (lf 25636552814))) (node (node (lf 614411) (lf 8043600157037493141532) (lf 122058945527876) (lf 614411)) (node (lf 3154468903) (lf 1026937269984608340) (lf 3154468903) (lf 3154468903)) (node (lf 6241820701) (lf 828739306377019400) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 6051252714582900473878) (lf 3309863) (lf 3309863))) (node (node (lf 14295408773) (lf 128655075131446) (lf 14295408773) (lf 14295408773)) (node (lf 1414162721943142426) (lf 891789699885613068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214755541699262988326) (lf 7305703361494888349704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 828753601236353050) (lf 3490135) (lf 3490135))) (node (node (lf 103914386186381) (lf 954857684774584364) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1103475377931894816) (lf 1630279) (lf 1630279)) (node (lf 13651122103079349665842) (lf 7305604284502109274124) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 10470121500) (lf 7969885240535582031904) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1204363) (lf 1053958870366240852) (lf 7453277332776530870314) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1116992771199778870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112149942421) (lf 138003206307928) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 7231844334202947633172) (lf 3547567) (lf 3547567))) (node (node (lf 253969) (lf 1026906483658915868) (lf 1071984267011932264) (lf 253969)) (node (lf 11215908654132681342992) (lf 1103458883646619656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 23623041056) (lf 6493929528659879837704) (lf 23623041056) (lf 23623041056)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 14563942551) (lf 128655746220096) (lf 14563942551) (lf 14563942551)) (node (lf 175926222913568) (lf 134702523645972) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755017) (lf 122058542481416) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 122058139975706) (lf 3424613) (lf 3424613))) (node (node (lf 10805829787) (lf 100061329932340) (lf 10805829787) (lf 10805829787)) (node (lf 13356253318) (lf 1103475378200330276) (lf 13356253318) (lf 13356253318)) (node (lf 9224480056518695862450) (lf 855774098549407756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116978478823964700) (lf 855780697229885476) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630683653) (lf 1117019160485757030) (lf 104465954111536) (lf 4630683653)) (node (lf 1053936882281627786) (lf 1035947767908483130) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5973401685) (lf 1130512371275055172) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 855777397621211156) (lf 3293455) (lf 3293455))) (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 127558248546408) (lf 3288473613)) (node (lf 29140480991253) (lf 134702523547656) (lf 29140480991253) (lf 29140480991253)) (node (lf 15772442819) (lf 999883788798607368) (lf 15772442819) (lf 15772442819)) (node (lf 3375425) (lf 122058139942934) (lf 3375425) (lf 3375425))) (node (node (lf 972878685320429716) (lf 15301640278) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1597507) (lf 138001461198870) (lf 1597507) (lf 1597507)) (node (lf 13355929156955920744490) (lf 8560262102494514708488) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 855774099891585056) (lf 3391859) (lf 3391859))) (node (node (lf 106113677910173) (lf 1116998268757737524) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101532535098123517960) (lf 1103509463061299236) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986798679) (lf 7305676342096147333132) (lf 7986798679) (lf 7986798679)) (node (lf 1106006) (lf 8560172045895129923620) (lf 1106006) (lf 1106006)))) (node (node (node (lf 581639) (lf 7822194192156302082076) (lf 8560181059691454447664) (lf 581639)) (node (lf 103915460059301) (lf 9150539929242110165056) (lf 103915460059301) (lf 103915460059301)) (node (lf 1558296054712647706) (lf 1044946172076949578) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3277083) (lf 1044939577087557652) (lf 3277083) (lf 3277083))) (node (node (lf 14161207443) (lf 12885426228) (lf 999917878088761418) (lf 14161207443)) (node (lf 135802505322647) (lf 1130534357481406472) (lf 135802505322647) (lf 135802505322647)) (node (lf 128108474425541) (lf 828753600028393480) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 8560262110191096102934) (lf 3457353) (lf 3457353))) (node (node (lf 8043492070650799079562) (lf 1035922479140732972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734143692867) (lf 138001058578458) (lf 46734143692867) (lf 46734143692867)) (node (lf 13503516619794991923246) (lf 5903633720499123699724) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391869) (lf 8560081971703559094304) (lf 3391869) (lf 3391869))) (node (node (lf 12013854883) (lf 1035947767908483124) (lf 12013854883) (lf 12013854883)) (node (lf 1810629) (lf 1103509463195516966) (lf 1810629) (lf 1810629)) (node (lf 1121531563521933528) (lf 909831587729326092) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 954857688331354156) (lf 7969786164642314584102) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 286739) (lf 128652189450298) (lf 7969885243834116915238) (lf 286739)) (node (lf 56628540137507) (lf 9150449851752004452406) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569923) (lf 1130514568956166192) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 6272586620770541846548) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 85766739279900) (lf 972886383511928902) (lf 1663115)) (node (lf 11879702695) (lf 9150566961834990714964) (lf 11879702695) (lf 11879702695)) (node (lf 1810645) (lf 7453115184498247565320) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 7305631311597431685142) (lf 3244331) (lf 3244331))) (node (node (lf 10256632915856606773254) (lf 704570) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565801250972) (lf 1130514566540247052) (lf 105565801250972) (lf 105565801250972)) (node (lf 135805324288167) (lf 104465953783816) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 7453232287984164061210) (lf 3440987) (lf 3440987))) (node (node (lf 103914386137229) (lf 1026915279752052780) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 138001058627616) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007251) (lf 6125039685380314759180) (lf 2007251) (lf 2007251)) (node (lf 819740903416971292) (lf 8560199065293870940192) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1597587) (lf 119856096297046) (lf 972878685991010346) (lf 1597587)) (node (lf 58827026554915) (lf 8634103147273783115830) (lf 58827026554915) (lf 58827026554915)) (node (lf 9003002018649834406036) (lf 138004280049768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 8781370836397368541204) (lf 3227913) (lf 3227913))) (node (node (lf 385055) (lf 8043735265026314502172) (lf 1044942878441013316) (lf 385055)) (node (lf 11879702701) (lf 1130485978969063432) (lf 11879702701) (lf 11879702701)) (node (lf 7181475939) (lf 7453160220494521352200) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 828755799991205910) (lf 3359031) (lf 3359031))) (node (node (lf 10805747849) (lf 14630469704) (lf 10805747849) (lf 10805747849)) (node (lf 106115691389105) (lf 1103489670777962516) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016103) (lf 7453367386077380771848) (lf 16712016103) (lf 16712016103)) (node (lf 3408231) (lf 7453367395972985421850) (lf 3408231) (lf 3408231))) (node (node (lf 10671579287) (lf 1053942375476805684) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 134702523777060) (lf 48933166964805) (lf 48933166964805)) (node (lf 958517) (lf 8560027917512914272268) (lf 958517) (lf 958517)) (node (lf 11543863340) (lf 882806693040783396) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 122058140155952) (lf 11074084997)) (node (lf 26941055131661) (lf 1117021358502264890) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901719) (lf 138003609059396) (lf 8120901719) (lf 8120901719)) (node (lf 3227925) (lf 7231916391796985692180) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 11543199788) (lf 8560199085085080240196) (lf 1204243)) (node (lf 1387172460461588500) (lf 1130511267736879112) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 57731139264549) (lf 7305631303900850290696) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522881) (lf 909831588400414742) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1130514567211335702) (lf 5033746499) (lf 5033746499)) (node (lf 1126030764498567338) (lf 5903624713299868942348) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539315) (lf 6494001599448057430048) (lf 3539315) (lf 3539315))) (node (node (lf 1335331) (lf 125351037042740) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 1130500274633703462) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130743) (lf 855780695619272716) (lf 16712130743) (lf 16712130743)) (node (lf 15301640199) (lf 999910178957115428) (lf 15301640199) (lf 15301640199)))) (node (node (node (lf 1630343) (lf 819740897712701468) (lf 8781623053369664536624) (lf 1630343)) (node (lf 97318390243469) (lf 8634103152771341254720) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245001371) (lf 134705074339928) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 7453376399873705295892) (lf 3490077) (lf 3490077))) (node (node (lf 29139004465171) (lf 14630469684) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 1130488178260787212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1099005867797004484) (lf 7453232278088559411208) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260747) (lf 6125039693076896153626) (lf 3260747) (lf 3260747))) (node (node (lf 1286173) (lf 7822239236948668891180) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 1130511268944838682) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407344877742) (lf 7231799293808627335180) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506557) (lf 909828290536620064) (lf 3506557) (lf 3506557))) (node (node (lf 1351717) (lf 1117019159478976564) (lf 1351717) (lf 1351717)) (node (lf 120959836651660) (lf 138001058709546) (lf 120959836651660) (lf 120959836651660)) (node (lf 1121530463204868280) (lf 7969876222341210996748) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 1116987273641295879) (lf 909828290939273254) (lf 1116987273641295879) (lf 1116987273641295879))))) (node (node (node (node (lf 1138821) (lf 1116998269764829248) (lf 999910179091333158) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1116992771199664182) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 16845881528) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 9887652990688889487364) (lf 864776895194464284) (lf 972888582535184458) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 9150639019429028773972) (lf 12819226795) (lf 12819226795)) (node (lf 14967062686) (lf 8781280757807751200776) (lf 14967062686) (lf 14967062686)) (node (lf 3457325) (lf 6493992586751244533782) (lf 3457325) (lf 3457325))) (node (node (lf 12282159251) (lf 15704342586) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550638) (lf 1130531059214909452) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076870068535266394278) (lf 972878683709308936) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 7305676349792728727578) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 8486529189186280128556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630151012419) (lf 1103490771094913056) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023635) (lf 855771899526119436) (lf 2023635) (lf 2023635)) (node (lf 954848892238331932) (lf 7305658340891777351716) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 872488965) (lf 136348770959446) (lf 7453367404769078444074) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 5771952186) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587159) (lf 111063426048074) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195149) (lf 6494001592850987663380) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 9150539909450900865052) (lf 1044943977952641094) (lf 1302667)) (node (lf 3691421747) (lf 1130491476527284232) (lf 3691421747) (lf 3691421747)) (node (lf 6913024035) (lf 8781325793804024987656) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 7231916392896497319958) (lf 3522871) (lf 3522871))) (node (node (lf 14563844233) (lf 16643981384) (lf 14563844233) (lf 14563844233)) (node (lf 106115557171361) (lf 1103509461987557396) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084387) (lf 8781532959386884407304) (lf 61030211084387) (lf 61030211084387)) (node (lf 3391851) (lf 999907979262738458) (lf 3391851) (lf 3391851))) (node (node (lf 14966579351) (lf 136347495383092) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 1103489671851704356) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 7231871351402665394188) (lf 2023543) (lf 2023543)) (node (lf 1105978) (lf 1044936279626416164) (lf 1105978) (lf 1105978)))) (node (node (node (lf 13221601413) (lf 119857237147676) (lf 972881984928546864) (lf 13221601413)) (node (lf 26941055082509) (lf 1035933474257174592) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865737) (lf 1103500669249847366) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 8781442893991406600212) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 11543429164) (lf 8781695121958818873412) (lf 1812127763)) (node (lf 1396180759362289702) (lf 1130514566271811592) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 59930430971941) (lf 8560009900915381501960) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195205) (lf 7969876227838769135638) (lf 3195205) (lf 3195205))) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1103469879971020826) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 828743704692031500) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 7453232291282698944544) (lf 3424633) (lf 3424633))) (node (node (lf 3422871587) (lf 1026937269984591924) (lf 3422871587) (lf 3422871587)) (node (lf 15772246211) (lf 1103489671985922086) (lf 15772246211) (lf 15772246211)) (node (lf 13872496543863466164312) (lf 7969786150348663422988) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 15436144742) (lf 855777398829170726) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658752028) (lf 111063426596938) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1053958868151468104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9224362949183415074970) (lf 138004683014254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 999910177883373588) (lf 3178789) (lf 3178789))) (node (node (lf 10182836931262867980292) (lf 16643981364) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 1130493675819008012) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 7231844337501482516506) (lf 3457359) (lf 3457359))) (node (node (lf 18143888187405) (lf 8633895976193365557292) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 1130514567479771162) (lf 14295802051) (lf 14295802051)) (node (lf 1908913) (lf 8559964867118130970636) (lf 1908913) (lf 1908913)) (node (lf 3408255) (lf 972881983854805024) (lf 3408255) (lf 3408255))) (node (node (lf 10773348923200854310916) (lf 954863182198292534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1504262753983479878) (lf 1130512369530224682) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 893021) (lf 999907978323214348) (lf 893021) (lf 893021)) (node (lf 136348770959412) (lf 1071957877524906022) (lf 136348770959412) (lf 136348770959412))))) (node (node (node (node (lf 1138823) (lf 116557292945492) (lf 8781623047872106397734) (lf 1138823)) (node (lf 819750800901554310) (lf 8634031089679745056822) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726246480931749908) (lf 111063023394890) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293443) (lf 6272613642368306118676) (lf 3293443) (lf 3293443))) (node (node (lf 11610988677) (lf 8486367050803601473564) (lf 1044953873154637912) (lf 11610988677)) (node (lf 16040583343) (lf 1117018059967332438) (lf 16040583343) (lf 16040583343)) (node (lf 6241853473) (lf 5682272789415183171592) (lf 6241853473) (lf 6241853473)) (node (lf 3260721) (lf 8560027923010472411158) (lf 3260721) (lf 3260721))) (node (node (lf 12416376981) (lf 12885606464) (lf 12416376981) (lf 12416376981)) (node (lf 105015575691422) (lf 1130491477332590612) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870067985174806694) (lf 882809989696618504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 7453277323980437848090) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 100059450884148) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1103500666699710496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056371) (lf 7969714092754625363980) (lf 2056371) (lf 2056371)) (node (lf 1026906486276390940) (lf 7305676355290286866468) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1409392645) (lf 1117012563684425818) (lf 7969885246033140170794) (lf 1409392645)) (node (lf 129204227498147) (lf 1053958868151468090) (lf 129204227498147) (lf 129204227498147)) (node (lf 12618104419557713788998) (lf 16846143678) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162383) (lf 7453232284685629177876) (lf 3162383) (lf 3162383))) (node (node (lf 1433759) (lf 1053928081825906716) (lf 1071967774740168778) (lf 1433759)) (node (lf 3691405347) (lf 1130494775062216712) (lf 3691405347) (lf 3691405347)) (node (lf 15369789603) (lf 7231817306008113594376) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8560081966206000955414) (lf 3473723) (lf 3473723))) (node (node (lf 14564139169) (lf 126458065109076) (lf 14564139169) (lf 14564139169)) (node (lf 869299194305118368) (lf 1103473178237517846) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930565173291) (lf 8560181037701221892104) (lf 59930565173291) (lf 59930565173291)) (node (lf 3309935) (lf 999917874867535898) (lf 3309935) (lf 3309935))) (node (node (lf 4362346527) (lf 981890277923356724) (lf 4362346527) (lf 4362346527)) (node (lf 57729259970569) (lf 909817292534661156) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 8560036924712169029644) (lf 8121147447) (lf 8121147447)) (node (lf 1105992) (lf 972881984123240484) (lf 1105992) (lf 1105992)))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 8560172052492199690288) (lf 1105927)) (node (lf 11068532859376786292772) (lf 8043735284817523802176) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16644776148) (lf 1103512763877933126) (lf 16644776148) (lf 16644776148)) (node (lf 3326231) (lf 909828289731313684) (lf 3326231) (lf 3326231))) (node (node (lf 12013707411) (lf 128654404042796) (lf 8560262136579375169606) (lf 12013707411)) (node (lf 105015777091735) (lf 138003608567816) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076773038304280612) (lf 7305649318299359805448) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 7969885235038023893014) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 136354877866086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1103473178505953306) (lf 14161600707) (lf 14161600707)) (node (lf 7449960527) (lf 7453151215494289850380) (lf 7449960527) (lf 7449960527)) (node (lf 3539321) (lf 8560054950105794822176) (lf 3539321) (lf 3539321))) (node (node (lf 11476967587) (lf 125351037157428) (lf 11476967587) (lf 11476967587)) (node (lf 1663173) (lf 1103492970520854566) (lf 1663173) (lf 1663173)) (node (lf 136905775456473) (lf 909828289194442764) (lf 136905775456473) (lf 136905775456473)) (node (lf 15704612970) (lf 828759099599880230) (lf 15704612970) (lf 15704612970)))) (node (node (node (lf 1138699) (lf 7084369465202851627036) (lf 130854635896942) (lf 1138699)) (node (lf 1433647) (lf 1026940568519524424) (lf 1433647) (lf 1433647)) (node (lf 6241869909) (lf 5903588682303826657288) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 1044957169273602068) (lf 3162407) (lf 3162407))) (node (node (lf 14295408787) (lf 12214517814) (lf 14295408787) (lf 14295408787)) (node (lf 32439015923739) (lf 138001058463756) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273252903) (lf 7453250292487068925960) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 6272631660065350516762) (lf 3490133) (lf 3490133))) (node (node (lf 88521223397517) (lf 8412580083304722071596) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295801989) (lf 1130531060154433562) (lf 14295801989) (lf 14295801989)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 7969876233336327274528) (lf 3539327) (lf 3539327))) (node (node (lf 94569074278532) (lf 1053942375476838454) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933443) (lf 138003608846378) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 8560199054298754662412) (lf 2007261) (lf 2007261)) (node (lf 981884783653765174) (lf 1044939578295517222) (lf 981884783653765174) (lf 981884783653765174)))))) (node (node (node (node (node (lf 548869) (lf 9060401210) (lf 8560172046994641551398) (lf 548869)) (node (lf 125355869642884) (lf 8412580088802280210486) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 138001461411888) (lf 14698586323) (lf 14698586323)) (node (lf 25636552814) (lf 7305586274501646270484) (lf 25636552814) (lf 25636552814))) (node (node (lf 1155211) (lf 8412535038512355262492) (lf 1044942878038360132) (lf 1155211)) (node (lf 7449468971) (lf 1035944469373567060) (lf 7449468971) (lf 7449468971)) (node (lf 14832853205) (lf 855760904141242376) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 6125039690877872898070) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670533) (lf 12885426234) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559213) (lf 1103490769752735756) (lf 12953559213) (lf 12953559213)) (node (lf 128108608643239) (lf 7453277314084833198088) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342681) (lf 855775199000576026) (lf 3342681) (lf 3342681))) (node (node (lf 88521223348365) (lf 8043735273822407524396) (lf 88521223348365) (lf 88521223348365)) (node (lf 43435608825923) (lf 1130496975696117792) (lf 43435608825923) (lf 43435608825923)) (node (lf 2023669) (lf 7453178237092054122508) (lf 2023669) (lf 2023669)) (node (lf 774704907143184412) (lf 999907979665391648) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1335435) (lf 1117009264881107028) (lf 7969786166841337839658) (lf 1335435)) (node (lf 1400875) (lf 8412697182392592056374) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 16443490488) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 7305631310497920057364) (lf 3383707) (lf 3383707))) (node (node (lf 385041) (lf 1035913683047874588) (lf 891820491110137924) (lf 385041)) (node (lf 1369121227842879504) (lf 1130480481410842632) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 193520221224992) (lf 828744803935240200) (lf 193520221224992) (lf 193520221224992)) (node (lf 3473717) (lf 7453232285785140805654) (lf 3473717) (lf 3473717))) (node (node (lf 12416376969) (lf 136352327729216) (lf 12416376969) (lf 12416376969)) (node (lf 106115691421881) (lf 138001058529300) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500738633) (lf 1044939576282251272) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 1044936278955327514) (lf 3457381) (lf 3457381))) (node (node (lf 10805829783) (lf 981884780365135924) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 1130496975964553252) (lf 126457193447558) (lf 126457193447558)) (node (lf 991349) (lf 7305649320498383061004) (lf 991349) (lf 991349)) (node (lf 11543085063) (lf 7305703376888051138596) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 882806693846089776) (lf 4630814725)) (node (lf 1053937981793255562) (lf 1053962166686400570) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106603593) (lf 1103492972534120516) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 7231889370199221420052) (lf 3326223) (lf 3326223))) (node (node (lf 2214731785) (lf 8634103132980131954716) (lf 1071984267414585448) (lf 2214731785)) (node (lf 1387172460461703204) (lf 138001058430984) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772442787) (lf 6125039683181291503624) (lf 15772442787) (lf 15772442787)) (node (lf 3408193) (lf 1044936278686892054) (lf 3408193) (lf 3408193))) (node (node (lf 972878684649324680) (lf 15435874390) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4765294659) (lf 1103489670912180246) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 1071978766232567816) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424627) (lf 7305649331493499338784) (lf 3424627) (lf 3424627))) (node (node (lf 12953329823) (lf 116553870278708) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 1103512761596231716) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647)) (node (lf 704523) (lf 7453376408669798318116) (lf 704523) (lf 704523)))) (node (node (node (lf 1122439) (lf 8412490002516081475612) (lf 7969903263730184568880) (lf 1122439)) (node (lf 95119232770189) (lf 1026926274868330560) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558296054712582170) (lf 1103509465611436106) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3375389) (lf 7453367392674450538516) (lf 3375389) (lf 3375389))) (node (node (lf 12013756563) (lf 589876) (lf 1044957173837004888) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1103463281961631756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108474425509) (lf 855775197792616456) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490121) (lf 8781623039076013375510) (lf 3490121) (lf 3490121))) (node (node (lf 981871590655615114) (lf 1116987273641361452) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530236715075) (lf 134702926348314) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040943847) (lf 6051207673089068548108) (lf 16040943847) (lf 16040943847)) (node (lf 3416479) (lf 104465953980448) (lf 3416479) (lf 3416479))) (node (node (lf 15235080355) (lf 1117012562409111604) (lf 15235080355) (lf 15235080355)) (node (lf 1613965) (lf 1103512761730449446) (lf 1613965) (lf 1613965)) (node (lf 1121531563521933496) (lf 1044939576550686732) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 981879286095626284) (lf 104465954029606) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 548899) (lf 136348770959418) (lf 999907980068044838) (lf 548899)) (node (lf 56628540203047) (lf 954863182198407222) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 138003608895536) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 6493947549655459119124) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 981870486714007580) (lf 122059079745606) (lf 1155085)) (node (lf 12819243183) (lf 8634103163766457532500) (lf 12819243183) (lf 12819243183)) (node (lf 14832803997) (lf 7969624018563054534664) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 7453205264187376533526) (lf 3260715) (lf 3260715))) (node (node (lf 10256777031044682629126) (lf 14630469690) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691372719) (lf 1103500665357533196) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608413863) (lf 882806691161735176) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 999890387076431898) (lf 3473755) (lf 3473755))) (node (node (lf 121506572181645) (lf 1053936877918928940) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 134702926397472) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007219) (lf 6272613637970259607564) (lf 2007219) (lf 2007219)) (node (lf 85771235573788) (lf 1071978767843180576) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1597603) (lf 125353654517846) (lf 122058140106794) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035933474257109050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9002984002601856041108) (lf 134703329296452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 7453223277486374420500) (lf 3260681) (lf 3260681))) (node (node (lf 647199) (lf 8412670146501176623132) (lf 909835989131280454) (lf 647199)) (node (lf 12953460911) (lf 1103466580228128776) (lf 12953460911) (lf 12953460911)) (node (lf 6778806339) (lf 7969669054559328321544) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 7231889371298733047830) (lf 3408183) (lf 3408183))) (node (node (lf 12416458901) (lf 15301640264) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389089) (lf 1103492969312894996) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016101) (lf 7969876220142187741192) (lf 16712016101) (lf 16712016101)) (node (lf 3457383) (lf 7969876230037792391194) (lf 3457383) (lf 3457383))) (node (node (lf 12819095707) (lf 4832313396) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 138001058660388) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040053) (lf 6494001588452941152268) (lf 2040053) (lf 2040053)) (node (lf 1105972) (lf 891813892295540772) (lf 1105972) (lf 1105972)))) (node (node (node (lf 13221568645) (lf 10469572636) (lf 1071957878195994672) (lf 13221568645)) (node (lf 59926672416811) (lf 954868679756546112) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426882121) (lf 1103509465208782916) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 7305703368091958116372) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 105564659515436) (lf 999917877686108228) (lf 1543675923)) (node (lf 1499191) (lf 1103490769484300296) (lf 1499191) (lf 1499191)) (node (lf 59930162520133) (lf 7453205256490795139080) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 972881983183716374) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (node (lf 6644392003) (lf 1103500666028621846) (lf 6644392003) (lf 6644392003)) (node (lf 1126029114627145898) (lf 6124985642184786214924) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 136347495497780) (lf 2617548835) (lf 2617548835)) (node (lf 12175328519692063694858) (lf 134702523793446) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577781943) (lf 7231916387398939181068) (lf 16577781943) (lf 16577781943)) (node (lf 15301927012) (lf 999917875538624548) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1122313) (lf 864776894657495068) (lf 1071978768916922416) (lf 1122313)) (node (lf 103915728511117) (lf 9150639008433912496192) (lf 103915728511117) (lf 103915728511117)) (node (lf 9224371956933029675210) (lf 138003609223256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 999907978860085268) (lf 3178785) (lf 3178785))) (node (node (lf 46732801122323) (lf 15301640244) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 1103469879031496716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099005867797004452) (lf 7969741112153366380552) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293515) (lf 6272613645666841002010) (lf 3293515) (lf 3293515))) (node (node (lf 18143888236565) (lf 819749695953223724) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 1130512368456482842) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958121) (lf 7305586270103599759372) (lf 1958121) (lf 1958121)) (node (lf 3539325) (lf 122058140024864) (lf 3539325) (lf 3539325))) (node (node (lf 55528894275619) (lf 1117021358502264884) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 138001461362730) (lf 5302214727) (lf 5302214727)) (node (lf 2056427) (lf 8560172032700990390284) (lf 2056427) (lf 2056427)) (node (lf 1116987274648551468) (lf 972878685722574886) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1204357) (lf 9060401224) (lf 8560199068592405823526) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 954863182332723254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 134703329247300) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 9887652997286160605194) (lf 7822284264148849655836) (lf 122059348181066) (lf 9887652997286160605194)) (node (lf 16040452267) (lf 1026940568519524438) (lf 16040452267) (lf 16040452267)) (node (lf 14967062686) (lf 828743704423596040) (lf 14967062686) (lf 14967062686)) (node (lf 3178801) (lf 7231862349700968775702) (lf 3178801) (lf 3178801))) (node (node (lf 12282224791) (lf 16643981370) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550622) (lf 1103466581033435156) (lf 105565935550622) (lf 105565935550622)) (node (lf 8781695141208057757862) (lf 122058139828232) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 7453250302382673575962) (lf 3375457) (lf 3375457))) (node (node (lf 8117414157133615939724) (lf 9150611975841031946284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687883331) (lf 909815093511405600) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023603) (lf 7231844329804901122060) (lf 2023603) (lf 2023603)) (node (lf 85770967367708) (lf 7453232293481722200100) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1409359877) (lf 1026940571136852058) (lf 7969876238833885413418) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 136347495497786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106488855) (lf 134703731949642) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 828753600833699860) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 981870486714236956) (lf 1071965575716913222) (lf 1433739)) (node (lf 3959857203) (lf 1103472077786349576) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035))) (node (node (lf 14564139157) (lf 14227783764) (lf 14564139157) (lf 14564139157)) (node (lf 106115557105825) (lf 1130488178931875862) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030211084363) (lf 7453376393276635529224) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457387) (lf 7969903251635556663322) (lf 3457387) (lf 3457387))) (node (node (lf 14966841503) (lf 105557948629044) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 1130511269615927332) (lf 57729259986953) (lf 57729259986953)) (node (lf 991351) (lf 7305658327697637818380) (lf 991351) (lf 991351)) (node (lf 475147) (lf 1071957877390688292) (lf 475147) (lf 475147)))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 59926672416805) (lf 1053947873035092032) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120901705) (lf 138003609075782) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 104465953882132) (lf 3227927) (lf 3227927))) (node (node (lf 5570224147) (lf 119858310889516) (lf 7969903275824812474438) (lf 5570224147)) (node (lf 1396180759362289686) (lf 1103500665089097736) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 57731139018789) (lf 6125057697579801018376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 8560172038198548529174) (lf 3260741) (lf 3260741))) (node (node (lf 50031738740763) (lf 128658162139236) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 1130491477735243802) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 855765302456254476) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251))) (node (node (lf 6644097059) (lf 1035944469373550644) (lf 6644097059) (lf 6644097059)) (node (lf 15772377291) (lf 1103490771497566246) (lf 15772377291) (lf 15772377291)) (node (lf 1693419988264583272) (lf 8560081960708442816524) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 15435874315) (lf 7305676356389798494246) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1188989884648439812) (lf 1035913683047710748) (lf 118760007991384) (lf 1188989884648439812)) (node (lf 846773498580123788) (lf 1117009263874179144) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9224371956382669815962) (lf 1103512766159634536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 8560199058696801173524) (lf 3195173) (lf 3195173))) (node (node (lf 10182981046450943836164) (lf 12214288438) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1130496974353940492) (lf 16711622839) (lf 16711622839)) (node (lf 57731273482279) (lf 828755799051681800) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375445) (lf 7305631313796454940698) (lf 3375445) (lf 3375445))) (node (node (lf 10478164982626875818004) (lf 954857684640153644) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15369543875) (lf 1103500666297057306) (lf 15369543875) (lf 15369543875)) (node (lf 15973810352) (lf 8781325796003048243212) (lf 15973810352) (lf 15973810352)) (node (lf 3441023) (lf 1044939577892864032) (lf 3441023) (lf 3441023))) (node (node (lf 10773348927598900822020) (lf 981884780365168694) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 909820591069544490) (lf 1728595) (lf 1728595)) (node (lf 208914994790492) (lf 8560181039900245147660) (lf 208914994790492) (lf 208914994790492)) (node (lf 100064886734902) (lf 891817190964641830) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 1204359) (lf 116557561380948) (lf 1044957170481561638) (lf 1204359)) (node (lf 1035923583015338118) (lf 9150539923744552026166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400518164) (lf 134703731900490) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3318163) (lf 6493974571253223391252) (lf 3318163) (lf 3318163))) (node (node (lf 11611119757) (lf 8633941003393546321948) (lf 1071975470918910040) (lf 11611119757)) (node (lf 8781505959783715651750) (lf 1117019159478976598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 23623073880) (lf 5903633718300100444168) (lf 23623073880) (lf 23623073880)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 14563860629) (lf 119859653066816) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1103472078591655956) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 891817188951375880) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 104465953931290) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 864791188308672564) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 138003608764448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859795) (lf 8560009903114404757516) (lf 1859795) (lf 1859795)) (node (lf 1035913685262712860) (lf 7453250307880231714852) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 2483134469) (lf 1035953267681312868) (lf 999910179359768618) (lf 2483134469)) (node (lf 783720904639398026) (lf 1117009263874179130) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511405016791359471638) (lf 138004280098920) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 8781397857995132813332) (lf 3211535) (lf 3211535))) (node (node (lf 95668115947654) (lf 1116978477548617756) (lf 122060287754328) (lf 95668115947654)) (node (lf 12282388643) (lf 1103475376321282056) (lf 12282388643) (lf 12282388643)) (node (lf 15772475619) (lf 7305604282303086018568) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 104465953898518) (lf 3506491) (lf 3506491))) (node (node (lf 14564139145) (lf 128657088397396) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305052832) (lf 1130496975025029142) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076604459) (lf 7969903241739952013320) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 1071978767440527386) (lf 3342703) (lf 3342703))) (node (node (lf 4362346525) (lf 1026926274868150324) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 1103492970386636836) (lf 57730333745161) (lf 57730333745161)) (node (lf 974951) (lf 8781397853597086302220) (lf 974951) (lf 974951)) (node (lf 1138760) (lf 1044939578161299492) (lf 1138760) (lf 1138760)))) (node (node (node (lf 73735) (lf 774704901304713244) (lf 8781532981377116962864) (lf 73735)) (node (lf 97318390292645) (lf 8412670166292385923136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 1130534361642156102) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 1044936278552674324) (lf 3162395) (lf 3162395))) (node (node (lf 14161191059) (lf 136350985551916) (lf 8781623065464292442182) (lf 14161191059)) (node (lf 101717107859607) (lf 1103509461182251016) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678058756990325784612) (lf 7453223270889304653832) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227975) (lf 999907978994302998) (lf 3227975) (lf 3227975))) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 1130494776270176282) (lf 15235342531) (lf 15235342531)) (node (lf 7449960495) (lf 7969660049559096819724) (lf 7449960495) (lf 7449960495)) (node (lf 3187075) (lf 7231916398394055458848) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 126450683002932) (lf 12013838499) (lf 12013838499)) (node (lf 1810635) (lf 1130514568285077542) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 1044936278015803404) (lf 136905775456441) (lf 136905775456441)) (node (lf 16644104312) (lf 7231916401692590342182) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 106507) (lf 819740898920677404) (lf 891820490707484740) (lf 106507)) (node (lf 3288719403) (lf 1117012562409111624) (lf 3288719403) (lf 3288719403)) (node (lf 6241869853) (lf 6124949611188743929864) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 7231817313704694988822) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670547) (lf 119858981978166) (lf 117108525670547) (lf 117108525670547)) (node (lf 172627285393450) (lf 134702926233612) (lf 172627285393450) (lf 172627285393450)) (node (lf 61029808365639) (lf 7969759126551875895304) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 6493992588950267789338) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638235) (lf 9150449846254446313516) (lf 103914654638235) (lf 103914654638235)) (node (lf 15369543813) (lf 1130534358689366042) (lf 15369543813) (lf 15369543813)) (node (lf 811091) (lf 828747003226963980) (lf 811091) (lf 811091)) (node (lf 85771235328007) (lf 8560172043696106668064) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 125355869642914) (lf 1116992771199549494) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107619411) (lf 1103509463463952426) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 999917873928011788) (lf 2007229) (lf 2007229)) (node (lf 1026920779927552054) (lf 1071961176059789350) (lf 1026920779927552054) (lf 1026920779927552054)))))) (node (node (node (node (node (lf 548871) (lf 9328836666) (lf 8781532975879558823974) (lf 548871)) (node (lf 1368103) (lf 8486367065097252634678) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (node (lf 3129462) (lf 7453160227091591118868) (lf 3129462) (lf 3129462))) (node (node (lf 1269899) (lf 8486322014807327686684) (lf 1071964475802632260) (lf 1269899)) (node (lf 7449468967) (lf 1117009263874195540) (lf 7449468967) (lf 7449468967)) (node (lf 1810651) (lf 7231754255613330292744) (lf 1810651) (lf 1810651)) (node (lf 3162411) (lf 6493974572352735019030) (lf 3162411) (lf 3162411))) (node (node (lf 954848892909928580) (lf 589882) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 1130512367516958732) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777095) (lf 7969786148149640167432) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 7231871359099246788634) (lf 3359067) (lf 3359067))) (node (node (lf 103914654638221) (lf 8634031084182186917932) (lf 103914654638221) (lf 103914654638221)) (node (lf 47833655337027) (lf 1130500274231050272) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056437) (lf 7969687071156861091852) (lf 2056437) (lf 2056437)) (node (lf 85770967089180) (lf 8560181050895361425440) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1597579) (lf 1117009265149542484) (lf 882806693443436586) (lf 1597579)) (node (lf 32438613270563) (lf 8634058111277509328950) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510330671253) (lf 16846143672) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 7453205263087864905748) (lf 3178761) (lf 3178761))) (node (node (lf 647185) (lf 1116978477548503068) (lf 909834889619652676) (lf 647185)) (node (lf 1369129474381430800) (lf 1103463281693196296) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1859683) (lf 7231799291609604079624) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7969741119849947774998) (lf 3506485) (lf 3506485))) (node (node (lf 14563860617) (lf 14227767368) (lf 14563860617) (lf 14563860617)) (node (lf 106115691421873) (lf 134702926299156) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257893) (lf 1071961174046523400) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 909831588668850202) (lf 3506533) (lf 3506533))) (node (node (lf 12819112095) (lf 1026920777309929524) (lf 12819112095) (lf 12819112095)) (node (lf 15436669062) (lf 1103478676735262756) (lf 15436669062) (lf 15436669062)) (node (lf 958565) (lf 7453223273088327909388) (lf 958565) (lf 958565)) (node (lf 11543830572) (lf 7969786163542802956324) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 9463472261) (lf 10469408796) (lf 891813893100847152) (lf 9463472261)) (node (lf 1417261) (lf 1117012562409111610) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 972885279504007236) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 7453250299084138692628) (lf 3178773) (lf 3178773))) (node (node (lf 3288473609) (lf 11543150636) (lf 7969885260326791331908) (lf 3288473609)) (node (lf 1387172460461703188) (lf 138001461084168) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1876069) (lf 828750301493461000) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 1071957876451164182) (lf 3440961) (lf 3440961))) (node (node (lf 972878685320429704) (lf 15704342614) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033730115) (lf 1103490770423824406) (lf 5033730115) (lf 5033730115)) (node (lf 1126030764498763978) (lf 8781695088973470040072) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3473779) (lf 7453223284083444187168) (lf 3473779) (lf 3473779))) (node (node (lf 12953329821) (lf 5771952180) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 1130534359360454692) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 7969759128750899150860) (lf 7986667575) (lf 7986667575)) (node (lf 14630838362) (lf 7969885242734605287460) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1237127) (lf 8633850931400998748188) (lf 999910179762421808) (lf 1237127)) (node (lf 103915460059277) (lf 1053947873035206720) (lf 103915460059277) (lf 103915460059277)) (node (lf 12765561280206010400794) (lf 1130531063375659082) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3391773) (lf 7969876226739257507860) (lf 3391773) (lf 3391773))) (node (node (lf 7748434236364146507923) (lf 14227767348) (lf 1071978771601277016) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1130484879725854732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 125909316706469) (lf 7231871349203642138632) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 1071978767172091926) (lf 3162443) (lf 3162443))) (node (node (lf 981870491076804746) (lf 819749694074175532) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042021443) (lf 138001461231642) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040943791) (lf 6124994649384040972300) (lf 16040943791) (lf 16040943791)) (node (lf 3441021) (lf 882806692772347936) (lf 3441021) (lf 3441021))) (node (node (lf 12013887651) (lf 1035953265466703924) (lf 12013887651) (lf 12013887651)) (node (lf 1810573) (lf 1130500274902138922) (lf 1810573) (lf 1810573)) (node (lf 1121531563521802424) (lf 7305793435686459179020) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1053936879865249836) (lf 882806693175001126) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480523) (lf 8560181054193896308774) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 100061330079798) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981901281160872082) (lf 1130534360165761072) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195139) (lf 828747003763834900) (lf 3195139) (lf 3195139))) (node (node (lf 80999653353768227677749252) (lf 1053928081825677340) (lf 1044943977549987910) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 1810589) (lf 999876092217098248) (lf 1810589) (lf 1810589)) (node (lf 3309867) (lf 8560009908611962896406) (lf 3309867) (lf 3309867))) (node (node (lf 10256777044239291965446) (lf 15301640250) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372703) (lf 138003608600588) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 6494019610548032061466) (lf 3490139) (lf 3490139))) (node (node (lf 6936696433977169445004) (lf 1116987273641639980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687899719) (lf 138001461280800) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 6493974566855176880140) (lf 2056439) (lf 2056439)) (node (lf 85771235688476) (lf 828753601907441700) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 7158066364012550996100) (lf 128652189450326) (lf 1044936280029069354) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1116998268757737530) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 138001864179780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 8560027921910960783380) (lf 3293449) (lf 3293449))) (node (node (lf 647215) (lf 8486457122796149047324) (lf 972886383914582086) (lf 647215)) (node (lf 12953460909) (lf 1130488177992351752) (lf 12953460909) (lf 12953460909)) (node (lf 7181492323) (lf 999881589775319048) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 7453250300183650320406) (lf 3424567) (lf 3424567))) (node (node (lf 14563942549) (lf 15435874376) (lf 14563942549) (lf 14563942549)) (node (lf 106115691323553) (lf 1103500665894404116) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093924) (lf 999906878543134728) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539303) (lf 7453376403172240179226) (lf 3539303) (lf 3539303))) (node (node (lf 14966579355) (lf 5771837492) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 134702926430244) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 828753600296828940) (lf 2007269) (lf 2007269)) (node (lf 1138740) (lf 909828290805055524) (lf 1138740) (lf 1138740)))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 891817191635730480) (lf 10000375941)) (node (lf 24741897609229) (lf 105558888218688) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385289) (lf 909835984232333382) (lf 5973385289) (lf 5973385289)) (node (lf 3293461) (lf 7453277320681902964756) (lf 3293461) (lf 3293461))) (node (node (lf 1812111379) (lf 11543314476) (lf 8560262135479863541828) (lf 1812111379)) (node (lf 30239992635415) (lf 1130512367248523272) (lf 30239992635415) (lf 30239992635415)) (node (lf 59930162520101) (lf 7969714090555602108424) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457347) (lf 122058542596118) (lf 3457347) (lf 3457347))) (node (node (lf 32437539397651) (lf 128657491050586) (lf 32437539397651) (lf 32437539397651)) (node (lf 97322144410151951708749891) (lf 138003608682518) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315742821) (lf 6272559594774731063308) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 7231871362397781671968) (lf 3375481) (lf 3375481))) (node (node (lf 2885984291) (lf 116554004594740) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 138001058676774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136356019617974) (lf 7305703363693911605260) (lf 136356019617974) (lf 136356019617974)) (node (lf 15301959780) (lf 8560262117887677497380) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 1188959098322862084) (lf 85766739230748) (lf 107764891713604) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 116554004594760) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956933029675162) (lf 1103509466550960216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 8781541973183208931348) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 15435874356) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1130491476795719692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099004218327990436) (lf 8560036922513145774088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 828750302701420570) (lf 3342667) (lf 3342667))) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 909811794976522266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927409) (lf 7453160222693544607756) (lf 16040927409) (lf 16040927409)) (node (lf 3359103) (lf 1044936279357980704) (lf 3359103) (lf 3359103))) (node (node (lf 55528894341157) (lf 864791188308705334) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1103489672254357546) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 7453376395475658784780) (lf 2056411) (lf 2056411)) (node (lf 116557292929076) (lf 122058140074022) (lf 116557292929076) (lf 116557292929076))))) (node (node (node (node (lf 1335429) (lf 126452897726536) (lf 8781559997477323096102) (lf 1335429)) (node (lf 127005875298467) (lf 8412670160794827784246) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632900) (lf 134703463465030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3260675) (lf 7453178241490100633620) (lf 3260675) (lf 3260675))) (node (node (lf 95118293049477) (lf 864776896133988380) (lf 1044946176573243466) (lf 95118293049477)) (node (lf 12819226791) (lf 1117012562409111638) (lf 12819226791) (lf 12819226791)) (node (lf 1826974) (lf 7453151213295266594824) (lf 1826974) (lf 1826974)) (node (lf 3211569) (lf 7453223278585886048278) (lf 3211569) (lf 3211569))) (node (node (lf 819742003734659206) (lf 12885491776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935485086) (lf 1130488178797658132) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076843046387410583718) (lf 1044936277747367944) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 7231916395095520575514) (lf 3408225) (lf 3408225))) (node (node (lf 8117414155484147122316) (lf 9150620983040286703660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 1103492970118201376) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056419) (lf 7305631306099873546252) (lf 2056419) (lf 2056419)) (node (lf 981870490002604060) (lf 828755800930730020) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 2483101701) (lf 1035947770391609434) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 96218878664867) (lf 981901273039798330) (lf 96218878664867) (lf 96218878664867)) (node (lf 47834326425623) (lf 138002266832970) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7231871355800711905300) (lf 3260685) (lf 3260685))) (node (node (lf 1302663) (lf 1026906483659030556) (lf 972888582937837642) (lf 1302663)) (node (lf 3557187619) (lf 1130493675550572552) (lf 3557187619) (lf 3557187619)) (node (lf 15772459235) (lf 828747002958528520) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 7453277321781414592534) (lf 3391803) (lf 3391803))) (node (node (lf 12416458889) (lf 119860995244116) (lf 12416458889) (lf 12416458889)) (node (lf 106115288670369) (lf 1130491477466808342) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030211084331) (lf 7969885227341442498568) (lf 61030211084331) (lf 61030211084331)) (node (lf 3162479) (lf 999910178286026778) (lf 3162479) (lf 3162479))) (node (node (lf 8191210140627843104918) (lf 954868679756480564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745221) (lf 1103490771363348516) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147495) (lf 7453232280287582666764) (lf 8121147495) (lf 8121147495)) (node (lf 1138746) (lf 891817190830424100) (lf 1138746) (lf 1138746)))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 7453367408067613327408) (lf 13221666949)) (node (lf 59926672416781) (lf 1116998268757803072) (lf 59926672416781) (lf 59926672416781)) (node (lf 12691900403601495457864) (lf 1103509465343000646) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277079) (lf 882806691967041556) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 125355869110316) (lf 999910181238816838) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1130522262853320712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 59930162274341) (lf 6272631650169745866760) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293509) (lf 8781532967083465801750) (lf 3293509) (lf 3293509))) (node (node (lf 50031738707987) (lf 136354743648356) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 1103472078994309146) (lf 15235326147) (lf 15235326147)) (node (lf 7449960551) (lf 7231790286609372577804) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 7305676353091263610912) (lf 3473785) (lf 3473785))) (node (node (lf 6644129827) (lf 1117009263874179124) (lf 6644129827) (lf 6644129827)) (node (lf 129207314768067) (lf 1130512369261789222) (lf 129207314768067) (lf 129207314768067)) (node (lf 1693419988264583256) (lf 104465953816588) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 15436177510) (lf 7453250308979743342630) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1188989885118226438) (lf 1116978477548339228) (lf 14899724472) (lf 1188989885118226438)) (node (lf 846771849111306380) (lf 125351037157448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810525) (lf 5534653800828964536328) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 8781559987581718446100) (lf 3227941) (lf 3227941))) (node (node (lf 10182981059645083369476) (lf 12214403126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 1130500272888872972) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616135) (lf 855777396815904776) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 7453205266386399789082) (lf 3391829) (lf 3391829))) (node (node (lf 10478164982626875817996) (lf 1116987273641410604) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182403) (lf 138003608715290) (lf 125908377182403) (lf 125908377182403)) (node (lf 974947) (lf 6051225687487578062860) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 7305793446681575456800) (lf 3473791) (lf 3473791))) (node (node (lf 125905692565667) (lf 1026920777309962294) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 1103492970789290026) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 7969903243938975268876) (lf 2056413) (lf 2056413)) (node (lf 954863185889493046) (lf 909831589474156582) (lf 954863185889493046) (lf 954863185889493046))))) (node (node (node (node (lf 1335431) (lf 1026937272601968724) (lf 1071978768245833766) (lf 1335431)) (node (lf 1035927981061849222) (lf 1026920777310191670) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307530437) (lf 138002266783818) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 828750302298767380) (lf 3449251) (lf 3449251))) (node (node (lf 774704907278172292) (lf 9150449837458353291292) (lf 127558248497256) (lf 774704907278172292)) (node (lf 1450033) (lf 9150639022727563657306) (lf 1450033) (lf 1450033)) (node (lf 193520221224992) (lf 6124994647185017716744) (lf 193520221224992) (lf 193520221224992)) (node (lf 3375413) (lf 855775198732140566) (lf 3375413) (lf 3375413))) (node (node (lf 10805764233) (lf 125357211287616) (lf 10805764233) (lf 10805764233)) (node (lf 21475369008) (lf 1103473178103300116) (lf 21475369008) (lf 21475369008)) (node (lf 66527500755045) (lf 909831587460890632) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 891813891624452122) (lf 3375461) (lf 3375461))) (node (node (lf 2214846487) (lf 100060390408244) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 1103509462792863776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 6493992581253686394892) (lf 1859763) (lf 1859763)) (node (lf 1053928084040663068) (lf 7969759141945038684196) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 4630618117) (lf 1053967666459263076) (lf 8560199070791429079082) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 136347495612474) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104419557713690646) (lf 138004682752110) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3244303) (lf 6494019607249497178132) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 8412697168098940895260) (lf 1044953873557291096) (lf 1140957193)) (node (lf 12282388627) (lf 1130496974085505032) (lf 12282388627) (lf 12282388627)) (node (lf 15504007363) (lf 7453178234893030866952) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 891813891356016662) (lf 3522875) (lf 3522875))) (node (node (lf 828750302433935496) (lf 136353669906516) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194036617376) (lf 134702523662358) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13355938164705535475786) (lf 999910177078067208) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3482023) (lf 6125057710773940551712) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976808796176) (lf 1035933474257109044) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12101532535098123534404) (lf 1103500666968145956) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 974935) (lf 828755799320117260) (lf 974935) (lf 974935)) (node (lf 14228185172) (lf 7453367401470543560740) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 188423) (lf 6715389547731715719196) (lf 7453376415266868084784) (lf 188423)) (node (lf 103915728511147) (lf 8486457142587358347328) (lf 103915728511147) (lf 103915728511147)) (node (lf 51133398212635) (lf 134705074225226) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 1071957876316946452) (lf 3195163) (lf 3195163))) (node (node (lf 10403111059) (lf 12214255668) (lf 1044957172629045318) (lf 10403111059)) (node (lf 135802102669463) (lf 1130531058946473992) (lf 135802102669463) (lf 135802102669463)) (node (lf 107598678076771388835266596) (lf 6272640657369000624136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 7969903249436533407766) (lf 3293511) (lf 3293511))) (node (node (lf 120407060603027) (lf 819749693805723692) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 1130496975293464602) (lf 15235375299) (lf 15235375299)) (node (lf 7449927759) (lf 999880490532110348) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 7305703374689027883040) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 136347495612468) (lf 15235063971) (lf 15235063971)) (node (lf 1663117) (lf 1103500667102363686) (lf 1663117) (lf 1663117)) (node (lf 136905775325369) (lf 1071957875780075532) (lf 136905775325369) (lf 136905775325369)) (node (lf 16644137080) (lf 7305703377987562766374) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 221195) (lf 7822239228152575868956) (lf 909834889216999492) (lf 221195)) (node (lf 3288719399) (lf 1117018059967332424) (lf 3288719399) (lf 3288719399)) (node (lf 761941) (lf 6272523563778688778248) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 7305604289999667413014) (lf 3227943) (lf 3227943))) (node (node (lf 10537312389) (lf 125356540198966) (lf 10537312389) (lf 10537312389)) (node (lf 172627285393434) (lf 138001461116940) (lf 172627285393434) (lf 172627285393434)) (node (lf 61029808136231) (lf 828759097586614280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7305649328194964455450) (lf 3359063) (lf 3359063))) (node (node (lf 86322065875085) (lf 954857684640268332) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 1103472079396962336) (lf 125908377182341) (lf 125908377182341)) (node (lf 811059) (lf 855768600991186956) (lf 811059) (lf 811059)) (node (lf 1105931) (lf 8781532972581023940640) (lf 1105931) (lf 1105931))) (node (node (lf 1026915284114751620) (lf 864791188845625398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151171) (lf 1130531061228175402) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 1071978766501003276) (lf 1810621) (lf 1810621)) (node (lf 1035927979182309430) (lf 7305793449980110340134) (lf 1035927979182309430) (lf 1035927979182309430)))))))
set_option maxRecDepth 524288 in
private def p30437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e06480c7156549062d582c522ea175291fd1a90192031c5c28137157d47a68d481ad2302036459091c102d60a048eb8af50076023c319d1e90c6548f60cf81a116a948ee34491e9a3d20a92579c24915e548e601a806ea46f166c2c781a723760bac18d52358ebe18ca8c9d193054948ce1669198a46317bc2f68b5d16e613fc89d8b6ca213160c2fa91090e8118963128606a24b449455951ab8b0646ac38f522f80a2027a916d20d17f548ae040806103a24844117867d24531d7c344522780c24842912cbdd15a648440639138a44706740b780b10122488631d875d0c61487e0618253054948760428047013d31462fc85f7008e01240cb461d87de0fc462840058cf61a0c306861d0c4e1b7c002521b8c7e02c290cc0b10c7618fc30686150c4e1b74002c00500e5485e33d9210a42b1a0c38986de97af01840318bd6a4272e748ce8c26a4230744108520f8bf2166c2c782eb06820c4a906c5ef0931482e1498244a40f475c5c351978bde17b41f783f11807302c89d8c088c23021c8cb43a5874a473c8d483150c222fac18a83a50c220a5c2fc8c030682481418b4c0398060c541d28611239e0a5c0d3920715f50006037800102154826025911ca40f01a412580bd0bda022c3f4853d183d47fe31991e98ebe1a5a601c315074a18446014bb5811602f2308d1cf23520a5c03485ef0bda0b648dd831b043602cc0cd81b5005a072c0ec83d9176a303402f8bfb18c21844124824b15e50e9614b8069074a07648f491ff240b06d461346198c3202c2901c74d0ca9480632a874d0c7d186630c8640a3ff0a5c0428069017947f630e869ca3f706845a74005800a0e6a8fcc07f01022d7a1d2c297010a01a41d280bca3ef2d7c0d08b3ca3eb02140c2918ea3e71d7432851f180be00dc062919180de02c48c88626874b0a5c1d281b500d247a461351eb852e01a48f4c2d904352ee639c86628c230a1404083ef0a7a08bc34486110c7a02c40648b9c976b06d40d88b4e874b17e414b808523d209c4034831523d60b6410b91ed074a47bc5f543a5a3da00b400b85ed0b2e161c47883e500f20e9449884ef176a07bc4aa4bb5976a2adc1d78bb8a3df08a42ab8910a3db17b446d855711b147ae0168297010a47a42f785ed063606d41ec85f904e22fec63085ed0a7a236c5e08249181947a62f681e10489479e19591e585b20c4a8f1c06523c3011c03c51d5859a0c748ea51dfa37e02f230cc6190cae042a8cac27f00c202c48ca863f063a1854189867f059a083a8eec31d23b70b3418951b1a36219ea8ecc1a10215475e0bd91c0a3ab0a8c89b820ea3a71d7433d51d18ebe197a8e7c5f90bda473613a827901120a4c8e451cb84f247260ed82448db31d7436c46eb8ebe18f2003c15b0cbe198c30886190c7a1bac05880070791471e0d3828d238b0cbc18b51c38bf217dc2f68085010e06543cf82290f1947062f78165810e05928dfc59b0b1e019c03482eb231946f619582b0a377069c1968316a37306b48c051b78cae1ce434051b5821601bc8d9c65123631d7431351af8ebe19228d6c2d9063546ae3b88740a35317b4102c0890409469e04583d8a34b187434151a38ee61cce3b28732a3430a3405e519f8d0602c430e8642a32f17bc8cb4205852609020fec1fd002e08128cec2db065a0c4a8cdc087232d46660e8820ea32f037c0b451958546464e058869523231d7431d518f809e027a8c6c0b701720c6a8c5c1d90435462600c802d03f5461e026911ca30b16f48c1c6050c4b1dbc31287618ec217d28c0c5ef22ff021c0b4517d836a126287ec5b521f90c568b58c7286270c5405d83128d670a6c2b546238c461aca8add15b0d69078e0f181e50b4545ee2d682f70bcd45e618385b10c0105d60a98174a2ef16d430351758ea21a863b286a08c3f1d4c30f86c7063d45ce2e1838f087545c62d682f50bcd45be2e585ad05e6179a310c71b0c421b2419051538b5a454a8b6c1df005d45ae0da84968d87189436151698b82181a355c7710d55459e2468600a2cb12243005163893a1bdc3b28716a2c306f4190515f8202064a351c6a30642187c363515d8ede456e3b8869ea2b30b1c896c5f5225a1a8a2ebc5a50bad455e2489155890e18023a2c7450b051be63aa86f88e0f1dc438351538a56178a8a8c61f0d5e0b528a7c43b0dea1bfe3b886fea29b1d54351514b855a02f2888c5970b1244428a4c3070c01451e149823ca28b12748a1c7530eaa1c62275c5af09d545062e082d2a27f16a422283f7082d37ae6f5825320b144f60ed8263047944ee045835907b144e615291378cf644d63ae8694a26706cc24951318e72195a897c5f50e4644b63aa876683bf07740ef85a2a25701ac1d15129811617b41ec51278b9217a2892c45d22362b6a891c0b7039117ae2d685eaa24302ec0e4511f80d60d441d2511d80ca01e288dc1a9092944662cc858b222f123c88ac3090c01444e2cc858b22230c1c887c48f0c014436230910b8bea1c1c884c7710ec1441e14a8240a20b078411e51038b4a175426d91018ea21c863b28720a1ff11e423150fd8baa181487dc74f21f31dc43b750f78b4a16ec2eb50f5880e102401750f385720bf2878c1e10522088a877c47907fa1182527c44b08aa293a876c44b08aa283a875ca690892295a2e9c5a50ba5) (ReplayFast.packedGroup 6 0x18ac037803907ca312a320c16b036a05b40b78c0d161e2cc413f82a3048e2bba10ac215059a06d49338c26842b4af40cd85590c822d845b1832b042919060cd8559018a017403f80d3253e4a2c328865702d605bc3ae8739042a189c320868116b22ea41958afa96b301745ac4afb95f649ec5d652a7855e0cf25e3c31d178e0b341899248a4a702ec05985ed039607449295249a57a06e40849273036d2f1e18e8215259d2d6601b806e842b031495e819b0ab208545b08bc716b24a9c5af828323692f1e06292bd033602ec02e85ed039a46d400082870e262df43418bc6842b066c2ac92d1018a017494f86510eba189c10a924915ed1566062827f2369085602e819b253e195c39c86810ca21d7431380c5017617b410a91b500de0a1c00180370ab22f1e10984f30ad5156660092a7178d085602e819b253e195c39c868d0d02190403f80c5017617b40e882830162085427982b10ad6091c11792bb0ab206d461f4ba9833602ec2f68ba903a20a0c0588215232e13cc2b58c0ea5a301740cd92d1253e19443ae86270cae1ce434080c5033602ec02e85ed236a01bc13f8283050e000c01b8ba904264ac4279856b18014b4606292bd033602ec8da827f05062d849588b5ea59f2f840da8bd0a59b09f460252cb817617b41f683ef18aa31cc964c50f0ad54b1e02e87a8a5874b0c2ba52c58a7a2fb2961c50f18614b06279821ca57f02ec2f685090ad546d602e80010e261a0c107800b000646d2000c05d0c5e196400052bd835a06bc61d52bb8506074404085ed0c821a04058821509e615642b58c72a24b0a3489252b98e261a3a5d4c5ed17522f9c8e4c08923914ade16d9266a54f076c95352b583fa0804959c1db04e91b8636086e0a56302142f682610481488691080b0a55f014413292ad83b607ea955c63d01614aa60449274a54f17b4044825d0485494692881bea54b0abc13a51eb83b247aa58bc055162d4a8e02e80bf011e01c4950d24f0c694a7e069810aa53b11e41fe8462a31701a48c5529b835a4a661468316a52f027413b52658b4a499294ad18101b20662949c0870bf217dc2f7801500aa01440b3816903460662948c28904894a3e2bd8606a4eb17b493a528d8ee61ade3b286b6a5170174062819f037e042c901866ea5131ce4346528780ca012403c528580d64a0e1a883a2a5031a3c93fc7130c7149f613582b0a4f70214135922ea4f3471c5b052778ea61b1a93ac1e105220912939c5ef092149c6145821aa4df1754936c5f50ea21d943b1526b802a011c0cc8166a4d3046c08c833aa3170a2c8c5526786560c4a932c5b50ba9498e3b987098eca1c22930c5550ae91d4e3aa8752a4bf190c058525d8c222d8a2c3c5ed1226251c2df86070ee61d9435b85868def1d9437b525b8b560ad4163525587b230da929c24517d944d6343913505451b0e1958b628d6b0c7c36186b4a49716fc30351ed856a0b1289ccc3707de30fa892c1ad06351ea61dd803900e51e9628f91028c2306ac308476f85720bfa2c3c2ff056a23c20aac7710ede45da054c29f0bde165c2c785ed015244e418a83a50502232c46a88db0f521e948f692530ab6144c46e851d0b4a16d429388d70a9e12ac2c38155118e169415a82ff0d6a1dc43a785d482ab05548c980c701924492921cb5f0a7a2dca2c3c5ef11aa232c8df85f90bee161c2cc8079002a0124023804d118e46e42178197056a2344422848307f2442291fc15516ed44e614d9139062e02a42fc829f0682463c613523d802644728c7c5ef223544e6054920498db09f413f8bc8963706c416d831a95d703648dc40a9853e02a4925829b237617e42fb923f23ee06b40d881b515d6064c080813511a223742288c6c962f07640fd4aeb908a02cc5758aef161e2ddc0b78b9c95df02cc8c74aeb8bee161c2cc8ae7013e48740298141085e116a573caef162e2b9c0b68aea962f05cc0b78b1695df2c6c5aa817115dd02a62fc85f70b0e1664054829b237648f409e8131085647dc0d68193243a211489c80c301922bba8f4c5ab23d144e68d488d12272231c0778b20a47f0bdc17a8312a47b02a414d91bb23ee490c0da91a917f644e614d827f00c217b42b584f3227248428fbc31b05e20c5a054c0a9026e48fc05491f70336460401580870bde184491e8315235217b48ce853d07b2491e5cc819f169548f62f688daa3ef04dc0928b34a3d30ad492340a98bda236c91f831504fe081c03091a90bde165c2c785ed015249548ce4b35a47a2cd40ce8b36a33b066c5c2819d033e2d7c3088b3c815348fc05480a3062a46a48ce925b23d247da92dc27f040e01842f785970b1e17b492ac53d23da13cc912c51b2276489291fc31504fe081c03085ef0b2e163c2f691ed11b61ea428d855b2276464c92a923f019204dc29e8b988dd708bc05886eb0d112e963ae868695e72e945798af4a49300cc03746158bde17b45fc913b17e518360308281016218fc30a867f0c76183434a9248a32b022414985ed0482091412381cb232949269249198a4b3074427f8214a4af1d3433f5255818e48fc29e8ad2a4a7165c2c791ed0a56144a5d2c25304962e92928c66f249f1d34315524d8bde17b4569913b159d48e60309238a4970e942f7849117c149261668313063a0a9a923c2c522b60bfa922c7710d69)) (q (ReplayFast.packedGroup 6 0x67460691c71739312e12583c6987f091401683d897e7022c0a885ed17e62fea1e3c033012508b606280c7187e2e620abc07f02a201742f785ed02ae0f1c045913b14860f6462a8bfb06a6312c01c83af07be2c3c05f8bc104f60a3c14c8c0d17c2092c0e8822d00e63006927868a878f3004630815700fe05442b8856d181a30246388bfb078e47ec03387b701790f1e13e80c70bda15ac279805d18b231545898be103a248445e3867f078e1d34345823498b3031c1f6869c8d371a6c8cc4c278656309a57bc0c7017e2bda5e0c5ef0bda2f0261fd1c7181530262f6808917e7091400f8b1b811202f20abc15302ae2c6c5f98c01853630ea5f9cb4f02a230ec18d8317059a0c749458b9d2376309a5e0c08b07b2008405e4b7d849202a258dcc3b05362c6c6134b31853602f2594c089052a02f2521c0890bda0a54122802d0bde0f62320c5970b1e17b40449275052a15ac2b685168a1f2c4c2b88c0882a32ca40a8450d87be2c3a10ac0c7249105460a880c7018a08545c3850d23ce2e2a286d13702a3085495e80bb0bde17b40a8850d16da44ec5898c688a1b49cc10a92a90a1e2fcc05d815116620c54142850d23ce2faa287cbf3042a14340a886410a1e4af495491f9033601740588b7d23ce0c546008bc10bda17bc89d92bd042a4aa48fc819b00ba02c431e875f0dd2143c52183cf183d290e05b8a429803054460c4bc1842a4aa45f54b7d8c7a1d7c37491f90bde17b45f683cd987e30c489d83cd186d191632280b08a1f2ca42874b31948a0a146188b13187d29169548bec94870d0c1d146158c2a0fbc600450fa4e6054495e8215255247e40cd805d17f6190452181b7148a0c5414280b10c7618fc3ae874d0cda19542878b4f23ba2e72287d2bd042a4aa48fc81510c82066c02e8bfb148606dc5228315050a02c431e875f0d1217bc2f6816b02a6143c62a4a458a1a085495e81b723ce054405d8b131831290e0d88c3a8c8317bc2f68c5525961902287cb9d227605b40b78c6116622c3c29e8aef048e08c20a8d2bd042a4aa48fc819b00ba2fcc62c815116fa2d7c9218285016105465f98215255217bc2f68b2917820544522850f036a2fb461f8c5d0a7a30da287c5ef16522f042f68151148a4aec5f983830a1a4af42cb858f036e0c542ab91e5148505469398b29257631645f992bd042a4aa48fc819b00ba054492a80b082a30544594929e82a32ca40a8850e97832f0495d8c5917e64af410a92a923f2066c02e92bf016249540da92c197da0a1461f5255842a4aa495e81b724aa0c5295fc5ef09224a7e31f874d0caa18ec3ae866d2576143410a92bd033601740db91e717164afc8eec1bf23ba4a7a95fcb4f257704240d88b0698bb4af410a92a923f231640cd805d17e630fc5f68285016202ec05b80b30bde17b41ec8c5d06a630ba5e0c14f0a1e2ca60dc8bc08a1f143c0da8b28a4ab0a145fd4b298a1e14345a182148a1f05ac62c8bf30a1a4af410a92a923f2066c02e8bed187e2e3c142816d02de02c45948aff0c7a49ec577875f1762091c30786890a1d490e62c8bf3042a4af405d80b7016617bc2f68c6907b231741a98b6aa433017408651e58ae61442634c21525524af4633c58724862df21e7c53d079d317631f874d0dba0d0c016805d075e4b041cd4c5997e60fc4621d27318e52fce2b8850c97832bec61d81a717392d0e8f38c268a1b143460281b518192c4e2f692c88d3b0ed402e92188c8344ec630450f842a4aa45f692bd23f202cc02e85ef0bda00dc0e7800f045e0d0c29e92548a1b4af410a92a923f2066c05d80b700ba17e428783a50aea30ac34e827104ea07641ef821d04361434166861d016218fc3a68b670c822c1a30ec61d18ba0fb46344b07987606cc5a1469d842a4aa434e805d006e01bc315874d0d320a941248bec8d3b085493980bb016e47945e0450fa57a085495491f9033602ec02e85ed0ad64afc287869d17e609f41258b13036a31c45878b0707be189c630875d25962ffe31d80b096271a745f9824b042a4afc05d85ed0ad6143c95e92a923f2066c02e8c43160e31645ff8b1307da0f7c6334c438d3a2fcc125827d042a4afc05d85ed0ad64af495491f903360174313875d0c7602c496183ed15fe0f7c61b4b0780ba01dc96383b518860f945834bf3842a4aa45fd81b517d91a7610a80bb0bda15ac28792bd255247e40cd805d0bf24aec13a83df0d3a2fec5f98bf9036a0fb461591928d3b08542fc92a9257609d41ef827d259e06d434e52cf842a02ec2f6856b0a1e4af495491f90336017462a8c6107da464a95dc215255202a4615869d842a02ec2f6856b0a1e4afc02e8c3d18620ed4152869d00ee1c4c31751e583b2087429381fc98574b345f64bffa5522ffc13e80b10c761d7434a82a7187a0c748f28c2aa4ff47e45af81d1178d49262b88c04975b30fc1438bd0842b08540d88bad1875467e27f9210879b14f41e65137818a2e3a10acbad042a2d3a5e3d19f04212eb610a81b3036a2d0a34dd137054d085605d8109042a2bec34d4ba9855e46a257dc1a9036a2e3a3a1c7650e86160a34dcc3b246e2e7232bd27f0d05190632a929e842b49240da8bc717c206d410a86410ce21ce434d8c0d018a09fc1534641833603140df8215036a4af402e8b7702de190434c874d161e) (ReplayFast.packedGroup 6 0x18448e08169246e0bac0b5802901960cac122850d05c118368ee815104f60c5c0ab8b5d04fe1b0c5b0450f8a1e47740ab85870c1a156c18a460d8bde1ba4043815102d2007459891dc8a1f1ba48ee87a90526143c040808317f1143e0ab85870db2477437487a905260a6c34d831500ba02c431d875d0c4e143c29e860d17b91ea62f7808702a205a40658029238205ac30891dd00ba17b418b831b246e091418e82cd05c20204058863b0c7e1d743a6866d0caa06fc0858b368dd31b648ee815716c22dcc5ae86e907de31a45bb46e982ae2dcc04191dd02a2017405891950c7e0f345af874d053619fc919831a8db347740ab81510b36163c146831706360cac92e82ea87b30fb45898c30879f05a401583d880e717b42f7913b02ae054402e8a4318aa00ac1a9918116d62d845b68b5d16be00e41d780c700e6189c3ae867b242213ec1e7469d848e0a9234dcc0b17ce14f46074643810e02f230ac151018a031c9038af68a1f17bc043815102d20364590923917910f3e2b68b7a845b17bc11643cd82ae319a170cb3d25162e12116c08702d2007405e42158db2189a0abc1510bde17b40ab82e1018a031c10a83cd15ee2e1c04283df045a0f3c5e58314879f0a6c8dd91de879b085417080c5171508561e6815705c202fc10a85ef0bda2bfc62183df178230da1e6c2e1018e301417080bf184d085610a82e182ae054417083cd015e47742878315074a0f3c1f88b990dd21852287d1dd079a0b840ab81510bde155414d831706360c74166850f0d3a02bc6348c0d0c822f82287c55502a2190c6348bfa879f465c60743cd85c2055c41c83cd0d360c541d2850f079e1ba602e806d0bde165c2c785ed121a253c2ab82290a7a48944a6469b879a055c0a885ef05361a6c34ec0690f9202f234dc3cd05c21a6c2aa8c6917c11a6e41c83cf04fa05441e6868385360c6c1668317063a190602e869a879f05441e68b9924590f36170815700fe01742f785ed15ea0f3c9548c2b016218f43af86e90c821a0c1e686830c822bd403f805d10720b841e792a9185602c431e875f0dd218ec3ae863102ae310c5a18c3707be312c57f4683948a0f3a320caf500fe0b841e792a9185617b414c856b162613cc2848c310d3a30f21e7caf502ae01fc02e85ef0bda19045d680b10c7a18fc3af874d0dd219fc3d4868318622f44621913b186e48441e784f3068e447c6174b0b80ba01ba341c7a915ea01fc02e8641175a20e46188bd117da01ac1d380890bda13cc34147a995ea01fc02e8641175a02c431f874d0cfe1ea45e8919f18851ea63208bad15ea20e403f805d0bda2f445f68c43011213fc341cbc70396090c12391928c832bd4170807f00ba190458592cd016218ec3ae862718622f440e88683223e15b461787a918792c2e0a8864317d92bd60ce8c5d1875190632082e1259a01fc02e80b117a218fc3a6867f00ba484427d856d187919061c1864117d920e6170815702a217bc2f68af51616303c59a883917972e645f38bc18a7a253a5ccc29318112cd61d28bcb181e17bc2cb858f070613fc28d894c96172bd4170855518d2303257ac2e1180920e62f785ed180518761208bec8a1f2eb45f983148a1b31b41418bca85c3055c0a885ef0bda0a7c286806905160b8430e850f188602f42ad88388c3b0a2c1c18bc10ae21872170c50d051605441708b35238e20de8c78c3a85c3143414592a900d20a7c0ab814b02a217e42fb85ef0bda20dc5f591c7062e0c6c18e82cd05c2143c18a8af5178202f40428839032a14f43cb8b9902de2c2a57ac151170a2cf406980bd251602140b78af497d720dc286828b00d20a7c0ab81510a1e310c5e08beb017920de28692a902a217bc60c8571093220da60cc50d05164aa40ab807f02a201742b892c1016218f43af86e917da310c5e08b43186d2fae8948c3696870d2c1e7483796862fea286d1dd051a054418b832b237e055c2f785ed0a1a2f042b880bd17ba0c5404488390a7a2f22286d1dd02ae15c418a828d02a20c5c19591bf0bde17b42868c192276307c05e8089107214f45f5450da3ba0a340a88317065646fc0ab85ef0b2e163c1c1850d062a146c27f8837017943f62d290fc9717054414683170656471c5c551e5850646628eec151226f17bc24c8c3aa25317bc2f68089258a20e2639c6db18e31d7c3744b1b85122c6a613caff184e2fb2634cc430536054418b85ef0bf2446c8fb834098c302c4900810c98bb17bc88d8b8e966b052c0ce8b35171e0b8418d4c59851a2f0262ac5ef22512fce1408287179514362cb858f0bda1432589c29916251a0e02e84f3178d1436147856b0ade145a0abc50d02ad190e14a8c088a1b17bc0a8849882af17bc2f681570d0644ec62a86430a1a30ec5a191fb033a484a5a1cc7316860a141f8807f00ba074427f8bc68a1b02fc286464382ae31cc2f685ef0d0644ec62a83f117f62fcc3218c3a97e72fec34180c717e60a2460646838d0603140638b9d181a471c61d4c2785124ac2341c15718e631841f78c3b0c862fec29e868316872f845a183a48d07055c639864317f601fc0a585ed0d063034306923f12251a0e0a8828d184e0c5a321c07f02a201742f6808924ea0a4c8d48be1048a0c6c18b8247050e072c166831d041e1a0c33d87130eba190c34a80b10546))) (q (q (ReplayFast.packedGroup 6 0x10b62d8842c885316c4214442f8b6210ba2a5c5ed0a95151e2f685468bcb16b42f245e98b5a17a22f3c5ad0bcd058e043816282c3021c0b04167810e059a23ac5ef08e90e9e03583a682d30f140b443cd81120f3255bc07324992ace2e49152955f0d648954aab80d243c2552c07315c529160398ad6948701cc569494d80e62b3a41cc073159520de0398ac08fab01cc55f47a980e62aea377c073156d1ba60398ab28dbb01cc555468780e62a9233dc073155d19760398ade816302c47fb90510dba3dc4793903118661ba468f86491cc2046c8394649819206740e8807f04fe0184067816d006a48e431386290eba1d7c305865d0cf61a1c324800f0d36056c9089199045e03d4258840305f61714126847f22111ba609290728dbb0484839406fa4a201ba315c68b0e9a18ac0c846d9992e05c4645469b80fe033c0b681588d2b130c01746938e7e1a4a347ce5b0323031c91c418f832217fc0c746898d1205bc0b68d5a8d1336640b88e268cff049479040b181623fdc8288f27206209fc03f81d10caa3dc406491e31bc6092c0b7822f0d1e1c4c31c808f0076398409890728cbf48247dc4655826e41ca328d135045d18f609b90288c3b04c470b4611826e3c82058c61d1fee414479390311a3e3b2c05881d104fe018461986110c2b034c0d0807f0c4e1d743288687243208bc12690ef08f2442a308c0c700de00e41f290a68163031c0e8807f04fe02c40b58615010a091c124922f1f710ea603086110752189c279875d242d184603780392506429a058c0d3034201fc030815b0cc2197c3a6875f0c56195433f863d00de01dc90c8211016200e41c584f30c211a0e0968e608cc70d0c1c9864d89e6417c31fc06b075118767fb90511e4e40c468f8de304fe01fc0e880c70496185691d822e8c23429c88f90ac8b3706a424b450fa512198a0b4c0790b36163c0b486110a1d05a603c828d02d2499c03c9205063505a603c828d0b36163c30a82eb03620c5c5d4861502d201e42c7859b05d646fc03c81b103970a340e5416980f2163c2cd861505d606c4906816900f2471c146858f0b36185417581b1062e18fc5ce85f90bee06545fd861d161d18fe03c858f0b36185417581b1237e468231dc6c10ddd18760b782af23861e1230ac079051a0cac18b80b3036a185403c828d06560c5c05b861d23c201e4146832b056217e490482768c3b01e4146832b062e06d43064615879a005c88e860d80e62b6a170c75d0cb901e6609807305c201e22c3c0cd02150f6604381af01790f362f69290836f01cc562407980f201cc563911d0092021c2fc85f70bde49aa03cc07916cd05a62b88c6680f3304c1e681b7255247e403480730bf217b40b48ac7186e30145f683d9188614f403c80490096011c628827115e62b9c43343d9980a2e3c064819d00e62b1c9548c2b0bda0a6458983d91862018c1a580b10c7e1d3436e856b0ada13cc61e839b075a461c61743a38226039a0b4c1b700d201cc2cb858f051615c456383a30ae605a21d1c07900320e8a0b4c51102d208720dbc1b716cd0f3e0449106836f20dc0db43cd80e60b8609b8ac6836f06dc61b807f171e06741e69139182630145c780c917a2018413f80b10c7a1d7c3448c4300e62b1c03282e100f22fb400983ce85c309fc0398ac70bf217dc0e8853d045e091c1258aff05c248721e7c0650bf217b49048079002e011c13c8242879b30145c780c917a209fc0308073158e17b461d92091762073490680b3017615ac27982110cf61d7434a82a5048e092430e422d811217e42f691cb0481072e04280bc836f2d9c89b80bb016601cc2f68ac7036e072c5f641b78ae244e46218bad226e2f449298c3700e62b1c0cd80b70a7a08b40db8afb23c201840398ac700fe2bfc06080b10c7a1d7c3448079045e012c1278bb0836f20dc0db41cb8396091218ac0c124450b860988192845b042458341cb803e05a600b807882af48840494151958e01ce0ab91dd00e605441164157a3ba18ec039c1510bde17b40b4808b079e05a404591dd02ae17bc2f6807316be0a4c61f40738db2055c5b08b5d0bda17bc0b4913b078a47742c385970b1e01cc18a851b246247bc46c83df239d01ce03980a3015647740a8868282d347740a885ef0bda072c04381690052482c2f781cb010e05440b480150052184436c91dd02ae161c17083150d360f348eb91cf015207ec579450d8e7219321e6c07302ae161c8ce853d248d0b868ee81510c2217bc14d8317063648dc18e82cd093217bc043815102d2032c8e0816b0c222d3c9458b9c83971b6403980a3015647740ab815100ba17b45ae8b6105c202248d48293048a091c18b831b03964752170c15700e6028c05591dd02a20f343418b5e80e70b8428680730dd2054417091dd0a1a1834039450da3ba05442868c590c2901ce170808b02a217bc2f683cf05c21b642f685ef227647740ab805d0b2e163c5ae8b6d16c209fc03983150a360fc427f927f0faa4652361c1c706810b868ee82e102a20a5c03486430d851ba60a891dd045b0a5c11646c3a3ba0b8431dc1510c1b0a5c18d82d902ae2d8a170d1dd0b36163c170850d0c221854287d29b224a0cac175450d818e03148ee815724f22d52170d1dd02a217bc2cd858f0bda143c13d831706360c74166860d010e) (ReplayFast.packedGroup 6 0x2f4456d824715fe027a56dc0b100022e7405181d104fa1cf411784f30d16480c68881a7065a04b464b80cf024204ec6558d3d021a10d469f8d352236072431f848915b52ec60e8806119ba092439e8bb1192e04b46884bb184fa3374124822f0d16480c27980a30102033c0208d110c260d0c0908cab021a0e5431f8d34973b04ac5d88001173a04dc5e883e717512e760e8827d045e1a2c901873d09e6028c0308081023e04e409b8e5b1d823ebc84980cf0082043421a861321120d0c31f46d98002074413e8b9d0db23664666824b045e4ae431c8bd91b321a245f08e268db30744030827d01022fcc645824b0e7a08bc279868b2572480c31c86d9023232ac0d080d3021a497c1cb8d350c7e0d0c1a8800f007e34aa36ccc8b0db22f8464b4bf3826e07446ed8bed84962e3a5f5c03b02e2023a5f3c1d1048e2e3a5f0c03b011d2f660988f6a973b00040e88b9d199a2e3c1248bc9a4123d1a571c1d104fa0924571465181020c743288247243a123c1838192973b00045ce8bc897a301441378bcb830e027a5e4cb99048e092466e8051013e061c0c48ad1148618025e3c29b06312e765ce8bb1826e2ec25e0d12f09bd2ec6123921d030e06245d4cc1d183e18025a5cb4b169218025cec001173307445c7c27d15c52e2e04f8b8783162e160c6860096f71c0c3794b778c8e2dce07a8b6d8822116a5b5c3e70c012d3e069819d0c6a18dc9018671021606fc1668afb863a0c42000cafb1ea603245a78ceb000236dc125816f00662d9e0478b5f846218d2000c0011fd50a8e13e80810546194434c80030463493c58541d7833a05b401a806e8003032413e8b5f1c76013c08d8ea5026a4044000824704923e540eb8b0b00ee00e41de9001202a13a40fe41d7848e2f64113816b013d00060ce8bd90002075c3138b0b00722c4a0ebc0d323e62e9439f8231045e171c21982fb03ae0b4c31185828c2b0d441c0422781a6067413e862705c2056c0ac82270c292d8e0e7803716c308bc6008b0a96bf03240ce8bd904fa05b406780351616189c314862f05c246bc8fe815b01ea0fe423d84610e0e1d8412682a4969f2bec5a74b5d807a073c5aac08f250208ba5a7cf531fd606740928131027a3a9471d901101a605b45a792091f292d3e13e8249039e0104117868b0c96480c07a844302192bee57d8db70496030c56f8ceb00663fac090812d02763a9471d90110342034c0b8808f0e9a18d43259203168703d4222810c967b0b3416d8acf1d492cde6008070966b17d4590c6cb06412c4e1f2900086af0d5c1aa85a28003000456792b9226208bc316800316152c3e5858b07a3662b3a57dc0b117ba2f6c7f5876715f52bfe0c4860095f70cb457bc1a703912bce0638ae784fa09240e78ae3a47608ba56fc1371fd52b6e20584728cef19dc3454ad78e961dc638d849c8edb18a491a80908ed704b47234769831618023b3c48f0d03061c30042ed95a61a048988ace85cb0b942ca82ec8ecb48541cd4763825a3faa003c083000d194613e865082af01f40ab475f80c22f1a320c27f0c81001603180048ebb067c8f8475580c649623a6c07d25451d2652790ea8b0f067c2c3474580d602f239fc19f243115660cf8558878f01f41e3473d850648aa39dc05503f501d602e807480e30174038407780ba01da26ec5a709b9137e2d384de82b301fc0ac420f80c2083a049c07d012508ce0408232845f0204117415b80fe056a1cec06307390e6e031839a811f01f404743cb81060f2a1ccc06307310e8603183a0873f018c1cf421380c2084a108c0610421043602f810c821f017c087410b80be042a1e4c0830791024603e8090812b01f404a42c98b560b22163c5ab058d0b2e2d582ca883b16a420e441b8b52106a20cc5a908310b162d582c4846b020411a45d58b4a17522ecc5a50bb1105e2d484168463020411844e18b4e138226cc5a709b1136e2d384da8e731d543a247018eaa1c02357c7550d5d1c8e3aa87228e6f1d943a446678eca199a309c74d0c2519de3a686768c971d34325471d8eba2ffa305c75d0c151b9e3ae87368d9b1d7437346cb8d9a1b2a35fc6cd0d7d1aa636686a88e371c7438d470f8e3a1c3a381c71d0e051bee38e86fa8dcb1c74372466b8e3a19aa1f9c73f07e50d3e39f834e8e6b1cfc39a472d8e7e1cb2371c73f0dc51c9639f87248d9f1dc436747318ee21cc2360c6c10e791c1636087048e271c4c39d46798e2619e2338c7390ce1183e3af860e8da71d7c36946758ebe19d22fac76d0be91d2e3b585f48e931d8c2fa47478ed217d23a0c7670be9160e3a585828de71d242c146f18e8e160a367c7410b050fce37983f28c371bc41f9434f8d9e0d3a007c61b001d185e30b800e8c27184c007460f8c1e003a305c60b001d01be062805d00dd2b4e03091e4959f034c02f91d88d37067434d4acb80d249c2563c5ab23d92b160449146958316b48934abf811244f2276c5af09d9086e034821a8a9317b42a4422380d2088a10fc069043d0876034821c844301a411042458112091211ec089047908fe044823e848302241204abb81124412121c0890485178e2d685e2885716c4215446f8bde11ba2a6c5ed0a9911c62f7847088e717bc239446d8bde11b208bc067022d027e042809e89e316bc27844ef8b5e13ba218c5b10861)) (q (ReplayFast.packedGroup 6 0x7540908eae83ab00cc5858629235e189c8f98bf500fe01840d080d3161e043438e82d1059e1ac40ea81cd0ed605c407980f5058a0fdc56d40019e1600047eb4227a3c6089c7f08f1b2046341431583f31ec1198e0168200870b44ac1c2905e8c8f191c33680f3037e0b1435086c5063d0fce062819d00fe0a0c0e8806107e62c2c313862905c2474c5d291af15a6489c11a82b90b8a198c75b82d502361ab47278709019e05b407a860b02b60fec23d84608cc701fc328c0d30ca10fce01c83f28ca30a0c0e880611616189c8e9871d0c16198c913462b9e36408c090812d1d6e393c01a862a8c9b043489886168c5701fc0d080d305060744030862b00ea189c8f991d30c1604349138343072a1932315c13b07ca41941dc905687e70f9482b4227a3c6290c05882271fae2fdc78a8cfb04fe01fc063862b1c8e013c08d8eaf0342034c1f386511f3a09341f946b1a3a6018410884f3072e40e431f911f068640cc01c860a8ca301840e68b59006e189c314860f23e6474c1a1810d04220e54279863f207118ae78a80cf006a18ac7ac819d02da0644313862905c246bc34d815b01e603d415a82fd07f211ec35e870f08c118ae78a80cf034e0cb40908eaf0342064431382e1207a446c31581c887e71da404f424d84de1802113cc0f03a209f48f18bc90192089c5b78cbf184e385c08d8e810ab20b3c604824d07ca3cac01c8b0b0c4e2e9409a82351e6a0bfc24d92450ec1089e5e48c0f23c6290c32883f30236013c6048247013e05ac0c5818d07ca2d2c06481d100c209f404080d30d6200e45858627044e474c305922706860d14279863f189d1ac6622860087e703240dc81d104fa2ec402883f31732091c04f83e707ca064c5dd83070c4e07f48e9820f0c370b3429682f887e72ec4028819d01920744030827d010230745f98247013e05ac1f28bbb0c4e47cc17091d3174a1c741079227046a171427d84f905f6186c16a83f30d61186e0ce80d30e7e056c1f9870d21dd13d60308081077a01dc31391f323a61c7439f9227086a10cc27c84f50e72186a5e4cc0f03a209f48f182a3197e3bdc579812d024204ec7808e171d022f2402880350322033412386270c52027c5d291af02d63062613c1d104fa00d40c88af30c4e18a478091d3174a46bc028820f244e08bc11a85c5048e47a415c809f05fe05ac35c80f30d5e033416a4bb195e62ec40b68e2c983f16b43004c1d98c6192473a4c19846a47a40794c13821a47cc3234c0f80023c2a606d2091f5d302e20a80f4981303245cc4b8b81922e3a328c0b100020a8c32880c902622b44521804f1732091c5c54651819206e40e8827d0ca2325c0b680cf15c63374028868d045e091c04f848f03260c1c602cc0506251a360ce868d1772056c22e917d1a7d194606481b903a209f43288125027a3024117824924123a5c8ed82ec981303240ce827d0d161a3490192571772489c2798c0902da033c0ad845d15c6302c0da92091f95302e2798c0d1816124c8714c0da4123a5a605c10d086a124c1d390d6981339c470380d3021a10d41d38e6a980b0b3416d82ed19552bfe9048da68db3007c0fd42a38002074436c80c705462bfc5f68d98980704b46ed4c01961600cc6ed4bff83a2474c1078bfb859a0c4257fc2a30db2031c00081d104fa2bfc0968ddb16c3092c0198b6097e7031c5cc4aff85461b640008aff03a2018413e8081024204ec5e4824b1ab635bc6fb80cf006a06440d0862723e6474c305810d244e0d0c21a8bd989e618fc6f74bc983a209f439e822f09e61a2c9278bc895ff074413e8ddb1cb6092c0c88c01045d18ae22e816b02b50a8e15186d9000218ac7b58af31e8e0144063827d026a3e2457f8247013e062c0c68bd897c30f947bc4bd9972e01cc3004b959f0213cc31f4aff83a21cf411784f30d16493c03b83b3074e3e02287c1590a1e08d2347c48b0c0118ae15186d915e63d1c0288b9500020744030827d0102389c0678191006a189c31491d3174a182c8d7820f244e08bc11a84b10b8a2f62151c6d900020a8c058418983122f4430042a3834e031c31591f5030a091c151831d039118ae57f862b234a18bc347462b95fe18ac0288af303a209f410792270b8a0744030827d0102306c72d80cf032200d431386290c162e948d784b1045e08d45ecc24705f6027c0b58b9d81e62e7407a4aff8c560144096812102762bfc8d2862f07ca2eea57fcaf303a2018413e8081041e489c2e284f31792189c3148ba5235e08bc11a824705f6027c0b58bd9019e00d4079860b01ea16ac56384b115fd2f661708e070342034c0ad845d223639ca5e4c0c7032201dc5dd8e710766447c735462b95e63ebc57981d100c209f4040812d176218ac716816b048e033c0c88035013e189c305801900a6474c7df9227068a13cc31f8fc49777031c0c88b0b007239925d8c1d100c209f4040862b049238b45dd80cf032200d4313862923a62e9430591af041e489c11a84b101e603d42e282fb173b2b1c57fc3fb15b71b3c34f462b818e074413e8b63045e18ac71646d98db2030c56d8d991916030c09b8dda95b71b64051800115b633345e481d104fa0204124822f0d163dac90180610262049409e8e271d1a3e240678041021a184c21a834322563e0256dc001173a290c5688bb100a2) (ReplayFast.packedGroup 6 0x8cc08d8e6084670a0c0e8808100c2033c01a816d1616143c313862905f60b848e9860b235e056c56992270962100c2e2823317390b46033828303a2020403091f51cc2033c01a8b0b0c4e474c38e860b244e0d0c1c983a92159089e0b8809083973b2c1688f710396378c019816f15e62c2a0e5c2d1050619448da80d3044e3ee461a82cf039601cc14f927d24f60a3c85d848f0ed205ac7b8828303a202040308e61006a191c8e9871d0c16489c1f8834303ad0b46328907301a6089c7dc8c330722378c1688682872330d40398188844f0a0c0e8808100c200dc5ac862723e6474c38e860b021a489c1a1839103af13cc31f90ac83970c741419073066e0cc47b881d71cc2089c6f181cb0c23091c1358b631f71072e61a8073009e2e1404f414f8016000432f814f197e19fc146828303a201840e582b1048e08bc34592030c223cdc0da87631dee385c344c311059a161a31cc6111ded072e1958f20829f072c0a78cab256e34420a7cd1101a60a3414181d10656053c6458b3d199a05bc31c414f8656034c146828303a22cf4666814f0c731a3431c414f967a2b44521814f04da2daa31ccb130561072e0e5863905060744344870d15b63032571c4b709d51c360b78f6a8d130234146832b02620ac434482470e1918e609b832f051a0a0c0e8812b0562091c11792b90c722fac72d41cb95c6072c95b8dda839706c403281ca95c70a0c0e891e31ade376c146832b0562091c117868b24062b3c1668ae31bf12d0e0ce81a11d192cf60d3832f051a0a0c0e88311059a2b3c32982b124522c4e123822e8cbf197c7934b0980c2161c32c91a515a519fe33f8e808ec704c4790465f80161d8c32a8b091a3e0a0c56d865e961305bc7b84aff851e0ac23b1cd1f23c6378a32ac6551a3d19460d08eca87e706747b8414f82d6487404f8ccd009e05b464b400b80023f5c5848fd700023c2c3288ceb029e36dc7fb8aff1ea62c4c0ce8763051a02fc01982b1048e0fcc047800b0c620b840ad845d202606d48998b4f1d492c4e1958fea95ff0004328814f1b6e2bfc7fb4b09850a15c480b4aff9e1633ac3b180bf034e0cbc14680330562091c047863524060c4459e8fea8ec705bc0b88f530ec638ea33bc6310121053e00080850ca233ac7858bdd1fae2f6c33b8f53029e3fdc1468aff006e00d47ca8e3b170e49ea57fc0c5033a01bc585831d0c4e47cc1b38ea5159e0b348098ae3836a0c421b3c067036202f2119c47916c60944886414f818a017403f816b02da49ec71d8f95009e073c01b809f1616091c3138629174a19d411981f302a6053c305826d17ba2f6c300848b090e0fa449b8367200119de33b8fea8313062493d4677810a194467580010cee061471d803515c6189c03a8ff7051a069c3a29009076604ec8084ae39e160cdc8f98ff7051a069c59e83108cef000478586511fee069c1468ceb24f63e5401b8085024204ec75290110342034c33b874500ea4024313843523e6043233bc6770ae6405256fc26d0c0119de1dd8b128ca33c2c00091e315be3d4c7f58db7018205bc7fb832b051a0ac41238131024a38ec752803b011e404c0da8b4e8c570a340da80bc870b06d459840b1839e08bc33b81f2800302c4000904885470a0c39e9227048e469404f862f006201d2000c0b1000240a2113c03302de01ba0eac4b70a9902563258634800302c4790800103a209fc0ea824b045e4ae431c80c3054605bc04a41d581623c840588ddb0546000405891e31a22075402780c907ce2f9c04f818b1751075660d86491cb502c6058822703aa3f8478d90231ba201fc3158f61033a03045718d0500660e14727811b0ca23ada1c2c28303a205bc01980c115b6067403f8061019e143c17d86470c161c741a18af3070a01c2579c0c10ed92b8e0988dd11fc20a0c78d8f6102de030456d8e4f00763f84141819d03a2033c28782fb0c8e0b840ad845d22fa419a56dc24f16b918ae78d8dd1026e3414315812d1c9d18ae0b880cf006602fc090813b1d6e41940d0862b0cdb18d4048462ba49e192c9018b4300e10fce01980bf16a90b460b880cf006602fc0e8807f0506018458586270c52474c5d2860b235e2b4c913822f046a1714258824f05f62e720eac2270162000413f81d501920b4478a8d8503a2092c117868b249e0fcc65f861d80662c2a1f9c27f1e2a36140e8861d019205cc01d83f285a319b41688dc5006605bc06484f58eda2c2a1cbc2b505f90b4613f81d105a200cc31542d1833a01fc064827f161219246ad811b1ade034c5798da7072e00e46f4813505a213a40fe824718110b466fb827f019206746b780d30ab20b3c1688b0909ea37ea1cbc1d100c22c2c31391f323a61c74305873f244e0d0c1cb8bd88cdb19b46e2816f19f606e4098818f15b648247ce4adb83d6094c13988448ed7046c6ad470d845e4ae431c80948d63122c215466d83a219b43b586b1191632ac01d811b192d1ac609886b100761c323b5c66d03a209fc3158c8b0e1b04946b7466d83a2032413f866d0e1a04c40e88bed1ab6010c8c38de88e1b034c645824b02de1a3411746b181922fb46ad466d83a2032413f862b19162b8c57f462b819205bc1f9c24b16a90756000822703aa3c546c281d10496030c5c741d58002089c1518dc51eb204dc67d80c304fe)))) (q (q (q (ReplayFast.packedGroup 6 0x184692286648b0704d40c9450f896e13b2201d26d0ba50c0e15a830287f749b42eb417780fe01f40de817687e71d4c2eb43a98956150a1cdc3f908cd002690d800904210e5604183ef0e390e4e00a81fa8723121c239438d80aa080219ac1a901790b4601d805f0182023c2c382a3a3e618c2119cebb076a3ad2047c173011d089e2d7820083af12f42a341cb87360854038418982b241841dc905482b30ebc1d9905881e703cc66680bf1b3103ce06280c1191502c60d580df02c10296063828303a22d82051cad10c010286262869480ef1174249400b86ba0d6c2d140018002002c03b80a501422fdc5fc80a319f6031405f8f591b8a02c40c283e702b207240d3903081632fe45fb80b103123e72058ce47006a02140e69031051a069c3a2903907220ed427d807523620842051c0a100ee028c7ac80c123c63712051c63d014301dc052800b000203cc03980c5017e02845b88ef71b0a028c70b818507ce05640e481a71e4d028e04280351e4e0a3419781a70e8a2ffc797862700ea0ed416840a180ee03cc05f80c5014a002c00080a11b32300c6ad8de3034e0cbc146803517fe189c03a8ddb0ae637ec1de813b1bed028603b80f3018a028405180a50016000405881d7044e3dac1f38b97051a01cc195811b24fa3a347a380d3006e1da40e54227865e069c0c281c883af02c403b80f3018a3dc40969072816301dc079800b000202c406280a1014602940eb8e271ed600d406785731f164adc74682330c4e089c03a423383a201848f991d30c1604349138343072a2e520e5c28d065615cc7c5822700ea072c3138e8d03622ffa113c3bb17c1072e0e8806100ea0a8c31384f323e6182c0868343072a072a0ebc0a503ae396c14681a7010a1d14052832f17fe189c01a807521120ebc1f2907e83af0cbc14681a717fe189c042812124fa075c01a8075051a069c0428745167a3b641d783e51da1075e0d3828d1c5a1d1401b8e6b00ea0ecc09d8e70816301dc07980c501623dc20e5c63f1f0102c603b80f3001602c40004159866a1802058c0731cc2033c01a8c35016206247dc40b180e6028405280b10032014c85381cb03a201841dd80750c4e474c3059227068a075a058cc350ece072c052809f048e0f9405884d5214d03ce03b80f3197e478c6c280c10c7103ce03b800b000203cc1138233071a322c0608ccd1a22046c0ac438d826204ac1d44233844e08cc688832b180908ce027911c844f08cc1c68c8b0182089c666438d871a0e4c1d4cddb01823daa1c9c38d023e2cf4760438d851a0744052832b0562091c117868b24ae476c5694233a3c6325c6888227199a0cac95b8cab23b62c22113cd110242056659e8caa829b069c05e40f380ee347c32a91e31bc603047b840778016000403b8227029a03cc814414f977218dc04840f39e2a03cc723814f1b8a00cc5858629246a0e34048414f9c8e046c757832b051a49f47ce8037161e0b340a7831081e73c5401a80f31b8a05c495b8eaf161e0b3c0ac40f3806a2c2c31491af1e2a033c195828d24fa3e7411980f30586056495b8eae82b300d4585862705c247cc06781a1021a05640ad82fd0d7a1c3c8774233806a0cac146823302da3abc7ac8b0f034e2fea1c8c573207d0e360b7812d1eb10bee0e68b592362083a119c1211eb205b408d8e46844f01dc78a800119f60534814828d0656049409891e305623abc7238dc5026e091c01d81711eb2023c5a7814f836a40f20a6d03100ef002c000814f029a01dc1138d8500662c2c31383a91e41089e03b8f21051a0cac93e8f01051a0a0c5ac862717fe06d479b407780ee06740cd828d0466089c6cc80331616189c8e98ad3059a0c6a113c233044e01dc0cd828d05060cbc17d4233844e01dc0d0828d00e60214119838d06ce3ebc5a48188871b02141468367168508ce0ce819b051a0a0c5ac862717fe0cbc7b5422780ee06840ce819b051a0a0c1958bff0c4e2d645858033006a089c3b58d6e844f0cac146927d1d2e04847a3407780ee0e341198c010c5248d46ed82271ed50e3603b8233051a0a0c19781a705f72ffc3138c00846707441418391072501de17d828300ee189c0e88ba5045e091c316867123a601cc56982cd07e63dac1c68e5b183608ca1c6c28d009e027c0b581bf063a0c440da838c87e701dc31383a9850607445d28393845e091c14691bc871b2bbc0c6818b18be180203bcb59051a01cc03b838d1f5e49ec135927d064e123c30085af03f90e36146828303a20204030832b24fa0ac4123822f0e7a48a427992ab071a0e9c7e242fb851a0a0c19781a705f62ffc31342fb80e62d6458582fb006a3ebc0c4927b030a2cb217dcb59065e0a34585803524fa04b4716414d829a3c9a168c5731e7108d61988600844f00cc1c941cb8ae642e20a6c14f00160a0c0e880010396042411382d11bc600cc58586270c522e9491a8235029a0242168cc3307e60a0c0e8808100c218448fa8e61019e00d458586270c52474c5d2860b235e2b4c91382350962171417d814d01ea0fec2c1862305a9089e000800b029e072c1688de300662c2c3149235044e398408c8f71072705bc048439185060204030868b2452493c92b92ab161601dc913803900660e342798de9223e37ba168c0010016053c0e59073050618441688f711866) (ReplayFast.packedGroup 6 0x1e4c23f84510f12175c3a886a10e6e2b1c12c82511b7d1d2e2d28085010e1ff43c583070fca37143fb847f0e961bec0e38195031e12240748e808fcb0c1c04280870fc7123471647858a72169424087850fc61ff43fb87611cc21c1c3fd8153253a1fe23f1c785090214e42d283330fc6154c39b87510fca43dc225881c8fcb0ccc29c87850b4a12043f185530e6e1d442fa86bf0572398417f815321ee112c41547e38b7612042d2808b01121f8c39b87510bae112c3f2882f03aa20b23f2c2b90902313a3f1c08b010a02242a887e303aa208c245837907d51f8e0598087103e398441a849502a63c8a3c2c4810a721694045808908a21e143f185bb0bae1d443a7873721f215442a9883f0a96155430247e388a212042d287fd0fc31cdc59647db8e6e1d442ec4785890211442d287850e6e1d4487b87b08f0b022c04481d50aa21f6a29cc3330fc220243f188070f0a120c15c85bb0a7114ee70f8e0f02de354a29cc5a50116022422885d70ea21cdc3f28743094e15343f485390a7640a23f2c08b010e0fd41fc83910fc9201e2dd830715d20fe440384890fc92ba6228847f010a021c2eb87510dee10640748e9690130ccc04280871cc21f942458809016a02cc043815306363c72405c7510d42496a404c785060e2022199c3330fea1eaa403c08b010e0fd41fc84730fc9200e042808904e9200639286a48feb0c146c9478d85660b1a199c2f70fbe0ccc3fa878d060e201c40587511002200a405c085010e1234404c101032d200640085a508fe1cda3c6c8010b4a1e34240926d100f43dc22588069003022c04485510aa6202c0ea88088667391c1998ae90f0620046bc8b5290031e0c1968e4302a61f2424288011b812ba619982f70fbe391c05a8025048e022c0428013011208a4574832b187e368c0ea854b03fe15bc2b28eaf0f9e147c3eb4eaf9bca093c7de4da38f3e34f46bcc48b10012ba619985ff016a02cc574831b06792ba61238085002600941968d7903f6368a199ceaf06662ba2721c089010e3c426e0c0850112390c6e081710f0535e612782491b950cce199832d066e0094123808b010a004c04481fb1d6e35e40ea8de31b453aee8968ac69d6f091c009802503f602247cc8de31af716bc3004ae99c8e3abc5744d7984521f6a6bbc7510d422b1a574cae9010a022404383311aee3adc6bc8085010e093c1248d7a9d6f0c9475b87829aef0c941988783048e004c01281fb1aee3ade0a98eb71a79368e6d1824b1f453ade4008dfb9cc21f226f1c7af03de1f3a6c6c4ab09b52d4e0448dfb16a605bc0b88e1a96a737ec04280891a9e05b46c64ae98116021c300858b1bc611cc3c187c9010a021c0a98ae9162a05cc5a94eaf816a02cc045831b00f13a9611485409d2f123c0cb4e8d87f21062740c41907f21fea730c08b010e12147304e47891e391a73cc4191ceb0b1c739c6a90df935e66bc82531e1d35de0428089010e35dc77d824b1df9398620284729c8f0c1c04280871c5b071c0ca4e21802600940fd4e178166008c08b4e11844e09da705c7350d7537ee0428089010e35e477681731c1537e613b8df78026009410046378c6e15026c9c08501124a926b7c5ff24d134f604280871ade34f471081711b2537a68a887749adf35bc7784d7f8d5235fa400c0230026041a3fec08b011215442a987fd1001378e01180130b62041a6edc03300e24a841e347fd83aa1ff26e8c1c70675371622887f69b4f1ce43ba470d8e1a1d026cdcb63082d36162ff83409aff1d6c2ea4d6f9c2205cc6bf4d3d82da05bc6aa4c9782e2366a636c29103c20872634c3bb18cf13544964c63a58e46cc0854c618516312a62fc5770afa10ea62ec5ab0d421cdc12c82ca98b315442ab9184989f15441148761248a0bf20f3c1e703d2168a625c1d90439311603081cd0c1530fe19b82b0873f13fc1cf4c3d835a058261dc531047d30de2de860482ab05543a74c35a2021752619c4ab09bd30c6724853d1cf130be9318462985709fc1408e3c95cf14f45734c278a7a0f2a60ec28d0561306e05f8033039205ac0484c0b8086302a60cc089052602f2607c5492275303614b821a9813183c3144c0580be3182601c05909d20802600c5cd0b452ffe1a3834520bd2fe613e81cf049208ba5fbc1ab01be045a5fac47f093a1c5c38c86f70ea6107420c83ad0af2174a5f9d14d0d8d2fb687b90fb0c0d2fae247809d03312f9e1a081b117c30a3418d44fd89fa10ea5eec4a909b52f6e1fb844308312ec61fb8bb097b3492c5e4c49f17771c6c3bc4bb18886492c20c86f90ee92ea62e5852d0bc92e9606c8160973b1c243b44b99880a10a25cbc295157d2e561ac863e971f10a42cc8600970f17bc3004b858b5a44525b8c5970c012dbe2f1859109d92d8e37d874a96c31214202842a96bb169439b4b55880a10ba5a7c5ed0c012d2e2b68546969310145a1c379085d2cf615982d4965b1d4434a4b13894e2c261bc84ee95e7111c39e841895b712dc2a34ad1890e0f54236476b8cd61d2a3b4c71709391d8e25d802e8e7b1bec3ac85d68e1b1be420c46958b6a175a346c293062d1a0e3a885d68cff04142174665897612e40174177890205da32fc451083203a40cc865583721292328c2ab01790e6e23d839a8c7b49dc1904639820210aa31bc7350e8d)) (q (ReplayFast.packedGroup 6 0x20d47e347bf902e3c84035813521b51c4e1d98e41014a04d41da8e8121c914564218bf50bb220843ac81010e361e74240849c814b029428a83b51d0239ea28cc6a10595145605b806b092e39b2079c5190b221452052c81700d602942b68e6f1e4201ac2b98e4d018e147407981eb0f7e1c4c2ff83e71ab209e412987ec8e27147438947bf806e01a40358e39050e019c702805b0bb21d6438d84a3093a067c2408b590c4e18a41ca92351cd602441ef8d588e271f742ec87570eb21b8c38d83bf093a0d8423f84790f7e2d543e340f380d201ac71c85731c9a019c702851d0fba17643a887590d421c6c2518559059e0b143d640a59c823c3c1d783b3014a008400885b10b5e0e0459540a58ada02940348e371cd213fc14383f10172007c0798e6506961bb4298853d048a3912079c0691c6e15cc72580c71cd20a1c05c801f07ba0f7c3008d5700fa1f9c11e8e450496489c32b83c6814b15cc1ed83e507c6180438980a51ce2356c73b807d07e21f9c09d80f2814b02e400f808307da1f9c11e80f3027639446ae8c31014a39223f3c0b700b600741238309060a05840e487e71c3a35447298e0d00660a1c18a47e780ce016c063827f23260a9434b9235078e352c0cf8d488e2702dc034806700b600747198e011c7635340638c2b07da00cc389824706120c140ab8161039206840cf8eea8e2701a471e8e3b0172007c11e854b1c62092c29e87e681e7019c02d80f31c12394c7158e771ac2031c13f819f01060fb4019919081e7019c032805b07e2353c0798e271c0e393c6ad819f00fa00cc3894d4f89fe0a1c1f880b900ce016c00f808306961bb4298853d047e380c6a78e3f1c3600cc05f819f0e272c2c92787129c8302e40358069003e3d8472c8e35075e0ed472b8e5d07b615b472d8e5f07da0d2c14384ff0dda14c429e82451c813d867b0812f017201ac034801f1ee21f0c7f6908b075e15b4840909d07b60fc414384ff21260d2c37685310a7a09148154f719ee20ef41d9908e9ee3422c1da909a9ec3019c0328147102e01ac22d84251ec23dae7b583bb075e423a7b5d07d076a42127b0c06500d615b43f28573016e3d8424b90829ec301ac034806700b60ebc01c8fe91d7e3da48238287018a067c58586270c5218bc1ca923523fa422415383df037a02446ec4f598fba2fd43df4f53884a116a77ac4e91b4513d601984f4812b05cc04a4d839b063bd40b88d969b0705cc0b68d829e8f18040b58187012237c279cc5810af610ea79bc4871e213cd62458b429e5716d43014f2787aa151a791c26d05613c8622a844910613c6e40b845a9e2b0d2c1e44f11816e00748bf469b87f2105c37a8707248a118c17e869a9e1f02dc03285ef092a1832785c7511e031a84162480b9016176277ecefd18f605c465a4efd82e605b463c4efb83de154c27040958122025407a4ef780ca019c65281a1033e32dc663817d22453bc6143827f1a3215bc67f4eed8dee1c5c0e5c47f093d0036006800303950db601c807106da1b4c3144ed9860a0abc1a04ecb88f21892761c5cb05e6179275bc3f7082d2056221844f10291f0e22487c2902f3a0440b4eaf90020b1274bc3071cf1205e74b82f7102e3abc74b80b9016e0bd418c90bc9d5f205c3e18eaf00d6019c75b8edd07661eea75dc6d306d53ade74b82f700d61f0c21a8e97017202dc17a831921613abe035806700ca350465784351a713a5e0328e811a2a205c740806700d642648468ec3076610d440a4e81816e125a73cc5ef22a937160328d22907b20f480e900d09ee407a41ec83d21be13e4870483d89f613fc87448179b8a178405b8069092e3fbc6e28817016e125c2f0806b0ada423427f90a0902f37142f080b708b2125c01080110a5614b440b8821107a0e041b490829b8b110422c8e790bbe371273cc0b7092e39e48c690769cf3172c2f24e47a2d2390e18f8e2d8d961dea70fc309013a09e25f5c30917d53846739925a9c1f458c20b4dc580d601a43e187bb0f7e11fc1fb849d0e2e1c6437b8701227e45cc1b487d30f9a370625a85169b47004400f820096f7170c5bd91729b270fdc8b98d79893a1bfc38a4d538bfa38425d8c27f0ebd00160028210972f12240cc4b53868a0eac1cc4b2d839a0a1c1084ae980320084013802d21ea10b241fc0cf02e2056a389c2810186486a376c3cb0ac61c4c376418183022e9241ac7cd03de1eb2417c801058d20b62bf82c890570da4411c4ab09b1207e2bc857b1cf120760d38c18901315f420984de900f11fc5d847fd896e07545cb85468ff70f541f547f9896e08e42a447f788f211823f4c309013a09d23f2d0871a320ebc84847e38b563aea3cfcce31fce0ebc7f4479b9fa23fac29e8ff284a31fd412843338b4a115424083fa84a31edc12883330fbd1e5e23f85a90572313a3c9c2531b7d1e2e25485a722111e260458087091211c23a5c5c90bc90cce19980b501661d2c249831b20ed1e16012821a8e970ccc73086fb0bca121c0458085004e004c296838107d51bee059808b010e164c24b84748de71bcc29cc6fb082d094629c8085010e1e14128874b060e1f8a3a5c5390f0a1d2c1288e610f2e11e42d287890e6e1d442dd85d708aa1e3a3c4c08b011215442a9879f03aa1e6a12cc48d22f1094672383330e9616ec2d280850112) (ReplayFast.packedGroup 6 0x1944a6834d9e6e18020dfc3c100de031401a80b700d600740df834d0c362fd4247848702c61922118c0350461196640292a10321186e074806b00ce16bc2fd87a1168e31045828199019a05cc04a83690f310d3603583e507ce2fd42d885ad18820ee422d8c52837f0f0403780c5006a02e405b806b00d2019c02d861b0cde0d3432c8ea31b6a05cc40281bf0c6a0c7490186891fe919662b980c5006a02e405b806b00ce016c58586270c5218bc8f9923523fa20146b68dcf0b0e09fc15382cd15f637821a6c61b078201bc062803500d60d341dd86591be90d3630d83c100de031401a806b00d20d346da865996be20121a6c61b078201bc062803500d62c2c3149235100a19646f383db0699196605c80b700d6007400f823d06120584324cd830f010d36062803500d6019c02d8b0b0c4e18a48f991d3246a20146b68b031bea37bc6e180cd0e7e161c1de82831052489c16783ff069a2dea30dc3c100de031401a83e507be1964585862d0ce206fc18e8035018a2c2c31383e507be196407480b900d601a403380650022007c609877f0f022fac0c1813f0f4e07ec11e87b317fe0a8430d8fd504923e4a30dc7ad0b560314035861b1dfe3e6c11486488c3720d417d861b09e12ffe035806900ce3f7c75a90551f4a03345ff8c44982702e4791466f878201bc0628035046219ba36cc0110db11e5605c8235056119660b58011013e05b40628035016e01ac034806700b60074133826f02c23cbc77f8f131e523c2473f834716b203344148628878301940358067195201bc68783c10f2a332c0cf80cd021a19648fe865300ca01ac6658c1319f200ec0218c8907ca34a267cd23500ca01ac0338ca9019a01a4674805b100a32241f28d2907be340c69a8cf9068e20a2681c011013e091c034806b00ca33a41308d0304fe0324152480582e6201265ec265013d304e91a806500d6019c6548ccb019a01a467480e90172016c00f816b17d6205464483e507be34a469a8043068e20a411e8cf8905302040e8860e902b00ec402c0c101211e5603580650f2a04ec69b4795902a01940358067088203a405b801d1a9e304c6448795197a058c0bd81408f2b03a46a78d510f2a20a40a988049aa3019403580671826322422080e9028201940358acd129a1d9a609c06500d6019c65480cd1e2232f40d08c131a99353e2208b611035353601d817101e934ee05b801d02fa0582126c011003e09340fd47cd80761b8e0608094878301940358d0f089234dc3e6851d0bc20f0437187570bb21f723e6c06500d6112469b8d3b102e1f3422d4d4b89d61f4e2ce842e8f9b1f7429285230f9a1f4c6a4c3791a6533ce13f828319e5351e12980929a6712d42754d3184fe0c5256fc0b9046a2b7c158420f839a083a68bc22921e5326664c8d0f077241f264cc3b307563432618c1bd094930ae2ea9175058d2fd60358065129a18025d8c3b1076e34a25becb7d218e0ef48644b7d87720eec86d4b2b98a60ee46204843875e0ed41d990ce904b13fc596482183a21d7a409c283244d1fc62b981888fdf031c03580691f2636d401b87ed84a62d7c1e347e782aa49923e3cd3b075634c23d0c021002216c42d783808f0f04d468a475d96fa1f52372c06900ca008462a816982d2290a33ec47b1d19145668b83ad1a19108e3a886a10f1907d6367874e80df019403781f51d0232620fac7c300de01ac03281f51a1e04d469b41f5902e3c840fa42039a8e0eb469941f5902e01bc0fa806900ca108c6718cd90406345c2b68d1909fe14542938da2884701bc03281351d0235021c6c4ab0a9e136a101c06500de344c40b83ad1ea634320fac06f102e07d479080650406344c0978cc6840704d40968cce83eb01bc40b806503ea080c68b87dd08aa04d46a1420383d60ec41c682030fba14943e683c3896a13b21c6c06900ca33b409a8ce2840713ec3e941f580de15b42b981f5026a01a4033806519c6329468c8cff039a067c1f884ff01921dfc5d841f580de205c0fa8f5908aa113c41241f58a3a205c080848b03ea080c1b0838d08aa17641e186e50eb10e363d081bd1025080e05b8065085210142498d41075634ba0fac48b1e1e16c430081010ada02e405b80210022007c1828181013e08f40fa842907d616742028549234d07d640b80b700ca0f6c21183911e4212546a040a580fe0c52037c0a500de04d4720406f84061474052801f00de0ebc1d9871317ea17643a887590e421a8438d84a3093a17cc23b8479090207d40f5838d05961fc45cc87ee83eb14742b685730eba07d416587ef02021e1a0fac0c500d2019c02d803703ea400c80d8ea707b60a040cf8b0b20220e5431341f583ea3b4c77283db07e213fc76f8b2d06960f24638867c83eb073413f8037018a156458582cf0c4e18a416391d30cea07d410887bf895213623aec06900ce3f8c82c906b1d723e9c1ed83f1050e4194041875c8e27205c3ee438d89d20e321dfc56d21a101be40b8f210406205c3ee806b00d2402c2b9906100ce3b6c28e80b9016e17643ab87590dc61c6c1df84a3093a00e40cf855909020b340378afb215d080e0528e4100d61c4c3df83bd040604d40968f82840704d406283bb077a01ac86383e51be200cc5858629246a02441e3816b003a0044083824700d6004400f83790406))) (q (q (ReplayFast.packedGroup 6 0x2406283b5006a01cc3d0822b0ca644c491a862d100a2d6411a85730c021e541348daa846b375477a8d9e84571e8402d8009076a01cc06685870e7e0b341c3838b0412180411583631b9508ae2b982350cde379204ac1bf076a0ebc037834d0126067c062803508820334034805b0c9219b41ed86790ce236ec80a8805012a0fb41a586350c62480c30982e10d9a1c742c382bb07960f2411584790d3519c61ed819f018a00d406680690bc215b42b986890ce236b45b680948ce301a433c80c5006a19dc338468987e20fb480b467980fa020c6db4677817201a40108011003e0a0413e8dbd1fb20254208824515b60e02338c0c5006a016c8c8466d80d2016c8028db30ada15cc03e8805200e3f7431883f105021c72324c19f018a00d403980cd00d2016c1f283df200a2f4c80085e10ada2b7c300808307da401c7ee861b05023c1c955816d0c9100260cf80c5019a064413f8627249e47cc8e9873f071e0e2c0044515818a00d428a8b0a8c9346bc5b9451582e61a221c4c07d039a0e245ac838718110e260e6807d017e2d6431391f323a63114086838901560842251c40f0b450f060b9816d1b0d0d36389806f069a06fc1da83b301d2019c03285d902821d640dc871b09450d363e1806f01d2019c032834d02810d8e192866e869b0194049834d065a34821a6c065037e02dc03781c906c60d34646807d00762b540348ced148a033405c805b003e350488d845d0c0205f41848cc1047a068441f8cfd0cc22ee40e892030c2e0e1c086434d80ca2b545228680846329143004093837e019403583c104621454324856d0fca0fc42b98cff00d2338c778806f1a1634340218ac3036e02dc02d834d190601f404980c307ba18041948ef703921c740b58676869b0f9c30081870652448a049c1bf00ca08c468883ed010601bc1e08d0d00860d1428a8067194a03340348ce3158606dc02d808d01260fac2ff8ef10ae60d3467f8cb70186068495543c180de01940338231194a03340348ce3158606dc0df805b07ca320c01d83db07c634441f6834b0412331c04986530782068465b8d3b0c01024e03e806900ca338c05c805b003e31c491a860f10520f2c0e68cf50a62336411f824704ba024c0618cfe878308c4032805b00de01a46718067194a2b0c1f28c83037e0f6c68883ed0696082466380cd021a10d46898d15102e446c22d8405072234ec73c4209807601f4066819f100a030431a86312406184c38e8209021508c60df806b076a08c405f83c11ed60f946ee43c18462031c05f81bf075e15cc82283e51b910bee33c81f2846301bc01a8b0b037e0ed40378035017201ac034806700b6007c31386290d9a48d41188f6b1fe23b1406683db07ca425c6ee83ed06960f2c04988290a62091c11f902e846308c43248629246a189c373806f006a06fc05c806900ce007c1f282fb1d3a35a42b683db0ae63b1c0498ec11d620fc427f82810ac614f41238531047e3aaa17dc7a10c5246bc03281b705f615b41ed83e30c0201bc0668035017202dc00e801f102e116c208841f01ea05ac891830502c208f41c8854b22361f6485090950a7a40b217dc06500de03a40338144846306fc1d780691fce18bc8fe86270dce474c05c806b00ca007c2b685730fca41141f884ff05020a949138563048e30ec81341bf80de02dc035806900ca25341e08035037e08c460b8fe905f63dac2b685732122411c14080c7032218a4317923523fa0a9c18e81c906c605ac3008091030e376217dc3c100de01ac1188035016e00741f28dd9017e2c2c3149235012205ac0b881611e3d08c60df83c100de01ac118866d0f320bec83083bd20c601ac1f28dcf017e19c43148b591dea3e92338c0bf00d600d400e9235012205ac0b886711e310bee3cc866d037e01bc1e083e5016e01ac03482fb0efe1b641de900f032218a491a90b3065a306a36cc0b700d601a480586d903220cb4314923518351dfe6fa83bd1be10bee063803500d602e405b8b0b0c5248d477a87ef04fe1dfc6f08da5065a2fec17d477f80d6007c0498d47048e092c3bf8ac51f351e6609d81be8eff01ac7db466d837e0f04037866d065a01ac09d86d90772429236cc06b215d19b6118803500d601a409d8189018e2cac336900b032218a491a806b00ca253489183631e8d19b6063803500d601944a6806907723ffc0c88629246a448c1b1816b0c0202440c38de6846319b42b982308d3b09a436c466d866e0d8c0358065129a02dc30081c9061202e461f4363816e123c0e4423180d61e8462b83bb188106fe1e0806f00d606fc7b483631ebe08c40358b9300ca25341f38ade846301ac01a8d97017e1a74336806b1b2e02fc118469d80d602dc00e816b0efd0d8e037806b037e0f0405b801d06c605ac34e877f82c2360a34ec06f078206fc035836302d601a47a881910c5e47f413f80c700221a7404f436380d6019c74580cd00d23d440c886270c5246bc91a80c7006a016c07a877f1eee0d8c04888291b2e3d5c9578f45188a020c1ef8f808eff01ac1f280911b2d1a2606680350c5246bc07a84111e3519c661e904e8cdf02e405b83108c9301bc074806700ca04fa30dc0b7003a060c0b041bf817202dc0358067037e067c75f8ec90c360c9418b461b837e067c033806b033a39fc033806b168e) (ReplayFast.packedGroup 6 0x1bc0108035075e0ed410481910c02019c034805b090e3c441f183dd1d423b546b58e7d1da215cc03e83ed1a623aca0c8c3e7016f0ebc104822a804301bc004806700ca008463b803b00fa01a464f8007037e02e402d801f100a18c436680b707c6121c1ee8ca71e2232ac1a283ad19360fb41e58cb1062a14c42b9824519e502de032806715520842057c48f03310086004800700ca019c55486dd16d5001e0048093037e01bc05b806900ce019409d802106c20ebc02183ad193e327465885730ada328c65980c904fe0fc4057861b07be326c65580cf02da0674003845d092a32ba057c06500ce01a464f8573194609fc64e80af0bfe016c63b83eb062a326c788846b195d0086049813b00ce019400481bf00de02e4034805b003e008464f8c9d015e329c1f283db18ee32ac01d83ed0696201431886cd07920f2c22e85311e22326c18a8283048a3282010c3b5006a019c034813b046a0f940c88e851d1e358c2b98ef5017e3a1c741825304fe00820c8c06707ca0ed401a806b00d2031411f8d731d52201431a924f16b2064474d869d046508fe1f285731dea15b411f80c5006a01a40338b0b0c4e18a48e99235100a359c4128d74847f00d403480671aca3a4432c8e92846b019c05c80691d423b542b9856d1d663b5c13f819109fe189c8e99227165a3ab455f8e948457019c03282118dba1802104c0670f422d12101c27f232102be05c806700ca007c040807d194231dc133823c814f11ec1fc841681471bdc38b84a4811f180c87d85d6804318cc6a34009869a01bc04981bf0012023c053802080ef46941084021827602bc03b801100420e0420880cd00d2019401d80a30dc63312051c0b700ca016c051849719a102be1bc8f1a814700ec03e80cd033e0304051880480ef033405b806900ca016c1f28c8b18f631f404183ed0696067c0578c81019209fc1018c71191e01dc1e440af86960fb4032806907ca31f405c801f0ae632442b884fb19260a1c37685310a7a091463f40a787b6023a051c635246a480c101810d015e0e1c104409588d6058a047c009069a024c09d806f019a06fc034806500b60254051808f046a0d8c0cf83df014e339c6808c8704fe03240b98815246a080a053c3df033e0334032805b068a010c1d68817045602bc05383f1040648d44028c910ada324a115c3df033e0334034806500b608ac63e8c81154609fc064824d0c320c94166866e8457067c034806500b605cc0608209045633bc6708281047d0d8e11a80651562093419280b9016e0c5a126c02118aa09b211fc56d19e1023e004808f046b02dc24b8dc4811f06fc1a6800901460254049813b00de033405c806900ca016c00f8235199a33ac6958d05033e0d1402180c904fe080c91a860f1052073467d8cdd047a091c132808f191508d60498235037e0d3400480a3012a04ec03780cd017202dc032805b07da0d2c1b185fd0bfe0c9427a861b0926010c18882cd049a08fc3298587159e32d211fc06900ca016c638860f079614c411f851503a2073c66a451580d2019466f81cd19ad08fe05c801f04ce08fa249c3ed019a02dc034806519ce33246808cbb033e032413f816d000e11742498d2e89eb17fc1f54395833e0324602438983f613ba1b1c093046a0d341b183eb0916205c22d834c86c70f9c30082bb8b6216b422d4235817202dc8fb80788147019401080830146315452140a3857608d4041806507ce0f7c05142bb846a020c03e806515461a1c645826d87ba180211ac07f00fa020405c80b700ca007400f823518f231fc11e830902c108d603f808300ca186c1ef8cbe8407194c10192aa8457033438e8b7684070e2c086409580120d3404981bf00de04ec035806900ca15cc04a857101e6080c11585ff1cf23c4424783e71dfa1e7427b84ff19dd08ae0328573012a04ec37286010dca019404a8795016e019400e830904da058477e8780812b2b741d68ac880130d34049813b037e01bc1d783b5001202541f28f7d045615cc7ae422b80d201cc1f28f4f1722016c063819104fe189c2b683e707be18047bf8f790c360e540d08ef2812b00240df83b5075e01bc01a834d012604ec03480951eaa3d3c6c58ef5017e3cfc2b987ed1e95025600481bf076a0ebc0378035069a024c09d80cd012a08ac2b98f7c84570ed4039813b00b61e841f185731b3a02fc1c48f490c0209a43ca409580120d34049813b037e01bc04a822b017e031c6c7422b87b604ec11583b5006a033402d8d8f1ec60e2477a8f4084570ed401a80cd032209fc313862f23fa0a941158d9d1b323bd4041834b188a3622115c247019a06443149235076a00d402d801d003e0e24048824b02d605c41158ef51eea2b147ad422b9e8630f47744095801206fc1da83af069a024c09d8f7d0bc21f9c3ee4009837e0ed41d7806f006a016c062819f012a0f8c1f3866d00120aec11a8dcc812b03140df83b5075e01bc01a8073069a024c05c805b003e0254004822b07ca0f7c1b185730ae2313486590d30c020fb41a584ff050e1bb413685310a7a08fc81b436387be0f940cf806f019a06fc02d905b180e415c2b6860101060fb41a5905d0c360a1c78b861925561c740b682cf0c1e0734323422b80b600241da83af04560aec28a8dcc857703142b98ded046b05cc27a422b80b6)) (q (ReplayFast.packedGroup 6 0x30bc3034d9b813202ba5e4cbc90c0d366617b8dd09b2f123c60f44df86c2137a590cb212495261623f89849b1f45a46c5d15d18fd362608084590855361e25585409aeb11fc23c8a889ae711fc23c89d09ae307bc7578d8c97e72fcc1634d6d801618fa5ffc5a717fd35ae275805903f52e7623c8b9d08c12a462938a909ad3113c8b1913e8df31c2c37c80a68bd30bd42f44d67805200b420745838276160a6b2c7730c05358e39b87730c11358614c821a9ab745142eb4c018b5e12d46004d579276148c4934d51889e284a337c66f139a113c4eb466f8cde273a6a7c455149935368f1813e9a77124484c46898d12201469d4a8b88f22a2a6a3d12b01e534c623c8d309a772a1c2248a74871300b400c84b9071134d669a84550892277a69ac9cd1a67112c4e34d31973a4a723edc5a50fb534be0438085032d34ae2dd85b9140534a62d591589a23469c1f54d0588b20bdc2f54cf9891a33e2681cb9d21dd2d1e1fa8581168d3406895851699f7390c5984b47968e10ba233c14b08cd33e622c8ce099eb1b141914c138886304a679c253059533c693291030ea215fc7804cef8af63aba675c5190bb1338608084308ed716ac3b548c5918a154c4334cdf8b9611648b8482da29a20b266ec5cd0982168a1fdc5a507f5335e292891699a307bc46a4ccd8916331e080842e880716942014cb3a29a1c8c1648cb309bd331688085d2997f03a43c647e18b4a1f8265dc4b50a4e13aa65bcaaf01e532d62a7855110c925ee2a7897a99670d84074842e8937196424d8cb1864238b48b44cada1f245a2655c5570a7e468c61b498588f22612653c479090222aa61ac54f186a208a646c29f19191c9e2a987368a7314e4411464786d2191c29cc5390e4d32968978822994701641c0468385661d0c3414ca1838e064a4bdc55112f5327e2c285890a21327673a841c9597005c56547a583de12a42db87a499370acc2e286ce8a0312bc2ab85008ec713c4276837d0ec5325e2408736939f112c4e747958f2a124a5d4c2f51751324e2d48d9a9923172c6434bf597ea43da647c5a9225920ae0de882a991b06e41914c8b8aae27aa644c5250c8d321e17a85e4987f03bc2418c3e990307bc63fc2b3058931f60f58c1a86bf00b400c835e8a7f12bc2ab853e86bf0d7c1a9838898f71144077883e98f306f459a4c7790020b2261fc451107f207c41f4c3b8aae26fa619d1010bb1306e25a852709d919de33b841a902b14ac40a4c139dda124a5b1cb630839301e2ab8c3696432c843bd4c058a9e1cda5ffc4ab0a9e2fee89784da97eb0acc7854bed89160f6c2148407080a469a5edc52312a52f4e28c85d6978f16fc3124bb9977612725d2c77324952e4e2bc860696fb127c8a185d28cff122c1bd867e87e716d41f94b77860a307a4f4c5a50b4e27a240cc00710312dce1498b6d835a0c5a5b3c4510cbe17625afc1c706792d1e07482c68753153c1d44a9b88862a6a598c5c10c092cae0e080bc960b03a40a5819696070d7c8d3465f891e1d443ac86f70e36197a004c4af0b6e002257dd15b072d2bce92d8adfa2ea49920f4c1e903b613b2562d15d0c092aee0f584ee907f175c33cc7510d421bdc33c48359e161762415c6a30f1920a629484b5102920962948d3290372d8c20d48178bc2331a389c1eb0e2520562e48510900b112c22a8a6e8a3314643a847fb87f21fda3f6c0ef0fd91fbe87c924a8fdb06f43c68bf306451e761fb879c8fcb0064100479987ee1e623eec4a5228617620aac1550bad1f661cb86bf0ef6492a280c38f0a011f0e29684ec8f67458c24947ad81de124a3d3c369227d1e861ed84ee8147110c07781bd0146124a05cc0b9005d1e7607787998b722bca211c42321ed1e5637e86a90f191e062da85bf13bd1dfe0de87558c7a43da3a6c37d0e7f07e4277471d8b4a16a44eb4713853e09e2376c7370ea24992373c44f08a229fa372c0ef0dc7107473982ca8dbb44740a046d983c20a44122469d81de06f4714469b81b2041a344c44f08a2110c53c41c98346072233cc4190cef1604163467185f23082337c44f08a22732336c3ef0dd919662e08bec8c83031c32042118b720842032c08500c9195e0678d4c807b00f46a3464990862df2323c54f105518ce24387fa873f0fc41cf446588f2119230dc2850ea91866019874c894311e42504093835e024a04ac1af0129161e01d88048a2b153c61944f5836a2f1a249c47f17b510f60d481c8878f017c2c343c1817e0f1a1cec5ef02ce00ac2f68165234e06b403c436385262afa1a6c29115750cde0ec821a864b164c2f1431585160882126c029002a080211fc337039108d60ec821e84671684175400d868a0e72002c00d000908ae02a81068423111c1fb843c84130f0464b8ef883ff03bc40340b7806602da032c065166107d60ed81fe837f06bc5d2417588fa05d20c8c4c1005d02de05f8b66812711ac24a406f89860f4c2a34069908a21540f7884680b700d40638b0a80431144225881a801307d42ea400780d2019c03781bf0012001c01083b3006a0ebc1da8ea71da63b8c1f285731ae23ae405f856d1dca13fc77a8e991a8e195c596402180ce01943e18cac800f019c0328009012606fc003802100b604ec64e405b875e02dc033813b07c63a22010c00700ce019400486dd037e) (q (ReplayFast.packedGroup 6 0x7c46e87a109e20fac0f583c50a7d1e861c48361127e11fc4cb85811c791cc630f8609091e007c29387a107d60f142b988dd0a7e07ac6d4453f8712322c23f853f13d631644f6453f92ba15443b087410e62453429f8ac714911e86293861f0c120d843d08999152311fc49f49998712265c2c08e3d152631645484997922a313c4ae47a1871225dc4c48965132e266423f82b50b7a12bc37983f7131d1a8e645847f1c7a0fe435146098c3e12dc3d08bd109da13ac1e283d500b24ab42a485550c1135ae0a580e91b8d1e8625b85ed091e007c2d78d6b07aa1e842b686010a9235149568abf06c6015405d818f092a42f46fac13b20ed0db61d7836c8f4312dc3d04793a0421e4c7cb435381160d4a54fc555011d187e54f861f1ba749840474da989de116c25d82431b5240946e9824f1f4d371e0dc818e9b5336a412482531b8d36a66d4824b1f3d081641b8079040a1bba6b5c56d15b535161ea84b70a920f6c2778393157e02ec8bf4cc7891e35ea30fccc7053e187c34a4cc7998e32ec60d852706ea0df40fd81d90ae2351a663caeb183a15cc702845b217d090614482409943180494a819488e3125c23846098c121dcc384893f0ff625425e8c4b717a130ee8218dd704a63ea25e8c4ed1c6e01642754b8f88a2355a5afc0bb056102a68d480a904961f52575c307003e16bc575848f0c022e3c15791cf16bd2e3e0e38307032a06640c3873a83bb167c0ee8d6a968706b48bf439380520e4a575c307003e16bc24786010b2e13bc0e3875d9e1e06540cc8087030e0364575805700f20d4e1a9802e8b070334086432d855e09e200fc01f0b5e0c1c2c1848d0c02478c0db875d065a457c2cc848d02fe2d0a3aec5af060e123430083df00f1160e00f8583091e1d725b8c29304891fde71d89648ebb0c1c8f185af0c02165c0db86ef09de0f8403c832b065a20dc5b887f7032508162f682050eb92dc61f080790bda061c04e82430eb92a7629e822e8b07007c18391e30b5e160c0c68601036e1fde09a86891489160e00f848f00a20c1c2d786010b0602740fd4583860e32840c3c02d005246e40bdcc5500f1007e00f83e50fee061c0bd85a11999061e24685af16e213ba0bdc09d00a2007c1f281fb0052076454e8583091a478c0bd817f22fe10bc21881ad0356164c0c3813e8b0716bc1f2801f153a12343fb91e30b0645f42d7860d0c012a7e28e87e68b072a7424684910b0612345c745838b0641da54ec48d148f101466347f7803e12341f28cbb03160c2421784310b3a101427784eb255e1fdc4c8c56d0a911fde28e81eb08821f9c17186a30c0e1de438d871d88f21272351c9e51322291c7228a9e830f061c17c455988aa3932251c6a305890e262d5871c85c716fc54e418782520bba0c1c2970439007e3448187013a0f942d78e3100a207ec25d84eb07be12242f78601003e060c8b58470853b02ec24b41879c6201443fb8389013a0f9465d85af03f612ec0c384ea803f15cc2b681d9003e4abc8f1808500f2180414e818b17a202f422d8df520e9061e28e848f0ada15cc1ef8c3b0d120c4c02881fb03b2077401491e305c6061c72842e3862607ac72885f90fce322c23f8313059a45f42ac82e30945322e72489888ab315647038c8b158e1dc43534559a0da3e3480f8d450ab23b9a728c601036e39445224c3b8ae615b402881fb03b2007c95791e3010a0a7403c80bd0c02062c5e8845b18752cf62e08b3c9c63123c2d783e509de165c04c809d09760e248f180850c02062c5e5845b1ca638c401747f7813a0f9425b84ef09d638e41e2851d03d64abc2a4855521fa18243b986a10e1223cc1628ac70b021fdc5234e39896e2b6c2a681db1c710e2604e83e50711396e7fc90531a423dcc2ac8ecc8c83350482090690c82406269bc3ad1a6d394e03381409ca3163c2c181292372460417780bb1895393e18982f920e9322e64589ec9c9b28342288a129c9724cc227893e9c9328f454989d71c8b08a457d4e438b263402720c5cd1c4e168a336c53d0cd938fe2288455146138f6649855112b938ee4d9822913d938e62a68567047938de25b854d255a13b2713c2bd1c4d38ce4c0844f131138c60a482f91c57044c0a040098b4a00226f3c2b51bcd389e15f802e9c3b0a6410e4e1b892e383605d856a811f16d40474e0982be11ca61dcdf50291270661d89c09c0f292c2ab8a489c0b248429189169c07148c4724e018332065c0e0917e9beb0be46f7c115028135466a88a1c9bdb353c52b844f14c5353e2288d4e86af0b041ab4deb891205742394de785fa4a343044de58d5e1dd206dc0db01ba168a6f0c48f07d537568bf818e9b9f12242364afb95f62b1a6e6c5af1b99362e6c58b309b9b0c242f6910e95bf2b7c563441b8586106a6e5c1ef19e1150e1128542816f094c05b4a9d8b7a2a722a1c3c50a8537161fb89409b870a3418c4dbd83de23426ddc775166136de6f58fc09b6b38b43024cef99de136a0c8c4bf032136ce2c0846282ab16d40aa4c339866136a6d6c47f126d0fce92583f30ee9260e22584511305145675785149b571c8c8a682cb058a03a42bf84df085d367e2a78d9e8e730acc2e087389b4b154c2a789989b471b343184d8d9b1a1762341c5bb0d05367e2e98d8da20236326cec5c90a561792617c5bf07fa) (ReplayFast.packedGroup 6 0xc5c10e8ce4800310e4760878909f600041118841016a02cc18d845e8447022c044854a80031ffc2e080b5004a088c059808b010a01ec04480870aaa15ac298800107da0c6c12888111b6a321465c8cf7033a030414188208f1302d4012822301660c6c6724475811602242a6445f816a0224298856b08be33dc29e8d2688bf022c68f4439816a02cc76a84390b9a0c6a21cc4751d9232bc76a8ec1016a02cc28e831b190e022c043883b106610d421c8d3f1986117c6a244759daa022c043851d1cc23b4423a87890b26167428b8ec70bca20cc41387a303fe1fca657c0b3092e32bc76a80b30046045c16d8d149dab348c768c0b3092d3b3628e8c869d9302cc24c4ec7816a02cc8d64ec18166125c69c4ebf816a2acc2b545198a324992160c02d00560b0275cc48b06f21f4a75ac02b08163ace1c88c7708d93ac62408894998b33144114c898a4a322239fc089011607521bfc37f0e7d3abe25d81f7161136d66da83209c6f38dc1904ea18b5e3a82756c29b0a913aae95083c09d5303bc424457f8e423c042bf84dc9d4f11ac88d41d3839a074c1624ba78ae62e9a109c1cd04253a962d685b10d113a8e75d86289aff16ec6bf8c7e8cc7016433183809d4309ac0fe4e9b8afe0b12652c17300d1085610a8398953746ac26c49c9a46a161a4d6c9ad10de054c4e448318a9e3292010c5ad0b6202f401088308cdf16b42d8866f0b5e38cc0f78a7195362a3a373c6e714e118562d785b10c293a6622989289d2b2394077884c9d2715a42ba4e9199de0c542ba4e8f8b620c248b341bf872206fc2364e8d89160de42144ca980ba32a2102c5f904e20812654c05f00c632a26e5c5b50aa6372a745c40519e13a262d885ef090a1802644cc8908a63312743c057085139fe75b8e2587ee453a1afc4bd06bd35f67128e7f1af93a1634c82a49d07036406e846e9c5315940eb4e2582e635f2711d07109f63f9270cc29504891ad635a90f29b2b122c2184d918b52120c39b4d819b0205c40b68d949b0336040b98ef29ab336446ac4e15a256006488e4d5d9aba38640b78e289c27384c0b78e229b2338940b78e149afb36440b68d7c9d030eac20a88a09cff05c47774e7d92ae23cc0f788dc8f0b1e1405e4e7b806e01c2086c0d3021939de069815a9ceb0c1c0ca41e783ce08f2282c5050b4519ee1ce867a800b13ec0024e71806601c263bc1af02c10d5e016802b06ad0a9e63b8efa852309f415341e183c20a4410d4e6f80be018416b4e6ba406184c1ff858299e30f541c84cef853208822bbccf10aee33ba734c0ef090620fa341c5ab0d050fce22583f29b4f369c3034e65838a0c3c19f47778e5a1dda6c4c4ab0e4a1cd46c484da9cbf0c149534d6b888e35ac34a4e5389fe13e48474de98b82190e6f491688c2f068c3214045868e011430b4e51834e4712727c1e3043d1eae044808504e61eaa607c653235e03da1acc3592276303c25e863e87330fb41a583989c9b033c0ce815a9c930ca430042a38b0e0a8c1e34e43896e152271bce370d891eee92d8e730925001e00387ba9c7f16fc6f4924a9c7b02fc0198b0e9c771dbc35b86c5064118e624686389c6f1adc4cb4e3181de1e32703c3f708753816241841c9beb2cc46f291409bdb07ac6754dc7856a1b3a6d4c6a1056a1b3c39b8477168d302660480709b1333cc0f5822504e1361e15785749ad71d446b4c6f71d6d1f4e3e984ee9aa302746f04cf5891a3622679c54f1b0d329e23f8ca69047153c4114065836a019201ec0c300792e662428b9893d316ac4f44c5d833e160a12bccf304ae317467a4cf38e6e1d04362914d19e60c8a393c5a70e4d351624e8d439776181a5b1c5a916c534de15480bc93573bec4d54d2d897e44aa681c0ef24b52fce5f983208a3706f4240849e869b15241a6851a99c3021404583ea991719246968d371a85313e23f8d6897db0ad42514af389720ddc2754a5594a6155c52a40b9816a02e2575d1c700f12b162cf859105d115668e8862885c716d417142318b9a145a0eec5591aa1007e0ee8309003e08c41bc8ac513d648240db8309091a35ea562c48d0202066409d8430949312ec0fb84ec948f07a412247fb8aca15a4122453f834e063a118c1dd003e14fc2d79209091e0c2422d8689046114fe24783090b5e27ac29f837d223a1fec01486010bde1d744f6c1b7025a38024f5c27704f213bc15584bb096e09123fdc27704f20aac12246f98df21fea4ccc4af1d4907760ee8cbb06f2266240ccac5158d1e8616f85a283bb2bac0ee8441091e007c3d0881913320de41f584310852022c5f681050b3a43d458484eb03b626423d0c4410f420de467047a19bda19bc5c792650ea21d6c35b86cb0f4238fa4ccc68903b902a641b80a90d0d265e15a82fe8f432bcc15a83211ad60bfa398c22502960c02351c249063d187e23c8d028c130ddc203842e86c70de465d435f8aca15220eec1dd091e007c1b1837907d60d7c5238d1086c70774247801f0b5e17b425b8379161213ac1f586330c0215b46a28549255a2afc1b18105017610c40c784951be914fe2f68d7a83bb187c3048aeb003e16bc398853f1976306c25a836106fa0dd40f581dd03f6322c0ec87a10d4617bc7218cdd08b6393a3d0c97712fa259415a91e908fe1b8c6b584a28a7f1cc430f8609091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18645b68afc80230224097812d1822069c008816b0c322c343e78020802316c4083801110390d9e3ef801d055e091c1b38ae50c3205ac2348b1915ee2c9a234c16b02de2c5461e8b2686cf1f7c2fe810b03d609dc2fd82470c360d9c0cc80d286cf0abc2d682f90ae215cc04485890b0a17f4155813b06ce1d14288861503463a9463743678ae215cc2c485850bfa069c1b386d90c2a11a42a3461b95f218640b580d282171f7c328861b021619b42b885890ae62c442d78df70b0a0aac3b287450a2231840d14765834e2bf2336c24708bd013e027810681a716c4069465184d6186e08582ab1ca22eba085c2ab055e042c06280bf16fe49f4576419b80ae041a085c10b0ae615c42c48585033613cc28885fb0b5e44ac557802d003208045d9861b04c20faa30dcbc50bfa09dc5d1828507be2ef41a3866c833715cc02285710556066c630821d17862f14016863f176e13dc497419b821615cc022857105560abc0cd927d04ba1ee431f81a3189a1ef463a8be317fa315c166834507e2186c27f876483471f24497419b97862f145d084f9125d04462d785fd0ca22c6c0428df8821715cc022824707ca1e0c12e8ddb15e100762d785ad055e0a7c065824d0f46042c06b80d9003a0be409682cd02222ce45ab8b7f03422b3c06291310c5a2e9c0228bc31ce2318c57883e51765044601580150b5e16c41c087a3006e0abc2d6801d05f20b34085812d01b2035c2d7824d0222068c0cd4111818a15cc08841a3855e16b400e82f9059a042c06c80d70f461ffc2d78c6903451ffe15785ad003a0be4166810b026a036406b87a316ea1f7c5a68b071cf5068e1dc8e7b0c4e47cc2b98b51159e2de20cdcb69161e2d12088c5af16fe2e7c6348b90803b00740118651182206d4612410b8f4601b42d7824d019616342d6858b055e1ffc0cd811101ce068c09f82f9059a204458e8b3916fe00d408580c5104344c42b9862d008a01c2408c7ff0b1a162c08880e7035a0abc2d687a300da068c09f82f9059a032c01b8573008a204431380749023066c8f9810b16811ffe00e80230ca11f7e2b980448ce316b433847a3802a44743d147cf8b5a16c4221844b127d1f263e484f909f6316a3e4cbe509ee2f523d1c0150ae6011456e85af049a2ad401585b10702319c5644469955e14421e0c5ad05f22b0a1b3c5850b1a045417740d39d2a249a022c2af008a034c1b385890b0a16342fe85710a220f046268c4107620ed46248ac9027a478c093861505d50f0606991870b5a16c422d846907811e0e2d785fd0b6209dc3dc8ca28c2b31b4630827688d316b42d8868918a60ed456a43c195ba315c1d98c6e86cf16b417c87bd182e30541da91871585034e02285890b0a16b415582af0ae20d9c17c8c150c2a447c00b80d286cf38540228367250a2b221b3c2cd0f0611a41de82ab00021d140228367035a1e8c1e09285159e2da23c1c045250a30b2234c0450b1217f41558c4d0c2a11a42b883db002e01642a3824504ed011615782470f9201b402e83b9077631bc3de82cd0f9e04a409a813b0f062ccc5cf80cd078e0b448988b1104c209ac5fe8bc307be02040e7804518c91f3e3e483bb18511f262c485850b1a17f415787c915ba1ef42b8920923c63854288827718ae31b41d58c6f027a049c17547c98b5a0abc1d687c905f2305c70a8ac28f930edc1d685890b0a16342fe87c9159a314c2b8813d2412478c093851105d631b413b47c9876e16b42d88e1508b62b523dec5ad05f230a23dcc02d0032354a3d1c2bb16990f061de85ad0b62091c1e087a308d2116c62443c18ca648d41e047a385762c323c1caa907762d4224ac13d185111a6029861484bf17b42d6825f22ad05960d7846902c9097e3c185e308821e8c12f85550aca125c24881af19220f54678859d0a9a08943dc847f177212523dcc9091bce239a3dbc47f0902213a24ac6030b7a17044804331892a02cc05e425f8f0617942ba833109220f5424b854b04be2d7a072c0e502c11e8e24b8491035e3a2a3c2c3fd08751e0e2c98491092e06bc678449985ea0b92188c017005a0e02000c00109321e1418885d10fae306c0f587af0f6e47a40a9801f0f051e262e8801e8f0b000429187bc8df707bc722449980021f3c29287bc86230c443e442098412357218cc48b06f23382188c487016702cc045808708e1094623f8ce106c2383a000c0272256000210dc0850046004c0438107025a0652069c21b0a2501ee23c8bc68067120463c401b856a2fca000c0010fbe006c2e58ecc80371edc128807b0f061ec405a80b305720c4400d81eb00661bec69e40338f7206e425187ae803702d412880b30622385c3dc831900f61e0c00d87850a3a00cc37d8d3d037204ec55985e30fae16cc27c8db480f71bec24c403380ba022c042807b0112021c7e98f051b623fdc74f8ff51f22073c05f803301a60ed41a58c088df703a43d8801b016602d43c2851d0f5e0acc163869f21f21aac59891410aaa13e407987d689331ec43dc801b016602d43c28085010e14740c781b90f5e0acc2e083211b6a1b1c2aa86af01e6450427c87d68633094428e85e50df602cc24c80b5063241da128c51d1d86094222fc0bf1bb510e63508c7e8447360c6ac4001a47a10e43eb800108723b0428e84fb0fbe02d405980251d86) (ReplayFast.packedGroup 6 0x2c7e3f7869e963b39cc33e4b1b837a054c71d48318b4e20c217fc6b70e120bfc2c090fe87c3099c13784ef07c2153258cc5bb18552c5601e91ff243d2c461a88428961f380c4774b0787b6151a565c6b70d5e2b2c16947a387ca1e8a580c08504e50a2e10e8c6d051609ca572c30525322b92083c02b0032041a57eccd7123d18660a9847d0c310a5e26a829704652bc64cd887901de27ca30ec0bf0c392bb694782fe95cb1a341394ae18b3e0ba256cc47f1d61055e2de8ad88187030c0ab4ad9837a36d251dc873037a26f231ec63d0d2920ce4199168911f223c478401b81de006a447c88f01de28ea569c1eb23d12b3e0b68320959b39cc164401b837a006a565c76f05fa04348db8812959303ec081802e8ee311143b84ac38b7e180a1e8c3d11d692af61f68f14832316240c84ab98bda2dda054d1cf01512ac605f8e70955b05b47264aa985e239920d5c1ab23351bce2d486f28a73153c29c40a38906028a3aec5f90eb92a9e2a88d708e7316ac39c432d860a0cb215ec2bd19b92a8e2928bda86b70d441ad842e93cb16942d589e4834301548b6410d8342043254ec1c5067d08ce2c98232832316442cf85971ad903f608280fd03212a2e14b8220908311641928cf490770de467c48339776146a414c52d1d85209e2ba918b250a03ca3a5c52b05ee1d2a1e1c38f1cfd0cde15792b506590a662e488291b820f0c14c8336904312043a04811860e3a223b8c47f0ee1150618385408fff06f465847df8b7e0c7c71686068ddb169437647cf8b9245ea3aac76f02da1d5222fc30508bd1f260778e048f7b07bc5ee47b9890e0f441ba83ea8f47386413947a1891610a2375c0810dd50b061c9822a80170b040054783856a0b22174c2e905d60a5c130470d8b521c323b2c5bb0e8b169493746e585721d0a20dc6f70b56106c3a146e18b561d1c2fa87250d523a6c26d46df873e167467842ed85da144a33ac1b3092d19c623c866d88922b5a328c4b7073e086c3198051197914262848cee8c37147c2db92408c3345dc3b986b70e1236cc17f461582c2059c0d7846c851f0fbc147424b811a092c3c9458d805200b43b183808b0b120c372454185e23742101c05d040514fe2a08e0b05f914ee1828e88848700b411e8243052a01ba28bc5a915ad100e2288402829f00fc060816f029e056a285c48b183d14162b380bc89ab164c2d082e888d338742a4445f855e0ce21e3c14b08e60f1465543c1890603bc708841c874315546c3439f87aa15321b3c47f15150bb62cf859105cd053614d814c85b749ec247914924f908fe064823e854b06b429f428f868e309a069c0d31abd09860f1821c847f0a0490d421b896e13ba069c0d3092d084e10f850b0a09068e15f80e30f41061614780bc82ff03140384111850a2a72087c0c716b1034e6aa81b51abd01d60d8811680d709f412482a480cf002c8954045808a13fc36f91a51659013e565911c808b13fc1a283f1074100866be853a803b298c44f80ef13850046008801d008a2ac4027813b0041013e0088ac3008b00740228137027a3a945cd4045803a2e2475281391841007600882af003a0b341e09287055e007416685ad05f206e42fd85fd164601140cc80d2808b0abc00e82cd0022013a00ec2bb003a0044010cea515a9007600e85890b0a17f42b985711c2a14448f18614803b004400e8ab900423a945ef4021827a2f3200ec01d0042019c1578011078204540884021803a049c0928ea518410076123801d00420114035813d167e0b44099813d164501ae09e8af8808b008400e82af048e3a942c2858d0ce201d409882ea8043008400e80110b0a1634157824707822aa45668aa305d6067c1688aa7026a2b5421a810f0cb61b842b98571008a0e7c5704021803a00442fd85850b1a17f42d685b1055e091c01082f905de05fc5548aa305a22a9c10d806b0c562b620bfc5850b1215cc2b885130217447400c863e80eb2c345a682d1165d008600885850b1a0abc12382eb07822be459f82d1250e2c8a00ec0110b0a1634157801d00420bac027d1e3078100862c68261010a00442c285ad05560abc17c82ef0e8a06b48f18aa9157a0bb4556401d8ae615c4022801123c616142c4851703462b72008c5730042031403a82af0b5a0be411f82db05b20b340088261021600dc00e8247008a39ec313862923e6474c33a804f042613cc0e68ad303e62ff427d84d517e2447c5f7404f8b622cec1e38acf163e2d6c0bf804e804301d415785ad05f208fc16c8185059a0044130810b006e2e0c5c08ad323a6189c010423f830a2e3403a823f02522d0403a823f026a2c9c062810b055e16b403a82f9059a00dc41083c6847f06145c680c5002201b42d682af00ea061408582f9047e0d9c0a085b1003a013c0bf82cd006e2d045878b6486cf046c593423f830a0abc2d6807505f201b407481411bde019c088418580ea04ec0088ea5013a08fc0d38c3880eb01d415582af030a070418b8c10830b16c400e801100ea061459180d38ae601140694185830a013a03acb89018a042c008826117d2073c01b8247161618a433a81f300ea0f9460a407589aa15cc61440218fbe01d2008c7df0bfa042c0f58277003a16c415582af048e0d9c0088021020e015c22f85af160215cc6348b10804317ec2fe816b032a)) (q (ReplayFast.packedGroup 6 0x1744289868908b616d400f85af0002012c332811305d20bc42a0911d05d20bc4645808e8a831a543ac871b01d204c46458bd3136a146c437404b842e086428e84eb032213c42e885130d12116c2da801f0096322c3b085d10d12356a047c6950eb61b2c0a081b906422954047430d861a02f2289c0010a3a14465798379172213ac25d8ac8842f086428e8cbb06ea173425a8d01042e306c02c8001005e2fcc2e883790d12116c9048a450b5e036c5b28e2b003e329c4ff44d5860a0f8c6bd442fa2c222e210cc2190461098626a82608387070c19d423195462f7c551892c843308c4000854104620864186830f000202f2176c143250e051a10cc2310a3a10bc2e682f10ba200041768219017a071408a8ac50a22116c70a8146885f08c4217830f0a2510be1188001085e15062b88569155202f2217c54105e2117c2e6851d0916144c0e28115158a1354288842f250a2abc57783ea885f04fc8c3842e837f101424281be8a27000428e8bef1d2602f2260c54f11b512fe66888ea866f0c1419b435182d202a2176c5cd05d908c6289855509820d442d08a1304624a143d043518a26155450985b10b9a00041a88491011e17bc2028485088212fc2d143518a26155450985cd06a208c4260c441011d08c650980010a3a130411882170f0f122c1bd842b08520dcc564437b8916101c1bd8be88983000424584be86a316c48958067080e0d442fb878708510dee564837b086112fe26084be9467125c0d784728a27144c22081548f0f16c4895806700320d6c039911d0f0d144e50985cd0a26085c000851d091612fc288912b080e2c4225fc59d097e2b242154a1393022a7c57e89810d2a1d6c365851d0aea0a7c18f45138a3a144a4c0c98118cd144e0798d2d0a2527fe34a87590e3619524e5ce870855260629284531271228e0da80bc88fb11f45ba479d89061e721f9c3f314c910661fb80ef159a10623b0c47f0902228230cc1eb182907fe2658a7f142628d42d386191146229c24081ff12c229f429d8cad1302154c3b04961a2d2054c17f877283ff132c45188a7139a29d40ff8a78914718642658a7f0b4e284c51a85c1060e228c2d8848d169e2a042a78ecb1d1229f2451ca7f139a29d423f88a3130230442a987e291470abc3f48e1f044a07ac57d46198996284c52b86190ffe229a30cc4cb14ae284c30c8a7e8c7b17b47474619939a391c6c7829f03d6387c608451f8b821892265c5a50a3e23dc31e86590882132c5ed88a30c3214ec6568b610d3e03a43c6896109021d824b0c55312c1186630c892a9147110430c8a7b139632b45b0869f197d132e265884c8c7b1a2432c88f68a3f132c31e81551466293c45182b90b760fcc3f386071bd2147c3b98acb0ee9228e3ff88a28c7b21f44ff90ed0c7931d69308b308c7b06f431e4c738b321a3a53bca7718cf11444934a778d2a1d3c87c924b125129be2a78d888997319c5378a33057216ec2d28a770cb2110431c83f51a66132c3f34a7787e629da519c3f3146529be6338c7307e629ba639c4510cb131a604e848f0329319e1f98a0e8997369c2658d8e83c3078465b4409813a1022632c0ef1855119e247846698c70c143474c6189021d1262dc30b0c0130f65f4842a875308a41d44c399c3209d2204c48d16c210ac2048e00985f0ad45534c2d83d63062614cc7f0f1a07ac613c0e9183130961b08b470d0530665f58c8d1c3d305e6c688f0982330444e64c1586124a5a608c1ef13012db62dc8744800f001c5b64b65800e2d925adc00716b5068600381a09593001c56440fd800e03f22c6c0070b1914160038504976b001c5da4185800e06120a6c007029930260038e408ccb001c3324331800e0cc2594c00716512ff60038d368c2f001c30b4b2b800e2caa1a9c00706a52fce0038e268ec7001c3b1481d800e20725f8c00718310cd60038334870b001c1c2462b800e18aa1ecc00707b12fbe003914a817b001c05e402f800e00ba5f4c00721e92f9618f8225053e1fa25f1c3071b2d119e184809d1aa2065c1e28466869b12f41a64bdf8a3e24ba310c1bd0c412d262428b488143001c0504bdb889628ca310c62109492f561b987a0978b001c04e8e1f0556123c5f58617032d2f0e1a2836a977b0fdc3864bbb83d62fd25dbc4871c912ece8458fed09fe42723cac0ef0f292ebe1fb86f296ab12145aa4ba7a18a3ff427d90b48d471a8c8794b6996d23b3a58cc2b316312e862e485e6973f3eb47c784ff1f692e5e49989570a42256a5c8c3790916352a40dcc8f058e160440d4b8d8aaa362a5c1c4bb03b213b25c0c2b50d422b1c3a181eb094e13b25bfcddd02e63dba5bdc2491b412de63e480ef15990b467b28ebd05a2375a5bac153185d2db687a842e96d342c421a90bc86df1054021836e96cb17bc2d18b5b881a102c017422b888e3a6206ec0dd04552d06115819b09dd2ab60e88283045d1566556855916812d66262823b0a912d5e063805d05020fc48c84b519aee174a347c5b10d1d2d368518e531fe12d161498eac835706ac0c74b41806a031458541ab972e06aa13ec08104fa486a59fc45111f10e6655e8c73073116562ca859f0a252a8604e8d10932b36944ca855115412cee1ea81d696733a342ce8b089667052c71b4b2d88920ff45bd43a3857e0e8a593c30910b5) (ReplayFast.packedGroup 6 0x140c1ff8c4503a619cc0f9433381ce16ec52785d30ea20ccc32f89b5137a32244db433381ce16ec199886d137a1204211433381ce16ec527848b0e3a17cc3f088990666294238ec5bb149e356a32fcad90cbe1694602465f94ba30fc44c44238a9e1d12201c361059e32ec4df43f38f120fca1fdc30908450fce07385bb07e6353c2e9875107f6100a211c09d0cbd100e07385bb0ba61d44350842314ba26f42018c7f12f607ac4bf44238b76174c3a887330d42153c4e7840312f10fee37b80e9084626dc24989b887e7293c1f980e70b76174c3ac871b02020de475c8b5503d62fd438e89ba87e7039c08083f3091a16ec2a787e1186a0fec1b08479138929960fb84ee922731fc46d86a312251d863b0884894ab12ac6198a458a86208a509c1eb1d71283e3508c7f13061e32410c0110c011d8624087da8d27039c2d284530e6e1a4c3b08dcb104125e652e8979190226da4e7c54f139d27fe4d08a171b9625aa167c3f70b760b3a4e7cd9f095633142a1c1eb06c2150a167c4af00120e3c28182cf04212086410886a938f154464b49c596aa26ea4c1c1eb01d23ae24c0c5ab1b8d25fe1848bc4846308c45cb49618b7e1e122c6c0250b190f4624383d08ebb17dc3ae44178972105a462c8c518a10f362fc8279079a09da462c015073a17e42fb85ef008e0124700465f88fe2d9a06ac0d51cd5095e2d582568a5311fc32f405d80ba4642101c0c70405100e23f8402853314a414c4005876a0012125c29f0495163600b858c90df16ac64d4827930638ca402c7210b4a372c255882312da259c1b085b91b51150e60a85431aa11f862ec87510d421c842558c2510451e8e8598d25075e42aa3cbc47f142d1d86240885e8e7b11e451b446786c2119a34ec1b517c118de0a3863700e91a6e0748b548d2b11444e746938902221232cca17134e31ec44246378292035c0a345d7958e31fc4fb45cd88fe29722b4d18709e1144e2d79148899711fc50d446988fe120443f445388a625bc2a7897288a715442a98a2a84b732d446240e781ce144c23440e78996114c073825a8a47120c0778c9c88a7114c265c5d1003e11a6073823088a7039c58780e71aae039c025852308a624042dd85d70ea21a84718885684b72c3c6ab876118f62132073c25b0ba2012c073851d1a92132a0dfc1bf16c1111e1d88d1c84b7147412d852508d2115432c425b9a92039a090c4550efd039e2e68c1b03d6039c402804b04b5039e2e6851d183607ac65d804b01ce114c2238827141e2e344e340e781ce173460d81eb19760d842e8801f009611fc2da869502421d442c086a1058a211c471877f11bd1136500851b10fd096e4738bf511f1039e2e68c1b03d6012c073844d04b62834539897f0ad2283463f89c48ad31a7c9228d17146111362e68cbb0a3a0c141578d870ad20f9413a822d09a9096e228851d0b9a306c8c48cbb00b207ec0ec8d470aaa039c0f583610ba2007c02587610c6e2fd46b589c681cf1a6c12d830501ce113449a425b8d36173460d804b0a3a07ac47c893d11a224242da8d170aa208a435d86bf0d261dec12d8605053e498234dc4530d361a7231bc5a50c6e1e5a34ec453009617342e8801f19760d8460d81eb0e7a1a723cbc9fb11e21e8c44446378f2e154431b47978fc2259a31bc7970c6e1f864af885f0f470ad45bc46378452324c2be86368f2f2bc45b14763922621644b0894e8e7b2fd447888c70f2e238234ec903119221242a8848316c603bc46f45cd9302173432c84688d370c1407346418ba2132a2e6c04b0ba2129629284ca88d3012c47f40e7800214746c38541055e15a4073833d087b071405e441786ea13aa207c05100aa0662195cb2b03310bbe1bc84ea85d3206448442e788fe24ea115c22b10090b7e52484f10a1e1e8a160cdfd1a823b8471e8f3a843331b423442178cca13aa0f4c2f1061e045417241218e7a105a089c51b1099039e1958dd281bb13c41ba87628097012c8c385d10432007c10b851300960df416080e701ba139c34486950ea21bdc178837506c2116c2d780010a3a2914173812102260b7c01781df03d207dc1fa840f073e0bbc3b0841705d229ca177c523124223bc42b869d12750b9e2e88219003e085c289804b06fa0b0407380dd05e200041ba8bf308b605048908c4b05ce164c17781a701790b9e16082f10ba2086400f851300960df407380dd08b6050434486950eb21c6c0dc83db07c610f42368ca70949037606e82e681cf0b0417880010432012c1ba837d17e61744289845b003e147427687630b3a044c17380e70392461c0a042e78b6a1a6c17342e98fc215444bf42e78ba21a241ed8391194e356a160c0010432012c1ba837d17e6085c2e8851308b6007c17484e705ce0b0408981151682461c2e8845b0002052489080bc858300045f982e90b3e144c28e82c114920bb4890821d15ee0b92174c5af0002147427687630b3a165c2c8811305d10b9e02591870ba2086400f804b06fa00041ba8541255a144c22d82c10b3e02c408a851d03f62e0c1c98bf30d1216bc1668a4502920b9c2c9831d0ba21a2422d800107b60e4488d8bef0c81168e627894485cf077c1738bb7081d167e90481448a833b64000851d011f361c0a6845e8097085c10c851d09d606442c8859f0b2e167427881eb15c6))) (q (q (ReplayFast.packedGroup 6 0x2a62373c5a717811b7e6c08e1301a51b4628285488d57009c1c08ce08d071dbc34190f28d37089436f46938aa63b2a341c22502961b7a33ec48b169d0ec685283b12151197e32f87a28ce70eb4837465f8cbe346c1da90a48cbf0eec1d68d1c8b7319cc32f85b88b3f41c42cf81768ce7429468d83b32151197e1dc83ab1a39196685f83ad215d195686290b5076a349a27bc4f909ee3fd2324c5ef22c9182e3a38b6319261c9440442438986090c2d246098dce115453845d78b4e2fea2dccd21075e42ba2d2c3d30a99168e24b846e8b3f0da48374349991619245d883488afb033460785828a8700ac1c0452986d2313a26cc5750682053419c41e18aca38a40f0835e869b15941a644cb897613ba047c08f1db10b3e64c82ce891333a41d58ce688d311a427c84fb212111a67f484f71fe508f614a823c88cf15242a5808b0141015e02b8380811f1fd4047444d8b4624ea211c0751add104e3b1890287e70fcc67643fb8c6e0cea1f9d003075e402a1a4c6490f8d0b3e1679080866742447f984fb21450b3e68983af21150b0e2d487470e4a0da426c857d192508466698817199d074e2f784891af5001e75c831906f2122c3048d1100a2001c757809e81a3265c567925a8013034400481d311122824108844b144108460de848101ce1f720e9c0d10012039c51085b90896174c3a8872103a617cc26584790202289c5aa836106f228ac27081eb12fe26ac4b941d38012034451085b901ce112c2e987510dee1d3c50881d314361e9c1fb8eb714560d8447889fb13022d442538aba83a700240688a210b72039c22585d30ea2174408081d312e61c9c00f8a2a83a7112c2dc80e717d606e45be400981a243b400441cb88fe25aa004c00901a2072c0e9878908d1074e07380d10bb21d44350837903a607740f5848108f221ac441869b19d5077618c8eb9161203ec081866483a70de40808eb916aa07ac23c89a5158e27d20e5c0d121da072c00485f301a2039c2ec87510e9e1d4c349847903a611fc4ff41d382021adc0e989a712de27dc114839683a71c844028823059e26920e5c00901a2039c87685f30ec207740e585d90eb61b2c3a886a10be604042da8c1903a607ac2eb89a683bb17643a887330e4217cc2348a550f2d072e2ec87510e661c842f98a05090212ac61988230a8621ea004c33303ba03440738b3f0bb21f6c3a8874f0dee00242a880d106662cfc0ee896b12be25b41fb8eb70b720d8465d896712e212bc4c04009967e17643ac871b06921e2400489a110d606f40e540098f12002450a8c3f110100263c48b3f0bb21d6438d874f0dfe1d4437b85d107e61e743cc83f71d6e03a41b08cbb05f2221c00482c308b621f47d8838f0b3e042410843f3967e11321a4c99d1402280c61f83f707f621ea0eec33301a217440ee833301a2039c2d285d90ea21d6c35087370d96153c2298a05134e196450b83fb107e16040748c2d05890cce06890ed01ce03442ec87590e360ccc3ed85510ba20d244b4801f1862217a1a4c0e701a217643ac871b0ea21a843a7831906f2122c757834908260fcc07480fb0206108c33289a31bda2c221f9c3f30fa5108e2dc831901d203ec0818665161207ac5e9851b10d5104e068899d1a562d1c65d8a07095e26044f7434986f2122c0808d510c122d548d3433381a2039c199844b0dda153c50f433381a2039c3ed854f08a628142ec87590e360ccc28d88848667027408083090caa02ba090c86701de261a068c0d1024223c42dd80e70baa1d44350875b0d961adc4898922824316ec07384130baa1d6c365916101a20d244788121084622c4228847f01ce16ec2ea87510dee35fc0f583328827034447883490242108c15985bb01ce104c44e4423856616ec07381f3088230ac4c18bf4824303441a4892310b2174409081fe882731945304333866622ea1a4c0d10b76039c1a485d50ea21d6c35086cb185223c20e5c45103950cce1fb83331d6d100e75c83791d5e0fce0fc800686930344533830901a216ec073844b0ba602741a48a6107ee14a21a4c44b020225fc5dd88f086671a0c1b084a709dd029e33e80a701d2119a115d1e319c5074e2ea87510e661c84075c4ab186a150c1c640d181a203ac22a8d3281d7034419980e71afe07ac2208b390455034620983f3066603ac07380d10efe211a068c5bb0baa1d3c35587510d42199c2e882b31afe1e3473781eb0082306c22d82f901a20d8488f908b0f6e16ec2ea87510dee074c7348eb710a1074e2dd85d50eb21c6c6188177915222bc1c788a081a3308c3c685af098e13bc20190810b3a129c2c886831c9e03441a48fed06e2074c368860b02ee1e42209c7890665100e2779081094e104c34143f387e60ccc07580e70ba2007c3bf85bb0baa1d3c87c924b10e10fce073833306f716ec2ea87510d421e340748a131afd0cce19989430b76039c2ea87ef0e9d0cce07380eb0936153c3b242cf86c22d520f9c3191d5e0dec74640eb87e6039c527833308462b642dd85d30e9e1bfc3ab872d0ea21bdc07589b9136a26dc201913e81d7131c2dd85d30e9e1bfc3ab872d0ea21a842d2878d18fe1cdc0f580410aa2306c1678e3101d6293452c880f14be12bc1c781f310dd0b3e4498897112a0b3c44d44238666238c07385bb149e174c507875083e7) (ReplayFast.packedGroup 6 0x1d9207cc47f12e903662e086050ee61adc34140c388fe26da01fc5970e9a00fc27684eb07ca44741ed807906a247ac0db403f8bee17bc2f6808b048e036436c80f903ee0974274826516e238641f58bad078a44ec9048ab717ae20e433d88370d0e2a941f8803f15ea030a07cc5ed01b21b642fc859709de461c1f2827907b605a206cc5970bf2036413b83e509dd03662fc80d90bde03e4904911b0c1903e6045824724f60f7c90480790cf61f5441b86e9148615b40ce80c9154a0e9429e83ef05061ea206cc57304e9022e2d78309013a022c5f58c6901b203e488b88830b2e1d740c380bb09d6091423841c1891e0f6423640f981f212dc3a6873f12da207c01740f986ea0f4a045cdcd003e14b4364808b01f20372045c48f061216bc045880315d6180207cc6c9003e0704191809d091e0c2407c819702be1a3438e83db00f2307a364c09d091e0c242d7802b06ea12e43dc84ef241227b43004323864619ae296801e8cd30274196432386460e6e15787e88647373452382951b0d095e1848b4e83ab340c34f8707248a0e6c0ea830282f3095c0bc86690cd61dac8a686c90596095419142c38aa60b0a3a0c1eb0d96309a359c6b301d2496c34f86a1248a1b145f283968d67123c04e830917d6065c0dc8b328cbb054c17f4641813a190436286a10d6e496c58289968c830c8418f81b9053e31a470f814b15a510e62d4881a883f17bc2438d7a881f0c142d2439f97722b0a1a9d1631d6d094e6d18090840b107c1c041ff88ba12420e8c74112c904467da904d04a6377a054c40f03f5009e00c8027005a17b488e81ff08721ea40548079148605a45b887d5040a07443f29189073e091c3ea8aa50aea0444274869110720a3e31d828e81530064015802d078a0d4c55b8839075a0f7c32e85730152054221ccc0d02a107fe00c911d036e006488e81ff24ce05420ffc1ff0a3a006488e80270aea05441cfc3850c1907fe21c8019223a0e7c0ff865d0a56006488e892f0bda24c42ab8c430d6605421cfc5ef0c8229f400f88a7073e25ca320c58f0a5a178c32e813d0bc910e62f785d10c82007c4b989ad0c82174400f85ed01ce25e44f8888b08722c640f580ef03ba28c24bcc5d10c82007c4bc8153109925e62f7892a92e7165c4b5867a8873499456f8751087227c24b8c459124d25be58482ef03d6147456f48258b820b4c6f291688533209494282988cef1bdc3508d91090619da40acaaf1029034636586a90d7e03424b6c1f903ee00ba4b5d209230e13ba107c27f041d25a629581e092cf15dc60b43498c7e0d22454c8a9075a0eec665495f88fe2872261c1f70916130c564840292270c4c03c48bb83de0ad428a45078a0e0e9a002c0c704fe0012458cd6703bd22ae67e903b075e40d2454cf77076a3322450cf7b1f060ebc6674543802a150a440c5a711010c96192842c8dd72fa421646df809643f22a2c5450ad50a0e03082828d1b1a3494c827488e315cc3f4428383a20a0c3754223890e0f6c23842098dbe08241d58222913b17fc13783ea86ef10a41bb8ac89137456c3c140dd949200bc0fc80dc913312ec532437f8b3a0dfc5f4489788922f223bbc3d517a114062df8c070eee140244ac77111271de49254889896e3c9a10cc1d90431220e2478ca081cb168407248818b5216ac4e9463386c218ca43ec48110b51fbe23f8a928f7b03bc49f4741931203bc434471f8aa61d02353c4791b5919f6221844f1251182e2d3860a8c2317cc23f893511ce1ef43f7871e861f11fc3b281ef11cd09c647881ef11b509862e585ad04c20b92046c30f0f0607ac13c8271011a08940bc8611072d0c3e34f86a7248a19ac1cb8179044a023413a4105820a19f20e1c307061e070a43dc36907850f4e1e98d5090e311fc4eb486f88fe298a2ebc5530bad0b0e22782c290030c1c0e388008baf07bc2eb486d87ee170c37943c3889e16f41e1485f889e0fdc8b9439f82a628d2198cad11e4e0e7c67881af165105767938cf115a2159c0ae83308e8307bc2d38740901f11fc407434d869a38a241fc1eb01d225fa355c0130d55130e24584c306e60f4c13283ea905b2ffc478408981122c0240fc23b1829205e11c87e881431674050815f19e1203e23c8a5a901304ec09a8bea8e831d0441685d6900b0c1c0578e7501f22d0a400c0ff1b351e9e3d38c528fcb00b43f241bf87aa06fa3edc3050fb511960a984648fc342cc27f8ffa8fbb12a443745258fce149426386408fb7121c1ea8e790b16162423683911e4e06bc282467781de0b2c26b86768f7b24ec3de88d08cfb01345aa45a58b6219f2261c4c30b49101e2038bd48fa7169c54d40d580be0352195cd2f06551026184840887c312dc1f04419890610623e3c5bf1a89053e0ce814e85b73a8416d47a7875e31223d1c2b3056a23d21a6caaf06991e764008efa8f33461c09884308f23005c10f41d38612074a361cac916a919e618382f10d8518762ce859715c1174e077881f0cf2174a072c0e50b450696755861c829317fc13c4145829205140d281168f130fdc428477f8ada0f6c56d450f8a3a143c073476588fe23420eac225078a07523b1c2ab05261d861f382748ea71d4c45483fd11551d5e1fc8dc48ea70fe41fb88b4800f2d2400347458a3a2b8c073471d891e2a82376c5bf0b7a)) (q (ReplayFast.packedGroup 6 0x3f9c1dc80bf02d605cc0b88f4d1e0607247248fe4829f053c095421580be041c71a803b014a09ec0cbc8a31fc9053e0838e35007602fa05bcce31f1e02dc7ed410d820e38d40b9803b1d3a0334086814f0c9603d42c3863108861b346988abd1c2a3fa20a7c1071c6a18d42c3410d820e38d462e89c90ca503661e283db07be065c7f38daf0c6a480c06c82151e0503660838e350882033c0a7861f021a036210ac0931fdd05b60838e3502da033c7f68c0b02fd065e0838e3507be06362c38dae82b72ed40ad8fdb051a3f920adc1071c6a033c0ce866102b611745da818d1fe63f94149819706b23fa20cbc19d00fe018c1f8823e831b0a6c7f2417f87b63f9a0b7c1b9020e11040a14039807205fa095d18719c504662b9856d1fb63fcc140921e817f2ac405f876c820f065c083812f1e99041e0c681970266338c062812b1fce00e408c8107023a3a740cf912b1fd21e7c038862705c21b347f78497092206bc22e8f031cee2af40b78feb03870f7c6d7418d8386065c5e7813319c6031410a818b031a307a10ac12b1fce065c0998ce3007205ac0e18daf012218d492792c715623fc43cf852b172a37820e1c1970232116a0cbc1971fdd04ae7f7812b032f125c2cd81b305d904ae08c845b07b6065c7f7852d0bca164c09541979fde046402b835507b604ae2488497035e0e4208cc19702323fa49428bcd179e1e842c985a100cd04660cb84071fda04647f38b990385046608c86751fdd046608c8197230e051a08cc1971fda09041f283db1b5e3fac095811919c63a741d98435042a2ac2120cb9922363fba0cbc4251fce04cc6718039082204740978e9d1e9a067c062819707761e7c7f88aaf0a0e3fac7f9857301060fbc7ed828100b9070e8958fe9075624a421a8e9d22663fba0cbc0c5007201c431486d317860dac7f48343225505a62b68ff282bb4a147f440f9833e03660938e9c81872e0c6b040b3838605a406180f90482345c11486b501661afc3bd815d053e14b463a40c3832e030a059c1c3059a02cc06c8009152105760b481c301f2090411486b5053e345c35d87350d721c8c0cb85f304ba12ac67985550aea14740ae84da8483065c06c88f0832f03640cb824102d2070c07c8d170d7245340ae8ac6848303e40b480d90d4e065c1a88e4518fa0b9a06cc6a7038605a41ea80d90aaa152c1129169251a43ca0e1c2770d4e09040e18c90848309040258a9084831edc00f824101f21f9c1e98871056a07bc8f48aa715f6052c34d87ee84831f9c23841c383860f1c54841c38a3a14ac296828301f2091c30840c3818602ce35387b7060e03e412380b3055219240fe815d05e22eaa0aec0f9048e0c3c14140b382ba149405987b70d4e03e42e885ef060e331c25287970646155459d80e70482345c922874f0c121762059c6a70f6e11dc05991112226070c1ea8f271bd614120e1c7b70d4e057423b81c30bde144c0b482e706ce155c07c85f30b6e17543a8873313320d9e07c85f304821e9447843238d4e03e4252815d1e5603643b982410d6e345a0e1d1130386039a154c7b70d4e17bc23b851282bb0574154887082bb11dc3db86a70bde144c0ae847105531edc35385ef17c50a0e23f8938848311fc546415d88ee1edc18386a70bde307c07c83d303de4444889815d0a3a30bc19887ee83874444198415d88ee1a9c3db91132222057423b87b7060e1a9c2f78c1f0c9203e412383d30fde08a414185750482070a141c0f9048e0f4c3f78229079e070e0fe8ba2832f11fc49e416988fe242207cc6a7032e1edc0b480f90eca11dc05982f1013a0c1c0e18bfd0473473419c419781f21d9423b823882d31d9407c847702d2065c11cc0b30fb507061ea8f270a96167411c81c119e105a607c87b70eca0c8c0b483670a4a35d20cbc76502d203e4141852512be17043f783d3055214740cb814b0ede1afc3bd83a10c090aa62f987b70eca0aa40b480f90a4a257c879822507350aa625586b90d761c8c39a8a450719065e0b4895f08ee02cc3db8765013a03e41838c69032e03a41ec833505521fa470f822503d60f4c438889b21e50a0e07c87b70eca0c8c0b484710f2e039c14144a588fe28e21ecc0f90f6e11dc889846e850705a407c87b70eca0c8c23881c717d603a458c825d88fe274a0b4c16901f216b43db830704b905a607c87b708ee2ddc04e816900f2117c17981cb804e31520b4c2af239d03e60b481cb07b203e20e5c16901f20a0c3db809d03960c2423b84e1094a07ac70f8011170e1a9a252c5f30aee12946b944e18d4e1edc18484770bde13842f985770d2912962ec9101094913860f588211c3d12962f984e10c66259a24dc2b50bb2202c41a87410eb50a0e23f828288e311fc54741cb83960f6643787b7061211dc438864107a711fc51e43a596b6382401741cb8f6e012c0e5808b094a17320e5c04b0f6e022c292849b0f2d03e60b483a50b6a261407c86070ee61adc1e381cb0d0600221e3c04b0fcd0e9623f898886a30ad423b85f30be216f42ab84af186e1dcc35b8743132e0fd41e342838f6e022c18484770b9a28e432089d284ef11fc47c41698b5a1edc23b816904ba2e142f7827708fe1cf213bc7b708ee2e142f78d730f6e11dc5c285ef0d66203a12ec7b70c92261204cc09906fa0faa0b4c7b70612) (q (ReplayFast.packedGroup 6 0x5ee8b780ef11f1040e1ed8b4a804f009c0bd40878916101c003837902062e6404341c388aa070a115c5f50dce1aa474d42298052008c3c38542842b12a42eb420585e606da0fac4791ac507562e581d522e105b6454816c83c311640eac0b308821f1a0c9c8e7112a012a057c48f032602bc5fb8d4c80fb0c2403e4099891e0262061c5090185073e1aa820481d7164407541c988ea1b420c3c0d7084505ce18c8172821b0c6428840a9873a17e42fb818701524a4c0868200837f17fc26c4113827a1e62075c5890c39012e075804b022620ec025811308b203ac0808b611256239449485ab125a102446785bf0d25044e4728907056a24a42d58927016619f4089892d0b7e0fdc92586251b4e1dcc2668d688227249c49483f711ca241c2d580eb0b7e492c3b9866b170103ae0758917109a06f4590892881d724a442688e50226249c077848301d611043d9411381d6012c208897081d7012c3e7892f05ee17ac296892d125245bc47b85c111ca0acc42685ab090203ac49386250aa6153c467840f126103ae24084a907ee19f4436878b09ae1062025c0eb11ca24cc02581c90916044c1b18379125e16dc2ea87510e9e1a840df41138226070e22589288227012c93287590e36245c08981c3122d0726499804b122e249c2288c3f109a007c0e1c92d1b96233c24d890681d724cc47280eb0097147402580e711ee14940f0892d0e8a143c1bc81eb171e2fd2075c8e5126616d493287510e9e1a84075892d003e213461f892709160de40dfc907168e06fa075c93311ca49943a887330e4216d46e588cf060a0724498854f01d6070a0e4c5a514ed070e630884c837f2b1c4c081eb162506d60de8b20836711640f941978ec235ea038c3051b0e292401f80711af62b8c157830507ce30e2041c6f70e12020a0c6ce290aca12f440a40dd882e03720bfc04b24c905ce245840282df33fc2f08d0882db3e1c7be83af19a505a615a89fc82cb12ac37340a18916101c31f90d90922101419889cb014206fa0aec53d11e1056e06885f4829f48242b44005a16e414c69090af1ff20fb4002412b81de10e208cc55711e10436134803f1af5041e5b490bd01b224a207bc63f223e03da07cd07520e20ecc68540f786ba13ba05ac0b50ad5036606c83bd076642ca06cc4471a4902fe0a981d4816f11a45a640ad889a24ba053c8df119207bc47f40a59cfa3eca04fc4830ba5025e2218516810f027c688408387f2029a01bc0c717f200dc59b4075a23a00540248075028501f604b827480e300fc26a403b895e155c01d406581ce2db202cc6e11059010e3d182c68077154411482b90a7d00360068e53066500ae7119078801b00ac7a68139230e00ac7a6803b1fda3f9c02c92091f1e02b40838e35019a017c0068feb068e010c041807100ca003a038c00d1fd60d1c0838e35082a010c0388371019a07b407b80650c9d01c636b8065a3fa046202cc059020e38d47f68fe7082a00347f5834700863fc41db91e31b5e0dac36a850d0cae3fbc781816507d50166006802b1e9a2f345e7848f0d020faa01cc02b1e9a166c7f7402b9fde01640068feb00720fb47f483ef1fe601947f681071c6a4a147f3841500e206cc1d3912b0a0e2b040158ae91fe229d4025811680e3041c0dc814280cb3fb49428fe7076e141c7f840399fca01647f6800d1fd6041c71a80711fce010c20a834700ca338c1dc8ea3007101960838e3500b23fb40388fe7082a3fbc03e8ff300ca0e146d780870f9a033c781407d820e38d40388fe700863fbc0da8bf11fa206e4142807d0c56021c0428f03031e00846d7877d014901f60068feb1fa214f47f38fdb24123e3c5fc828f0d2101c609580591fda01c41d9815c80e3041c71a83e51b5e05cc0a7405980e23fbc0068feb00fa3fa41f680630106041c71a80591fce1e7c1d680f91fe215cc2b68fdb1fe6032414092ab246a161c056d1e31b5d01667f78071001a3fac03e8fe906960fb422081071c6a0f8c1f28daf02e6161c31a86310c96480c36683cb00b2049c74e810d18ba10dc10a82510cad01660068bcd179e338c1da8ff10ae615b430080b70f360164274826303e901c67f781071c6a02b405f8ce3006a03140388629246a0f940c640bfa30e02b605680c1018a08ac6d740ad801a3fac03e8fe907da0d2c7f380ad0c52041c71a804300c6020c0388ce301f24aac13d80bf010a065a05fc1071c6a3f9c021800d1fd601f47f483ed069602b4314807119c6049c74e8daf07d605cc086848f0f1e0852056cc71001a3fac0ff83c880fb041c03e40939466124203ed12b074e1244243835b1b3a116a006caaf07be36bc03e8f4d020e38d40b983db1fce010c00680d919c61e7c05f407d83860f6c006813900fa2abc3cf407d820e00341ed8e3500fa3c0c0b8813919c63f9c02180be80fb3a9c7f7400d83863fbc00680931e0500360068f4d1fde041c71a81731fda05bc0d9815b0c9605b2006c1c9155e05fc7f48fed023e3a7421a81071c6a0d141d5823f001a2d4c7f883f102d100ee08f8e9c801b3fa41a281071c6a1054031803b00fa033421a8fef035208fc5a9800d015a11a42c1857d0c9a2ca4329865b056e3f443698705039e0dbc30d8456847f105401d8ebb0db507267f68ce3020e38d401a8bcd179e0f7c1ee83db1b5e) (ReplayFast.packedGroup 6 0x295c4e680a3114d016e73086c2804705fc5ae875080070e0c036884301ae048401180df0005008e13f87f08007210c2b9838300da035c09083af076602ac76980e3019605640018f7b070601b406b812107660ebc0708023029a434427f80ab1da60b3c0968e67006a016c03f86270526474c40988aa8007067c147805d071e000c13b40e38766038a070c38300da16e206bc06d0706035c2dc40df818e1fc206bc06d0052303416c82ce80ff0e0c03683af00464334315833502b222840cf807e81570e0c07083af01ae399c036838301be0a6c0148023002a1bac623812101c616e40c280ab033a43347bd862b029a20740ac90d1016622ac27f88130d0a495c36086990ac60a4429b8b34830b06c401a83af030a4344143805c830b00d40c2820302b1038e1d7884307e20efa070c0e301c20ebc624884300e601b4014821305ba0b3a14dcf311e5a0ebc660407f80fe2d5a101c07f0405017603f805c81ab01fc06a428f80fe0e52142c07f0c1d0a0e03f8644801f01fc007427b80fe184a13bc07f0ebd09c603f9192817302e410e426386fe0ddc215425381de2c74164424f8b5a14b42f2808f1d2e164c2c887c309d60e4c24383db1d65092e22c803a835f154c37041a983de182a0b7ca49148e38641558574823f17543a886a1158e223408f8a3682c724dc61f8852823f03bc28c409582de341a048c7930496093c7d04031a13e447400c809123c6461c88e80150032012404a8031210a030484d8139031e123c0d7917f08d60faa060c3ab0095025672e90851bba05ac5bf81710272047c0d48f2521363b140b1809508ba425c895908f075610d41cc4031a23a00640188091a256423a018d11d009239748c3908500620054009801723c637741a282631ede03040488f25035e058c04a845d212e0fb412983c8812301fc8f18ddd223a005c0099187210a012472e82631ede03041a292091f6600c406782712136049c76282a301220b343188c4520f2303401c4271882a1f32131c13921361e1c740425d8f7a23ca128d09f09f64232041c5cb0bd10206041876880ff01fc3b9924b0f8901fe03f80810d6e0c043da42419e7a3c3427f8f32847f36e46ff84ff1be508a63ad86cb0e9e43e4925842e834f4acc13c4187924a06f442d4147924a00cc42d414596462c94300404d8862013461e403b85ee00ea084c48b18e610aa07cc5c30b8e2402050c79d190102361c0805304f101d6462911c8077023447485eb0a5a0234084803b0a3a179c2c78ba122de012c3d788ed071e01d40a388470a021124463848111e2154c0508bbd11cd02362f5852d02121474046892d01f205144a140f98bd614b4046892d0bce164c2c8894308920cc469d408d8bce164c07c81870bd601d4084803b0b6616442c7916f047e02341144147860a117c76c8b77034e1d8c18d408d8b560acc28e871f028e234c428890b060a0abc76c81b90119051e02584a9028e2cb419888d4847f179c2f5803b0212164c07c8187009616cc2c785ab0a3a1c7c11f8305055e051c4a3854f0aae29bc3a3423f91a6140446d42298a3a094438f88c8828b14044aa40f98bce163c8b785eb230e14b4114814500ea066c213823f125a2e8488f8c1f01f20ca431b423f847e179c2d9858f22de0904128c14711f509062f5916f047e042425484c706c200ec28e80a709ba1ca4354878311e908fe159810909520d8401d85eb0a3a0b1c352872509ba208c2f385910b1e17ac2b6823f160e09c211fc30507c6307a0bdc3071b3104861f9848907720ecc7ff41098bd614b42f385930242061c084803b174217ac0bd851d0e3e254a0c3c477085202ca0bdc5e70b66163c5d088d9128a051e1828c1f1db2012c23b81b9112d04865d0812111b217ac2968361021200ec28e8ba122de24044a982b303de0a9a090c3050bce163c5d0916f0b5a461c090817b047e2ddc88b83e9030e066c0a3824d04f20cbc49d8945088641d211fc17b0242461c8b78543028905ee29685ea8243179c2c78c62821304845d0810913aa179c2c785931d1a122c4f38b770b4e258c2a98be310ea12045e3412197422772084cba113ba201c01dc03b174223bc0848075024200ec5d0924b0ef224ec07787711149048601d80e9174204841208a8482432e8401d89dd01de01d445c403b84a200ec49a81098bce03a411f403b8bce03a42c986b104c605ac12885e70b222e842f5916f024200e401d85550aae13fc49e804b0a8e2abc224908a807700ec084833b016606e456187790e36127c0a1c4490095042601d825101d21f04084814d0b364282084d16f17ce050a01dc17b04a203a42f588e705660c1448488d1007624f412e83290286042471f425da0f615bc3e08a9d0a0904862848aab151608d410f831504ba005c014833f060a2f2c23381210aae41ea090c8f118760482131c07504a2179c07485930d62213a12eca8b062a0ce2128c25111d203bc128885100eb45bc03a425180961044059825080eb0c1c0e38d9900ea0fea128c4451b2505ee8b788df01d2179c2c986b102f509062f3823f8b261ac20bdc5e70b66163c5d0916f047e285450c8a0d071e2f8c43f817b0212112421f8703112508fe2f3858f22de03bc5f1884882f703a45d0916f02f626844d189a90286120c0dc8443093e1c64380885f133d))))) (q (q (q (ReplayFast.packedGroup 6 0x226184809d04ae02240088e1f034e0cac07f822681130aac40b406d890604aa02dc3090c8100c625984b105f6003a015c13d0061009e3c9809116f63722012c1fd01490026651808c800b2ea4012852d0012097c0028299092e02ec706807e804b0bdc004824f09210026012803b004e048c414852d17ee341400282f70bca16443e1839309d6163c20b8be30336002415682db03d60a6431f8e91088200e40108251128a21d40908886804f00942968d05000a0bdc2f285910f860e4c275858f17c6066c7108009029e0ab421e813e804b14b46488009000a14b414c8aff004a11641d3814f1d222d7c6e1804b0cbe19541b080e2804b00240028b5f0a5a2dbc1c9811705320e9c7488dc315fe008e5b4894501c22e9a004c0050a5a15d46488299016a002417b8d05007606fc12785e5016611042c785910b66144c275836107b62f4405680ab082601b43d184af00450026002852d19220e9c01283db17a20022012c31309e2482432f804a8013001429685751c1a32441898009004e35ec185883b074e02d406185af0132447401281eb072607ec10b811706c200ac02d8223029606040be8141015647a40f0890a80b7045c18988b10bbe041a015c313005602b2012c0b30a5a105c2ba80b519222dbc3e184f10b1a11042538361074a02b405580cb00da1e8c2e280238eae1bca004c52d091e0f8c08684eb0b2214b400440058b5e00140118597222d008e0128005096e008c0018b0302de165c2ba82df09ce22740cb4025800600142c885e3192201c40d9829f0049008e00285970b5e45540e980050006164425b807100b60224004c0b30bc611040f080230c422142002c00309da027c13485750aaa13ac18485ff00e20d840f58a4907b61ff45d480c30012178c75f85b304c60012004c4ed03d60bbc00440058626461c94283db013624a406c8004813f000c27583e3007e307a04dc313000a110c17488e6800b001485f408980062bcc01f83190a160de40b984f1091603741378e831a21019603882f900ca0216189907680cb016c2d78e790921016e00185ff00b613b4278859d00bb0f6c049405b800609a42ba805b096a386a02dc0030bfe13ac1ed809300063b440fc8a4916b61242012c1e1019602ac011806d0fda2142011c1e112350026220806d015616140f088508007002401180030ace1fe2011c009007e16bc2b6826d15b5000e001800909ca2afc4c84009804a000c04584e903ee070c00483d100b602cc2da8d5a8013009429385b500e2000c0f5800902fe1d44350808b0e9e43e438484e90a3a0174059802300ca2b1c16282cb023e16044478f2b0a6a1182032c17f0e9e43e447886df180e08a44e0405d892207dc263831902e60dfc7469209074e04bc5648135068634547b69083211a03141b640258a4e14b44ad808b00e2009401bc877138604640ab40258a5a149c4ad851d004a28d45258501147d0096293852d12b601c428e802514ae29b42808a68804b000c0f58ac70d421b14190852d011601c40c34009811614b4038800303d60094004818711e600dc5058bed13f900de15984a3124900960458071000613a40f585270a3a1944012803700ba01944d489e313622c6c43a40658a4e0534001405d940e28b44df8a530b7611545a84037804a000c03881eb0a3a16dc2ea87510d4200dc47187a3058900de0018025011607ac28e85b70baa1d440e1875b0d961adc33384e90ca21cfc01b84c30d42017443c89f3013e266a02ecac722c221aa01bcd7f11d6211c47081bd0eaa05d2012c08b000613a4328852d03d625444798037004a0acc0b4403780061cfc26140259c96216c129893e800700dc2658361097600a4012800303ba022c296852700e215cc2b680f7230e09cc5a081850d1231b411b80bd015a2ecc17c82cd022a37bc19a8617058100de001808b0a5a01c40c28037043613bc4f5859d097217fc688857304e6091405d91210b4606040b080b1002a1b7201bc57309c6000c3bf896b06fa0dd429681dd0d120614293828b011600fc03885af011209cc017824516e2448483a82f903460b3472d40038a4e0f94277819103ba0f941f383df0136021427786650b3a06748f1808b007e14b403885af0ae615b45b58267030a1a240498037115635040c4800321ba031c00182031f8d00de34480b3125201740328d4120d23f3482090e70a6e00da101c00315ce43520cec03f0b5e086c1f483e10c0106160ee845a82b311243e340b58e7e02d2038c0710ada056415783050b5e00fc1368b6b15b60bc411c4159830a05646c38295055e0c143fa85af05be0994116860107c602f465d8ae31c19056601f856d042607e40f582031132149c335852d033a0c143fa85af0c0209dc22f8e5f027604b41ee86eb15b606e4209816309421c5c38a86a121f2301c0ac416392a2058c47542778b5e0c14300856d04ee0f7456d4277830a0a4c8e4821384060c142d7832d09de165c5b5420389d20f9419641b1a3c60cb20d7c2950a89061618282af04ea16bc0c2419d860a107a0c2c03f16d505664778ac7122105360f58945029a27e458f8ac6829b25140f58b1f18fd0486159893b0832215a071c0ad01c313dc3f040df83de06ba06bcd290b021c32065c1e111f502ae0f088e880ff0ac42ba406d83c224d202eca751252) (ReplayFast.packedGroup 6 0x542f084590216461c02c802118ee021202cc3130096167c42a40478b963244295856d0ae64474023920923c6005c66f82f501520524139827905160f342f38b850882049c075849904662b945b88b73015e151c01080a50ea60f145ce40478092011c00281fd0b960b3428e852b0ada15cc66f82f50166179c093813900b201a472a82e518da009c1684069824e03ac14b80bb092e04e40258049008e00540fe8b450526009c0348dd51b9e0f1407281591319039607289930a02262a072c54f19562362034c1610042211202cc2f50b96179c09380eb0272110466f80b30096011c00a801703fa087424c82eb0466483c0978549004e01a418b86791b0a05840728021014a1d4c431886700b22192034c049008e06b4152802100d2218412d87e310b9039e0c4800511d902861b480a080f33da42f08f8280e305b4025405988f6191a004c0a9060a01c400480e700f20cb43f280ff07ba0164714852f02c5016618280a900e20abc03c832d04ea07ac0d3809d016602ac0ba8b710a9e397c0e28b291b0e147402c40ff81fe04542f78d1080f30c141ef83e7022a17bc03c917d0c19002604e8305055e01c4004801907ca0cda073c09d08b502a690481b0813b0abc182853b013a45f434791cf23c6183204ec45f1cbe0c14096813b0211016e04e80c3061212340ba80ab0a9e27a4054805b01cd057e0af80a481cf07d40eb85bf24963b2c3ba877b014a1b2c202831f0e2636aa02dc09d091a0c2402d81f30fbe2c84925829f03721dcc35b80e680b7123402d40a9815212ac2a781df03ce246c15a85bf091a492c3ec8da70eea08941fa8619196505e60de817884531dcc30340ab8156255a012c0ab004900de0558036844f02ac12e41478156051a0e8c0ab03a1088e055895a843702ac73e421781561fda109c0ab10f908160558994840702ac593401d81560072100c0ab0fe507ee05587ea83f302ac54341f78156288a0fac0ab147d07ce05589de83cf02ac51741e38156216a0f0c0ab10d1077e05589c283af02ac4d941d5815626220e9c0ab12f9072e0558976838702ac4fe41bf815628f20d9c0ab1019068e055889e834302ac448419d815624520cdc0ab131d06660558948832f02ac4b24195815623720c8c0ab10ed062605588f2830f02ac4924185815622f20c0c0ab127d05fe05588b282fb20440524175815625720b9c521009505be20280a482d322dc0778a8282c70d24025415d96aa0292054c0a91d1d055e31f8aaf1c510556184811482a311b405240a98cd217dc18381c70152071c2fb85ef060e054419e40a984d602a40ca4151813a20120a7c4450095053608b8200802302942f7812a80170044005414580220682033c01100cd05060088c08826700441ab412f8022079a095c011222d0486008876681b7004406d411f80220af208cc01103c5045e00881de822b004430040ff80222d3a06cc01118b5021e0f980868163121c05240778ada390a007c077001d02be8b581ad08dd029606c891d0162001401d80a5060e03fc0e382f71db207f44a584bf015e2f8c09986ee81ff029405880ff021b2f8c03ac075040903fe06c891c81cf0654398827481b323ac07f80d901ce12fc6c740ff81620364166831d014a123c07f41078b56147a07fcb85062601d40a840d98162036447e40e7816200144a540b181ce2544058852481ef1a84563883f24b5039e4a5801f0149038e1b4804a817b03bc60940a5817a029406cccdf03aa2502065c0c904e1029647e80a50ffe214a052c0a5123902f605280bd1239030e001810c817b02ac46181bd16422a5a055c04b08aa0552052c0a5015602c61e3895081570294179824b009603641258937014a00ec220824b009602ac05982f306d202f41e0890c8157032c05580c30f7603bc05840c3800a2902052c0a5018614944a540a5814a030e0618950814b23ac06189e500e2038c0739265014a1d42071c0c3096e058c1bc896f0e8a0dec4fa40c38096092c17b80c301b327644e880b3000a36744f0887b13c5030e00280c301962a545128795117d032e12580051511030e1258937049602cc17b804b007611041b480bd0a460acc47e40bd916a0f0c6ce88c08163001445f40ab800a2a52052c85311aa271c4a7409f96b20c2a008c0bd0162110405585fd014a00448f180bd04f2027c058c0a52412029400885fb0b5e17f48f1911d04f20124065813d026e02c45df8b0d01862e6a065c0110bfa09e405285fb0b5e30845d5814515f204e45c480c383323292058c0a5027a02c205ed209014902d613f8b14816304c459740a59d4a029415d8ad4814b02c405285fb0b162abc04940b1816a012c15d80b0816b02942fd858b00b902c63d383b907663102055cea5177d02962d685b105761a24635409f8096115433740118ae2027c02585af0b5a0044297823115ba461c88e8c4d003218fc62b83ab092a31ba008c573013e16bc2c485ad193e2abc2a38e1515ba039c00881fd1cfa2ad204fc5b10b5a012c05592850ae6029422d809e8157012c2d685b10ae602ac62b83b308b631ba055c5730b5e16b41188571193d02961de83b91899027e62483bb18dd0086099813923c60082041c4590105026e2fa910d1d9607d435f83c50af6155417e81d702b902660e5891281231dcc8b4408d891e)) (q (ReplayFast.packedGroup 6 0x4abc2b6823f04820b2c0b881e28093013c0f9400780060074015866b000d00ae00e8b91000500960b780fe803b08c400e8003013a02ac2a98194803b0074001809d044602ac254821b09b61ca435481fd0a5e088c1d38fc90312006463f81f6803f06243f1819c803b000c04e82f10a5e08c4012400383320e2400180b3178d006e2d483f70b7e1b3a00ac3a902e9004e0a980128007007c00a82b5000602ac2a781750be6006c111835f1c5208941e2805905fa1af435f870f0ef62e4c230401b8b7a005400d8009003e000c055854f0aa6181c3b9877b0d421adc07b86cb009a496c1cb801d063e0c840f68b8a8037007c00180ab0a9e05d42a985f303aa209c071802b1c52088c25485bd00362ebc0cd402b878a1be402c401f800602ac2a981cb000602ac2a78175001202340d081f503ce06fc0de80bc80370ad400a4003803e02fc02481750aa20054045801b000600aa00dc1f5030a07e400d891a805700ac0bf80dd836a2462015c3f701ba06842df924b00561dca06ec0ef09261eec37b81e70e2e02ba045c01503aa066c04581e0817f01240ba85510012072c0cd81d5002a007c0e887ba817b02f400a40498302012400f80150d1212dc06e81f5030a02fc1e0805906c238e427740dd802a03743dd819c811717cc07787bb039605e40f340498e7e0054045819d03c601240c0404d958e04241654049809202fc0584049896e1d3468180bf0d3e0164922854d044a08ec181814b009a0194024802e825f1854032412d837a0682082c1051cad049683780a520e1004e23c801305fe04462bc82288217006473f4109834203bc0df404f80322582026c04d009e0192040c4790cfa0202082cc95014a396206ec22703c5020e06e851d0106172422c85e281ff01140a840e58b4e08aa06ec08306f203741b083db1c5202ac0ba854f0b4e039410d805b028d03960c481750a2a0ad40ce40dd86f202ac8c3808306c200240ca81fd0436154c37783db1c5209640ba821302c9020e04183790461020e041851d01ba05cc4a2814304962484419884110ad0376002894302860374125891e81bb20cc42088548107020c00280b48107147404140b782de011421540b5920205cc47f40af8286146a025c387009502a61c5804a814b0ebc02540a18766012a04dc3b50095025e1dc804a811f0d940254085875a012a034c45d02cd019623980a480b30f54052404f87ae0292026c40b0149012620680a4808b1214052403f8bde029201bc005003d00ae2d58b80804711fc04b400d8056155401189e903ae003401380a5006e07041094027802a11e47658579004d00360068037804627a400a87370ee6492c0f9402b804627a400a802b02ea1e040468213230500ae01189e9002a14c40068781230500361238213001a02ca013c09b05c5008e04581910426005400480c303be0e2463c40158be634d424e802b0012065c2a980ab006e149c11185bd004e008c38a90f90c0615544448014806f00ac00481970aa602ac01380230eee0052015c1df004606f459081f2804f008c0b5820102ea15442a78197015600fc00480650006005406e8037081a0afc600822280470644013802302e9009e2a8854f032e022c05540238bda064401180ab0aa604ac0cb4023803e064200ac0a50be6075c5ba81f28027118c388870f0d7e1de4576400d80b6065a000d187008e004c013810b000215b42b9911d2412005c024800d1b2a461c0238013004e042c000856d0ae6482488e8017001a087c8f18005002a012c011838f08923f1c8059061016a37c2011c95311b224ec1b484451b6d00560098001000a012c28e80b311a624d41618942801b478c2f08459043e012c0028039001a00544a98529127500560258b9f071e411c6ec909105022c52006c94511a624d44a1811106d213fc83e4001804e004c8c38005001a155400080150bc617ac2c985b3026210b44a988d91102154c010c0b323050056220845901660052000c00d0aaa0014000844108b200ac02580b3073e0082000c0470026461c00285e30bd6164c098842d0002012c2f581310042482401188d3126a250c05088e88047029c50a8e2f1f8610547e740218a42250a000c00100330e3c0254001801a011c00c80270216000485984f521bd00068c38047004e042c00c800d0bd60494000802106262da2010c3850042012a006c047004e008c00691870032042c009804b004230742ba400d821604f488e87910019009e559813d1b39008e00c89210026236400289530aa6169c4a2804b223a19c4019866d014a215c08280b28043013485f90b3075642aa00cc013008e00ec09e84590096447490491e31b3a02cc00b810b043e00ac00c80b702b2251200cc441000a15542b8823d004e005429088d6802b0e7c4a2401380260054047813d007500560098047230e447490491e3002e005400c8049225600842b88045064a008a022c3130089008e02783130bd604dc092804b009a42fc8558e63082a42cc079802317d6012c63b820902ed01361d883b70cb10116025802b027a19cc83840218aea052413987fb035e0faa009c047230e0014295856d0ae64474904810b0096478c0548017002601240a4828b079a2e14010804d008a02cc0ac4045862601142278934808b43048548fbb1ff201148574021a23a) (ReplayFast.packedGroup 6 0x178400140698bce000a032c0331199018e019890480b7046405c40558006076402a82350172172c06d402f89a600ba02cc03b1159013601d884e809300cc48d4005800a211a022c003088201c428e85e100f208440528f66807f1164001401d80660c4c85440058066238c0da800300660014240891b13b606f42d389af22c22cd4362854f0cba0074478403b8066037449a40358006001449c403380060bdc0018059000600cc0598037007e00d449d8005008a24e44688173042900d60018033016600d401d8005009900ee00180490b8e00dc01a803f0076110437a86fd0dfe1aa471888570032381a024c00300b600dc01a803f00761104019804911f2240442480f9003238943d64049800600140018ec30a3a00cc0598037006a00fc01d844100c60fdc02686f50dfe0124032843b01be00644a9406580061bfc87c8033016600dc01f803b088201140248ac31196236427e898080c7000c01b8ec30a3a00fc01980b3127624e4022821511a10136001803f00761104026405b800601660198035007e00ec2208851126a242c1e080e3000e250a025c3a70095013675b87ad01c62152000c0010005012e7d68fab014a3362024c5bd0b7e251201ac003060e123c5f1807502f6071c4008035068100fe001803f021a000c01f8307038e0bdc1a0880102f6123c01ad11d006900fe01f874b000500fe001803f0066012400289d28093000c01f800513b621cc4f386ed0032000c241803b088235e4703403f800600cc05982f71b3a0124071803b0882012c026854115722ddc478803f07f214e2026c0e311d201342a98022809b000c01d844112c616fc085404b80060bdc02480e3016207fc1f19082809300cc4734045800600ec2208ed903722f6201bcd9d000500d60018327183e1a7430640338496000a017c4d10dc500ae015802f1a3a025c857402f81820294690402ba152346c05090a4804f14ac00140258006178400acd152106029484640139566000a006c855123e23fc41588ec800f0014001c007001a030c0014007801a001c009800303be16ac0e98363006e088c1098c590049004e009800d0006011401f8007006e0362009c013002a1544012c175001a000c00380370bda122c06c40158006066c2df800d06c600dc11181e1015e050c38c87010055004e00a801303ea075c2df85ab0c49004e006801303e616ac0ad80370309004e23e8bc70b56004c0c840158426004e01b800d800e003401280131236068c23e81e6802700940068015004e004c0fa4027842611f40174015802a00940c4800d0156169c0c281a107fa16fc15a924b1b4e1dcc26684c9099e15fa00ac02500ed00360138033001a0052019c01d0005009e00380250426009c0f381f5005f04b40a18bd8804f001c01282130156169c00180270b7e246c0c2801d009200ca013c04d0296265c35f8086804b00940068027002b00540f981d7042e492c0a187730eea1adc3808f3905f9009e001801d004a02ac2d3802703ad00960128003003a000c012802f0486055c00a81ff211a00d431c8593069a08c429790de806b05ac0018411020239b409e813b025234e47c28edd006a031406680f50a1a18b4585402f804a18f40014025804a000c0ba805b015606742a785a7005e1bec03d819a805f0ad425585a7000605bc6668361117607ec0cd85150b7e1f7c59087d91b4e07b40f880c908020ffc142869700d5009600381e7056a000c48d801501561d2401281d30aa607bc16287e30d4a1a7c23c87250dfe05bc62f84df1999005602c8015004b000c246808900b500560558059002a012c2a981ef00c6019400181f50032088c0d98d8f038611e401f816f199a19fc08f8373004a00bc07e815f07450196370808501c9018e00a80ab009607bc563869f21f2492c0cc404b800e016400a816b03a6072c0cd80630006104459087df24961f640dd80c90ee61a8435b8ac724b6265c02080cf01ea02a4325827c802b00540068196802b075c00381df000607cc055806300d211e459087df249603240dd82a10ee602a402582830e6618ec00e83c9002901660328059040a01de05580070b4e051a034c72717490166109806900b2088c00c819880b302ac2a985a71c520f1402c872702224432034c19b00d216fc6a14069800e074c0cd80af03c101960348065034101a600682130156169c00180770406022c03480d10e2217d42a781751c5200741e284648117001c11182e30032246c06880878ef6181a03bc077007e066423e81e280ef1a3c0014069800e061a032c00703ea16fc0f386070ef21c6c057404f8a9e1892026c00302de122c2d3806500b21894024c54f02e900960b78dfb0281007e6899081014a422a003c0070006027401283630156154c024821b003d0126001821308f205f2012c003013a065200ec48b02de0164049805900490026022812e800f002402480070e76076c00e80551c420e4c3328003006e0bbc0268077010d013600180491c42001c9048393231218fc58b8223026a108408e8199003225340a285cf03d20c341724049803a07740014007800600740038eb8805700643c24007800e000c00e802b09d205740ff84e5072619ac109822300d238e41e28f351b2a0fd422084610e1645343808049132200742728219231218fc0f5866b0446))) (q (q (ReplayFast.packedGroup 6 0xa7c18f86c70d5e450410380f30b2a019a00ec00112a6002c2e080010aaa007412387d111de01d401189590aba156c02b402391de2d6448880750fae1acc42b80d10dfa008c49d867d0051008e01f8786803b0004005801991de23640f78d8e80170004005800d945203940098077134e00fc04c8a1f142e008c051845302562212005c00112020016009803f01ca240c47c88fb0a9e008a000c0070aae0014019890300160014019800100e61554006848b022a007c3d88787013e030c00f8787098a040a006c005001600cc0008073004a007c28e855511f223fc46f806f001a011c1c080530032232405982148033091c04681a500d2034a006c8f901c619f400e400189e60e9c0038557000a00cc0068001011213cc2aa8903014e2d6468e821f006d00360068557000a002c01992091206001c0fe801f0aaa2d6460180890055003601980050aae0004279800d19b62aac10f82210032079405d81c9144100de27f8ce4801b335427f8cda801700cc002855709e615544818e91074e033c41e4005800a002c0424005859a002c2ab88f1001a091c00380370a3a23b42a991690ee61c843df836101c6239c0618004806f13cc2aa8e9100fe15d4144828d0a962e54070400d8016039c005855f0ac216f42d384a9001a00dc02f80510d8a1b9447040378b7a012c16a82b911c100362af85610b0216f4321805f00a9002e2af85610b7a00f4005804500c2015a005c2b30b7a16ac00584a9001a1d0c3568e6f0e721ae43ee869f0de200f42ab85610aaa01e403182d305aa43cc563925b041613fc0668225045e07c42a5868b078a09ec047834e801b003400f803d00160acc2ab84f307ea016c04e848b009210ac21483ff080203a401b8361223e20bc074851d095216f426e81f103da0064943878d19521a9434f827b0e5a49143458503155a43cc031406b995a1a7a006c091001600342de82b30b5612a43a186a10f1a03a4035804907fa00fc05b400d801a018401e855f0ac216f402b400d80160acc03891410d5e1b1c006831e80e3002c15985bd00e20274024807d81c605cc254814f07ee21b42f987d280e3002c0b984a9056616ac2de84f300920064281872b0e5e1d0c31182d708660e9c01f90da80d7027402dc3f7009100f60058c810aa607bc352872502e62f72005c06b000e0b34044805b0566091c2ab84f303fa255448785ed00e2450427c84ff00fa00f47de8fb7004a002c31f407d8d7e1dec8b4403d859a00f41248e4680e31ab435786a10d6e1b1c3518c7e80b7016c035c007014901461908051063d016e2af85610b7a001c3e5805780962cf402accb11c8e01460cf80ca8097188c04340458566209201ec8ff21e6243a001c809000500e60898002806f046c0014033817e000a012c0b90005007e0388002802f000c09d8012801b12a415985c10b56363c8b488251bd2369c65881ed03de07c4006401589520acc2e081f103de07b42d58e4722d220946f48da7196200363b9820d033e0324350878d01aa3a12001c037000e007c006800301ee00fc00a83e30d5600941f2831106c215cc2b683a70a3a005c22080ad007200cc04a8d191906158458a40338066412a01ccb9f03063ea2019c00d059a031c08786270c5218bc8e9923523fa083c01e806b007231b46df4015802e003400180f70ae6012c0198025002900ce6f187aa802b0e9c00a4025801a000c0db829d0cea228c06e40038006003200bc007004a007c3f29209007e198c31f8017023a0414091804500aa02cc220803300a1015600f800d015e48240db81fd007e02cc220814d2232014606c87c702d1009600684c70fca007c90480f7007e198c31f80170cea0092019c05103fa0c240d54017801a1f940578df7241203dc2b981b7049a07f400b813f00aa045c0a6805705ca207403e803280af0874636807d01b501560068297189608ca00bc00d01d602bc0a28055046500360068057002e007c5fb8123023a049c0448d0b1e3a39542ac8f6480af007c0ff801717ee048c08e8127006e0e9c0c783e5002900b62a981a88053038c3e44017806e00342478001036e04540aa8089000e00040db801f0126087c7488017005200b4058805b0c7e073c02b40938112001c0fe8001012615cc1d38d0b20f2026c8384093807202240db800d20863ea413f8b151bae04840c5813e801b007c01f800701260032021ca1f014601da006c0b3003e1104026800d01c6107437e86a90086201c4744093806e02cc00f8441009a01a404980ef0ffe0212049c85110ae21542e3801901c639fa034cea911bd015e0928d0a803f000400f8013074e015c034859307c60f6c0498d150142423200fc01300d2164c00083a7003e0f8c1ed80932131015e02b8d0f012e41f202bc0c10142343201dc03b115d011e0998056806700cc57b400d80660032001c047000503de6488002813f00cc04f40998066026203fc03300fd025604a800281eb063400140e592d2000a06ec2610005036e019912081b300cc51d40cf84be000a062ccf50005030e67c8002817f0bd400140bd8bc6000a05cc5dd000502c62ed8002815f172c00140ab8b92000a054c03314d50296019891e813b00cc48c408b8066212a044c0330625021601988e280f700cc4de40798066248a03bc033140901d6019892080e3) (ReplayFast.packedGroup 4 0x1d40118009004e03d405580bd0882027403c808b0a9e120c07780d6802f02940118021002e03d403c806309560ad400d80e90df62fac032401b8012027400d82c68043000403a401581020042000c021002a008c0148007000200cc47f4001800e1f2c00082471662362c3b986a11c621e3442a804101da004401883f9004900860048015004616ac2de8001000e029446b803311fe33ec6c58255004100a60048035002b002400085bd002a0274011804d12121acc6de88188037012400d869e802b008c00085bd002a131c2798033016a038c00f80df1062232448185ed0256212433b8d64802b008c0148001009200546c540298b8a008c159807c804b000439c8dba804723a40048192803f0024059401d80d61e32007c1cd001d0026019803f001202f424585930852022402e808321850026044801f004a122c0048429086216642d0806700390026942801f0916022401c802302de02dc06280fb07b60022011c1ff1a4642f405090b0803b4a1c015400b801617042aa801d0026039404c8441007e22040598029006e008c02788f0806f02cc024809d01c60d4a014c01d002600fc059888108820264072800b0b821554014807b0152012404e82b307ee127438b87430a662b5a014c0130882008c3e389da8047009c05582b30aea)) (q (ReplayFast.packedGroup 3 0x147a004c021000203d401180090066153c012801f020d000600080270002254c019800b0036005c07180330046000448087d1056600742e08cfb1662362c6fa801901e203b413f87730022003c23d83f9095a106a004c0091279009e004893a804b002447c4021801224e2006c0010019006e00d88550066002400d8059004603bc00b882b0086008a00dc01b00660024000803b0046215c48080ef0039006e004804d001202cc009844101ea008c071801b00422164077802f00d9008600480e30166004c22080230a9e01b43c48c928037002405988310046216429182b30066240a002c0330009005e0528001002e) (q (ReplayFast.packedGroup 1 0x8c00685ab0a3e154446b40038002004c001801a800b002400d80150012038c00080130882008c002801f0059001600f800101ea001401185ab0982) (ReplayFast.packedGroup 0 0x1c00080f5000a000c00f803312aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30437 : (runProg 6 (evenMask 217) (s30437,get4 s30437 0) p30437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 43] [57] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h31 h47 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4356,Z7606,(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5433,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),Z6492,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7040,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4957 u107 107),(R Z7744 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5703 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6720,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3503,Z7182,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5097 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6070,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2634,Z6831,Z2634,Z2634⟩,⟨Z3719,Z7314,Z3719,Z3719⟩⟩,⟨⟨Z684,(R Z5256 u100 100),Z684,Z684⟩,⟨(R Z1762 u100 100),Z6298,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2947 57),Z6924,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4050 u20 20) u84 84),Z7468,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4570,(R Z7633 u28 28),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5477 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2166,(R Z6554 u28 28),Z2166,Z2166⟩,⟨Z3337,(R Z7073 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z302 7),(R Z4992 u100 100),(R (R Z7767 u28 28) u47 47),(R u7 Z302 7)⟩,⟨Z1184,Z5858,Z1184,Z1184⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),Z6752,(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3564,Z7219,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5122 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6124,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2669,(R Z6852 u31 31),Z2669,Z2669⟩,⟨Z3776,(R Z7356 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z716 7),(R Z5317 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z6350,Z1791,Z1791⟩,⟨(R u121 Z2963 121),(R Z6949 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4114,(R Z7512 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4696,(R Z7682 u47 47),(R u1 Z43 1)⟩,⟨(R Z1073 u93 93),(R Z5560 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨Z3386,(R Z7108 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z336 7),Z5031,(R Z7793 u31 31),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5988,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2548 121),Z6775,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7251 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1658 u128 128),(R Z6198 u31 31),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2741 u61 61),(R Z6878 u47 47),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3833,Z7400,Z3833,Z3833⟩⟩,⟨⟨(R u76 Z785 76),(R Z5348 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1843 u40 40),(R Z6392 u47 47),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6973 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4152 u20 20) u84 84),Z7542,(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4923 u93 93),Z7714,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5613,Z1105,Z1105⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6664 u47 47),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3445,(R Z7139 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R Z7831 u47 47),(R u65 Z427 65)⟩,⟨Z1384,Z6026,Z1384,Z1384⟩,⟨Z2586,Z6807,Z2586,Z2586⟩,⟨Z3651,(R Z7287 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5196 u90 90) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨(R u63 Z2843 63),Z6900,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3873,Z7438,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z849 65),(R Z5391 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1957 102),(R Z6440 u47 47),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3117,(R Z7002 u31 31),Z3117,Z3117⟩,⟨Z4196,Z7582,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4400 u93 93),Z7612,(R u1 Z13 1)⟩,⟨Z928,Z5439,Z928,Z928⟩,⟨(R u121 Z2119 121),Z6508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z7052,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4962,(R Z7748 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5762,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z7194,Z3519,Z3519⟩⟩,⟨⟨Z493,(R (R (R Z5105 u20 20) u84 84) u93 93),Z493,Z493⟩,⟨(R u126 Z1546 126),Z6077,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2646,Z6837,Z2646,Z2646⟩,⟨Z3735,Z7325,Z3735,Z3735⟩⟩,⟨⟨Z693,Z5275,Z693,Z693⟩,⟨Z1768,(R Z6310 u28 28),Z1768,Z1768⟩,⟨(R u121 Z2951 121),Z6932,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4060 u90 90),Z7475,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4590 u107 107),(R Z7646 u28 28),(R u65 Z31 65)⟩,⟨Z1032,Z5494,Z1032,Z1032⟩,⟨Z2183,(R Z6562 u28 28),Z2183,Z2183⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z308 7),(R Z5012 u107 107),(R Z7772 u31 31),(R u7 Z308 7)⟩,⟨Z1210,Z5962,Z1210,Z1210⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7225,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1635,(R Z6136 u31 31),Z1635,Z1635⟩,⟨Z2694,Z6856,Z2694,Z2694⟩,⟨Z3783,Z7370,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z740 71),(R Z5322 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6360,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6955,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7522 u28 28) u31 31),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4906 u20 20) u84 84),(R Z7691 u28 28),(R u65 Z63 65)⟩,⟨Z1077,(R Z5579 u93 93),Z1077,Z1077⟩,⟨(R u48 Z2247 48),Z6614,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3413,Z7114,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5058 u20 20) u84 84),Z7801,(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),Z5998,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2561,Z6785,Z2561,Z2561⟩,⟨Z3618,(R Z7258 u31 31),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1668 1),Z6210,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2767 u118 118),Z6884,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3840,Z7409,Z3840,Z3840⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5355 u90 90) u100 100),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R Z1893 u38 38),Z6404,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3046 121),(R Z6982 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4160 u20 20) u84 84),Z7550,(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4935,(R Z7727 u47 47),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R Z5623 u107 107),Z1113,Z1113⟩,⟨Z2325,Z6672,Z2325,Z2325⟩,⟨Z3454,Z7151,Z3454,Z3454⟩⟩,⟨⟨Z440,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z7852 u47 47),Z440⟩,⟨Z1390,Z6038,Z1390,Z1390⟩,⟨Z2602,Z6811,Z2602,Z2602⟩,⟨Z3663,Z7293,Z3663,Z3663⟩⟩,⟨⟨(R Z651 u93 93),Z5209,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,Z6262,Z1726,Z1726⟩,⟨(R u120 Z2858 120),(R Z6907 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3877,(R Z7446 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z856 65),(R Z5406 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1968 102),(R Z6454 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3121,Z7010,Z3121,Z3121⟩,⟨Z4240,(R Z7590 u28 28),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4452,Z7619,(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5450 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2136,(R (R Z6534 u28 28) u31 31),Z2136,Z2136⟩,⟨Z3320,(R Z7059 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R Z269 u38 38),(R Z4977 u93 93),(R Z7753 u28 28),(R Z269 u38 38)⟩,⟨(R u71 Z1167 71),Z5781,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6729,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3525,Z7202,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1600 u93 93),Z6094,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2660,(R Z6842 u28 28),Z2660,Z2660⟩,⟨Z3741,(R Z7334 u31 31),Z3741,Z3741⟩⟩,⟨⟨Z700,Z5290,Z700,Z700⟩,⟨Z1776,Z6318,Z1776,Z1776⟩,⟨(R u121 Z2955 121),(R Z6936 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4083,(R Z7492 u31 31),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z35,(R Z4614 u107 107),(R Z7654 u31 31),Z35⟩,⟨Z1047,(R (R Z5522 u93 93) u100 100),Z1047,Z1047⟩,⟨Z2188,(R Z6576 u31 31),Z2188,Z2188⟩,⟨Z3372,Z7095,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),Z5017,(R (R Z7779 u31 31) u47 47),(R u7 Z317 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5970,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2521 57),Z6762,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3577,(R Z7238 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1643,(R Z6160 u47 47),Z1643,Z1643⟩,⟨Z2719,Z6861,Z2719,Z2719⟩,⟨Z3801,Z7379,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5335 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,(R Z6368 u31 31),Z1826,Z1826⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6962 u31 31),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4132 u20 20) u84 84),(R Z7527 u28 28),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7699 u31 31),(R u65 Z67 65)⟩,⟨Z1083,(R Z5592 u100 100),Z1083,Z1083⟩,⟨(R u48 Z2254 48),Z6632,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3422,Z7124,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5063 u20 20) u84 84),Z7814,(R u1 Z396 1)⟩,⟨Z1361,Z6006,Z1361,Z1361⟩,⟨Z2572,(R Z6790 u47 47),Z2572,Z2572⟩,⟨Z3632,Z7266,Z3632,Z3632⟩⟩,⟨⟨Z606,(R (R Z5170 u20 20) u84 84),Z606,Z606⟩,⟨(R u65 Z1689 65),Z6226,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2781 62),Z6890,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7416,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z823 1),(R Z5374 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1902 102),(R Z6416 u31 31),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3071,Z6986,Z3071,Z3071⟩,⟨(R (R Z4169 u20 20) u84 84),(R Z7568 u28 28),(R (R Z4169 u20 20) u84 84),(R (R Z4169 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4943 u90 90) u107 107),(R (R Z7734 u28 28) u31 31),(R Z163 u12 12)⟩,⟨(R Z1124 u118 118),(R Z5666 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2345,(R Z6704 u47 47),Z2345,Z2345⟩,⟨Z3472,Z7159,Z3472,Z3472⟩⟩,⟨⟨Z460,(R (R (R Z5084 u20 20) u84 84) u90 90),Z460,Z460⟩,⟨(R u76 Z1426 76),Z6046,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2612 u118 118),Z6817,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3683,(R Z7298 u31 31),Z3683,Z3683⟩⟩,⟨⟨Z657,Z5217,Z657,Z657⟩,⟨(R Z1737 u38 38),Z6270,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6913,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3881,(R Z7455 u31 31),Z3881,Z3881⟩⟩,⟨⟨Z884,(R (R Z5419 u93 93) u100 100),Z884,Z884⟩,⟨(R u7 Z1996 7),Z6466,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3189 62),Z7018,(R u62 Z3189 62),(R u62 Z3189 62)⟩,⟨(R Z4282 u90 90),(R Z7595 u28 28),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4506 u100 100),(R Z7627 u47 47),(R u65 Z23 65)⟩,⟨Z961,Z5468,Z961,Z961⟩,⟨Z2159,(R Z6544 u28 28),Z2159,Z2159⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩,⟨⟨(R u102 Z291 102),Z4985,(R (R Z7763 u28 28) u47 47),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),(R Z5802 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6745 u47 47),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3547,Z7211,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5117 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1604 u127 127),Z6110,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2664,(R Z6847 u28 28),Z2664,Z2664⟩,⟨Z3760,Z7346,Z3760,Z3760⟩⟩,⟨⟨Z704,Z5308,Z704,Z704⟩,⟨Z1787,Z6328,Z1787,Z1787⟩,⟨(R u121 Z2959 121),Z6940,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4098,(R Z7503 u31 31),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,Z7667,(R u1 Z39 1)⟩,⟨Z1053,(R Z5545 u93 93),Z1053,Z1053⟩,⟨Z2209,(R Z6586 u31 31),Z2209,Z2209⟩,⟨Z3378,Z7100,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z328 71),(R Z5024 u107 107),(R Z7785 u31 31),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z5978,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2541 121),(R Z6770 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7244,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5151 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1654 u128 128),Z6178,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2725,(R Z6866 u47 47),Z2725,Z2725⟩,⟨Z3823,Z7386,Z3823,Z3823⟩⟩,⟨⟨Z758,(R (R Z5343 u90 90) u107 107),Z758,Z758⟩,⟨Z1833,Z6376,Z1833,Z1833⟩,⟨(R u57 Z3021 57),(R Z6968 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4140 u20 20) u84 84),(R Z7533 u31 31),(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4917 u20 20) u84 84),Z7708,(R u65 Z71 65)⟩,⟨Z1095,(R Z5608 u107 107),Z1095,Z1095⟩,⟨(R u76 Z2284 76),Z6648,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3428,(R Z7130 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5068 u20 20) u84 84),(R Z7827 u47 47),(R u65 Z418 65)⟩,⟨Z1372,(R Z6018 u47 47),Z1372,Z1372⟩,⟨Z2581,(R Z6796 u28 28),Z2581,Z2581⟩,⟨Z3642,Z7272,Z3642,Z3642⟩⟩,⟨⟨Z620,(R (R Z5183 u20 20) u84 84),Z620,Z620⟩,⟨(R u65 Z1698 65),Z6240,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2837,Z6894,Z2837,Z2837⟩,⟨Z3863,Z7428,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5382 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u103 103),Z6425,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6994 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R (R Z4174 u20 20) u84 84),Z7577,(R (R Z4174 u20 20) u84 84),(R (R Z4174 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4952 u93 93),(R (R Z7739 u28 28) u31 31),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1128 u118 118),(R (R Z5678 u100 100) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6715,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3495,Z7169,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5092 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6062 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2620,Z6822,Z2620,Z2620⟩,⟨Z3710,Z7303,Z3710,Z3710⟩⟩,⟨⟨(R Z678 u30 30),Z5237,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u102 Z1755 102),Z6286,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,Z7462,Z3885,Z3885⟩⟩,⟨⟨Z909,(R Z5426 u93 93),Z909,Z909⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R Z7024 u47 47),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4336 u107 107),(R Z7601 u31 31),(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4384 u93 93),Z7608,(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5434 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2100 57),(R Z6496 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7041,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4958,(R (R Z7745 u28 28) u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5755 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2367 62),(R Z6721 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z7188,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5098 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6073,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2637,Z6832,Z2637,Z2637⟩,⟨Z3722,(R Z7322 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z686,(R Z5268 u107 107),Z686,Z686⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨(R (R u57 Z2948 57) u61 61),Z6925,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7470,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4576,Z7637,(R u65 Z28 65)⟩,⟨Z969,(R Z5479 u107 107),Z969,Z969⟩,⟨Z2171,(R Z6556 u28 28),Z2171,Z2171⟩,⟨Z3339,Z7074,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z304 7),(R Z4996 u100 100),(R Z7768 u28 28),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),Z5954,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),Z6753,(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5123 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6130 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R (R Z6853 u31 31) u47 47),Z2674,Z2674⟩,⟨Z3778,(R (R Z7359 u28 28) u47 47),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5318 u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6354,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2964 121),(R Z6950 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4116,(R Z7513 u31 31),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4702,(R (R Z7688 u28 28) u31 31),(R u1 Z44 1)⟩,⟨(R Z1074 u93 93),(R Z5561 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u48 Z2243 48),Z6604,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3388,(R Z7109 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z337 7),Z5034,(R (R Z7794 u31 31) u47 47),(R u7 Z337 7)⟩,⟨Z1296,(R Z5990 u28 28),Z1296,Z1296⟩,⟨(R u121 Z2550 121),(R Z6776 u47 47),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3614,(R (R Z7254 u28 28) u47 47),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1659,(R Z6200 u31 31),Z1659,Z1659⟩,⟨(R Z2744 u61 61),Z6879,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,(R Z7402 u31 31),Z3835,Z3835⟩⟩,⟨⟨Z787,(R Z5350 u90 90),Z787,Z787⟩,⟨(R Z1844 u40 40),Z6394,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3032 57),Z6975,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),Z7544,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4927,Z7716,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,Z5615,Z1107,Z1107⟩,⟨(R (R Z2318 u47 47) u61 61),Z6665,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3446,(R Z7143 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z7837 u47 47),(R u65 Z428 65)⟩,⟨Z1386,Z6028,Z1386,Z1386⟩,⟨Z2589,(R Z6808 u28 28),Z2589,Z2589⟩,⟨Z3656,Z7288,Z3656,Z3656⟩⟩,⟨⟨Z647,(R Z5203 u90 90),Z647,Z647⟩,⟨Z1714,(R Z6256 u28 28),Z1714,Z1714⟩,⟨(R Z2848 u56 56),Z6902,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3874,Z7442,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z851 65),(R Z5392 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6442,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3118 u128 128),(R Z7003 u31 31),(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨Z4216,Z7584,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u93 93),Z7614,(R u1 Z15 1)⟩,⟨Z932,Z5441,Z932,Z932⟩,⟨(R u121 Z2126 121),Z6512,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4967 u93 93) u100 100),(R Z7750 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5766,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6725,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3521,Z7195,Z3521,Z3521⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6080,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2648,(R (R Z6839 u28 28) u31 31),Z2648,Z2648⟩,⟨Z3737,Z7326,Z3737,Z3737⟩⟩,⟨⟨Z695,(R Z5279 u107 107),Z695,Z695⟩,⟨Z1770,(R Z6312 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2952 121),Z6933,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4064,Z7477,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4592 u107 107),(R Z7648 u28 28),(R u65 Z32 65)⟩,⟨Z1036,Z5495,Z1036,Z1036⟩,⟨Z2185,(R Z6564 u28 28),Z2185,Z2185⟩,⟨Z3353,Z7081,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z314 7),Z5013,(R Z7774 u31 31),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),Z5964,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2512 57),Z6758,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7228 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1637,Z6138,Z1637,Z1637⟩,⟨(R u120 Z2697 120),Z6857,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3786,Z7371,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z742 71),(R Z5323 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,(R Z6362 u28 28),Z1820,Z1820⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6957,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7523 u28 28),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4908 u20 20) u84 84),(R (R Z7694 u28 28) u47 47),(R u65 Z64 65)⟩,⟨Z1079,(R Z5582 u93 93),Z1079,Z1079⟩,⟨(R u48 Z2248 48),(R Z6620 u47 47),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3415,Z7120,Z3415,Z3415⟩⟩,⟨⟨Z387,(R (R (R Z5059 u20 20) u84 84) u93 93),Z7806,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),Z6000,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2564,Z6786,Z2564,Z2564⟩,⟨Z3619,(R Z7259 u31 31),Z3619,Z3619⟩⟩,⟨⟨Z599,(R (R Z5166 u20 20) u84 84),Z599,Z599⟩,⟨(R u1 Z1672 1),Z6212,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2769 u118 118),Z6886,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3841,Z7412,Z3841,Z3841⟩⟩,⟨⟨Z811,(R (R Z5357 u90 90) u100 100),Z811,Z811⟩,⟨(R Z1894 u38 38),Z6408,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3048 121),(R Z6983 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4165 u20 20) u84 84),(R Z7554 u47 47),(R (R Z4165 u20 20) u84 84),(R (R Z4165 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4937 u90 90),Z7729,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5639,Z1114,Z1114⟩,⟨Z2336,(R Z6690 u47 47),Z2336,Z2336⟩,⟨Z3456,Z7152,Z3456,Z3456⟩⟩,⟨⟨Z446,(R (R (R Z5080 u20 20) u84 84) u90 90),Z446,Z446⟩,⟨Z1391,Z6040,Z1391,Z1391⟩,⟨(R Z2607 u118 118),Z6812,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3666,Z7294,Z3666,Z3666⟩⟩,⟨⟨Z652,Z5212,Z652,Z652⟩,⟨(R Z1734 u38 38),Z6264,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6909,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3878,(R Z7447 u28 28),Z3878,Z3878⟩⟩,⟨⟨Z864,(R Z5410 u90 90),Z864,Z864⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6456 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3123 u128 128),Z7012,(R Z3123 u128 128),(R Z3123 u128 128)⟩,⟨Z4245,(R Z7591 u28 28),Z4245,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4462,(R Z7620 u47 47),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z5452 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2145,(R (R Z6536 u28 28) u31 31),Z2145,Z2145⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R Z270 u38 38),(R Z4979 u100 100),(R Z7755 u28 28),(R Z270 u38 38)⟩,⟨(R u71 Z1169 71),Z5784,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6730,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3531,Z7204,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6096,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2661,(R Z6844 u28 28),Z2661,Z2661⟩,⟨Z3756,Z7336,Z3756,Z3756⟩⟩,⟨⟨Z701,Z5298,Z701,Z701⟩,⟨Z1777,Z6322,Z1777,Z1777⟩,⟨(R u121 Z2956 121),(R Z6937 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4084,Z7494,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4616 u107 107),Z7661,(R u1 Z36 1)⟩,⟨Z1048,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1048,Z1048⟩,⟨Z2193,(R Z6577 u31 31),Z2193,Z2193⟩,⟨Z3373,Z7096,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),Z5019,(R Z7780 u31 31),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z5972,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2522 57),Z6763,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,Z7240,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1644,Z6162,Z1644,Z1644⟩,⟨Z2720,Z6862,Z2720,Z2720⟩,⟨Z3803,(R Z7380 u47 47),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5338 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z6370,Z1827,Z1827⟩,⟨Z3018,Z6963,Z3018,Z3018⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7529 u28 28),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4913 u20 20) u84 84),(R Z7701 u31 31),(R u65 Z68 65)⟩,⟨Z1088,(R Z5593 u100 100),Z1088,Z1088⟩,⟨Z2256,Z6638,Z2256,Z2256⟩,⟨Z3424,Z7127,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5064 u20 20) u84 84) u107 107),Z7817,(R u1 Z398 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6008,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2573,Z6791,Z2573,Z2573⟩,⟨Z3633,Z7268,Z3633,Z3633⟩⟩,⟨⟨Z609,(R (R Z5178 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1692 65),Z6234,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),(R Z6891 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,Z7417,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z825 1),(R Z5376 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1903 102),Z6418,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z3092 u64 64),Z6988,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7569 u31 31),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4946 u90 90),(R (R Z7735 u28 28) u31 31),(R Z164 u20 20)⟩,⟨(R Z1125 u118 118),(R Z5668 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2346,(R Z6708 u47 47),Z2346,Z2346⟩,⟨Z3488,(R Z7160 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1427,Z6048,Z1427,Z1427⟩,⟨Z2613,Z6818,Z2613,Z2613⟩,⟨Z3684,Z7299,Z3684,Z3684⟩⟩,⟨⟨Z663,Z5218,Z663,Z663⟩,⟨(R u102 Z1743 102),Z6272,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6915,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3882,(R Z7457 u31 31),Z3882,Z3882⟩⟩,⟨⟨(R Z887 u20 20),(R Z5421 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6468,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u62 Z3191 62),(R Z7019 u47 47),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4308 u90 90),(R Z7596 u28 28),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4554 u107 107),Z7629,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z5469,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2161,(R Z6545 u28 28),Z2161,Z2161⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩,⟨⟨(R u102 Z292 102),Z4986,(R Z7764 u28 28),(R u102 Z292 102)⟩,⟨(R u71 Z1175 71),(R Z5805 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2467 48),Z6748,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3548,Z7213,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6112,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2665,(R Z6848 u31 31),Z2665,Z2665⟩,⟨Z3762,Z7347,Z3762,Z3762⟩⟩,⟨⟨Z705,(R (R Z5313 u90 90) u93 93),Z705,Z705⟩,⟨Z1788,Z6334,Z1788,Z1788⟩,⟨(R u121 Z2960 121),Z6942,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4100,Z7505,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4644,Z7669,(R u1 Z40 1)⟩,⟨Z1056,(R Z5547 u93 93),Z1056,Z1056⟩,⟨(R Z2210 u47 47),(R (R Z6592 u31 31) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z330 71),(R Z5025 u107 107),(R Z7786 u31 31),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z5980,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2542 121),Z6771,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7246,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5152 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1655 u128 128),Z6182,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2726,Z6867,Z2726,Z2726⟩,⟨Z3824,(R Z7392 u47 47),Z3824,Z3824⟩⟩,⟨⟨(R u48 Z768 48),(R Z5344 u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1834,Z6377,Z1834,Z1834⟩,⟨(R u57 Z3022 57),Z6969,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7535 u31 31),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4919 u20 20) u84 84),Z7710,Z88⟩,⟨(R Z1098 u30 30),Z5609,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6650,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3430,(R Z7131 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5069 u20 20) u84 84),Z7828,(R u65 Z421 65)⟩,⟨Z1373,(R Z6020 u47 47),Z1373,Z1373⟩,⟨Z2582,Z6799,Z2582,Z2582⟩,⟨Z3644,Z7274,Z3644,Z3644⟩⟩,⟨⟨Z621,(R (R Z5185 u20 20) u84 84),Z621,Z621⟩,⟨(R u65 Z1700 65),Z6242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2839 63),Z6895,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3864,Z7432,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5384 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6426,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3105,(R Z6995 u28 28),Z3105,Z3105⟩,⟨(R (R Z4176 u20 20) u84 84),(R Z7578 u28 28),(R (R Z4176 u20 20) u84 84),(R (R Z4176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4953,(R (R Z7740 u28 28) u31 31),Z194⟩,⟨Z1129,(R Z5681 u100 100),Z1129,Z1129⟩,⟨(R u62 Z2354 62),Z6716,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,(R Z7170 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1464,(R Z6064 u28 28),Z1464,Z1464⟩,⟨Z2623,Z6823,Z2623,Z2623⟩,⟨Z3713,Z7308,Z3713,Z3713⟩⟩,⟨⟨Z680,Z5241,Z680,Z680⟩,⟨(R u102 Z1756 102),Z6288,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2941 57),Z6921,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,Z7464,Z3886,Z3886⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5427 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z6484 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),Z7025,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4340,(R Z7603 u31 31),Z4340,Z4340⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4386 u93 93) u107 107),Z7610,(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5437,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z6500 u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7046,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4960,(R Z7746 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5756 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2380 126),(R Z6722 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z7189,Z3506,Z3506⟩⟩,⟨⟨Z484,(R (R (R Z5102 u20 20) u84 84) u93 93),Z484,Z484⟩,⟨(R u126 Z1541 126),Z6074,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2643,Z6833,Z2643,Z2643⟩,⟨Z3732,(R Z7323 u31 31),Z3732,Z3732⟩⟩,⟨⟨Z689,Z5269,Z689,Z689⟩,⟨Z1766,Z6304,Z1766,Z1766⟩,⟨(R u121 Z2949 121),Z6926,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4056,(R Z7471 u47 47),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4582,Z7639,(R u65 Z29 65)⟩,⟨Z1023,Z5482,Z1023,Z1023⟩,⟨Z2177,(R (R Z6558 u28 28) u47 47),Z2177,Z2177⟩,⟨Z3341,Z7075,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z305 7),(R Z4997 u100 100),(R Z7769 u31 31),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5956,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),(R Z6754 u28 28),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3568,Z7221,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5125 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1633,(R Z6132 u28 28),Z1633,Z1633⟩,⟨Z2680,(R Z6854 u31 31),Z2680,Z2680⟩,⟨Z3780,(R Z7360 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z736 71),(R Z5319 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6356,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6952,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7515,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4904 u20 20) u84 84),(R Z7689 u28 28),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),(R Z5562 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2244,Z6606,Z2244,Z2244⟩,⟨Z3390,Z7110,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z339 7),Z5043,(R Z7796 u31 31),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5992 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2551 121),Z6780,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3615,(R Z7255 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1663 1),Z6202,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,(R Z6882 u47 47),Z2761,Z2761⟩,⟨Z3837,Z7404,Z3837,Z3837⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5353 u90 90) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,⟨(R u57 Z3033 57),Z6976,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),Z7546,(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4931,Z7719,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5619 u107 107),Z1108,Z1108⟩,⟨(R (R Z2319 u47 47) u61 61),Z6666,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3451,Z7146,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R Z7849 u47 47),(R u65 Z430 65)⟩,⟨Z1388,Z6030,Z1388,Z1388⟩,⟨Z2590,(R Z6809 u31 31),Z2590,Z2590⟩,⟨Z3658,Z7289,Z3658,Z3658⟩⟩,⟨⟨(R Z649 u93 93),(R Z5206 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1715,(R Z6258 u31 31),Z1715,Z1715⟩,⟨(R u120 Z2852 120),Z6903,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3875,(R (R Z7444 u28 28) u31 31),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z853 65),(R Z5395 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6446,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3119 u128 128),(R Z7007 u31 31),(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨Z4224,(R (R Z7588 u28 28) u31 31),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u93 93),(R Z7615 u47 47),(R u1 Z17 1)⟩,⟨Z935,(R Z5444 u100 100),Z935,Z935⟩,⟨(R u121 Z2128 121),(R Z6524 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩,⟨⟨Z247,(R Z4971 u93 93),(R (R Z7751 u28 28) u47 47),Z247⟩,⟨(R u71 Z1163 71),Z5775,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2393 126),Z6727,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7196,Z3522,Z3522⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1584,Z6086,Z1584,Z1584⟩,⟨Z2649,(R Z6840 u28 28),Z2649,Z2649⟩,⟨Z3738,(R Z7329 u47 47),Z3738,Z3738⟩⟩,⟨⟨Z696,(R Z5281 u107 107),Z696,Z696⟩,⟨Z1771,(R Z6314 u31 31),Z1771,Z1771⟩,⟨(R u121 Z2953 121),Z6934,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4068 u93 93),(R Z7487 u47 47),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4600 u107 107),(R (R Z7649 u28 28) u47 47),(R u65 Z33 65)⟩,⟨Z1044,(R Z5516 u93 93),Z1044,Z1044⟩,⟨Z2186,(R Z6570 u31 31),Z2186,Z2186⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z315 7),Z5015,(R Z7776 u31 31),(R u7 Z315 7)⟩,⟨(R u120 Z1217 120),Z5966,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2515 57),Z6760,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z7230,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1638,Z6146,Z1638,Z1638⟩,⟨(R u120 Z2703 120),Z6859,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3789,Z7373,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z6364 u28 28),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6960,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7524 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z7696 u28 28),(R u65 Z65 65)⟩,⟨Z1080,(R Z5588 u100 100),Z1080,Z1080⟩,⟨Z2250,Z6622,Z2250,Z2250⟩,⟨Z3417,Z7121,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5060 u20 20) u84 84),(R Z7812 u47 47),(R u1 Z389 1)⟩,⟨Z1341,Z6002,Z1341,Z1341⟩,⟨Z2566,Z6787,Z2566,Z2566⟩,⟨Z3620,(R Z7261 u31 31),Z3620,Z3620⟩⟩,⟨⟨Z602,(R (R Z5167 u20 20) u84 84),Z602,Z602⟩,⟨(R u1 Z1678 1),Z6218,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2770 u118 118),Z6888,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3854,(R Z7413 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5361 u90 90) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u38 38),(R Z6410 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3059 121),Z6984,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7561 u47 47),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4939 u90 90),(R Z7731 u47 47),Z141⟩,⟨Z1116,Z5648,Z1116,Z1116⟩,⟨Z2342,(R Z6692 u47 47),Z2342,Z2342⟩,⟨Z3469,(R Z7155 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z450,(R (R (R Z5082 u20 20) u84 84) u90 90),Z450,Z450⟩,⟨Z1392,Z6042,Z1392,Z1392⟩,⟨(R Z2608 u118 118),Z6814,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3668,Z7295,Z3668,Z3668⟩⟩,⟨⟨Z653,(R Z5213 u107 107),Z653,Z653⟩,⟨(R Z1735 u38 38),Z6268,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6910,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3879,(R (R Z7450 u28 28) u47 47),Z3879,Z3879⟩⟩,⟨⟨Z873,(R Z5413 u90 90),Z873,Z873⟩,⟨(R u7 Z1990 7),(R Z6460 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7014,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4246,(R Z7593 u28 28),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4478 u100 100) u107 107),Z7621,(R u65 Z21 65)⟩,⟨Z943,(R Z5464 u107 107),Z943,Z943⟩,⟨Z2151,(R Z6538 u28 28),Z2151,Z2151⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩,⟨⟨(R Z271 u38 38),Z4981,(R (R Z7756 u28 28) u47 47),(R Z271 u38 38)⟩,⟨(R u71 Z1171 71),(R Z5790 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6738 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3545,Z7207,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6106,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2662,(R (R Z6845 u28 28) u47 47),Z2662,Z2662⟩,⟨Z3758,Z7337,Z3758,Z3758⟩⟩,⟨⟨Z702,Z5301,Z702,Z702⟩,⟨Z1779,Z6325,Z1779,Z1779⟩,⟨(R u121 Z2957 121),Z6938,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4086 u107 107),Z7495,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,Z7663,(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5530 u93 93) u100 100),Z1049,Z1049⟩,⟨Z2198,(R Z6578 u31 31),Z2198,Z2198⟩,⟨Z3375,(R Z7097 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),(R Z5021 u107 107),(R Z7781 u31 31),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z5974,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),Z6764,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1646,Z6172,Z1646,Z1646⟩,⟨Z2722,Z6863,Z2722,Z2722⟩,⟨Z3806,Z7384,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5340 u90 90) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z6372,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6964,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7530 u28 28),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4915 u20 20) u84 84),Z7705,(R u65 Z69 65)⟩,⟨Z1089,(R Z5594 u100 100),Z1089,Z1089⟩,⟨(R u48 Z2259 48),(R Z6644 u47 47),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3425,(R (R Z7128 u28 28) u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5065 u20 20) u84 84),Z7819,(R u1 Z402 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6014,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2576,Z6793,Z2576,Z2576⟩,⟨Z3637,Z7270,Z3637,Z3637⟩⟩,⟨⟨Z615,(R (R Z5179 u20 20) u84 84),Z615,Z615⟩,⟨(R u65 Z1694 65),Z6236,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R Z6892 u31 31),Z2825,Z2825⟩,⟨Z3861,Z7421,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z827 1),(R Z5377 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1905 102),Z6422,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6990,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7571,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4947 u90 90),(R (R Z7737 u28 28) u31 31),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1126 u118 118),(R Z5670 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2347,Z6710,Z2347,Z2347⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),Z6056,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2617,(R Z6819 u28 28),Z2617,Z2617⟩,⟨Z3707,Z7300,Z3707,Z3707⟩⟩,⟨⟨(R Z675 u30 30),(R Z5225 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u102 Z1744 102),Z6278,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6916,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3883,(R Z7459 u31 31),Z3883,Z3883⟩⟩,⟨⟨(R Z888 u20 20),(R Z5423 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2083,Z6469,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7020,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨(R Z4316 u93 93),(R Z7598 u31 31),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4556 u107 107),(R Z7630 u47 47),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5471,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2162,(R Z6546 u28 28),Z2162,Z2162⟩,⟨Z3326,Z7071,Z3326,Z3326⟩⟩,⟨⟨(R u102 Z293 102),Z4987,(R Z7765 u28 28),(R u102 Z293 102)⟩,⟨Z1177,(R Z5809 u107 107),Z1177,Z1177⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),Z6749,(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5119 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨Z2666,(R Z6849 u31 31),Z2666,Z2666⟩,⟨Z3763,(R (R Z7353 u28 28) u31 31),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R Z5314 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1789,(R Z6340 u47 47),Z1789,Z1789⟩,⟨(R u121 Z2961 121),Z6944,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4102,Z7506,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4674,(R Z7675 u47 47),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R Z5549 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2213,(R Z6596 u31 31),Z2213,Z2213⟩,⟨Z3384,Z7106,Z3384,Z3384⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5027 u107 107),(R (R Z7791 u31 31) u47 47),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u121 Z1276 121),Z5982,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2544 121),Z6772,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,(R (R Z7248 u28 28) u31 31),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5153 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1656 u128 128),Z6188,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2735,Z6870,Z2735,Z2735⟩,⟨Z3825,(R Z7396 u47 47),Z3825,Z3825⟩⟩,⟨⟨(R u48 Z774 48),(R Z5346 u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1838,Z6378,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6970,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7537 u31 31),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4921 u90 90),Z7711,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5611,Z1103,Z1103⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨Z3441,(R Z7135 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5071 u20 20) u84 84),Z7829,(R u65 Z422 65)⟩,⟨Z1375,Z6022,Z1375,Z1375⟩,⟨Z2584,Z6800,Z2584,Z2584⟩,⟨Z3645,(R Z7275 u47 47),Z3645,Z3645⟩⟩,⟨⟨Z629,(R (R Z5188 u20 20) u84 84),Z629,Z629⟩,⟨(R u65 Z1701 65),Z6244,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2840 63),Z6897,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3866,Z7436,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5385 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6428,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3106,(R Z6999 u28 28),Z3106,Z3106⟩,⟨(R (R Z4182 u20 20) u84 84),Z7580,(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4954 u100 100),(R Z7741 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5685 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2358 62),Z6718,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3500,Z7180,Z3500,Z3500⟩⟩,⟨⟨Z473,(R (R Z5094 u20 20) u84 84),Z473,Z473⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z6066 u31 31),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2625,Z6825,Z2625,Z2625⟩,⟨Z3715,Z7309,Z3715,Z3715⟩⟩,⟨⟨Z681,Z5245,Z681,Z681⟩,⟨(R u102 Z1757 102),Z6292,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2945 57),(R Z6922 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3898,Z7466,Z3898,Z3898⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5429 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7031 u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4348,(R Z7604 u31 31),Z4348,Z4348⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4388 u93 93) u107 107),Z7611,(R u1 Z11 1)⟩,⟨Z917,Z5438,Z917,Z917⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),Z7047,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4961,(R Z7747 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5759 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6723,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3517,Z7191,Z3517,Z3517⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),Z6076,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2645,Z6835,Z2645,Z2645⟩,⟨Z3733,Z7324,Z3733,Z3733⟩⟩,⟨⟨Z692,Z5273,Z692,Z692⟩,⟨Z1767,Z6308,Z1767,Z1767⟩,⟨(R u121 Z2950 121),Z6928,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4058 u90 90),Z7472,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4584,(R Z7644 u28 28),(R u65 Z30 65)⟩,⟨Z1028,Z5484,Z1028,Z1028⟩,⟨Z2180,(R (R Z6560 u28 28) u47 47),Z2180,Z2180⟩,⟨Z3351,Z7076,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z306 7),(R Z5000 u100 100),(R Z7770 u31 31),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5958,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2507,Z6756,Z2507,Z2507⟩,⟨Z3569,Z7223,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1634,(R Z6134 u31 31),Z1634,Z1634⟩,⟨(R u120 Z2693 120),(R Z6855 u31 31),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3782,(R Z7364 u31 31),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z739 71),(R Z5321 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6358,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6953,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4122 u20 20) u84 84),Z7518,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7690 u28 28),(R u65 Z62 65)⟩,⟨Z1076,(R Z5564 u93 93),Z1076,Z1076⟩,⟨Z2245,Z6613,Z2245,Z2245⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5057 u20 20) u84 84) u90 90),Z7799,(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5996 u31 31),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2560,(R Z6783 u28 28),Z2560,Z2560⟩,⟨Z3616,(R Z7256 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1666 1),Z6206,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2766 u118 118),Z6883,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3839,Z7405,Z3839,Z3839⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1885,Z6400,Z1885,Z1885⟩,⟨(R u57 Z3034 57),Z6978,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4158 u20 20) u84 84),Z7548,(R (R Z4158 u20 20) u84 84),(R (R Z4158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4933,(R Z7720 u47 47),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,(R Z5621 u107 107),Z1110,Z1110⟩,⟨(R Z2320 u61 61),Z6668,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3452,Z7148,Z3452,Z3452⟩⟩,⟨⟨Z436,(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z7850 u47 47),Z436⟩,⟨Z1389,Z6032,Z1389,Z1389⟩,⟨Z2596,Z6810,Z2596,Z2596⟩,⟨Z3661,(R Z7291 u47 47),Z3661,Z3661⟩⟩,⟨⟨(R Z650 u93 93),(R Z5208 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1720,(R Z6260 u31 31),Z1720,Z1720⟩,⟨(R u120 Z2855 120),Z6904,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3876,(R Z7445 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z854 65),(R Z5403 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6452,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3120 u128 128),Z7009,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4238,(R Z7589 u28 28),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4431,Z7616,(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5445 u100 100) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2131 u107 107),Z6532,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3319,(R Z7058 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z268,(R Z4975 u93 93),(R Z7752 u28 28),Z268⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6728 u47 47),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3524,Z7200,Z3524,Z3524⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1585,(R Z6092 u47 47),Z1585,Z1585⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨Z3739,Z7332,Z3739,Z3739⟩⟩,⟨⟨Z699,(R Z5283 u107 107),Z699,Z699⟩,⟨Z1773,(R Z6316 u31 31),Z1773,Z1773⟩,⟨(R u121 Z2954 121),Z6935,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4076 u100 100),(R Z7491 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4608 u107 107),(R Z7650 u28 28),(R u65 Z34 65)⟩,⟨Z1046,(R Z5519 u93 93),Z1046,Z1046⟩,⟨Z2187,(R Z6572 u31 31),Z2187,Z2187⟩,⟨Z3357,Z7093,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z316 7),Z5016,(R Z7778 u31 31),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),Z5968,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2518 57),(R Z6761 u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7232,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1640,Z6154,Z1640,Z1640⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6860 u47 47),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3792,Z7377,Z3792,Z3792⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z6366 u31 31),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7525 u28 28),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4911 u20 20) u84 84),(R Z7698 u31 31),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5589 u100 100) u107 107),Z1082,Z1082⟩,⟨(R u48 Z2253 48),Z6629,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5061 u20 20) u84 84) u100 100),Z7813,(R u1 Z392 1)⟩,⟨Z1355,Z6004,Z1355,Z1355⟩,⟨Z2567,Z6789,Z2567,Z2567⟩,⟨Z3627,(R (R Z7262 u31 31) u47 47),Z3627,Z3627⟩⟩,⟨⟨Z605,(R (R Z5168 u20 20) u84 84),Z605,Z605⟩,⟨Z1680,(R Z6224 u47 47),Z1680,Z1680⟩,⟨(R u62 Z2777 62),Z6889,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,Z7415,Z3858,Z3858⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5373 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z6412 u28 28),Z1897,Z1897⟩,⟨(R (R Z3069 u107 107) u127 127),Z6985,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R (R Z4168 u20 20) u84 84),Z7562,(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4940 u90 90) u100 100),(R (R Z7733 u28 28) u31 31),(R (R Z162 u12 12) u20 20)⟩,⟨Z1119,(R (R Z5663 u100 100) u107 107),Z1119,Z1119⟩,⟨Z2344,Z6694,Z2344,Z2344⟩,⟨Z3471,Z7157,Z3471,Z3471⟩⟩,⟨⟨Z459,(R (R (R Z5083 u20 20) u84 84) u90 90),Z459,Z459⟩,⟨Z1393,Z6044,Z1393,Z1393⟩,⟨(R Z2611 u118 118),Z6816,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3670,(R Z7297 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨Z1736,Z6269,Z1736,Z1736⟩,⟨(R u120 Z2911 120),Z6911,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3880,(R Z7451 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z882,(R Z5418 u93 93),Z882,Z882⟩,⟨(R u7 Z1993 7),Z6462,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7016,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4274 u90 90),(R (R Z7594 u28 28) u47 47),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4494 u100 100),Z7622,(R u65 Z22 65)⟩,⟨Z958,Z5467,Z958,Z958⟩,⟨Z2157,(R Z6542 u28 28),Z2157,Z2157⟩,⟨Z3323,Z7062,Z3323,Z3323⟩⟩,⟨⟨Z290,(R Z4982 u107 107),(R Z7757 u28 28),Z290⟩,⟨(R u71 Z1172 71),(R Z5794 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6742,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3546,Z7209,Z3546,Z3546⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6108,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2663,(R Z6846 u28 28),Z2663,Z2663⟩,⟨Z3759,Z7345,Z3759,Z3759⟩⟩,⟨⟨Z703,Z5305,Z703,Z703⟩,⟨Z1782,Z6326,Z1782,Z1782⟩,⟨(R u121 Z2958 121),Z6939,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4092,(R Z7502 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4632,Z7665,(R u1 Z38 1)⟩,⟨Z1050,(R Z5543 u93 93),Z1050,Z1050⟩,⟨Z2204,(R Z6580 u31 31),Z2204,Z2204⟩,⟨Z3376,Z7099,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z327 71),(R Z5023 u107 107),(R Z7783 u31 31),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z5976,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2538 121),(R Z6769 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7242,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5149 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1649,Z6176,Z1649,Z1649⟩,⟨Z2723,Z6865,Z2723,Z2723⟩,⟨Z3818,(R Z7385 u47 47),Z3818,Z3818⟩⟩,⟨⟨Z754,(R Z5342 u90 90),Z754,Z754⟩,⟨Z1832,Z6374,Z1832,Z1832⟩,⟨(R u57 Z3020 57),Z6965,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7532 u31 31),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4916 u20 20) u84 84),Z7706,(R u65 Z70 65)⟩,⟨Z1092,(R Z5596 u100 100),Z1092,Z1092⟩,⟨(R Z2266 u12 12),Z6646,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3427,(R Z7129 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5067 u20 20) u84 84),(R Z7820 u47 47),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),Z6016,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2579,Z6794,Z2579,Z2579⟩,⟨Z3639,Z7271,Z3639,Z3639⟩⟩,⟨⟨Z618,(R (R Z5181 u20 20) u84 84),Z618,Z618⟩,⟨(R u65 Z1695 65),Z6238,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2836 63),Z6893,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3862,Z7427,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z830 1),(R Z5380 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1914,Z6424,Z1914,Z1914⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6992 u28 28) u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4172 u20 20) u84 84),Z7572,(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4950 u90 90),(R (R (R Z7738 u28 28) u31 31) u47 47),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1127 u118 118),(R (R Z5674 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2348,Z6714,Z2348,Z2348⟩,⟨Z3491,Z7162,Z3491,Z3491⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5090 u20 20) u84 84) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u76 Z1439 76),Z6060,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2619,(R Z6820 u31 31),Z2619,Z2619⟩,⟨Z3708,Z7301,Z3708,Z3708⟩⟩,⟨⟨(R Z676 u30 30),(R Z5233 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1746,(R Z6284 u47 47),Z1746,Z1746⟩,⟨(R u57 Z2939 57),Z6918,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3884,Z7461,Z3884,Z3884⟩⟩,⟨⟨Z897,(R Z5425 u93 93),Z897,Z897⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),Z7023,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4332,(R Z7599 u31 31),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4568,(R Z7631 u47 47),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5475 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2164,(R Z6548 u28 28),Z2164,Z2164⟩,⟨Z3333,(R Z7072 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z294 u72 72),Z4989,(R (R Z7766 u28 28) u47 47),(R Z294 u72 72)⟩,⟨Z1182,Z5833,Z1182,Z1182⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6751,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3563,(R Z7218 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5121 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6118,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2668,(R Z6850 u31 31),Z2668,Z2668⟩,⟨Z3775,(R Z7355 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5315 u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z6342,Z1790,Z1790⟩,⟨(R u121 Z2962 121),Z6948,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4108,Z7508,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4680,Z7676,(R u1 Z42 1)⟩,⟨Z1072,(R (R Z5557 u93 93) u107 107),Z1072,Z1072⟩,⟨(R Z2214 u47 47),(R Z6600 u31 31),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3385,Z7107,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),Z5030,(R Z7792 u31 31),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5984,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2547 121),Z6773,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7250 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5155 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1657 u128 128),(R Z6194 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2740 u61 61),(R Z6871 u47 47),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3830,Z7398,Z3830,Z3830⟩⟩,⟨⟨(R Z779 u12 12),(R Z5347 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1839 u40 40),Z6386,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6972 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4150 u20 20) u84 84),Z7540,(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4922,Z7712,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,Z5612,Z1104,Z1104⟩,⟨Z2304,(R Z6662 u47 47),Z2304,Z2304⟩,⟨Z3443,(R Z7136 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z7830 u47 47),(R u65 Z424 65)⟩,⟨Z1377,Z6024,Z1377,Z1377⟩,⟨Z2585,Z6806,Z2585,Z2585⟩,⟨Z3649,Z7279,Z3649,Z3649⟩⟩,⟨⟨Z632,(R Z5193 u90 90),Z632,Z632⟩,⟨(R u65 Z1704 65),Z6248,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2842 63),(R Z6898 u47 47),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3868,Z7437,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5388 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6434,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3107,(R Z7000 u28 28),Z3107,Z3107⟩,⟨(R (R Z4184 u20 20) u84 84),Z7581,(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4956,(R Z7742 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5696 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6719,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3501,Z7181,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5096 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z6068 u31 31),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2632,(R Z6829 u28 28),Z2632,Z2632⟩,⟨Z3716,Z7313,Z3716,Z3716⟩⟩,⟨⟨Z683,(R Z5248 u100 100),Z683,Z683⟩,⟨Z1758,Z6294,Z1758,Z1758⟩,⟨(R u57 Z2946 57),(R Z6923 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3903 u20 20) u84 84),Z7467,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5431 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2097 57),Z6488,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),(R Z7035 u47 47),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4352,Z7605,Z4352,Z4352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30437 ok30437)
