import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24907 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954873081225707592) (lf 155653) (lf 155653)) (node (lf 1351104630041640972) (lf 1026920777309962294) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 7010438362724686807048) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 882802288551723056) (lf 2007261) (lf 2007261))) (node (node (lf 42334217805837) (lf 1117015860944044043) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 1117009263874179130) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909840411) (lf 7453160222693544607756) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 3691175955) (lf 9150485866255372320796) (lf 3691175955) (lf 3691175955)) (node (lf 1017928978064244931) (lf 1008916276150272072) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 125909316706469) (lf 882786895388934164) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1026940570264436826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 8191102050933888303130) (lf 15906676909) (lf 15906676909)) (lf 1116987273641295883))) (node (node (node (lf 1204363) (lf 1117002668079775816) (lf 1204363) (lf 1204363)) (node (lf 16040468655) (lf 7822338321638029361206) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8191102041038283653128) (lf 14430150867) (lf 14430150867)) (node (lf 925761) (lf 1071961172301299768) (lf 925761) (lf 925761))) (node (node (lf 1187979) (lf 126452897923174) (lf 1187979) (lf 1187979)) (node (lf 4362543159) (lf 8486403099391829803072) (lf 4362543159) (lf 4362543159)) (node (lf 15101305045) (lf 7453250294686092181516) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 3825377289) (lf 8265123215508996046876) (lf 3825377289) (lf 3825377289)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 693636809745448982) (lf 131407143526567) (lf 131407143526567)) (lf 3228009)) (node (node (lf 12148121765) (lf 8486322028001467220020) (lf 12148121765) (lf 12148121765)) (node (lf 1495237412451287052) (lf 1035953267077333092) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584161873) (lf 8191102056431446442020) (lf 7584161873) (lf 7584161873)) (lf 1026919680147488820))) (node (node (node (lf 4630814725) (lf 1008922871206674443) (lf 4630814725) (lf 4630814725)) (node (lf 864788446912544912) (lf 8486511180285328752694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804037) (lf 8191210127429340741640) (lf 14832804037) (lf 14832804037)) (node (lf 3178765) (lf 8560172060188781084734) (lf 3178765) (lf 3178765))) (node (node (lf 936845489248239752) (lf 8043555121041219354652) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864795044384964764) (lf 981890280339488832) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025195727) (lf 6493929535256949604372) (lf 123710025195727) (lf 123710025195727)) (lf 3195205)) (node (node (lf 1946329101) (lf 9150395803058917769260) (lf 1946329101) (lf 1946329101)) (node (lf 5839118409) (lf 9150611997831264501844) (lf 5839118409) (lf 5839118409)) (node (lf 62129454227529) (lf 7453250300183650320406) (lf 62129454227529) (lf 62129454227529)) (lf 3416479)) (node (node (lf 12282355879) (lf 918833288486420532) (lf 12282355879) (lf 12282355879)) (node (lf 8707854107422429315212) (lf 134701180715044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 8191147093527231856678) (lf 1859795) (lf 1859795)) (lf 1008906378532012043))) (node (node (node (lf 145140366778372) (lf 117656804786262) (lf 145140366778372) (lf 145140366778372)) (node (lf 1387137825643986964) (lf 1035933474257109050) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 6272559594774731063308) (lf 15101255893) (lf 15101255893)) (lf 3440925)) (node (node (lf 5704491029) (lf 7822239228152575868956) (lf 5704491029) (lf 5704491029)) (node (lf 4362592305) (lf 918844283602698312) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 8191048004439824875540) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 2080595991) (lf 7896125292435443646508) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874249) (lf 9150593984532266614870) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960227) (lf 8560145016600784257046) (lf 16040960227) (lf 16040960227)) (lf 1008892087766876188)) (node (node (lf 1044931881714614408) (lf 1008905281033994292) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966972619) (lf 7453115184498247565320) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 8781650069469870669862) (lf 7986798679) (lf 7986798679)) (lf 123154631229498)))) (node (node (node (node (lf 548875) (lf 963880280748900424) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 7379562420672666271798) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 8191029983444245594120) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 1044931877552980016) (lf 1810621) (lf 1810621))) (node (node (lf 9887797121271134789642) (lf 123154631475296) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 105015642742935) (lf 119855223881786) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 6125012663782550487052) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506477)) (node (node (lf 100065692762246) (lf 918820093407363100) (lf 100065692762246) (lf 100065692762246)) (node (lf 55530505183301) (lf 1026930674659786824) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1044916484390191124) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162463)) (node (node (lf 15235080355) (lf 1026915281496997932) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 119855224062042) (lf 14698520779) (lf 14698520779)) (node (lf 62129856897103) (lf 882790193923817498) (lf 62129856897103) (lf 62129856897103)) (lf 819754091852234763))) (node (node (node (lf 1597587) (lf 954875280517398604) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 8486457137089800208438) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 792708304966385672) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 1044942872669356088) (lf 3227907) (lf 3227907))) (node (node (lf 1433739) (lf 136348770959472) (lf 1433739) (lf 1433739)) (node (lf 66524816023605) (lf 8412634137495366893632) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832803997) (lf 909804095509299212) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 50031738724379) (lf 1008892085954936860) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 1117004865827897420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999206) (lf 6272631657866327261206) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3285391)) (node (node (lf 15369412773) (lf 7896071253637961613364) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 1117019159479058534) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 7453277329477995986980) (lf 974931) (lf 974931)) (lf 98963563118603))) (node (node (node (lf 13221568645) (lf 116557293158484) (lf 13221568645) (lf 13221568645)) (node (lf 3959873587) (lf 1026920778115612726) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 8191237149027105013768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 8560199081786545356862) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 774704905331245084) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 1008911878103760960) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373654) (lf 7674521155976508391444) (lf 123160269373654) (lf 123160269373654)) (lf 3211591)) (node (node (lf 103914386137229) (lf 819749697698054188) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229558850879554) (lf 1035944470984310868) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 13282196222757368004680) (lf 7453277321781414592534) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 810733698323546123)) (node (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (node (lf 663631) (lf 134705744511032) (lf 663631) (lf 663631)) (node (lf 2040053) (lf 936839987327336486) (lf 2040053) (lf 2040053)) (lf 1035927978913873974))) (node (node (node (lf 900799099506311300) (lf 1008926169741606923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915996881045) (lf 1008916274136809530) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 7231790286609372577804) (lf 16711950551) (lf 16711950551)) (lf 3277089)) (node (node (lf 117108525670547) (lf 819740901605031964) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953567420) (lf 954873080621727816) (lf 12953567420) (lf 12953567420)) (node (lf 15369789603) (lf 747678905762365460) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 532509) (lf 918828890439909420) (lf 532509) (lf 532509)) (node (lf 15638012101) (lf 9150611998930776129622) (lf 15638012101) (lf 15638012101)) (node (lf 16040878251) (lf 8191237156723686408214) (lf 16040878251) (lf 16040878251)) (lf 85770362912779)) (node (node (lf 32438613270563) (lf 1026919679543509044) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535523156041) (lf 5682263782215928414216) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130775) (lf 936842186350592042) (lf 16712130775) (lf 16712130775)) (lf 900825487650652224)))) (node (node (node (node (lf 1106053) (lf 1026930672914726923) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 8043645207327418089526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 7453178234893030866952) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040505) (lf 8560199074089963962416) (lf 1040505) (lf 1040505))) (node (node (lf 95118293049477) (lf 1117018059967332363) (lf 95118293049477) (lf 95118293049477)) (node (lf 855784546461073558) (lf 126452293746746) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999920078253867162) (lf 7231817308207136849932) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244337)) (node (node (lf 188437) (lf 954848890426392604) (lf 188437) (lf 188437)) (node (lf 46734412128261) (lf 1117002666804641864) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 7674728321559367811092) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1351717) (lf 1116987273641852972) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 9150612004428334268512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1044919782925074458) (lf 16040911023) (lf 16040911023)) (lf 918833285130780683))) (node (node (node (lf 872488965) (lf 112157702848523) (lf 872488965) (lf 872488965)) (node (lf 167130062790700) (lf 8412679167994082541622) (lf 167130062790700) (lf 167130062790700)) (node (lf 14698569875) (lf 909801896486043656) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 1044946171204288568) (lf 3326211) (lf 3326211))) (node (node (lf 1695919) (lf 136348502573176) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629402) (lf 8043744292016778559552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 1071933684510556172) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 85772310036618) (lf 1026906485403975708) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377182341) (lf 963886876006727764) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 8191093041535610290198) (lf 1908841) (lf 1908841)) (lf 3506547)) (node (node (lf 8412526040113556504708) (lf 864790092957876276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301325) (lf 134699301666824) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1044925280483213348) (lf 679987) (lf 679987)) (lf 100064886734902))) (node (node (node (lf 11074183301) (lf 116557293273172) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 1116992771199991862) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 8560199052099731406856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 8781587038866296668234) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 7379508363183486566428) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372719) (lf 1035933475868033088) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 6051225691885624573972) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 990895282651873428) (lf 94566456180780) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436416069) (lf 8265123247394833252438) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 909809593067438102) (lf 136904835915977) (lf 136904835915977)) (lf 85771235573788)) (node (node (lf 15637815463) (lf 963869283820683316) (lf 15637815463) (lf 15637815463)) (node (lf 6375989323) (lf 1103512766159634536) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 7453340380972290916390) (lf 2023543) (lf 2023543)) (lf 1116992772475125814))) (node (node (node (lf 352267) (lf 119856096591962) (lf 352267) (lf 352267)) (node (lf 9002857884217955877012) (lf 109959619084346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711852233) (lf 8559955859918876213260) (lf 16711852233) (lf 16711852233)) (lf 3211559)) (node (node (lf 117110136348821) (lf 7896071240443822080028) (lf 117110136348821) (lf 117110136348821)) (node (lf 1597507) (lf 963880278936961096) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 7231889370199221420052) (lf 1859747) (lf 1859747)) (lf 3391829)) (node (node (lf 1335331) (lf 8043744281021662281772) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 1117010363386036310) (lf 14027399305) (lf 14027399305)) (node (lf 130857723248810) (lf 8191291199919214952470) (lf 130857723248810) (lf 130857723248810)) (lf 918828887084204043)) (node (node (lf 1342104577679573002) (lf 1116991671688364084) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62127843418185) (lf 7231790284410349322248) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 7453340383171314171946) (lf 16577650871) (lf 16577650871)) (lf 105560632983563)))) (node (node (node (node (lf 1597573) (lf 109960223391816) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 9150449851752004452406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 6493992579054663139336) (lf 1728595) (lf 1728595)) (node (lf 991345) (lf 909831583300042808) (lf 991345) (lf 991345))) (node (node (lf 7527046280383705464964) (lf 125353654730852) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220062870) (lf 7527172407557188288576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 7231871351402665394188) (lf 15101305051) (lf 15101305051)) (lf 3391797)) (node (node (lf 466967) (lf 8412679153700431380508) (lf 466967) (lf 466967)) (node (lf 97926681115941660810297348) (lf 954875278705459276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024039) (lf 8781559987581718446100) (lf 6913024039) (lf 6913024039)) (lf 3457381)) (node (node (lf 10773348927598900822020) (lf 7822239241346715402292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 123153758945376) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 8191264180520473935898) (lf 62129856913457) (lf 62129856913457)) (lf 963869285364187188))) (node (node (node (lf 1409392645) (lf 112158642372619) (lf 1409392645) (lf 1409392645)) (node (lf 1369155863667154988) (lf 963870384271835190) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1531270608053633044) (lf 1071931485487300616) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 1071971067906097208) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 6715389547731715719196) (lf 14026940557) (lf 14026940557)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 8191264172823892541452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 1286173) (lf 85770363600924) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 1008922872280514644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 8191102048734865047574) (lf 66528037642343) (lf 66528037642343)) (lf 3449251)) (node (node (lf 161635054706722) (lf 7896125296833490157620) (lf 161635054706722) (lf 161635054706722)) (node (lf 8707854109071898132676) (lf 1103478675661520916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 7453250308979743342630) (lf 2007219) (lf 2007219)) (lf 954863185889493046))) (node (node (node (lf 1122439) (lf 1008923973335646294) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 918839882200645690) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 5534689831825006821388) (lf 14967038103) (lf 14967038103)) (lf 3162395)) (node (node (lf 14161240211) (lf 810733702350274588) (lf 14161240211) (lf 14161240211)) (node (lf 12819284142) (lf 8265060189303468556360) (lf 12819284142) (lf 12819284142)) (node (lf 15101321425) (lf 7010456383720266088468) (lf 15101321425) (lf 15101321425)) (lf 3342667)) (node (node (lf 253979) (lf 7822320301741961707564) (lf 253979) (lf 253979)) (node (lf 5436416009) (lf 981902374967394390) (lf 5436416009) (lf 5436416009)) (node (lf 16712016101) (lf 1071939182068695062) (lf 16712016101) (lf 16712016101)) (lf 954848892238331932)) (node (node (lf 15637717129) (lf 981883682330198068) (lf 15637717129) (lf 15637717129)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 8191264187117543702566) (lf 8121147447) (lf 8121147447)) (lf 116557561364538))) (node (node (node (lf 1400971) (lf 1035951068658057312) (lf 1400971) (lf 1400971)) (node (lf 34638441930791) (lf 1117004865827602490) (lf 34638441930791) (lf 34638441930791)) (node (lf 136353804878024) (lf 6272568601973985820684) (lf 136353804878024) (lf 136353804878024)) (lf 3162411)) (node (node (lf 954862087519248530) (lf 864776898818342940) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13624713411) (lf 8486484168583169130568) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 7231916391796985692180) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539285)) (node (node (lf 3422871587) (lf 981879284283686956) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8486511200076538052698) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 7453223280784909303834) (lf 1941733) (lf 1941733)) (lf 1008900880973791243)) (node (node (lf 26941055131685) (lf 918834384642457654) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220488) (lf 8559955857719852957704) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1693419988264484920) (lf 8191264189316566958122) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 105561572507659))))) (node (node (node (node (node (lf 286725) (lf 954873077803057163) (lf 286725) (lf 286725)) (node (lf 1351106279510409228) (lf 1035927976698921014) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573321) (lf 7231799291609604079624) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 909823886718599216) (lf 2007229) (lf 2007229))) (node (node (lf 9887652997285959254020) (lf 1117015862219309152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104703966975552176150) (lf 116556688949306) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 50033349713947) (lf 7674521151578461880332) (lf 50033349713947) (lf 50033349713947)) (lf 3375405)) (node (node (lf 3691241495) (lf 900805695837372444) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 909808493555810324) (lf 130307766132933) (lf 130307766132933)) (lf 3440987)) (node (node (lf 15235063971) (lf 1008900882987483180) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1035947768579670106) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 765696602806763546) (lf 15906480301) (lf 15906480301)) (lf 1116987274916986924))) (node (node (node (lf 1335435) (lf 109960223506504) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 9150503894947532996662) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 6494019600652427411464) (lf 14698586323) (lf 14698586323)) (node (lf 794689) (lf 909834881834975288) (lf 794689) (lf 794689))) (node (node (lf 1187975) (lf 126452293746699) (lf 1187975) (lf 1187975)) (node (lf 66524816023607) (lf 900825486107148352) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305037) (lf 792710503989641228) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 466953) (lf 8412697168098940895260) (lf 466953) (lf 466953)) (node (lf 125908377182403) (lf 1026932872743518284) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 7010456384819777716246) (lf 135805726941351) (lf 135805726941351)) (lf 3309929)) (node (node (lf 11611185285) (lf 819754095744565300) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 1117018059967430756) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161841) (lf 765702100364902436) (lf 7584161841) (lf 7584161841)) (lf 1026919677798285323))) (node (node (node (lf 9463472261) (lf 1008922874092453972) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 1008906379606097974) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 8560145008904202862600) (lf 14832803989) (lf 14832803989)) (node (lf 3195149) (lf 8781532989073698357310) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 8264916049926136627228) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8412724209487914467392) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 675621311724306452) (lf 123710025162959) (lf 123710025162959)) (lf 3227973)) (node (node (lf 1279038238836817932) (lf 819749694074175532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912860233) (lf 1026937271729553492) (lf 6912860233) (lf 6912860233)) (node (lf 66527500738633) (lf 8191120063133374562326) (lf 66527500738633) (lf 66527500738633)) (lf 3383707)) (node (node (lf 15503581351) (lf 8412670159695316156468) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898083468) (lf 134701314932774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 855775192826708006) (lf 1859763) (lf 1859763)) (lf 1008906381418037302))) (node (node (node (lf 9731907717) (lf 117656804900950) (lf 9731907717) (lf 9731907717)) (node (lf 1387139475112755220) (lf 1116998268757737530) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150857) (lf 6493920523659648335884) (lf 14430150857) (lf 14430150857)) (lf 3490077)) (node (node (lf 5704687637) (lf 7896026204447548293148) (lf 5704687637) (lf 5704687637)) (node (lf 4362543153) (lf 8412670170690432434248) (lf 4362543153) (lf 4362543153)) (node (lf 15504023779) (lf 738671706507608084) (lf 15504023779) (lf 15504023779)) (lf 3539277)) (node (node (lf 4228112411) (lf 8265060173910305767468) (lf 4228112411) (lf 4228112411)) (node (lf 12101532530700077006856) (lf 1008923972731666518) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960203) (lf 8781505945485701529622) (lf 16040960203) (lf 16040960203)) (lf 1026906486276390940)) (node (node (lf 127554490237064) (lf 8486529193584326639668) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040714443) (lf 7674476113383164837896) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 792726996664057898) (lf 7986798647) (lf 7986798647)) (lf 7516667915)))) (node (node (node (node (lf 286739) (lf 1008916276754251848) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 7527136373262611120182) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 8559964864919107715080) (lf 123709085524113) (lf 123709085524113)) (node (lf 134156258083004) (lf 1071953475719856176) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 112709673787525) (lf 125353386180708) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 123152819290170) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 6272586616372495335436) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522861)) (node (node (lf 117657878806662) (lf 8043735265026314502172) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042054213) (lf 1035937872975020104) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 1071938082557067284) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244383)) (node (node (lf 12013887651) (lf 1035922479812231212) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 1117012562812010586) (lf 13893198019) (lf 13893198019)) (node (lf 1648379043718676558) (lf 909811792090693658) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 864790093830291508))) (node (node (node (lf 1597603) (lf 963882479772155980) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 954863184077553718) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 7453277314084833198088) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1071964470836232248) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 9060728944) (lf 1695883) (lf 1695883)) (node (lf 8120639541) (lf 918839885556187200) (lf 8120639541) (lf 8120639541)) (node (lf 14832738461) (lf 936825693676175372) (lf 14832738461) (lf 14832738461)) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 1008892086894460956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377247941) (lf 112158642667596) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108013067185963174) (lf 6493992586751244533782) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3309935)) (node (node (lf 15369281669) (lf 8043645206227906461748) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301381) (lf 126452293828710) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 909817289648832548) (lf 974899) (lf 974899)) (lf 1116991672695062580))) (node (node (node (lf 10000375941) (lf 116557561593940) (lf 10000375941) (lf 10000375941)) (node (lf 3691405331) (lf 1026920779055136822) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 8560226103384309628990) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 774704906270769180) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 1026926275673751616) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269373646) (lf 8191029990041315360788) (lf 123160269373646) (lf 123160269373646)) (lf 3227975)) (node (node (lf 121506572181645) (lf 819749698637578284) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229559387799624) (lf 1117009263874408532) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13282196226605860044872) (lf 8191147084731138834454) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 810733704162213916)) (node (node (lf 11208532105) (lf 954862085505450036) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1103509465208782916) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 999890383050047526) (lf 2007269) (lf 2007269)) (lf 100064618741814))) (node (node (node (lf 1138699) (lf 1008926172627337306) (lf 1138699) (lf 1138699)) (node (lf 1098981675319574692) (lf 1026930672914726970) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868617) (lf 7453151215494289850380) (lf 16711868617) (lf 16711868617)) (lf 3195173)) (node (node (lf 117110136283283) (lf 85769423634460) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115624304816) (lf 8043744296414825070664) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892579) (lf 7231871355800711905300) (lf 1892579) (lf 1892579)) (lf 3293521)) (node (node (lf 794653) (lf 954857686519414828) (lf 794653) (lf 794653)) (node (lf 13490495625) (lf 1026938371241181270) (lf 13490495625) (lf 13490495625)) (node (lf 16040681643) (lf 8560172038198548529174) (lf 16040681643) (lf 16040681643)) (lf 85771236130844)) (node (node (lf 10994520700901422022666) (lf 1035926877858742324) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434573) (lf 6124985639985762959368) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130743) (lf 999892582073303082) (lf 16712130743) (lf 16712130743)) (lf 900825483422728203)))) (node (node (node (node (lf 1138821) (lf 1026930675532202056) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 8412580088802280210486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 8191047997842755108872) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040497) (lf 8781560002974881234992) (lf 1040497) (lf 1040497))) (node (node (lf 112711552966797) (lf 1117018061242564708) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 136347495825466) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920078253801626) (lf 7453178237092054122508) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309873)) (node (node (lf 1543675913) (lf 9150539909450900865052) (lf 1543675913) (lf 1543675913)) (node (lf 55531042021381) (lf 109959619412040) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449944167) (lf 8191237155624174780436) (lf 7449944167) (lf 7449944167)) (lf 3375461)) (node (node (lf 55528894275619) (lf 94566456623148) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1026943868799320160) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7453340374375221149722) (lf 131407076245678) (lf 131407076245678)) (lf 954862086109429812))) (node (node (node (lf 1409359877) (lf 112159515082828) (lf 1409359877) (lf 1409359877)) (node (lf 167133284016172) (lf 8486466144289054965814) (lf 167133284016172) (lf 167133284016172)) (node (lf 1744981) (lf 936823494652919816) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 1071967769371164728) (lf 3350935) (lf 3350935))) (node (node (lf 927837190414745734) (lf 136347898544139) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1414162721943142426) (lf 8486466149786613104704) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 7231979437793722482700) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 119857237680266) (lf 1035913683719208988) (lf 119857237680266) (lf 119857237680266)) (node (lf 8412670172896167502018) (lf 963886876946251860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243941) (lf 747680005273993238) (lf 62129454243941) (lf 62129454243941)) (lf 3539315)) (node (node (lf 1368103) (lf 8412616116499787612212) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1103509461182251016) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666396739890462770) (lf 7453340379872779288612) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864791193073483830))) (node (node (node (lf 13221666949) (lf 116556688949259) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 100064014762038) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 8191291192222633558024) (lf 14967038163) (lf 14967038163)) (node (lf 3293455) (lf 8560289163674697580624) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 7896017197248293535772) (lf 12013723795) (lf 12013723795)) (node (lf 12886466742) (lf 1116998268758130752) (lf 12886466742) (lf 12886466742)) (node (lf 6510338129) (lf 6125012668180596998164) (lf 6510338129) (lf 6510338129)) (lf 3408201)) (node (node (lf 990895282651873420) (lf 864785693971841068) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047028805) (lf 8486484176279750525014) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 936831191234314262) (lf 16712016103) (lf 16712016103)) (lf 900805696441352220)) (node (node (lf 15637733513) (lf 9150548929844295155764) (lf 15637733513) (lf 15637733513)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 8191210143922015158310) (lf 8523817079) (lf 8523817079)) (lf 100064618856502))) (node (node (node (lf 614411) (lf 1026943869403299936) (lf 614411) (lf 614411)) (node (lf 1098981675319459988) (lf 954875276826345530) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950537) (lf 8781316788803793485836) (lf 16711950537) (lf 16711950537)) (lf 3227943)) (node (node (lf 117110136283269) (lf 8265006121918684200988) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 963880279876485192) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 7453250299084138692628) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 2617548835) (lf 963864885774172204) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035209) (lf 117656200806486) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857723052202) (lf 8560226081394077073430) (lf 130857723052202) (lf 130857723052202)) (lf 954857688331354156)) (node (node (lf 11745452195) (lf 98964503134260) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 7453151213295266594824) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117028512710705334) (lf 7453367404769078444074) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1116998269764829248)))) (node (node (node (node (lf 1204359) (lf 109960491827272) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 900819988549009462) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 747672308692598792) (lf 5839167571) (lf 5839167571)) (node (lf 991329) (lf 936853181466918968) (lf 991329) (lf 991329))) (node (node (lf 7527046286980976582794) (lf 126452897808486) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737953558581) (lf 7822320312737077985344) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853205) (lf 7453232280287582666764) (lf 14832853205) (lf 14832853205)) (lf 3424565)) (node (node (lf 3825393673) (lf 963856089681149980) (lf 3825393673) (lf 3825393673)) (node (lf 112713432342723) (lf 9150539935839179931724) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449927719) (lf 8781650059574266019860) (lf 7449927719) (lf 7449927719)) (lf 3506533)) (node (node (lf 12148056227) (lf 7896026217641687826484) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 1117015861346893920) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 8560199061995336056858) (lf 7584211025) (lf 7584211025)) (lf 963869282075574283))) (node (node (node (lf 2483134469) (lf 963886877818667092) (lf 2483134469) (lf 2483134469)) (node (lf 12953460911) (lf 8265123229802647207990) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 7231979435594699227144) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 1044957166320730168) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 7527046286976412385308) (lf 11879456905) (lf 11879456905)) (node (lf 12685058221) (lf 8486484164185122619456) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664121374) (lf 5682272796012252938260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309887)) (node (node (lf 1946378261) (lf 1116978477951549468) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172895966150788) (lf 1008922873220038740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243913) (lf 8560036930209727168534) (lf 62129454243913) (lf 62129454243913)) (lf 3539321)) (node (node (lf 161635054829607) (lf 8486421107193269551156) (lf 161635054829607) (lf 161635054829607)) (node (lf 8117504253868195217548) (lf 134700106973204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 8191120071929467584550) (lf 2023651) (lf 2023651)) (lf 963870384875814966))) (node (node (node (lf 1237127) (lf 1008923970718318603) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 954868679756480570) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650839) (lf 5682263784414951669772) (lf 16577650839) (lf 16577650839)) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 9150395794262824747036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 8486421118188385828936) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 7231817312605183361044) (lf 15101305041) (lf 15101305041)) (lf 3391821)) (node (node (lf 253975) (lf 900814490990870572) (lf 253975) (lf 253975)) (node (lf 7047028745) (lf 8412724221582542372950) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 7453340372176197894166) (lf 15638241481) (lf 15638241481)) (lf 963856091493089308)) (node (node (lf 15637815433) (lf 981883683269722164) (lf 15637815433) (lf 15637815433)) (node (lf 14027448523) (lf 6493884492663606050824) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 8560199068592405823526) (lf 8523800679) (lf 8523800679)) (lf 117653516009483))) (node (node (node (lf 1663115) (lf 123154362925152) (lf 1663115) (lf 1663115)) (node (lf 34638441930775) (lf 112158642372666) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354475983048) (lf 6493929530858903093260) (lf 136354475983048) (lf 136354475983048)) (lf 3195179)) (node (node (lf 954862087049461892) (lf 7822320292945868685340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 14161584323) (lf 981894678385999944) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 7453277320681902964756) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063)) (node (node (lf 6644097059) (lf 981879285223211052) (lf 6644097059) (lf 6644097059)) (node (lf 50033081294923) (lf 1008926170815397978) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941709) (lf 8560027925209495666714) (lf 1941709) (lf 1941709)) (lf 1008900883859898412)) (node (node (lf 26941055131661) (lf 954863182198292534) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771784) (lf 5682272789415183171592) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712130793) (lf 8560199070791429079082) (lf 16712130793) (lf 16712130793)) (lf 918844284206678088))))) (node (node (node (node (node (lf 548869) (lf 954873081494143048) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 100063074795574) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 7453160220494521352200) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 936845484885475376) (lf 1941725) (lf 1941725))) (node (node (lf 9887797112474035109892) (lf 123154363039840) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015642841255) (lf 117656200593466) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 8191029985643268849676) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440941)) (node (node (lf 5838921751) (lf 8265060165114212745244) (lf 5838921751) (lf 5838921751)) (node (lf 55531042021443) (lf 1026930673720262728) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 936830091722686484) (lf 128108474179749) (lf 128108474179749)) (lf 3490139)) (node (node (lf 11476983971) (lf 1026915280557473836) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 1035947769519194202) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 94566456066059))) (node (node (node (lf 1597579) (lf 109960491941960) (lf 1597579) (lf 1597579)) (node (lf 12819226795) (lf 918834387998048310) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 765686707202113544) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 936856480001851448) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 136348502524016) (lf 1433745) (lf 1433745)) (node (lf 8120639543) (lf 900825487046672448) (lf 8120639543) (lf 8120639543)) (node (lf 15101304989) (lf 7453277316283856453644) (lf 15101304989) (lf 15101304989)) (lf 3408183)) (node (node (lf 1261038683465875464) (lf 8486484144393913319452) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 117111747322053) (lf 9150611993433217990732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996386) (lf 7453178242589612261398) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162479)) (node (node (lf 15369347237) (lf 954862082686664756) (lf 15369347237) (lf 15369347237)) (node (lf 121510062301387) (lf 125352782200932) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454063665) (lf 7453250307880231714852) (lf 62129454063665) (lf 62129454063665)) (lf 1035926879402246196))) (node (node (node (lf 10000343173) (lf 1026937272601968724) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 1008906380545622070) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 7453367386077380771848) (lf 14295802005) (lf 14295802005)) (node (lf 3260685) (lf 7674755366246876266558) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 8412490002516081475612) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 1008911877164236864) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099727) (lf 7010438369321756573716) (lf 122610245099727) (lf 122610245099727)) (lf 3342661)) (node (node (lf 86322065875085) (lf 7084369473998944649260) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912925769) (lf 1035944470044786772) (lf 6912925769) (lf 6912925769)) (node (lf 66528037642313) (lf 792716001547780118) (lf 66528037642313) (lf 66528037642313)) (lf 109960223064075)) (node (node (lf 15503646887) (lf 8486457135990288580660) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 134703328297016) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 882796790993584166) (lf 1728691) (lf 1728691)) (lf 1026920779659116598))) (node (node (node (lf 13490004101) (lf 117656200593419) (lf 13490004101) (lf 13490004101)) (node (lf 103915996995749) (lf 918844280247222330) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711868629) (lf 666609714423037964) (lf 16711868629) (lf 16711868629)) (lf 3178785)) (node (node (lf 46732801187861) (lf 8043600157037493141532) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691421873) (lf 954873079682203720) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876195) (lf 7231862348601457147924) (lf 1876195) (lf 1876195)) (lf 3178833)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 15906660555) (lf 7453367393773962166294) (lf 15906660555) (lf 15906660555)) (lf 85771236016156)) (node (node (lf 127555161342088) (lf 1026919678603984948) (lf 127555161342088) (lf 127555161342088)) (node (lf 16040845519) (lf 8190984947447971807240) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 7453277332776530870314) (lf 7986667575) (lf 7986667575)) (lf 9329049658)))) (node (node (node (node (lf 548899) (lf 1008916274136809483) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 7822284278442500816950) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322191048) (lf 8781325793804024987656) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523735103) (lf 7453340386469849055280) (lf 8523735103) (lf 8523735103))) (node (node (lf 95118293082253) (lf 125351842578443) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322647) (lf 123153758814266) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 693631312187310092) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 963870385950048390) (lf 8412670146501176623132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734143692805) (lf 9150620998433449492552) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074083391570215076) (lf 7231979442191768993812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151)) (node (node (lf 15235113123) (lf 9150620983040286703660) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 8486529217773582450784) (lf 14698537163) (lf 14698537163)) (node (lf 13503584177088541540430) (lf 936833390257569818) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 900818890580885556))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160097803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 9150539923744552026166) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 855758700152291336) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 936859778536783928) (lf 3293443) (lf 3293443))) (node (node (lf 1433735) (lf 8456634379) (lf 1433735) (lf 1433735)) (node (lf 8120705081) (lf 954868681635692608) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 999876089398886412) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289221) (lf 1117004866230616140) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996326) (lf 738672806019235862) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3482023)) (node (node (lf 125905692565637) (lf 8486367063997741006900) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323589) (lf 1117019159881777254) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 936838887815708708) (lf 811091) (lf 811091)) (lf 1116991672963498036))) (node (node (node (lf 11074117765) (lf 1117009263874179083) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 1035927977370370102) (lf 12282405043) (lf 12282405043)) (node (lf 6376054867) (lf 7674755336560062316552) (lf 6376054867) (lf 6376054867)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893935570974) (lf 1026926276613275712) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123160269340878) (lf 8559964871516177481748) (lf 123160269340878) (lf 123160269340878)) (lf 3260743)) (node (node (lf 846763051944411276) (lf 864785690750566444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229559387799618) (lf 116556689178708) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 136904835916005) (lf 855766396733685782) (lf 136904835916005) (lf 136904835916005)) (lf 819740903416971292)) (node (node (lf 15637733541) (lf 8043744285419708792884) (lf 15637733541) (lf 15637733541)) (node (lf 7449747535) (lf 1103509465611436106) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 1044926379994841126) (lf 2007253) (lf 2007253)) (lf 100064887177270))) (node (node (node (lf 106507) (lf 119856096477274) (lf 106507) (lf 106507)) (node (lf 1098981675319574676) (lf 109958679560250) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101239497) (lf 7674512144379207122956) (lf 15101239497) (lf 15101239497)) (lf 3309861)) (node (node (lf 99516339626117) (lf 7379562406379015110684) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953567408) (lf 8265105225299742343240) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 7453232284685629177876) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 794689) (lf 9150539918246993887276) (lf 794689) (lf 794689)) (node (lf 128106595131529) (lf 1035945569556414550) (lf 128106595131529) (lf 128106595131529)) (node (lf 15235375275) (lf 7674755344256643710998) (lf 15235375275) (lf 15235375275)) (lf 819749699509993516)) (node (node (lf 1342096881098178570) (lf 9150620987438333214772) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 62128917192783) (lf 666607515399782408) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 1044928579018096682) (lf 16577781975) (lf 16577781975)) (lf 1008911878707740736)))) (node (node (node (node (lf 1204357) (lf 1035937874518523976) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 8486367065097252634678) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 8559982879317617229832) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040481) (lf 8191291214212866113584) (lf 1040481) (lf 1040481))) (node (node (lf 6346382602072256233604) (lf 125353386295396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974220161174) (lf 8456634426) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 990912328639266970) (lf 738667308461096972) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326257)) (node (node (lf 3825393685) (lf 954848891365916700) (lf 3825393685) (lf 3825393685)) (node (lf 97926090784102505085681668) (lf 1117002667207360584) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 7674755343157132083220) (lf 61029942616103) (lf 61029942616103)) (lf 3391845)) (node (node (lf 55528894341157) (lf 1116987274044571692) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1035951068054077536) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211049) (lf 7674728324857902694426) (lf 7584211049) (lf 7584211049)) (lf 954862082686615563))) (node (node (node (lf 2483101701) (lf 1117004865827602443) (lf 2483101701) (lf 2483101701)) (node (lf 1369155863667154988) (lf 963870383332311094) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 186922681647172) (lf 999873890375630856) (lf 186922681647172) (lf 186922681647172)) (node (lf 3514795) (lf 999913472794427448) (lf 3514795) (lf 3514795))) (node (node (lf 9731940489) (lf 136348771008632) (lf 9731940489) (lf 9731940489)) (node (lf 12953559221) (lf 963875880890449984) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701903) (lf 7453340366678639755276) (lf 69825498701903) (lf 69825498701903)) (lf 3211583)) (node (node (lf 981870491076804746) (lf 1035913684658733084) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7822338331541218279556) (lf 981901274516242516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 7231871356900223533078) (lf 66527500755045) (lf 66527500755045)) (lf 3252619)) (node (node (lf 56628540137507) (lf 900818889037381684) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 1103463281961631756) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 8191291207615796346916) (lf 2023669) (lf 2023669)) (lf 900819990092513334))) (node (node (node (lf 13221798021) (lf 981902372551442443) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 1116992771602710582) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 8560226073697495678984) (lf 14430134423) (lf 14430134423)) (node (lf 3326223) (lf 8781695136252470034526) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 12886466734) (lf 105561572900928) (lf 12886466734) (lf 12886466734)) (node (lf 794719) (lf 6272586620770541846548) (lf 794719) (lf 794719)) (lf 3162443)) (node (node (lf 8117414155484147122316) (lf 864785694911365164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899512329) (lf 981902374027870294) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 999881586957025302) (lf 15638257865) (lf 15638257865)) (lf 900805696709787676)) (node (node (lf 11879620745) (lf 963869284760207412) (lf 11879620745) (lf 11879620745)) (node (lf 778319) (lf 5682227753418909384712) (lf 778319) (lf 778319)) (node (lf 8121147495) (lf 8560145025396877279270) (lf 8121147495) (lf 8121147495)) (lf 109955995090955))) (node (node (node (lf 1155211) (lf 1026943867054456843) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 963882476215304250) (lf 1499191) (lf 1499191)) (node (lf 123159665344712) (lf 5682272791614206427148) (lf 123159665344712) (lf 123159665344712)) (lf 3260711)) (node (node (lf 810733704834072708) (lf 8412580074508629049372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 8191120062033862934548) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 2885984291) (lf 9150548925446248644652) (lf 2885984291) (lf 2885984291)) (node (lf 15638012041) (lf 1117010363788755030) (lf 15638012041) (lf 15638012041)) (node (lf 129757540335786) (lf 8560289131788860375062) (lf 129757540335786) (lf 129757540335786)) (lf 963864887586111532)) (node (node (lf 783720904639398026) (lf 1116991672091082804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192777) (lf 7674512142180183867400) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 7674728333653995716650) (lf 2039929) (lf 2039929)) (lf 1116998270033264704)))) (node (node (node (node (lf 1335431) (lf 1117002667811340360) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 9150485880549023481910) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7010510420318724866056) (lf 6107603027) (lf 6107603027)) (node (lf 991297) (lf 999903577189630008) (lf 991297) (lf 991297))) (node (node (lf 7527046286980775231620) (lf 126451354222603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825655861) (lf 8043681241621995257920) (lf 3825655861) (lf 3825655861)) (node (lf 14832853197) (lf 8191102043237306908684) (lf 14832853197) (lf 14832853197)) (lf 3473717)) (node (node (lf 172041) (lf 9150548916650155622428) (lf 172041) (lf 172041)) (node (lf 125907571876035) (lf 8412679180088710447180) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 6051225692985136201750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301)) (node (node (lf 15369281699) (lf 8264961099116549947444) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104516) (lf 1035953266137808996) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584210993) (lf 747687701855387684) (lf 7584210993) (lf 7584210993)) (lf 981883680853491723))) (node (node (node (lf 4630618117) (lf 981901273039798283) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 981884781841825846) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 7453340364479616499720) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293449) (lf 1071984262045827128) (lf 3293449) (lf 3293449))) (node (node (lf 14026940553) (lf 7822194192156302082076) (lf 14026940553) (lf 14026940553)) (node (lf 12685058205) (lf 981890279399964736) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424395685918) (lf 6124994653782087483412) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3350935)) (node (node (lf 1946378253) (lf 7822230229749414133804) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172896167501956) (lf 8486529211176512684116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 6494019608349008805910) (lf 66527500755017) (lf 66527500755017)) (lf 3187075)) (node (node (lf 1324114369164140578) (lf 918833287546896436) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8707800064226900869260) (lf 1103496267847827476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 792724797640802342) (lf 2023635) (lf 2023635)) (lf 981884783653765174))) (node (node (node (lf 1368199) (lf 1008923973604081750) (lf 1368199) (lf 1368199)) (node (lf 1387139475112869924) (lf 963875879145439290) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068439) (lf 6051198665889813790732) (lf 135804653068439) (lf 135804653068439)) (lf 3277083)) (node (node (lf 1220629) (lf 810733703289798684) (lf 1220629) (lf 1220629)) (node (lf 35738356228145) (lf 918844282663174216) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958095056) (lf 7453178241490100633620) (lf 123709958095056) (lf 123709958095056)) (lf 3440973)) (node (node (lf 516127) (lf 900814491930394668) (lf 516127) (lf 516127)) (node (lf 57729796874309) (lf 8486511197877514797142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 7674701301061115166742) (lf 16712016073) (lf 16712016073)) (lf 981870486713761803)) (node (node (lf 96768164659336) (lf 1008905280094470196) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 630578718380752904) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 8781559997477323096102) (lf 8523800663) (lf 8523800663)) (lf 117657073008698))) (node (node (node (lf 1155085) (lf 123152819290123) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 963886874261880890) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354475966664) (lf 675616913677795340) (lf 136354475966664) (lf 136354475966664)) (lf 3244331)) (node (node (lf 7822230220957683957892) (lf 8412616103305648078876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15235326147) (lf 8412724213885960978504) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 8191147083631627206676) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424599)) (node (node (lf 11208532131) (lf 8486511174787770613804) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 1008926171754922074) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 747682204297248794) (lf 1941677) (lf 1941677)) (lf 94565516541963)) (node (node (lf 24741897609229) (lf 963870381587251254) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755400) (lf 6124994647185017716744) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 136905708437736) (lf 8191291210914331230250) (lf 136905708437736) (lf 136905708437736)) (lf 918844280247222283))))) (node (node (node (node (node (lf 286731) (lf 963880280480464968) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1116992771199549494) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 7674521149379438624776) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 999895880608186416) (lf 1941693) (lf 1941693))) (node (node (lf 9887797121270128132100) (lf 123153758814219) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642841239) (lf 119854284357690) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 6051225687487578062860) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457325)) (node (node (lf 118209782145171) (lf 8412634117704157593628) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412161093) (lf 9150611991234194735176) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 999880487445397524) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539291)) (node (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 1117012562409291866) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574823) (lf 7453277323980437848090) (lf 69826572574823) (lf 69826572574823)) (lf 819754097288069172))) (node (node (node (lf 1335443) (lf 954875276826345483) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 8043735279319965663286) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7453250292487068925960) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 999906875724562488) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 136347495825419) (lf 1695889) (lf 1695889)) (node (lf 4362543157) (lf 7822338327135587500096) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 882782497342423052) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 1269787) (lf 981870488190664732) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 1026932873683042380) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 8191048005539336503318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244399)) (node (node (lf 12148056197) (lf 7379562419573154644020) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323595) (lf 1117018060370149476) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 792723698129174564) (lf 974947) (lf 974947)) (lf 98965107114036))) (node (node (node (lf 11074084997) (lf 1035944471588290644) (lf 11074084997) (lf 11074084997)) (node (lf 3959857203) (lf 8486529194683838267446) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 7674728314962298044424) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 8191264200311683235902) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 8486276978811053899804) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 9150593972437638709312) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973774) (lf 7231799298206673846292) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162439)) (node (node (lf 103914386186389) (lf 8486322023603420708908) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468220762757857346) (lf 9150621005030519259220) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 13282160193960349040712) (lf 7010555464011580047382) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 774704907143184412)) (node (node (lf 8486322024707295297670) (lf 954862084565925940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 134704133701688) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 909818389160460326) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026920779927552054))) (node (node (node (lf 13490069641) (lf 117657073336406) (lf 13490069641) (lf 13490069641)) (node (lf 99517816152213) (lf 954873077803057210) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255881) (lf 7010429357724455305228) (lf 15101255881) (lf 15101255881)) (lf 3211553)) (node (node (lf 99516339626131) (lf 8412535038512355262492) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115624304816) (lf 9150539933640156676168) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789635) (lf 7453223277486374420500) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 253981) (lf 918828889500385324) (lf 253981) (lf 253981)) (node (lf 114912455598217) (lf 1026938370301657174) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040878283) (lf 7674728322658879438870) (lf 16040878283) (lf 16040878283)) (lf 1116978478823964700)) (node (node (lf 127555161325704) (lf 9150611980239078457396) (lf 127555161325704) (lf 127555161325704)) (node (lf 1712209) (lf 5534689829625983565832) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 909820588183715882) (lf 16712130791) (lf 16712130791)) (lf 136348770959418)))) (node (node (node (node (lf 9518817198302440800260) (lf 1026930675263766600) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 130304007577741) (lf 7896071254737473241142) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 693629113164054536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438225983) (lf 8191264192615101841456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112710479126669) (lf 125353654616164) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968320663) (lf 125352782102586) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253867210) (lf 7010456379322219577356) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211569)) (node (node (lf 117659959222406) (lf 8486457122796149047324) (lf 117659959222406) (lf 117659959222406)) (node (lf 55531042086981) (lf 1035937873914544200) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 7453340371076686266388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163)) (node (node (lf 8338730055520019054755) (lf 1035922480751755308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 1026943867859796064) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 999883785980280858) (lf 16040911055) (lf 16040911055)) (lf 900818886352863243))) (node (node (node (lf 1089541) (lf 1008918476045942860) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 954863185017077814) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 882780298319167496) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 999910174259494968) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 9329164400) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 954868682575216704) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1044912086343680012) (lf 53332690034775) (lf 53332690034775)) (lf 3473723)) (node (node (lf 120407060603027) (lf 1026906484464451612) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 8043744303011894837332) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 7453223278585886048278) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)) (node (node (lf 125906229436549) (lf 864790092018352180) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 136347898544240) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 999889283538419748) (lf 811059) (lf 811059)) (lf 98964502642699))) (node (node (node (lf 13221601413) (lf 1117009265149542484) (lf 13221601413) (lf 13221601413)) (node (lf 12148170915) (lf 1035927978309894198) (lf 12148170915) (lf 12148170915)) (node (lf 6376054807) (lf 8191264170624869285896) (lf 6376054807) (lf 6376054807)) (node (lf 3244303) (lf 8560226109981379395658) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 7084360458003596869660) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719620923899934) (lf 1035933474928508992) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 122610177982670) (lf 8781325800401094754324) (lf 122610177982670) (lf 122610177982670)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 94565516656684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1117009264277127252) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 882787994900561942) (lf 15638257893) (lf 15638257893)) (lf 85765799510027)) (node (node (lf 11879637129) (lf 8265105214304626065460) (lf 11879637129) (lf 11879637129)) (node (lf 647243) (lf 1103509466014089296) (lf 647243) (lf 647243)) (node (lf 2007221) (lf 1071947978161717286) (lf 2007221) (lf 2007221)) (lf 1116992772206690358))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 1098977826827436180) (lf 1117002666804314170) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950549) (lf 8191020978444014092300) (lf 16711950549) (lf 16711950549)) (lf 3162407)) (node (node (lf 117108525670533) (lf 7822284264148849655836) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953551024) (lf 8486466154184659615816) (lf 12953551024) (lf 12953551024)) (node (lf 1859779) (lf 765693304271880212) (lf 1859779) (lf 1859779)) (lf 3375445)) (node (node (lf 1297089473536049180) (lf 954857687458938924) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 15638077641) (lf 1035945570495938646) (lf 15638077641) (lf 15638077641)) (node (lf 130857723248842) (lf 8560199059796312801302) (lf 130857723248842) (lf 130857723248842)) (lf 900814492534374444)) (node (node (lf 1342104577746755594) (lf 1035926878798266420) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 53331750395977) (lf 7010429355525432049672) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 1071950177184972842) (lf 16577781943) (lf 16577781943)) (lf 105562176880704)))) (node (node (node (node (lf 1335429) (lf 1035937874786959432) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 864791191529979958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 6272631650169745866760) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040449) (lf 882809985133166648) (lf 1040449) (lf 1040449))) (node (node (lf 7526974222789667537028) (lf 125352782102539) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107986125593821334) (lf 136347898544186) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999919527894007962) (lf 747674507715854348) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375413)) (node (node (lf 188425) (lf 8043744272225569259548) (lf 188425) (lf 188425)) (node (lf 97926681079912863791333380) (lf 8486457149184428113996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 8191264177221939052564) (lf 7047274535) (lf 7047274535)) (lf 3424613)) (node (node (lf 10773348923200854310916) (lf 7379517383576880857140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 1117015860944175200) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 7674755346455666966554) (lf 62129856913489) (lf 62129856913489)) (lf 954862086377865268))) (node (node (node (lf 4630585349) (lf 1117004867103031372) (lf 4630585349) (lf 4630585349)) (node (lf 167133284139057) (lf 9150548930943806783542) (lf 167133284139057) (lf 167133284139057)) (node (lf 186922681647124) (lf 1044909887320424456) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 1044949469739221048) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 6641602571436743295004) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 963875881829974080) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 7674728317161321299980) (lf 69825364451415) (lf 69825364451415)) (lf 3244351)) (node (node (lf 119857170497674) (lf 1116978477548830748) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412634141899923931268) (lf 981901275455766612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 7453232285785140805654) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 161631833481250) (lf 900818889976905780) (lf 161631833481250) (lf 161631833481250)) (node (lf 130305886822541) (lf 1103509461450686476) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 765703199876530214) (lf 2007267) (lf 2007267)) (lf 918834388870463542))) (node (node (node (lf 7231862348606289805445) (lf 981902375839809622) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819754100241744018) (lf 900825483422728250) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577716439) (lf 8560289124092278980616) (lf 16577716439) (lf 16577716439)) (lf 3490073)) (node (node (lf 12013756563) (lf 8486313007608072929308) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550638) (lf 1116998269160849472) (lf 105565935550638) (lf 105565935550638)) (node (lf 794705) (lf 693635710233821204) (lf 794705) (lf 794705)) (lf 3195211)) (node (node (lf 990895282651824268) (lf 7527172396562072010796) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7047094345) (lf 9150566962934502342742) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1044917583901818902) (lf 136904835899593) (lf 136904835899593)) (lf 954848888546885643)) (node (node (lf 15637815461) (lf 8265123228703135580212) (lf 15637815461) (lf 15637815461)) (node (lf 909391) (lf 6051162634893771505672) (lf 909391) (lf 909391)) (node (lf 8121147479) (lf 7674755353052736733222) (lf 8121147479) (lf 8121147479)) (lf 116553870163979))) (node (node (node (lf 1269899) (lf 1026943869671735392) (lf 1269899) (lf 1269899)) (node (lf 31339772796967) (lf 1035940071326974010) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354475983060) (lf 6051207673089068548108) (lf 136354475983060) (lf 136354475983060)) (lf 3309863)) (node (node (lf 954848892909928580) (lf 864776897878818844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 614467) (lf 8412697192288196706376) (lf 614467) (lf 614467)) (node (lf 1603338648727339076) (lf 792714902036152340) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490133)) (node (node (lf 2886000675) (lf 963864886713696300) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 8412724223781565628506) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857051963562) (lf 738675005042491418) (lf 130857051963562) (lf 130857051963562)) (lf 981879286095626284)) (node (node (lf 1417261) (lf 900819985864540214) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292552) (lf 8191020976244990836744) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121032761) (lf 7674755355251759988778) (lf 8121032761) (lf 8121032761)) (lf 105562176995392)))) (node (node (node (node (lf 1597575) (lf 1117002666804314123) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 900819989488533558) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7453232278088559411208) (lf 6107619411) (lf 6107619411)) (node (lf 925793) (lf 1044939574134423608) (lf 925793) (lf 925793))) (node (node (lf 148439304486922) (lf 1117019160754192486) (lf 148439304486922) (lf 148439304486922)) (node (lf 66524279136309) (lf 8412616123096857378880) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 765688906225369100) (lf 14832853149) (lf 14832853149)) (lf 3506485)) (node (node (lf 466965) (lf 963856090620674076) (lf 466965) (lf 466965)) (node (lf 117111747289283) (lf 9150548943038434689100) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 6125012669280108625942) (lf 128108608643239) (lf 128108608643239)) (lf 3359079)) (node (node (lf 125906229436579) (lf 8412535051706494795828) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104460) (lf 9150621013826612281444) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 7453232293481722200100) (lf 62129856716849) (lf 62129856716849)) (lf 1008905281637974068))) (node (node (node (lf 4630683653) (lf 1008922873824018516) (lf 4630683653) (lf 4630683653)) (node (lf 12953460881) (lf 981884782781349942) (lf 12953460881) (lf 12953460881)) (node (lf 14295916741) (lf 7674701293364533772296) (lf 14295916741) (lf 14295916741)) (node (lf 3326217) (lf 7674728344649111994430) (lf 3326217) (lf 3326217))) (node (node (lf 14027202705) (lf 7895981168451274506268) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 9150566950839874437184) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195735) (lf 6272568606372032331796) (lf 123710025195735) (lf 123710025195735)) (lf 3547567)) (node (node (lf 15944730714125) (lf 810742498443296812) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839069251) (lf 1026937270790029396) (lf 5839069251) (lf 5839069251)) (node (lf 66528037642341) (lf 765694403783507990) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 12282290339) (lf 9150503893848021368884) (lf 12282290339) (lf 12282290339)) (node (lf 8707854109071898132620) (lf 134700241190934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 7453277330577507614758) (lf 2023603) (lf 2023603)) (lf 1008906381149601846))) (node (node (node (lf 1122313) (lf 1035945571099918422) (lf 1122313) (lf 1122313)) (node (lf 1387139475112869908) (lf 1026926274868150330) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568553951382) (lf 6124985642184786214924) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293467)) (node (node (lf 3557007381) (lf 7084369465202851627036) (lf 3557007381) (lf 3557007381)) (node (lf 4362592313) (lf 9150503904843137646664) (lf 4362592313) (lf 4362592313)) (node (lf 1859683) (lf 7674539170375017906196) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 778271) (lf 7822338316140471222316) (lf 778271) (lf 778271)) (node (lf 44535120437257) (lf 1008923971792142422) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 8191210135125922136086) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 981870490002604060)) (node (node (lf 127555161342116) (lf 9150593965840568942644) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040730831) (lf 7231754255613330292744) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 8560289140584953397286) (lf 8523800631) (lf 8523800631)) (lf 119852807700491))) (node (node (node (lf 42334217674757) (lf 1117015861950873696) (lf 42334217674757) (lf 42334217674757)) (node (lf 34638307581975) (lf 1035944469373550650) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7231799293808627335180) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 954862087519248516) (lf 8486403079600620503068) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14161633475) (lf 1008916275210747976) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 855765297222058004) (lf 128108474425541) (lf 128108474425541)) (lf 3490135)) (node (node (lf 11476967587) (lf 1008900882047959084) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 1026940569324912730) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906676941) (lf 7453232287984164061210) (lf 15906676941) (lf 15906676941)) (lf 94567329038380)) (node (node (lf 26941055082509) (lf 1008906378532044854) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 675614714654539784) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007277) (lf 855780690384846896) (lf 2007277) (lf 2007277)) (lf 918844284475113544))))))
set_option maxRecDepth 524288 in
private def p24907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c0844f79816a04e436581f71e913dbe09d8d029e9319ec39f868f05c208c232ec07102c60abc32e812a9bb336e46bf807102c60abc32d8c9b03f604f40f786810e1e191c32f8f808cb70b84157816300b602d40218dc71ede07dc36581390cb605bc08f806919da0dc40648dd71e4a134c6ec465b80e219a433387290e7e19fc32d8f489edf0abc17080710cf207ba76dcedb0cf53bae7b78eeb1ab6046470c4f6b8a2e3bb2775ceeb1b0e36fc6f28f7f1a913bae7bc8f7d1ef601c40bb8eeb1ed634927c0c083000204aa775c27f02ee01c47bf8c9303f63baa7bfc27f1ee705dc03882af1ee53df66dc8d7f1a6e326c0388163055e031c0fd81ef0d021c3c32f813d02553de67778f791ef7350408c8de69ef33de469281191b153de60bb80711ed70abc0f8867d0e6a19cc7b58eb49ddf35fc69b80c71b720abc77781391ed6371c16e8f209ddf02d43658eef03ee19ec39f868f04623dd616e8dc69edf3dbc61e81171ab53dbe7b78f749ddf01c403a81f103de05d40fb8eef1b3d3dbe7b58f6f1822045c6924f77855e00c40fd81ef0d021c3c323813d01053dd660f81171a6d3dbe0378f6f055e05dc7b9c1f11ee33c1c33e4f6f9a82309c08d8de68cbb19740f84f6d8996133478ac4290929197678a865c8d771c3c35d46b782c61adc7984f6b9ed234dc13d8dc69ed309fc13c8d5092e312cc4b846d98d7a1b6232cc73d0cb13c3e75a81fb1e1d3d9e03681ff0076020a73cc02906752df602c8e7895732df430b8ab89df73bec0f8436780920d9a757c09f0b3e3aba7b2c1ff1d653d8e2688f0a9ec30dac1dc4f5f8c322e227aec0bf07ba02ca76aced5010d3d6e11d80b28d6f3c1c35b4f598b3e0fe2003c00703711946328809e8cef1b3c0b986769eaf0d1c7a1c6c70c6d18be039862f1e853d560fb82309daf3b5c04f4f538d921b5e39f86d69ea30a2416c4f4f8b3e3bc27a6c05d043a02ca002c00500c13d2e28d8eb69e9307c4005812a9e8f00d40304f4584ea0b627a1c3c705ee3d061ac83489e7f1b941fc4f3d9daa020a325c09f006a192a32ac655013d3cee04f864b8c961cf431b80609e73134c7344f378c96027a79ac1771d6d3abe75782369e67146c7704eb79d6e06e233bc70f0cee06e2787c0831e1e19da798c2af05993cbe17082369e5b134c1fd4ed79dae06ea35cc7290d713cae10f82d89d8b003c04f8ec50c4d3ca638786809e4f0324792c05b08b2042a790c16300de3c82361c7350d853c8e1b483348da31af43684f21859a04ac35d870f0cbd3b5676a809e9e3f193404f4ec7855e027c763812a9cd3027c1fd8e690c953c763088ba483d70abc0f54f1b883e12bc2434f19843e0b5278bc07103d51aae3a086aa9e2b1ca433f4f138dda1af43244f118d023c3e38786469e1b01d405b820b1ddd3c2e756816e8ca7194c04f46f18e821bc2784c24704bd39f612382b08cf319e473e82309dd73bac75a4f078e6a19cc75a4f0588c603ea781c24704b93c061ef80b29dff0f942654efd816a1b2a77ac2471de93bee04f8ec50cf53be639e86789def1cd4339463b8e6a18ea77ac25d03120ac2354c7430d513bce33d8edb0465190e39f86429de33ac41194ebf8b663afc3894eef809a0252776c07102ee3b84775c1ed0ce23ba639f867a9daf3b5c3394ee782b204f404f80851dab192c39e86408d9701d402180948c9f231c46b8195125918ce021804502a918be368809f0c661952312c66f0cee189431786370d9e3b52315c09f0c96193c312862b0c6e1b2c76aced500c13b9639a86ca9dc70f842674ee182ee06e276fc51b03713b7604182310c863b6e39f868e9db301ec1ed80b29daf1cd432746938c5e1a4a76ac00506913b4e394865c9da30f140594ecf85c608c2766c73d0cdd3b2e39f865a8d8f1cf43634ec9813e3b1e32d8ec58e7e1932756c09f1d5a1992099c07702653b0e16c821f05dd3b0606481089d7f1d0c3974ebd82ee3adc0db4ebb8c9e027a75cc62f0ced3ade33b809f0c5e194a09bc077026d3ad60bb81b6826f034409b4eb384623ac604f8eaf8d1a3ab639e864a9d571a34312864b0792027a754c1d705dd3a9e05282d89d4b3a8c74bc6111d2d3a8e4ca861313213a860d48e809d3f01dc09b4e978c32264a0c4ce970d51061e0c381890b8d3a7604783c28d331d0434c4e9b8b9e09341364e99830200b2351c7430d453a5e3a186968de7107421b4281820a0a0232bc7390de518d631a86568e0b0ac438287110d613a5637787018e861c0237dc6ef0e861bea749c25f1d231a7c31a86f7086d3a3e12f86610d371ce434d4e8d8bca04142284e618b6e3982745c2b90c153a2611281f4882f15ec24e83890771103620680a7082d3a1e20d84349d0b00540148334841305fc10481f49d07099c06680f49d03173c15a826a9cff032407a4e7d8e7a1a3273dc2b70c15060e05580af005906060c081830b8d39e61b880689cef0f940594e7589460efa739c05906d601a2384c73d0e1139c606480f69cdf128c1e14e6d87ba1052735c6c71cd31cf43724e678442164a732c07b05f239921b3c059017a0d9c0344e6587460f6c1c84e6389560afc3054e618572397e255860a9cbb06140fa47158e821c52205c4a30c15100e201840b0165396e2128427005939660c28223038d395e257841f0909) (q (ReplayFast.packedGroup 6 0x7ec25a413f9afe04fc6dc4eab814a0b52744c5c90c153a0e3888f3e9bef009c0d84d19808601a41b8804300d2056409f817700e234643298f2903da07dc6fb4d1980b201d404f8733023e0f247164d15845a164a399c3c51a2a0f343998d189cbb11640874b7d80862df272cc57509ca13c40d84df79dfa37dc04c4299853206da613ceb9184d391e253860a9c6306040d84e0d8c7601826fbc4ab02a2181c7b04df182ee07e417e81ed05423dc26eec5171c61376e013810a9b2738c46a881611ab7145c650c3c91d6d085605882d884230854303821099373bcc0f64c3d8dca0fda613c3d50ca5307e01380d304da06c23a0c3270afe39842834733845a02ca37fc6ff0e5d04fe39a809f027e326c09e873305c6371a399c1fb00e21ccc001814a842f15f410b4681807605d425ac0831e2207b209fc0b500ea01640ac8dc705c60bf46cf81d91bb604fc03886811d6208da17ec07103f205d40a542fb87aa1c42119c2330c4208c214cc27505ad07be17e82fb0b8d06ee0b28710813f027c13a81ef0e8212d40f7809f04ea0a646f88de703761d0e0918c26837732841708d85027a196c6d28743027a0b840b181bb0cea3b34334868d02de187c797465b807607fc399429983de05dc25a809f04ea0a6464981fb1ee207b214cc177053207c40f682af03f632d225ac1ef013e09d43a0865b096a1b2e61381231bcd12d60f7865b013e09d403884b5187a364c08b8159023a3ad46ad8d0f1d72194c0648f2507aa391a25ac17700e209d475a86710cea3ae477486690d7207c40f682af03f230446bc811d05c2045c0ae8cdd059e349432980c90d9604e40b784b51e4a3662365c0c90d961cf608585f10525196e0f7809f04ea1d040f7809f04ea196c6f88d8505c2010c05a80690e7207646fd873d06e237da39ec06f02b21cf23a1c1d90a2e37ea32dc043016a01c40bb865b1b260b840ae814b1d6a07dc33a8eb91d9a3bf433486530d1a04e40b78f2f07da01a41b88d968cb705dc75a86711d9a3ba434681f103da0abc0fc8db3008602d403481d91c323924171865a8e8338346c38f731bc91cfe0f882998cfa3bdc0db4291852216fc14c473d8b4a3aac11b473986ea077a32dc2370b4a0dc472241ef813e09d46bf8dd11b7236fc157865b193607ec0f7867f0d723dd4166465b8cb61cd660f81231b8d196e6bf8dd11b7236fc32d8eee8e6701b476e473180da3c3a396c06d1ec91cae0368ed48e5301145be462f879e18ba0f5c07103d51c961e58f2c8e430f247a0412b80de04aa043c06d010d07b603881ec825b01bc096408380da020a1bfc07306fd0df6039837c810b01b4042408980da02220f8c07103e10e06039838083df01c40f746fd8e721bf2353c7390d4d1c5e39c87168db71d0436d46298e6a18a238fc7350e411c4639e8f368dab1cf439246bf8e7a1b52359c6bf0d651a8635f86a08d171afc34546ff8e221bfa37bc7110ded1b8638886e08cc71c4433146df8e5a1b7a38cc72d0e3118c63a186308ddb1d0c38f46bd8d7a1bb2362c6bd0d891c3e387872a8e471c3c391466d8e1e19b2386c7290e1919a639486688c4f1cfc31346c18e7e1b02335c73f0cd516ce39985b28e5f1cc42d946318e5e16ca007c631001d18b6316800e8c5318a400746278c4e003a166c2af02c60b326ecc0791d111b2e0288e82841301e4104439180f60e4204ec0750139026603a80988a13172c284426f8b9e09ba138c5cf04e1071e02e81c683eb01e40fa468f80f23972087c05b021d01a602c8068812f01d404b409580ea025204dc0750135043602d810c8217016c08545078b96141a287c5cb0a1d142e2e5850a8a1b172c28644498b9a1122136c5cf04d909ce2e7827284d7173c13545fd8b9217f2098c077026104d603b81348d0f017472c46818b3216946ee8dd70cf708b4780413f80b20f14059822d07ae377204fceeb013e04fa33cc2e3029719e40f6413f8c9a343c084c11f1c31027e775814b013e04246c38dbf1bca32940378163055e05dc0f886810e1e197c09f4109821235fc6498d8500da07ec0bb8f4882131a1c33d805b02ee1b2c084468780de36e460f8f771935027e775809f1b0e36fc6f2806f02c60abc0bb81f10d021c3c32f86870c9a33ea343c06f018a04ec095409f82963bac04f867b984e04743268cf28ce713bc016464d81923dea2c4c57b0c15053e3968686813f052c775805b1bb2027c608811d1d82337204fc05b029e3b0404f414f82ee031409d865c813f01c40bb82af03e219ec39f868f0c9a19f439a867302c6016c170809f1dc23cbc1e285110b1234642c980a5029e04226ecc05b183e04747608cec8d6b15fc305414f81860054157807100ea07c432e867b02721cfc04a868f1ea9052e0a58d87029e36fa09fcf7b00de030c064812b027e33ea0a7cde500de05dc15781f10cf61cfc35a81631c0609e416f8f3082973bac6ec814b1ef2379a0a6c14f0c1205327bcc05b023e04240648cf2829701c40bb814b1ef2324c0fd8f499e9207b27bcc17700e20abc0f8867d0e6a19cc7a48eb503f609e465446cb8186032432e866f827a04ec635414b80b601d405a80431ef20b846c582791d6a19bc39e868d0462047c0fb806919ba1b2c04c837106d6052c2bd83b89ef305dc03882af03e23de432e80c31ef7) (ReplayFast.packedGroup 6 0x37ce1eb85130691379e2cf82369baf03440864dd1849a0af41364db9841e36ce05b80989b570f94733471389c213e2376c41b086d147628e86ed0e253696214849081ff032c09840f981fe005407c4d9f844e082219ec0b908250cce19980190679366e05c80989b3316ec28448a38d42097244ec8a30c2622726cbc3890331364e378871509ee16b421a4d8b884611226bfc5f108bd35be2f882949ab70ad43054d51849a09ba6a4c2b504d93506195850c9a5f06247844d2589ca15ba68cc49d0712123a244c4b10911343e037807316fa1074679c7030cae10da273c4e909ce00b2676c423091d339e07882708d5f053c3574cdd81ca050a65ac1a904d5328627285088567091c1594bf380e601b45f94c27847a0b9a5f9c3f3073d2df620e848a800f1b3c7728eb9000e3aea1e9c07307a61c4239fc49d0929025e02780968e6b190c364473386921ca67a180608d9713ac2b7466f894a055a336c043012d19ae0688f7a898b1314214848e8cbb034409842998b2e144c2c541bd81ae04c20ccc429093212fc247414b807a0e6c04341098af2052a06cc131026603642474089811204246dc86cb017607546d281731bce046408f8d4119e603240228f2503b601a46fc8dfb069e0dac1ea8df3008213d428b82f306921b24367866b1d72066414e81bc82130424336807101120a6433781230e5219740648f7b1c5e09d40af8c268ce713c4339472989b20f7405f84cb1eda1274209466f82460a64038866f0cba03240858e2f1c5a112c0af83cb09a61c4432886e50e1a0d6425e86130e4919be14c8f270cbb048c08b8d50853304740918d02821319b40388109182205645f9420d8952182a084c0890176042410687291969083605d872903aa19bc05d8b7c82130224336817700e204240ed820d1b2e362c6cd81191a4a03247928517079236640af8eb6841b022405d866d0212011403481d5041a1ccc14c865d01923dec08582871c223c12399c0890cda02ec08481db00ea1ccc10f8159008a01a40bb80710e6a32846b78d5b1ad91cd603880c91a323dec1e282751d791cce0ed817700e2056439987351c8a356c724473582ee1cfa399c1771c3238b41e48cec841b02ec084804500d20754106865d019235e407b465d82b219746508c810d0234ba32ec159194204f46404325827a1a0214cc1db03aa05dc39a82af03e219f477b8eb504ea19347b4420d8176011403481d5041a3bf404b8c2b041e129c19283b8821302ec65a865d0212053410f80750086076c66e8733023e05dc0388e2d1b26056468c83c505311cce02c873302b20a6266ec14d057208f40a884ab013132d666e811f1b1519760ea80bb0212087c32e866f8cde32d43408ce7023e36aa65acc6b023e32a232ec17702b23522084cd0f1c1e19740844735996a36cc72481fd1ed519b633687349a6f01c4763466d811207546cf8175017635fc336804500d2371c0ac81191a6e0dc40648dd7079233b46e88f7b02160a1c23180fb1c2703dc708c2bd04d533b603882af1df519b6676811f1b8d18b6336862c9a1f05dc687873f1a051ae61b884148cff12a40a9420d841a052477e465d82ee0abc32e81f1018a19fc68186b905be09e41664e0f82ee383c15781f10cfa3bdc75a82791edd1cfe15782790e7d383e09d8d0e9c07087c1204df1849a09aa6f2c3cb0e2137760108f7a9b7f187c4544da9844209026c3c57b0ae9361627285069af3118c085429982ee01c475d8ef70531352602c807100ea3bf40fb81ed1dd23b4478f4d1980b602ca67dc2790d6d329627084fa985703dc07f80cd04d504fe2c984eb0ae9027e17983468113027c0448d871c0604fc0918c2a827f36fc6f2817700de380c09f8ca502b2047c08c813d19f6352434080c91e4a36a470781d91c22145c1ea8eb6827f01646f2817700de01d405a804300d205641ba813e99270324086467b80b619ea3a1c2db05a904fe70885171d6e0f14059822d07ae384a044c13f0112379c6498742997307bc19c4c939bce36140378159023e04646798d4101923dec79282751bf20f543298ed71d72145c0db8dfb02e607646d24c05837200341a4467987ca345225ac28d050e171a1f5c22d1ced052e2728574811304fc0388177180a07ec0f6867d1dee02246c5814b05423ad2044c13f02ee30140fd81ed1e52191c0388159027a3ac432984b5011200f433c8c311c460d9c71683eb1935301609f817700e230146498d8b05c6048c08c811f1be2052c6088d2519ba35e40fb80b5008601a40ec80c901320d3c1b88d9b1e4a0e4c6cb85a5079236640af8e82980b01c409f8159180a32a408c811f190231ac0648f7b1e4a09d46138cb8980b0564038813f1a32301408e8123022e340c6a880c91ef63c9413a8c271c5d30160ac807117e730c408c811f180a2fcc0648f7b1e4a09d46278c27984e3ad268cc07502b204fc0bb8071013e016405a804300d234646508ddd05c6052c0fb8efd013204e41c98e3301923dec13a8eb50cea3ae476686690ca61a340b783c5046e0fb4059822d06ea0dc472785991ca138ce1a7837506e235bc6b685a507923a0a6eec05900e235440648f7b04ea3ad475c8653078a02cc11683d71c6532860bb807102320dd41b88ddd194238b2340c1fd0d0112d601884b49d830e6c0424eb1827a))) (q (ReplayFast.packedGroup 6 0x8400980f71bba02a416c8cd483d30384376416180d634743a68f890f061d9c0b084a303d221bc7b28dbe83d334743b3812909461e0c03d8075002601e40118077021215ec6df88931cea15d42e6840509d6182c410889f0abe0ad429b87ad036206546bd41619bba02a403d807500f201dc41b8081021205844378129191a31d413d82d9191d05864498837015201d401280131eca213c19d82d9116a0c3c1658cb280d73e24441806b057202a43dc413f857201d403b867e80d704fc035833f0e9a37740b08f6508ca07a43ad416182c21d8430f876482c301ac19f874d1bba0084009816101ee1ddc3bd41e9815601dc42b84c70e09058619f8ddd00ea009400987bd0f6e1dd441d85fd00fe20240f4882b01020c1c19a816083d312740f4416198fe329c13e8c98827f01ac05580a100f601d4012801300ee12b409f8f650f7a1edc24987730eea21743ad883b093a01fc19a840f10562024040830707de32da09fc06b0e9a3774243813f02c221ac0b5875e82c30cfc03d807700f202242fe8021002612040b080f70ef61d1c3a582b51d5209ca3bdc07700ea32246698f5504fa050465d416188ca21740b5875a827f0584302807b00f215cc05580a900f601e409f4161857201ac2e4860b095a121c2fe8ddd015602a401280790aa6164c73b85c108be0582243c5e902c3215c42e84b110cd01ae0358161095a121c3b9c07b00ee127c249472f8e5e320c1ca8c7e8e5f0e5c1cc8d6682c31d34225833f1bba02ac05482d9099a058219fc0a90046071c19f83418bce17f20b0c07900ee0d0439782af020a350a035c44b0e9a377405580a9004601dc03584c702c2179c0e382d9090e0d0439782cb10e204a43b5472f9c3a357c13e8dd282c3112c055806b098e1d346ee80a1002601dc0b0847100d21cbc08287730eee1d84257875e8eef04a40b5886a8ee734840918bfa8e5f04146aa812318111c1609483419b1e349c13e8d8082c337743a6806b02c217f419f844b0156131c1a08487890e21ac25b8888890f12bc30f886c8683377403a807906821c142438dbb03f607f46e081d71b411c1603c8d4303f607f46a581d71a61121e03c827d1bd607ec0fe8e0703ae36ba1a0ccad190a09f464e433f8152008c2a981c682c3112c05584c7049201dc3bd87470ee61ddc094841d095e363c2438d2704f61c12035c44b0e9a377403d80771eca1edc0b08493092a12b420c806b0ef6187c3bf406b8bfa07a405580a100f601d4012801300f201fc207833500d61d644218829100a02041f78cb706122112035c1e9067e187c03541e980f601d40f4836f06d20eea0f4c0ab014201ec03a8025002607a405580a100f601d42bf8f40867f112c7b7876083d3105419c83ba82c33d943a685e50492181424e8161108620bc20d872e82c312747b2844b0f6e01fc6ee861f0efe212c035c06b106501fe2ae85fc80d702ac050807500d60094009807900ee103c19a881b060e0fbc6ca8d671bea32dc0b080c703d20cfc1a0807f1d891ede055807b00ee16f426684968e9b1d343db87c28f7b02a478a86090f730b6417447b78c3e1f323b6c55d08e91d367c487d11bba1ef42378d1d0e9a04a43b6807b00ea0094009807900ee1ee46ad84a30f6e020408487c7067621da6adc7b91a3a1d3409485c90eda0284010801300ee356c23980f700d203845f4811b19751ef6054807b00f201dc3de8499092a0b642e082e90c0e15d26adc07b00ea004c03c80771b06323404081fd0f6e35dc2bd8d5b1cb13e263088619115d36fe03d8079021201d401280130af636fa644cc8d18ea09f46444877861e3242397c07b00f204242ba887709be0c3c39786f708693e1e37b872e908b04244224f8589560efa7c1c5930aed3cc666b813d18c936fe1e083bf080a0ce266accd51e620abc6df4f818e321a727bfc24501be097a7bcc24504bd347615c807500ee3de23a5c07b00f204243a581f70026008c03b81b10ec6065466881111a393df609e8c5c9b7f01d403b8dbf1e61335666a813d19aa01d403c813b18c13de625281529ecb01ec03b849b1ec91e5e7bc80e101be1e5a7bcc74b01c61d627bbccbb027a31627bac5e505013dbe7b7885c9ee71a7c37b86ec9edf179408280e108a21bec21b4f6b84be3da635086f89ecb108c24a4dbf99a609fc65d814118e9334e03a807719a6050464448839b7e220a7b0c71909ed335603a807900ee322c0a08cd490e321c416587bc9e6301d403b8cd99e6233627aac07500ee32340a08cd69e9307541774f438b9e356a7a0c415077d3c5603d80771e293cfe30482ee9e6f18643f24cd999b205046474f31827604f46334f2d809e0262793c18b031a171a78bc3e50b25104e05f84129e2301cc1e887109e1f02dc10380989e0b3994248844109b611f2102c21b040a3bee0bf81f49de7011c0344eef8c223bba585c5430a7e2c2a777c61917553bae29c853d0a6a2c1276ec6191db718445894ed59da23b54309861715a53b565d7862115ad3b4630c86110c3a2b52763c397072a31a275ec621170d3ac630c8abc9cef15dc2bd83909ca312041be4e4983f63922727c05101f539260418f111e2d391605282d69c673b4c32280849c5f15ec2b846398c4e18e270cc1fb02ee3c5a707c055005937ee1188edb1e2d37e60ba81f903d9) (q (ReplayFast.packedGroup 6 0x21a435c80500b60d543db486784ea3b5a42fc173036d20160da834f100a111402d8cc300b2045c5f6485d8c22186445548498b7e117a423c01b00220aec15f80f48ff7065413187d99f0213f20bdc2bf0481052605180110291040608080590fb205ec26c8c3482f705ec3ec834f108e0d4402c801f00221fec61748478fb20164619483b989a0e645f147d986aa04043ec817a9067007c00883390afe0cd23fdc4450ff5201600f80110ff70ce419a857f0ff51f661a7801f00360044402844506720cd407d80f70b9615fc3ec480580b60d6440281171acd201626c81171ad10406080801d0eff21fc30c887a82f705ec1a788050efe0d64682480582f60d6440284d91a09201602d8117199505ee02c8bec82f305ec0bc86308203134408047b186a6311a080c7b1069e02bc051841502011fee00d801101f603dc3f6c5cf0fb1040602c810118651f9e0378ee68a5b185445845298a5a16ec29447b182020d3c05780a30f62105468247b182020d3c00e847d088a1ec23dbc1171a9d1ec63bf876f86aa38920a4c149012904061fa801d02011db60b98eb686fb0bdc1be47338e662f4c09e8be88e67050409d8bd488a3065427e41018c36229200ec0590fce1144399801d02020d641a88c2f088a06d2080c34f00b2007c008835906a2040200ec733003a1f9c3b6876f05420c4a3d3c89b068a21823b7c7e7003a1ccc3b687c7054e1e9c1fa879e86270c4c3df476d8fda0fd43f7473388a2157400e87b08007003400187328ea7138427b41018f6e30ba00ec01b002200743e38101098f03ec0da430586a22fc20dac05b00b220ca081c61f115504063f380af08ca11c426687e500b601641ac8351186a30246248115088a2fda00ec7e702060d64081810108e2119422887e70b9202bc02d880b0f6a201c0828559101e048c6aa84c70846126c18282b90c1606d400e87fb07e6206200ec78d00b600742c18d2d032a1dba0dac60b060a03c40da4305901605ac3a941b5803e0044224857b066d040e02e805b00b220ec080847108ca114402d805902061ed4403810517fe154c42e88148207040423284510fce040c1fa88610f96041423280af00b601642668c08820721641a2855310f10406228805b00b2007c00888050ab21db42ae833902021efc405883f108e21ca080c55d003e00443f385590672016c02c855310921d143da8801101e20540da881907da21745ff8c2f02060404182485d815a016c02c827d18123c5c28d8c0c90930fd402d805910921f2c4458847861630bc13e8c0286270fd43e5430586260c14762476d88a21db43f3846b06b21f92410c10302023b12402c4510fce172402e805b003e006c0088805089611ac423884f10ba048408d8cbd1a6a03ec07b833510421f6242ec05d003e00443db8dc4909f00dc1afc35f00c20f241798f56908f017402c805b1077306c08c8bfc9043007c0088503067120163b684508ba30fdc30f83f888a31f9c1f380590fc2213c235847106ee0c0c02d85fd0ba2179c41d8821100a114428b8d75023638ea228c7c9108e217c20d810508a1201602d8059186a302462b827d1009213e42787e700b217f441d885786b20d5c62b484f80ba016c3da884f0bfa179c41d88151a72145c6ba484f820a201c425c5e90bf92116071843c8f8f17ac3e34843881e1c4a41dc0af0bd21332404c4eb0a551f9e3f38808906720a4419883797da04645f3483380b6016408f882f82222ffa415c01b002203dc15e80fa9053048c08b811d1985202605780a3082a1ef2402c5170f911f9e057846b099a201440483410fcd208602e805b00b2308469c811b1b95202605780ad00ba14442c988091bbe144c6f048098a2e146c72a480580b601641b78e351ae2046c62947e990c6185442c47e79142185443c47e59046185440547e18bd617f200ec011003a15fc2c181b08fbb1a6412f47d9857a397a3e8c49f0c151f36071877b0df73da4784445188a21bec21a47c780ba016c12682968f7b016c02c87bd0f87354c08b8c328f7b016c02c81230232301a3dcc4e30a551ede2ac83388f63202c31187e88eff02bc05184148ef7038c37646258c4a06e233ec1730371197e1fb8e0d0dd118a602180b500d114962c784eb0a4907b61148f5083d70be41c8412b807605d40fe86290cfa07b2005c2af03f607ac0958001001639220f5c65f1da63ca432281eb0006020a16ec2dd046d1dde029844506750e0e24e83830989051e0a380fe8eeb102426e4773857e054c33780cb1d3d1d863b080df01c624323b0c8d501c2270a3afc05b021600840594421884217c42e345a98b5216ac749475b894a13723acc6070c0a054c0a8804b01311d5627281091b3e15ba3a8c38907811d3612880eb04e11d2e00a8e788e8f013c04e47059c560d5461c467f98360d546e2440f91461c72108c5e70aa217f20b0c07500f208f40d0821080d701ac0b08f370fcd0cfe6f68caf03f638220b0c06b02c21f8430f87e482c31ec46ee80750042004c03b8d1d08d21d443ee846f0fb203dc207406b8e9a01ac19f8160881f03840828f76867f34746ee833f08d21d6c050807b004a0084009807902121d8c23784730eb203dc3aa8069067204141858cc7180604846a7433f867e3474237840e890f02ac054807b00f216ec2f38f82881f) (ReplayFast.packedGroup 6 0x5427aac4b109662d524b8c4b112e1101e00b802701f50ffe1ff84069ea314dc3894f1b832a35da37ec41f095e1bf478d4f4196ba13f279bc61316f53ca605384cc8b5716ac72b4f1782022062775c42b0b8d3b9e2fe85e908e925be309896e9d1b107c2578e8c9da712b422f4ec58b7e17f23bdc0e30ef53a762f7852a9d2b1cdc2fc4e93802e00ac19a44e989d206742864e8f8ab6141a73cc3e1099939de03a807b014202ac7a04e698ba617642ea8a4e9cbf042c14849cd939a276c25789d4939b12cc25889cc903b01dc03a81548f9f20743e7829d020139562a983408e073bf41bb46fd8e061bf474645ab8dfa1c0a207c5ab081d39267bd845e9063037c4184e359f021c4a706c04b016e02526fac24501be0a7474781429bc313a40ce850889db17bc2764ddf8936108c6eec0551ba701442244dc18c120f0a6dfc4ab1d3936ee187887c9b43071c0ee4b938c362e4a21ac41d061610d26c9c30f1b25367e39186ce9b2b13dc6c1cd250e3536062f582929af709142f18630900304044004d77848a09726bacf8104c535c60e082909ad317bc14b4d5b8bde34b26a5c30b08791dee7b5877a9a8717dc27c4d39809a02724c0c9950c2a260269bc5310bf934d612f8d250d3d0e8604083a09a632e9c30a8b909a4f1c6c38e86a10dee349c1304d2d838a14aa109c1a50425349e2d8843a9a4b1bdc21e4cd581ca0c3c21e49df93ea18544ef4cd3861e3a1a65bc3db0829307e15b8c1e99670adc7444c9d969e184c3088b4a969f2d3430c8b4e97372e6c309861516712e6e5a6861f16752e5e64e8b9b0c2618445cb4b9b993a2e6430c8b9a993b185430f861b175d2b2656489dd0c262782564c6150c3e27ca563cac70c3618743088ac8958f2b1c30b862317352b1e56b8615158d314e014801901f5101e20380b2983f08f410c4bf388762d7637b871a8de31cdc34c86f104be16c421b4b0b8c2627d2556c1a50a1d22c611e81a50431225e2a68340912338142698e06911b10b42e3487d883a2df474a8434909b12dc5ae4843885a041c6bf42b38d361c0a0c4c2b303123c0a420c841155e184c55648418c2e18845a648399396184c4e34805907218843118804907320e430a8613158920e656a861f159120d61858e8690630a7c7bc41ad865e06b4286482d905a184c30c88b0905b22ac30888a4904f209c30986211361209e4f98617135d207e308861913e520463fe86130c3227d2406cb930c262e3a402cb990c2e2b12401c61513611ff64f9861113e11fe629988428ee712943b9412b80da04aa3f1c1631a6d1ec60648c1e8a3b14cc28e429987ae0a623d7c07518a5021e01d80868f0b0d6c3d847558c0e1d523a8c49d0ea110862e684208f0314d4585477d807220123b8c4a31b7d1b8629987128d1f15e46924683844a08222a8c2230d1d08063d4806d00e215442be85790efa22340ca82010d061aa43704717809a06c2001c51b00051b8e43e861511591b863f186dd80de01c4159468b87ca1a2611380b28d0b184445645518af215f43d485510dc61a2c30986dc8aa31ea42a8857900da01cc1d08bf30d0a0e7c1f886e10d121dc430c884c8dc315445f986e10d091c0630986210ff11a2618786888dbb01b40388785112e0654100468980e601b4344881107e20c1c1cf86dd0cae2112344c4730d111b862a8807300da11b423785790d1215f4380878107e20c241cf86dd0e2e1b823c0c619103d1c062a0853f103d1b8627e81950f011a2630c88908d0b1544302807300da01c42be85790ef221d40ca82010d0a1a0c344869b0e021b841d0830306120c3c42087fd08921ebc06e88810556098a3fec06f00e61064211848b10d11ebe3b88875101a0c3c23888408ee311cc2378811061e200a2a8c5510afe20c430988388aa315444468613112d15462a8857b106115463b887af105a138444e8619104e179c2fe85510af61ff2416c07100da065410086850e2e13e429885330a7e22741a088278af620d23c0c6190f011ebe3d787718afa15ec3b847af8a8201b4038819504021a1438b84fd0616186430f857b104e20b423788348f531ebc3d44c998c3e1ea23d7c6130f5d323e2e1852a991313942bc85089907171414b46258172026a001c0030c4931fe2f085d70bba2eb263ac5410a7615145cf4b0d8a66150429f8b0c96072c1c7758b0298a7016405a83ea8cdb02d43364c4d808a39c2610c499181b108c24844ed8b8e07bc276802c97f702f41b98068862f01041ae84f5062d2f8e2bd84ef070e15ba5eac17d038d147627087130b0e14724e1ccf717da0754671490d8b4a39a246ac04f0129228e024836d00d1226e255815681070504041487180b621c41aa83591acd222e253844891130d44629487f8ce206da436c48d026921ae3cc83450f49040608080dd0369020e0ff8082908f12741df480582820212368c5c10891136e0048149801a3ada080c0af0202028c1a7841510d6201402c8c2f06a230ca080c86d10d62014080834f00b2057c5d88bed185e0f541a882f31866136c368884702922f72423c06d0ca91b4602c805b17fe113c1ea80af015a1b441a685110a36164c61c414990fe182c423814890ff02bc05183b3082121de2f6852a90e3016c02c8c0310df0d4460347b186ae1ec2436c86b00ba016460d408783fe)))) (q (q (ReplayFast.packedGroup 6 0xbf463044ed80520cda12bc02b0052095a0b8ce73016a111463e8e7301760bb40528f4502e1095e12b81ee82e3012473980bd016a02ec25084dd08da118421f8445108e0bb405280a100b2173480182f902e20b647e480db09da19e20b8c4a11ce602f405a80bb08c210fc222804909ba11b4423900300da0bbc15b82ed014a028402c87311bb215440b88cc11976047c6908d591aa634fc6994cbb999232ec6678cbd1a7f0f240ac8f4a998301b40ad8111023234146858ce907923d2a398c2f900da0b647e480db1fa606fc398815b0222046467b8cef1a0a342c0fd8cbf87923d3a398c06d0e6233246608cbb197e333c1e4815903f63d3a398c1410072047c6a28d3f0e6234ca801c4dd092a2b02423c2ef056e181c7f080a5026604c424680270052211c0fa8109066d31f68008c59023e31f2800c11102323192759c07103f23aca739c0491ce53ffe36286489ffb0afc2be8fc29267157431448ff91fe15044994ffb81a2042a73fc0451cfd136e02280fa800f001c26d83488f6715e43d94c0d89c63032613c2b7184d3fe631481dc9fef0e2439f47dd81c61f72207c5a7081d3fd6122829f0ef53dce1e383f89d8b01540d84cb583523b141358607196939360788dd09b330f841c84d558af63a2265acd990bf9328615a8df0981b153c2844beb856a22160d48df090f70e3c24748798c2624a2439ce550ab21f8434381de867b0ea419e48718d7a1a5242cc079044602ca41fc3cf05ee0d1a405c0c502b204b23f4c1f5031a15ba3dfc5790ab632823d9c4e50ae11e7e24d8c0c8eff0a7415387b28c733dcc7bc44ad8aba1f82081c01f0c361fa400f84ad003e12cc08146319aaa045c61a45df86aa3932296c4a91d1512b600e852c803f007c3bf444d8b8616ec14b4419848e18c213bc63900c1007e00f805d00b609dc02c8bfd024634ca00fc01f0aba1f8422687be803f09dc00e84ad00ba016c02c801b0022202c080801f0bbe21642f4846508be20fc20c85c5022a046c5f5843701f620ac07b86f51c2232d42fe8e550e32064443985310e2621e200fc27700ba016c02c8bfd06b6007c69d45df889e007213bc01d095a017402d82770f7e17ac3f082970aa615742e28879101635fc1a2885884ef09dc13e810110161136235810510b109de13b801f815e028c2ae84151016154c43c8559003e004443883450672119442c4277803a017402c87e10f7e3fd43cf81e3032206a444288730bbe3fdc13b85fd1caa17a443c887b10b21384370844d1d7d3fde02d8d570a2e0d0443c4ff584b23fdc7fa810108e2202a7fac79f0036004441f80fb01c63fd27fbc29d0fc21efa7fac05b199a145c72a88788a9b138c02e854c91630adc458451d8bb61472041c039010506b62c181ac9a8315fc6a047518af61d426f1c4991bc53eee24f8fba9e0b032408543bd85720ba21b2c3651e090eee1de860507753fce13c885e9fe3014c74280f69fdf01140344fed857606841354feb80a60cd27f4c07500f60f02446cfc911193f9e3fa82a70f593f9605a8098898b127c2624fe38b8616ec14a45238a46171a7f0c2b90cdd131626280b28e9b0cc43a64fdf85aa0a527eec423084e3a7a7edc15702a6032c7274fd980a603ea7e3c2551d3d2b5e7e38ad69f7310ac1804eeb8be23baa63fcc7f1f71378e25f8da4905f20a44178bec8e771a8439d85f89b470c8c2128448993f378c6d181ff193d3f4e03d8fd292870b2416389429f7704bc7dd4f6d9eda124a7ebc21b044215c27eac21b03e93b0601e8ec09fa70be401642ff85fe0e420bec44908c216f42e284271cb605f47e8c10b052d39e673c84949e430abc7904fc7952e0b1452a473d8e7a0a4250ccfc7143127de16389f69f9f0a5c729c0d50b8d215e42b8e52911b17c44464fcd81ce00b27e5c24f04a200b23a6c2bd06461d327e4c2531f9125ee4c1897b095e25da7e4c2550059298e2278c0a8e9b03c43a64a1994c60b2c50c474d8e9a09c4127802c9f5303c41394f918be210b412a85c693eb171414949b193623ea47c889f493632b5c15589b09f530aa47d449fd858e0b244fe4a5b80a60cd407d824d03dd283652d82cb14193f1e16482c7140d3f162f58fbc9f8712947444fc1819a033c2e34fbf8afa182a2a6c54d0bce14aa7dec255052527fe123824513fd3eee21884909f7317545b74fb78afa0afc252860a92b7184c4ad4f9f80423e7a7dac3a70c15254e7da86170c26254a7dac9930c422552578caf10c262bca3ecc7d904b93ece6b3835918053ec623788109f5f174c2eb8b729f5b174c2ec8a529f5714d429f89ea9f530ab44d84fa7854e2b4a7d2c1e51de6077a7d1c53717513e867c7826a95bf0c3c56f4f9f802603ec40e4f9d9626185c55149ab935618844ec4f99932206544f8496f962a184c588496b9f322e2a452c96f12d51fce3f9862111493e6e0e682969f33184c5c34ebd9eee26da560c0a7099d2af655e86170c422e2255ecac10c262af256fc30b15bd2afe75e8abe9f2f102420080b29f2b0aac152899e9e430314790440f881e13e27c9c31f08913e461538ad69f1f066c0d3802c9f1b15542954f139e260fda7c5c6bf0c81203640686150c3e2e92522ca450c26290a56ec30f06162b727c3cb371eef091414e877a95b30c3c1858ad89edf3e1c21d4f6b824e) (q (ReplayFast.packedGroup 6 0xf240ec81d305ba31746328c5f18e605cc7f98eb718ce144468a4a6187920fdc4518ec68cef298428d867698ef076c6314bd58b4a0fea16ecbd505b9151e2898c6920120d4c6f98d9f0a8d1d0e32a8eb70db200341c0471f80e23cd2023c047017a1c7c393c34f00d11c7e0ec8c710b320f5c28d871f0e4e162a38fc51b07ae3b9477b83490dab003476f463d8d223b946f9458d891a3a7a16ecc7717a50a6614c8de70b3e144c1ab83c905ba1ba439383fb0c2a163216ec59f0a260d5c38f861d0a950a6634686d505310016631859f06b231dc6388c65000a1a4c11b82dd0e86319a002c6cf0c7a00146f947438006317c114874298ef0d640018c5f0b3e0f240e68c5d006a018431e863f0d261af4665823697ab167c0e981d918ca317c62e851b0cfa3bdc34882e3046d2a460b2845918dd2a3e2cf8c9a94c3146c17983d70699297e15f8dd8940709ac74d805101ed1eb63d68f309403339467881f919f125565308a91058a293a4a8ca4b159a0b14547494d929a284c1658a5e929b0b241638a00928b298416482c71405250e4a18945129a0b2c4aa49439286252c162895095af2f540f34a1994322b5a49ec93d03fa07e463d493d98ee07ec69548bd927a22f407188b6927b037c070893ca03312ac1dc47b782461eda80bc6010b92173426e847c81fb012c07e4f7380a603f2679c3951ee5243e17c833891af243c07188d6890b038c07088dc883b107467984849af7132c6bd80b2a02b02f47f749f7859227da541ca2f15060b145574a85950a28e41628ab6a0273d0c15c80f8906f20dc4174c4b86b20d4462550119c6e04646b9500f833a3222806c01700560ce27bec0f11ef93a467488260a01707140f24f7d857a12a440e4f6d8afe3db2457c41d01c210da3fac7f50c3222ba7b6c4a706563fa2457c7f50c2222ba458c58111611e2e15582ad0f152f660548bd89cc701d403c82169af702ac03d80771ed933462c18e6298330a8463e416182c201aa60bc1171a992f6e20f8d7a97b30b6460b4bd79efa334244fcbd91127224c5eb81f917b5224e0fd81fd18311fd68028893113e402c4548c170fe9402e05482d8991f16fc647500998ba13d46344d37899a126424a489f890e34da449d009112522663098898912714c444988a90a66227c404c5ef038a2022804c5310fc13e0e05580a900f601e47c14c23888a0ce260bcc2700d51fd631087f497b32f6460b81ff1845401e2bf85068da3129c19586d11a8123e647b861311f1401603c807b02112ece5d98359179d400e1f18d149fcb07142af4fab8c2227ca696c5b70b6a34b24f1cfab13c614e44f24ebf8b5e097259cc6131671337e1d480b919bd24ae75f84f690f321e44954f63875e025a7a7c92f0c4223d2489c91301c6236a5a3cb41169614cc5a34b3d8a7214fc59e4f4b967e14d45a24f0b894e3552747cdcd1aae09fc70f420d8b9a0afc1064dfb9f8200b26a2c5cd052e3f3c210810a8e7f03fc39f4d3f80960272284c1a50b021422446c88d00590bfe21482fe9a2f134c0b74ce18c0a181c0a9404380863f9266dc04d1b35332e31183fa846707fc77b8691046532462bf850e991b12a422447ad82821eb263ec5171b85313e2bc8e8e93eb16f44fa4c218a2e001a530cad114c20b2c50a400387ae000a609c1c503bd304618484f68ed704ec0a08c908ecb1dac309876497d3073c63e4901827a336a3d6c13b19191e0e4498783032a1eb20b8c44502e120a601380f48ccf009419b44bd8c220fa630c893886f73f0407a43658572054a17dcf2703e905c617d811f02e220a401c84d105b60fa4230836509b20dec7fd8c0f02b205bc3338ecb0c86202c042847f0726240c619839718610dee08f882e86cb0bec0b8882909a20b6c08883e900da0d946a28c0886cb118425084dd087e0bec0b888290072134416d83e908de01b47fd8365097a05640b786670cca3b2c321880b010a1c441bd83d5189d12f60b884611ff60fa441482db09a2304c608815f02de3c4433243e9823a0bee0b8846110520b6c26882fb08da11bc25e890100622fa40b786670c8602145f4812318420fa46824be982b2056c5f48ffb06b23322610c06d05b63d8a480c1711052118417d846d08de12f42688c2112022f9a610cbf5079201b416d8ffb17d20564785490182e220a417d8bf5079201b416d84d102b63c2a25ec07d1fc212f4480490387c207aa25ec61112050bee0b8807d1fc2118441482db09a230847fd846f09b234fc0b782fb0cca2f9c5fb870907aa113c25e861112390bee7fd806d05b605bc332811705f6332a610c82919c2136416d882909a205640b7866500da30847328dfb1a2e0f3c3884dfb85b605640b7866500da0bea670c06d05b6134426c8ce11a8b057c1ea8f0a9a7f057c0ad8cca9a4714147624d219e4e376266fc3db0821333e0ae8d22905311142308141027a05c44144cc1826213b600a84ec97d3337c1ac8be8997b24fc784894e905332f44148ffb19ad32f609188291ff62fa241bc11f105320a441b4cbb80aa00b41918ec498fb0a241764171894217340248e73017a02ec26e846d08c210fc0b88ffb021e042c12a802700520bbc17682b5056e0a341448ac11f9e125463e81df09fe0e2419b4c8b80e201bc6454c7d8a023b12423c17503f237ea398cc6318ba) (ReplayFast.packedGroup 6 0x88e5818781161a2c420bbc59307c615d2068c3850af61b2a023c15f0e21001e1ac8060800b383c13f8c710fea0014631804719960f140e78c5f00b20344639816507ca31b463783570a2e057c00340d184fe31c43fa800518c6011c66583c5039e317c0ea8c5d0a2a19f477b8d2b18e2317c28a85850a522272023c00518c6073c62f827f18e2088410f821b18e6319c630851502ba0b32002c0d118da02f413f8c710fea01640028223059e011c63983df016608ac113822d18be3184633807102ee3b84170815d1d6e19d41e783d50cd231ac637816f027221b462d8cfb18c9011e0688c6d04fe31c42cc804706ce151a023c0d118da072c0238c5e859f0344636827f18e205b41b38c6906a60bcc1678c730c7a394a167c4d1017a0f7c35c4223817a09fc63887f500b2145c2898c5f18e608ac78040d181a20b3c62f827f18e2169400282231ef60a246338f2f0d2a1af41e48d9e859f09fc63882cf18b2088c1e483570a2e2f543748ee51dee3012167c27f18e2056c1e48357184109fe068853105c6112c1678c6d03b209fc62e8c7306ce074c634867718bd0b3e00282cf02be05646378c5b05ba1634635434987c6088466542e3800a042a167cc7718ca0b746358005059e31a402c80491fa60f245da82e303b2042c62e845b08aa3acc7938c60844700142698222859f0f24002835105e60dd40ec810b1ef631742258275068e1b3c7728c651d723aec171885f0fd62fa462f429989ca143213fcc7106de31941678c71053231941ef84150822318c26c8c6f07aa057c171834d18be0d24288838104fe08b41138c6718c209e4783876c84ff09fc059438180b2016c5e9811b18b10d3602e88590e610d2638f812318c21a245e942cf98e2076c707427fa00a1dc4237855e84473c9463741f182be3c420b2c0bf2011052623f8ac0800b0014068d00118b1003613f81b6800b00140068c730456317c068822718c208b46338eb504f23192068c005001a31cc1158c5f01a2316c1168c67044e3184157817708b900360a48671000a0034631821d18be086c0b2414981a2316c002800d18c6087c633821b18c20abc10e8c5f02ee07c2006c00d18be034462d80050452319c1118c61055e052403783d70ca61a4c17088471ca6406a006c2cf18de0f640a480d118b601bc75d8ee50ca63ae428d8edf1dae003413a834d0896043a167c3d70292034462d806f0a3612ea0b2cf3318c10526068815918b500160b28c730292319c0028c5f01a2316c037851b07ae05641c04165859e164c5da80d301aa0524633834918d614440b243498ace0d242e341658292319c0028c5f01a2316c1e7816518de056403784bb9dae09d472e416580de05941c0cf451dad0d2614682d885bf184c25d42cf81a2316c0ac83c5000a317c0688c5b00de00543298ebb0caa3ae477286d9059e31cc16f83db18da146c36a83c5014e0d24390838085bf034462d806f078a001462f86550db20b3c16f43818e4e2f4a16fcc6b18e60f1403786550db23aec77286530e1e0b7c2408c6f07ba31b428d82f70b160d241f8837e85bf0f141c042cf878a0f941f18c6f05be31aa0a4c0d118b601bc0b18149059e0f141f283e30caa31bc63586d905bf12041c042cf8292034462d8163000a317c03780d501a62ed416785110a3e318416f856b18de31ac1ea84810e85147e0bb82af1dc2117633881f19dd207c216fc5690ad6171c2f68d3708ba133a167c593029331cc0688c5b02c6001462f806f07ae3aec77282cf0896146c0a4834c859f0f5c087800518be146c0688c5b00de058c43342cd87ae1c7a002c0d118b6147c1448c6702c6319406980d5176a0a3c2e3827500de001463982cf18da0f2432986bb05be0b342b48c60859f034462d851f04ea0a246338c65000a31cc00d802107be02cc14cc0bd02462f4a002c16300de006c010802707ae194c32886bb0d261c340028c6d053202cc05f8c631d9e0b7c0fb82cd03ea318214ccc6d07ae058c1ed83dd18d631bc240860f059e188c25d400587ae0a645e9800506b20744315851318e1147e06a80d3004e071c0688c5b176a1484291851f17a5148e63983d700de3fcc0e98c6318ca31c40ac82e30ca61a4c729451f976a148463983d70a2201bc08785ed0b8e147c638835b152218aa290c5210a450e0617b83809baf057c6eb501b98ba0734638500984423c027f9c1db039e14a279cc6210e493cd61a8809e9e6312842244ec78d2608da729c599046d383e5e9812318c9151e63482f30a8d0a660e781d318c60a646384d9f86ae2f52679c5a519e5152e6cf854a8d13016403c86889bcf034c7294dd787963ce2665c059017602ca63dc15d0e211db60388eba8e63073439841ef83de383a16ec3c700e61db463d8c6f03b6318c66582dd1d75332e0ad815919951db61e3807303b6318c3b68d2b9d76057c0ad815918de332e62c8c5b14c30344792476d878e0bdc77283490a2201cc3b68c6f02be134c38886e50e4a29842cf80a5014e164c639476d9dca20fc2258ef705ba05740ad815918ce316462d8dd704ea0a2462f885f0ed90b7616e876d83b2317216ec073078e3bdc0e982dd18ca317c6398ff30eda319c288867898f701cc1ab8c7106a231a41e4815f0ca63ae463d8c9b814e228a63dc15f00e60d5c63881db18c6))) (q (q (ReplayFast.packedGroup 6 0x15642a980af054e1e92057c101054e1e643d0879308361784270830b125502b630987ca814709e4056855304fa1ed43e480a308d2040a051c7b5015e028c20a83130f7909f613e82a10fdd09f63f782790c423c5a13dc01b002203dc4158fc284f31574056c7ef015a11cc0b6801e815b02b416b87ef053604042a6827918aa0d6c02e805b00b2307413e8c0084f3040402e805b00b2321c13d827906b62ff22a6c7ef015a0b5c14d81010f761f1462f877f0f0d0a6e3dd805d0f6a208c40782c90a9a315440a8c7d0536317c3c647bb80ba1eec3da8823059231542fe85e7183220523ddc1010bfa179c2f487bb05421f223ddc5370f76321c08147bb98aa040e1a287ba803b016c0818ed300391fde3db811918051fbe3f786130fed34ee6c184fc9a6f138431e4c878586017402d8e8f04f609e469d4c5580ba016c7478d371ba9312e1948c4e97af11ac23981029727138429984f68bbf312c2ef8c54933b15bc2ba822705f509261248247133929be44d84ab0c0e0f0a4ebc6111725273e4e78bd685eb2a4c2a08a6e82570bd409549cf828204ec643400b827a002a4e6c9cd139e275a1e6c3cd1d5d35d630182ee9adb020400241f983f232520f8c4d303e1359645a861311533e2445448b59f1222d26a6ccad027a363a2e9c5d70ba5347e72d8448911b3bac4464cf3974e184c5d146c18d921b0418c4c818c221864595472f8b8e10c6218842f00591c9e397872719020e6c6b64ccf879a167c1fd4c57856e0bba61ec4e519162f4a1a6c4e50699298e5318c5697df05640ad8d1e962f056c0ac8cce8e6b1a1c2b84113822630b408a8bee8227044c08d8cfe824333146a6812118010d761ae8cf2829731bc39a814a8d1701e434541bb80de06ea56dc3751a110f1e01a865e83e30f1c0f88c3c93c32b6c58b830b1641273e4f084b7139d2bce25884af15e534f62e68e469a6f09f46b04d2d80b201146fd4d2b89de0e3c2bb4d29871a34a22b2c5c10aca125249bc93b0c2624da4c8cb710c262dd24c6cbad175e14cc5d34987931a264429989869a531264260849299f702fc20a48d586fa3d4c41f463d861e360c31e43b9877e23541dc434d834a0d32608c53709c23042676c4f1031d10ee604843a99cf0c2c6ca4a7193ee29c2333c0130ccd334e1f18390890b121448a80df1395332e01080f4996b041c06d4c8b8b221b2a4d2c0df01c2269237dc6fb0de5272615b8c8b1da9244e48980e101be2722645c469056e2012641c469100931fe70d8dff0b3e388263cc30b070131de67f81111a9900360b98233001931d621e8f6916a5254622c865d1b4925364a6895098e7034c0864c718262125206bc0d70269174e2ec85d31471312e1ab8c4a8ca3155469643cf80e219420b1c3cd1eb1002e0b1800a86fb0f3c1be436186c23d1a5f4c0bf17d12ab62c18aac98df0f2479a434980f60d22636c0bf1b5131ae2538f92989f13946274c698062018219ec3db0679202e09d880a95d717d4575477589461dd2633c49b19d931961b8901498c715e46c24c6180da322a62fc5591969317605c8f6282fb12840be4a5b9d0a296a57ac2551f9d1ec600a87b08f171e2c7f34aeb8ba631fa259caeb15f612cc57a4c5b80a23a6262cc2e50c15314e2de8c82988f09247ba4c45981220d2611c0dd1ed52ab6193855b15591d0e2ad8742984307141484c17861e334c604cf610de9084e2c082b7047a084a569c3330672013c73a4a1789f23e045a942a99bde32c40fd8e0a85470aa44d789f10546268a154cad3142e0aa45284ad385360a7c5694c07982e30b2602cd59022e30e25f4c3df08292f8e1c481328ea313141c680b28e7f0e2439f843101ee014c025875097a715d42b782270b252ed6222871e927b014c61147118e2224f463c4b7b80a6111474280fa96a7091c13046e19aea1b8258cc5590fc12c36699811718352c0e0ee8add8452071a14cc57905312a462148d18938f0f241fc4315807a0c547ff808490b3065438a86991d7e13e2423cadd15ca0c2458c482f90b220bc42389c5857223be11f82ee91af17d45cb486788d62e5a42cc82d1caa19e2423c22d05a920be11683eb00ee0b541b28d1d093e3bfa3f5c0df01c623ba3ecc2470fb11e0615a82e88e870c9c6484731988e0e5c62247278e5e359238fc05318a60ce2388c07d127a34a40ff8d3c8e1f01f40fd8c9e8e1b005c01380f68db3154c3f046d591ae038406f89c48d770b141658aa48d730f6c1c843d187a23942003c00707923d5a344c1530096054233ec57d196519de06581348ce327f45074223844631d433885430a7a2e72338cc750ce22e8a33ac55503cd19c62798c751f45195601581f5044e2f8a329c03d027a38cc096463d861e13da196c32d111518c615f8150855f387c6f682af1b2118ae15d81a11be1183e014801901e916662cc80e101c623622ccc91101be271a2c6c93701be27c22c5c60705cd16162028e6e8acf159c6648d530242301a2b3c56717ea046c6824567822a044c6194547895e2dca294cb5309662de2291cb7b1eaa2e22290c60905d1147e01483908a2b18c40918119181112ee27584e50abd11760e882e687b302fc736438181ca1bec21e434d8b021432175c2bd19cd0b8e1c48d8685bb170c2dd8292859f03e441742cd85720baa13fc2b51d35) (ReplayFast.packedGroup 6 0x184c525452396be2e6425b85228a8f3d542a385229bdf0d641a88c2e9bcf1854589426b84d609b40288e709b07373c28b8e3c906b0c2c7a088349a6f360c5c9462d81c214cc69b44e789ce1ed421041978c5a065a6f2c48d1dc5275e4eb826c9bbf05a44944dd5821a20da6d9c0ef01d2139a6d2c4671db9367e80a8355186d2aae07080e311a1087610e81c6803f06a400f492991ee05b449449d78b8a2aaa3a6c9d71a61007e3a68f7d003d366e14e8f7e8acb18142b24c73850e31ca635c42518d5280e1268a02800f0d64003470f845e1c3a6cac15f1bc9345e0af8d1689c7153c2714d8f9c520d4471b4d49992604341288d488e9b3df43a64b6d87be1042539c30b061229ca59fc2bd1f512b5e05482d49557093c450832d0f75131e15a85c5084e10942634365834a06be11e81e6833f12947f080cb06c9007e078801f191a06bc0cf420b841636ca518cb670a6a2db2362c61114a62d347fa8b728633292459f8ff516cd003e00786c50631255629e8a490a6a2932495c92b0a6a2e922ebc5d70bb228c24a2c245140921364a289548a532b5c0f244b18a5212c44264a7b95560b1453d40ed81da069c0cd8d8e9b2710a47dd8e4881db0af4708827301da1eea6c7c2bd036a1eec1364271849e09c26c5c46d158d32560ca8081192934d60728d34833f067c3d24d858b0634f26bdcac109b9350e05b82d90599138e27188089a3f186c3088b9899830aac4d14cbb86ae0d6c6194cb3824e01f41b24ca981f20012653c5991a69321e24c8c7098fb185c5654c5b814a070c7d24b27860e2c9a583c5cb0a022c1a62ac0a704812ace2eb85d50c3a2aca622cd9b19c1088611081e4983b3f0407b4c19809a01440ab48098656401a29ec6190a7a20242fa8bfd88da2e5a4b7c425084e2f7a404cbfd101114f62fa896f17d6186429e88ab8bea327229ec53d0c222dcc15588aa980712947454beb90222fac76a453d8c3214f25f0c23d00b114f646b896f17c224ac29e861108ce2c4a5fec53d1db52f862f885310f7307143dc4bdf835606740164bd79c9e3f64285485185a20a42190c32110a12d762e584e51f212c1e21f85c689f72d7427d4aed8932182a573c01501311a26344809906c91fa63f4857295bf0c4c660879e95a731c40658494935f26bc14b4a718f4a171a534c04f02ad295e2e684230b8d27de0228448935f093408580c904d9228607988a090d7108c435496f911a14d429f8809901224ae3088baa91571f3454a42ad855a0aac4d748a181d600b244ac23f05d9223630c8f1c90f713041c6848e901314c4404486b8b9a377c718486381d20042430c0c9052d217657a8fd090a31ed43e9483b896612c425b8aec906708f47fc8c1e905b3b744b7482b8c322c4a2c8c58f0b2202ca35dc82b141220ac35d8a56905729c416289f7143d14b62e6852c8b3735642cd8d5290470a9c15089969033036c196802c902b046c08a8bf8901f013c6dc47278ce615da056c727015a046c1ccc399101e0e5c1ca8ca6901f388c1cd8ca8815b02b441d839507362f821ccccab1c5a0e6471241559d3e0552403ce9f06c91f660ca87d884af095c19b480183c61fbc0ef47f983c6077c3f9c0490fdf02ec034470d9fca079a138c70d04e11f1e11f87c68fcb02dc04d40118022347a345c0110d1510c600884308fa7004444647cf8022316a3a8c0110ea11f2e0088ed883df00440f7416580220592273c01109cd1f260088d7a8f8f00447ad47c5802232ea262c01109891ef60088fd282fb00440be47bb80223f2a3a6c0110e991ede0088f968f6b00447e443ff80220ffa3d5c0111f1d0fae00883ea8f4f00447ae40b3802202ca201c011080500b6008802c8f4b004472d47a19b263a523ccc58319651bce0ca80e50de61bd437c87190d42098413185af1a851e4e15c84ab1aa91e3630f8a688f0f2b943108a9a8eff2c143108a9e8e8b02743a3804d053119e67eb80b70481105e569841685c715ec1c482e30ae613ac33c4731832a1fe2397c49d0712036424946ef95ce2b7c58346ed802210c443d802c8ce7004433944c780223e82175c01103363e3c277872e84f7181c80942778afe39ba125cf711c3106d600880ed1f9905e66f3810a815b1cc45ef405d8246302a02dc57b09463d0a02cc2b905dd007e07882eb0b8a323200ecdaf09a636b200dc0e10c7900460088bd710590046008801f0c3e1854455401190ba016c02c801b00220074416805d0f8e11bc07d883680bb02b43e9401d803a20b402e846902f206d472a87a6836b184c72a8c5f1142225429d810108de21420bcc8610c26218a080c30b09c2311200ec27500ba0074080829d1caa11a443541018f9e1eaa02ec8230c26206200ec82d02020074234846b0fc900765eb877f10020404403841b0e8a007402e805b00b2006c00884c70f8e1ed408285e51a662ffc23a81b501ba03dc13d86ed077a20cc37782c31a9e1a8c0bc82f3006e3dd41258276898f006c00884c68eff11c4080846f0fc915362bc860a8627126c6c5427d818e09f216bc3c9068d0a6e23f839084fb11fc09642798b8a1122081c53309c23d8200ec7ef0c3a00743f940af81e20af464685c504d9028e3db8c2e803b1fbc05187c70bd6016c02e8c530fc20a5c121801d0aba188440c401d8a62040400e846908de)) (q (ReplayFast.packedGroup 6 0x19d456e4161803e0ad40b0827104d914767c187d2830713bc75481830b25058600f8161096312b45cb4387870e361a257c36b06d20792248ce79092105860b08e98888f0c3c5a543ff94a6185452141618a3a058218dc31b07fe0dda02ec05d186e045c6ab441389622e142578b6e842312c45ca4161888e075c15a819b034e05843c28e190ffe11dc2fe85bb003e08440d481d5040a275c733841306ee38bc3bb44139cce081471784128fff219c00f4785888e069c01480f7003e13162388b96888f3a0400f82718b7e01fc5cb40af9de601a40228272803f007c76980ae835f0d446b540af856a0bbc00f82b504e601143f7401f835e09c400f80af1a3a09342e780ed09de3baa215c57b02ed02be00f82711c9a328423e87850fc1007e138801f00b20ef410f81af1a3a0ad407688ef015e00a421580b31d423dec2618848815f09c400f8059077a087c0d784611a3a0ad407688ef005210ac0598f7b09861d6c22f87b70f9616ec1998fb880ab01ec03a80ad0ffd007e0b0801f04e20ad407681a1047a00ac59f80ae803f015462f827100aa007c23e405580aa3a62057cebf08f901ae2328b9680ab01ac57c8055035e075c425847c80ab09c40d782b5095203c4057826d00aa111c19b82f9047608fc128820b098a05524afc3090616257a57cc2711c2216fc15a81af00d609cc11f823b049e3f542e185c50c9a02cc22f83e107ca15da138ce990a8e09c40d784610be2093465082b504d6072414b4a1f8ede1e067168a1e890f121c3c0478d8f1a29b2579c61f15192b7615a8e7084e306bc15a8271194209342f88b9708ca298e3f0826b1f3509c61388b97035e17a43c285fc84e32e5c0d78465056a09cc615801304e23afc11d823f0166275e10a8780935f047408b8ccc836726bc1aa81b2935f38fc1ac8c3a8fdb204c3f681110609240639983550ed71dac480800490df07ac5e9485786b20d546884305860a2fd23f6c11d022e0d54663456380520ce228ecf2b0779121e6508f2a835f06bc24380590a3a32840eb87e08a3b06bc263c3bd09773cac02c4487835e01641de84791c9a3caa223cf7d01e2275a18fc3ad0fd907be0888c0a8387133c26e41b386a230fa0d7caf9056a06bc4778dee835f2be415a81b3097606cc57c81a9033606bc0b0866704fe016c2bd8446835f070c15a8af90366066c243831f03ca01540d78e1909de07bc56e8c5b1df615d416c858a83df00a415a85cf049a14740f7448780aa01ec17c8e18863f06a42438af9038606cc0e4823b047e158c6a48161056a066c02a8e19063e21bc11184ef0052131c41682050aea15dc3028c7102621c9c2228cbb1b56209442b8b5714c521be15a8c8f10dd158e0d98af9088a09fa0d9c1c3090e2be415a81b319423a0413981e703c605842e2824f105a03cc11d823f1c32071c624838b070e10442ef41b383862be415a85cf0322069c0cd89af03ca2bcc56e827f049a06cc075807b0ce6131c2e3851d85160b9a0d9c1e50366318c6288075014202ac2b184110bbe1472628c27f01d60ad42638e190ce60c02579c1c3135e066c0d3848715f20ad48058161098e3864624838b070e3b3c5794c4989d60c024d7c9af056a2be40cd81a700f638641c581c3070e08fc20885df090e20b24d7c1c90336069c57c82b5135e05842638e1909de0c024d7c2b504fe26bc075810b049a0a5c62985bb1f060c0470c45638af63b620d7c1a1035d121e0e18af9056a3a3c2fe8c49034e066c2de85bb090e3abc6288e188387070c57c82b50f0a12ee222827283872be475984bb0f0a0a642af82b51d02093c13980f31942058470c85bf0b8a110c7a181c30602158c29741c391de07440e14eb395f20ad43c28ca11d0209cc0b085c50b86093c0798e191d7e314611d823f1d660c02624c2b50bfa16fc437c44504d9209630c8611054a294a40dce0f14a1205e6248c1a90273ecc1aa886e8a3b204c40d88250a3a205a50fcc51023221ba41dc83b143d38663dd8e18888f111c18f8e7711413b6625383c09daf128473d4ed3856a3d22767c8ef08212be657c8e989cb715f460f4af984762be46508e5a9d73395423c4e338a2e144c6e74af99d7238ca577cb0f15de12dc57c4eb983ae1f8423c41c383863ae405982150b153afe72a8c149d7316440e186cb1d670e2c0594eaf8fc2395456e472788220f7c3e580ab0e4d31261ac8dc882ef05dc2b8488991123122113c22703e93aa62b8857300f619ca74cc2b505dd3a3e2fe85bf1d013a2e02983389ce33a041278c149c0338041aa8c2880bb046402e4e5b85b21e02729c029003203da728cc2b04e53926753841096030854753841495e7177c41649af856a09342f789ae9077184c50d44b3907612cc5798b009c8f184c30f8b00806700cc018800495bb079456e82e695c3184c5704e339e561e023c2c2b51d51177e3c285de9c5b046c1aa8fb298a304647d94c1596060b9a5abc3590acd0156029805504e5298e6288a63182a12045ab4e218c262cb26f7cef300d203cc1394cbb997638823b7cdef0ede30ca4ebc31f13ad06e60b982330371379e2bf8d3c95ff379c57f4b638c3e2d8a710cc3706b238da2a3c781056a3b0a291c5470a452d7e5af861516e5290630f8a409c3322841364e0f8c262952705c613143d37ee3098a2e9733) (ReplayFast.packedGroup 6 0x2fe2115c90f1ce908867f7821c8387012403440af90ce02ba090cc77023e0482086c2790892066c0d3862c81db3f5c12040db860211a462f82bb0b9e11bc19980db04de069c07640db8576182430385cf0b8a16fc2e181c2815f016c05780cf9f3a184c3108aa4815f016c05782d3019e0aec20985cf0352069c13280db01da09fc76a84690716088408680bd1de5043602d82d3019e104c0d480db04fe3b54234838b021e1e12076ccb904ce0cca06dc27f015e033c13484610826016c30482bb0336069c0e3826503520af430385cf036618b423785f30386060c0768efd021e0d9c06d8be31ce903b6111855f05a6043c06d81331a32136440a898c819f09fc05782bb057a181c3ff8c5f019e08ac13785bf049e094423785fd066603b477e804917f61ef473a40ed80b6104c3ff8c5f04fe11a4115826f08de0e2c1698251021a03b20e1c99d07460e141c481c2845709fc3ff80cf18be08ac057430198be08ae15d846f06020cca090c1191989033e13f87ff08d2317c209805b015e0b4c15d82bd0c12181c067826f04f2170c1278251071605847eb810b037a08ac77e8cd9087204841f0842f1c2d048647a812111cd10e6474812111ed0f8618583e0885f047c68643e18c262452115c22b0e6a0772067c27f0ffe11a462f841300b602bc16982bb057a1824303846f071610bc1f08c65008a137407b8069019e2b4c56043e1887231940228c4d1dfa03742348c5f00b6173c1e187110bf614c40ed80ff183a2c5c26f856d18c20f842438513973a0d145b34487908e212c27b4439808a1584034442f85a611a41c58c930f090e2e4a6884d0eee27ec0808670860313ec74542c78cd639743cf427984f209ba162c4eb19163bec2ba42b5856a0b2c1648a58856b27e41638a0a84db01a40ee4267867216ec1c3422193fa1c420e3c62d089106ce19b84ed0f7a13bc2b441a18c12181c1e183c1017a1f2a0c2ccb70781060e339818300f23aa2090c2a118ed044e05880a702ee09040c281dc81e32adc5668aaf02022b42076c113024102be02d82d3082609fc16281a11c2209b40c881a901ba039c07887ff08d211cc08681c7036603b405080af0f0906ce16281a104da03c413f87ff08e638440d48fc30af60ccc277842f04fe1ffc234847308260b140d08e111fda13bc02d8191035209b406e80f11f86071c2bd833301ce04340d382d3094a099c2fe82210b7a0c041c582b504e63a7c2678c450366121c52e8e430a262bba139c0af202a35ea133c1d90f09071e4fd894d0d760c2c21c41a1858a104c2e18f8301da006413f84a5038e06840d4826704e60e3c3ff847308de0ccc50c41c7838e0b1420985c31f0603b400c825104fe2cfc3ff8ffd18be3f0c2398273066628641c7838b1ffa006474f84cf188a1d6a243c78714061dfa115c5611b52121c11581dc838f0b142df827f094a2a6413382c504fe11a420985c31f0603b400c824f094a173c23381c70a9a157a133c26704a23a7c0a841c7843a20040e380ae8443104c02d82208827016c2094a99897e364a542c27f00b62a0e2348ed48fa7184c29142218ac202bc11047118e221f4c725465583520a6227dc4ef070f19541c34439929a27ec42686710836138427d843894bb357c620811b1c3915a65e980b102c1158605280a70b25060e33985690ac202a40c14a198b8a170c1808f8301d9088650c822b044128662c98c550a51205665d894d14322d5c2a18815181527f60ec81b28ce32a1433882cb13fa2972209ce551da90846209821094e70e3c180498d98860d64725492b925626345a04a218c2631f2506cf4b1695280e423830b061e2b824fdca83141a0b1c16489fa843b079c10e81e2885f0e3c217830093af15ec6c382270add2636183830b164924ae184830b16350b16162886784fe11cc3ff41b5836a2632424c4050af639ba3d2c5fd08ed18b62e08f830f490b1616280af00c6212472881a1058a02bc02d8063109239440ec81a9017a391413f85cf10ce3b5472a85fd0b7e09b4729893d0c591f4e1a88e408e230d5c1a98e3e8c5b1c443e9862d11db188430b8b128e231c443bb90111b1e04640d748678f623dea162c27f058a09b412887ff08d23752162c5cf04fe0b143e9c4a30b110b163ff827f1caa11a46498c5f01ba016c42482d3058a0b4c3e942c58f0a253442687771096138427b8c11061629cc51082c5154d212e38d86f71a962102424c27f08de1ffe02d8ed48e230ad43888357023235720e3c0a5038d1f4e35d8785980e048c08c8c008c5b2a7c54c8aa111da2a8c3168a9a84e71eec32a82728eef213429b894c8e230d5c70d46758052126c2a3c38f18e1121e1208da087c331fc08c87111a8e358c65f8d5c856b358408c8e1e84ff016c40242738b860e1c3dd41b5925614e429f8ba082c307d40bb405b80b60ad40b0827304fe007c2338d4903690c6e1c78c8684e3085417441b585de075441b405b856a0584477801f0b9e09c40cd81a10a8e016c07383bd00b234740da82d103ae075405984030eb60ddc18d84c118063cb474f8ce085cf0f8426e405b84e206a40b0805b003e151c13382b508da280c13580210e960b9c168840305de075c0ea837685cf0b9c0e4829084e3058415a801f0b9e3a046f885bf0b8611b42638c1d00ca121c15a8df1003e))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb47d58e95054a1a6442c82ea8f43016c40f47358c3218445a68b2b1272264c1878734886b016c28f8434854b0a946604787925e27946cd8a48886b066c02d875508691d1e2bc874684f7182413d477f98d62062377c05b1c6104062a081008ddb1bbc3764747816230f2329c1590ca510d630884351685051e3cf814715bd1c7630c89e484b3327412c830f09fa1c7435087468eef3474252887b01651d5630c8fad051d1d2e2e6857d1dad1d1e24282628e7f1d1c3128d3f01360c4c210473581ca1fea37fcf8108a11bc618784fc886b24c421a89e8833f067c2f246ef80ee01ec24946db8c321662369c04302991aee55985f88d1f13041c68c6689cf401414c8b5d09cd106620d84188d1302c416a419b83363b42316c5c11b663232315c0b30bca100c3ad84c1033d139e198832309cd104e211849b0826295a0aac4a9002a03bc0aa419f9d3e2b9c0cf45e5894a0ae434444398bde153c3dc4421894213742308ac087d3114c26e43a19f7a397a0cfc4a5033e201a1b1c60705dd0c6e0d981dc8337066c46b429585721f420cdc5790b96300c272900508720c6c2508ed70c1630340cd81b30bca15e460684e508720a64198900506461ed40d9842306521084181829503ba0bb402f82d102c2009c63883790c220fa464083630da61b6c1d08e9686c720ac1b183f116e60d145d5419b8af2303414c8331200a0c8c3da85cb0942182c76b84e5191206cc0cd862b004e0b9439e462b836621bc64d81dc8bcb3f5c172823f0522197469480b286370c6c2d3c23d18ad15a62fa8619102232742cc8430863715e42e58c0309ca0a6480284390f7e303474981b30336058418d823b0092077228fc2a50c32330221cc5f508722e5a28ec423191a3f8479680a51a8510e62bc842f0b96300c768443581ca10c62d486f10bf110be14a829f80b618647d685f50c22204449c8a53053e17e439b86991b35104e0de849086373a14749833508620c6a1f0c6710d760e2e1a2884c86770f7c1dc4301968a2cc41a28ae485d724fc464883112910af64b0834512ad006e00d85a70f410a3e308828e852b14c4644428f8c322d343d08c8084ff1ecc34781f5016207aa137cefd034109ae339857b1fd109a6275852e8417127435a41a781022ca2079c5e501e50136026820a8227187c5c840f38dfe3a32078c4a11b45039e4ba8081163d036e1c48754815f14c4631405b88261ffc057805b190502be3ff80db057a02bc12685eb1ba237c407380f281d712b423a40db84fe03ac057862b00b61ffc2f5857b18be11cc2fe853108de036c13581b309be033c06e80f119ce2102078c113144203c2089c6210ad1036e057862b0ffe03ac2398c5f08de09bc25185cf0b12036c2f585fd0a62016c1268d510322069c0e681d9052e2174149865d09be3aac04a81130efe13e438d88410dee23b447c88af1539044e4808f4f09f21c6c37b88f90c42244421a8926820f38a46cf8d8e81d703ac15e805b015e09346e88df101ce1ffc6418106821b028403441078bd603ce2fe81cd1fa103ae4338113015e093402d87ff0bd603ac079810704d6070408683011be1043630482d512a235ba075c0af0ffe044c08680eb051e09a421c428f81d602bc2f5824d0c56016c6f8838b0c0e07040d982d5052a0324217410d822602bc12687ff0bd618ac62f805b1d3635440868609032234e419d87e10a6207340ec82970cba0bac1478a0310810bae5108b09120224c2147c76b031e13f438d88410dee23e47438617123d063e48c88fd068a24b2083c0af1d36182478a8d51034e17c4126805b0b9e147417581c1020e0b546b740f382260434075c0eb01e63d9424d80af07c2063a135c0af049a0e2c14b826904d5044e542811284e724ac3774113815e044c25687fe822709cc08980af051e09a43ff84398bd609345314301839a17f2147c0af04e6044c126805b08f217ac1c581c11e0a3f7a139c0af00b6093474d8d51034e3b5430387e10bd60734149868305aa02c41168ea90a3e15ca089c113015e016c2568d8a83370584058886e82270434079805b015e03ac21c86730c56044c12685cf0602066c31685c70bd611ec05785eb0abe088c13480eb049a016c25082730e6a0a3c02e473583ca3c6439e4301815e093431585cf1be2181c0d9885d0bd60c020d9c1bf03820582086c0af0c56044c74d8d510c0e18240cd81a703660432223c4471651188e39a86210c462e3a243c48700591cd6561861f159519562e084ef066e112219dc1a70e960cec01283e08ad305a4497454d88da088a0d4c5710ae613bc1c84113849a06a46a888850caa1efc2728053200a181c708805b1fe2063c19188a110de029c03481128a8f0f9426e451d834e066c126805b0b9e17c428e8297052613bc0838ad70f55121e2188a7287170934708838a831f354407580f30ce60934708805b084619d445081bf031e07cc16a873c885f0b5421743878ce60e1c016443995ae3e0c217c10b1fc50e2e126829300b6354478c838a87c3066c21885470f550e2e14b8c4d03b90c062af880084df09342e7873f071209bc0cd89d70b8216ec7fb8d190cba0c047f1438387ca2f4a180cd2105c50aee5248539148d09e62368edc84cf15ec69e4265964e2c22128c38307122f4a127cb75020a29520f7c9af03de) (q (ReplayFast.packedGroup 6 0x47e2778b970bd610ec232851f0fc214c42568e5500b6047c2538d550af61e6440a88070f0e0bb41688dd902c204cc26f85c303260374782844d03a6084429189cd0fa625ec0ca8a1715e508462648514832710ec2538b971aaa119425687990f0e132472a85eb0a3e1f842bd881505b613cc39d877f051208440ee826d126602f42b0865500b62b240c989cf09ae21e20c9c25b032a064c68d8cfd151e33d2108c4b30422148c1a2861316c5047e2778b970bd610ec23287e1095a047c26a46c59516184c54646559c2a36d417e8dfc815b12cc71680ad113e25a44b8896289ab1b1427984ad0bd6119420982d10a3e1f8472a805b06c60bbc30482b710de201c0b080a70b8613542248f05052e074c3c044d5914613b2209c49b08261d4407f8131002a195208fc05b09e608f43f281d103b61244264813309da1e0478284d50246047c5fb44d58966240426a88788f03132420685150f0212ca276c4ed16f621c608588368923126c24884128d8b1f8436281d105d91b16232881889df2e5c2f5843b08ca1f8425684f3057212a43c9867d08ba03bc17744878c262bca077c4a90572147c2e6875903a23fec14b8fc70d8a121c0778a6888bb0ae43f0845d103100ae2c987e9072200ac277816090df18243038d150fd20e4417c802b0032183c008485d93e23e6450b4759847a08fc3ac8c58908f04dc7828150906308fc415c5910a5d20667e28e5e8ddb018c04580c0892317042268ffb092109b6196873b04d9100603486ec877315ec053838508020ee23a5c10b099e1dd43a580b2902b08ec17281d105ba058220bc847082d1dde23487e100b2271411d81d1033e212c3bb408f8af60164730823b0f8e1edc1c2808f0eb51c3602c823b0e1a1f1a3a5c2d11ae1099e3a582b904ce0a7a403c5c10366212a362c3fd099a0f9424380b10d8a0cda0c0c253037e06047938cec853f01644e2823b053e067a339c8070c2619cc153885c900f205441588071032040443789d48ce719cc4188345154521763398831068a26d2425c5eb0b9217042e2885c8ce727441538ab4890f0c4c07780e90ce6121a21dced5190610ea415caa5054e26da21dced50bd6016c415880508e617f436c8531109610ec309886f136e04044ea486f854e038c5528ab70616219e20d8bf3172510ee2708827054e038c5518ab50616106c21d484b900e184c418484789b23462418cacf054e27aa415ced5100a11bc4204819955e0a9c4e5481593e60a9c56a480793de0a9c56846f384aa032437947ff9f4e27c23fcc9f10a6627b23e8c4e1142d1ee6423861f15b11eae4ae8195136d1d4624d87508f0f15ec25384231a320e247948e6d0771149e27585268eab155480547518846124239dc5cd065a1bba39ac24d1c263542386c4a510f61304214875b080611e2379c1c51ad11bb60e081dc8d8b07d469546ab80a206c2293c5ef038a15542c885268d1f0e143f445f780b610c22ecc4850baf184c2cc442d885a32d22b7c7f903c620040228f30851f07142f7828e84d3164413445438026009419c8fe88a3f009c12981bf1fa109e634c86ab04f114765da8106811f15ec73a856f1b0e023c345449f881e3b4220bc3890af6105a1c1c3830add103e02d809287fb127c7dd86ec8127235c04985431dba119c23687aa8127147c04942eb8af602c41c287e90af60e141ef901884b33b0c1744093812608e412c82b904cd09462bd8250859b01a405e8dbe812708e412c84ab059a024c2c182b91fb6307a166c81f059a1cdc42c8e96859b18442fc85d905d6252a13ccf09184639f212cc5f5172e096411e80590471096612c846d0ea9096611c8d1d0bea096411f823b04f202cc0cf868f08f10a7e211877684f334743a8819e84b308e468e82cd04b20b643aa80a5044a08b42f2819f091a1474695812f0aee03bc278802c84b30854724875a84733b4402d85f504b20a7c29f854304f23b745cb82b703ee15ec16d839309a2128c3a584050c1603e42cc8bbd047a2ee411c887107f909e613c829f0a7e347a13cc29f0a8609e414f853f0c2224e420789f313262e243798b4c881f14fc12c8d970d8a27ca175c195081d096602d8c8104b217dc2fa8b970e1a0bac12c853f063206442fa861114a635dc34f86f719aa175c64e42eb84b214fc17542599da2147c12c471d80a237dc07a42598c22207c12c88d6854b091c4a24259854a0c640c885f504b11c36308870d0a7e24e2386c70d05561c3418c81910e3a09142ec873b04b91c7630c88e88e1b186446c443593920b0218cc01b1da10aee29e82ba8037235c18c8ca1003610c6155881e8037006c3c3428f98423ef4085401b80360c640cd85f5051e11b421a428f80360c64650873f103e184430c8c811d2e325449c401b88620c6429e8ca1003608f4233828f0aaa304a147caeb051d006e39a801a88630c6429e8ca1033617d42188435847a10d438681dc886b19b472d44318036066c19980f90c2212146718d01086206544af8958803718444e589c10036237218cc05b086a0c643c385d78a8609e218cc5d703361ee438e861906311ee621a85d70f5714fc362853f1f55175e2eb8787833622322ebc4350a86369221ac19b086a118402d87ab0c323e542eb873b0f0d1eae21a82a58c32016c3a582a485d7016c7d542a5854a) (ReplayFast.packedGroup 6 0x46e272811b053109860ec850c842f085c1308b191da9098610b81c7800e28840e3421784c2085c193832f85ea11a4230891301f20cbc49b833b0e8a001219dcea301020ce67108b28865f10e4125c4a30b9615fc17a85f109ca2d741dc824b17a613a40c083a307d10c9e130826b042d0bd62348059138a118411d87c70e1a130c0cf87b70eb509ae23482f484a3099c1288478842f098410b826b034f156c23681a700b227143a0823b0c55069e256891301f2156c18e81a7132a24ec5968081000a3bf43f28d3903cd069e2ad831d095a244c07c8745000a3a8c30981a7126d0c76202857f064e1c0c737426b842e12b40038ba3095a001c309826a860b15e460142f5800e33ca10bc21705632c6421c82b10c262c545ba834517590ac65888b71068a2ea20d9c57f065613a42728299036606ac782817c842f001c10b89e50c2627a210bc007042e001c72a82b105c72c245b5834517410ac630985131609085e5d18613042d0a2662787bf16ba0c745ef41b3836621440b0426d89ca05da135c21713d109860568b96849713ec0168bdf065e0a6210bc2ab174d071e4f482a7159906d62f584650a3e212c0d88ec51ba505562f5846510d6147c0d8871702a9061625586b482373a4c0b040ad800e2c6440640a9800e203203cc7bd077d01561858c08805f0614206402588aa12d2003c5f709e6016c0038013004200943c5802f1a3a1d9c07a8055056e08f4731405580ea004c01180770f0606c44e7402f8bee001c4418025805e11cc012805b0db211bc2348672805f2014012c007015602a405080250042004c02d84f3095a00bc68e846908de03d43af83390f2e028400980690152008403c87710e4e022c02a402f800e01d403c802f056e08f410b402f89e6001c009805b004606c425680ab014210540348e5500ee1724054807b00ea008403c85931f0615cc30286070af615943e48667005e3e7c232845d02161d6402a80ad1026046c444402f80f201ec05580a90b2615cc2bd84f30cce18143fa80210026008c07a81c70f2e00ba003c43b000e016c2fb824b036a01641de85a7045e0b0c15c84a510223a8c1218195048e09845a980dd1fc2054403e812704061abc15842618d3a1a5c0a786a9040632cc73e41b58876169c0da425b825239f2121ca970c262a4a0dac24b00b617dc40881b50b1a184c06f893a836b016c21d8007049620442fb8ea3048632740da85ef038a13ac7c68195105a0c2c693845118ea0bd20dac05b0bee098464e88111d460654279825b036a184c5498ba916a6091c27085db0d4216cc20d846716e1098602d85f704d5090e02d88111d46065413685ef038a13ac6a2824304c21a7438c82890a6214aa144c5ef038a13ac6a285c50b9a2bd4230851f00b613f41818f310c1e1f3c696883103b909b6236805b04d713cc111825b90223a8c0ca825b0c262a4c5d484e110b9096e54b87d11759092e003843b049609462d387930eed092e21d85a7000e10ec237805b0423176408f4123936e184c4da40eb8bd611a428f87e11caa172412d80ea823f11bc02d80f90bd611a428f87e10a6212b472a85c909e6047c10881d71faa096c19981230fca0014135825119ca0c3c125426b832a07f4125830f19e1096e251857b102a1622108c05b1caa12b423487e10a6211bc08f80f909e603ac199821104a2092c1878d3a84a309442d685af1d21094650b863d14ca29dc1a28a74842339543f08531024617ac28f805b03220654125830f0c7a280426f8dd90b160842125c9bd0c262702091c1230c7a13844c58613131d08462f5851f1caa06cc0b082d11031048e4b3861312d103ae2e484a301d6162208fc8a51072065408f8a1709c22d143098b48823f299c53f834514f903ae2348e550c0e201c30485eb0a3e11bc256805b09f60ee420b84cf0e961dd400a80b30362100204ac1c500b61bcc72784db03c5001e21d8007023e2e5c72a84ad0fc21e4c2d3853100b600bc02d8ac901c62e6a017cac917361ee421e86f50e3211443a9897d0c3e262a003cb9709e610ec07580071caa10a42f885c90302025408f84ad06661f8402d80f904da17640178119024621e46638bf10cba24cc3b540958852127468c82510cfa25447f18dd905c5022e42b8304800f2e5c08f805b01f203ac21d84f31caa12b42d38007066602543f2826d0266022a04ac4f30666016c07c82ed06c60b44099802b04da029c04d808b8ed621e40178615090900be2068d1109a6344c08c8459198d001e2bd842b02660b443f08531095a112c02d808b0c120bbc11f81d103b61f1c1c287e917d2176407c82110776025400b802f13ae07d426f8089000e2b245cd830b0f1a285c3d5819512b5001e6888bf105ee001a108c4fb09e60c0c19c801713ae137c27b871b1a4a2e6a045c57b08560b443f084ad1caa17246aa8c590116060e053838506761fa2045c57b09f614c402d80f909e6164c05984cb0fd213540c185d90115060e49981a08117016c564857b108609d410885c10ada09ac6bf808b0512001412d818319d633e41258cf089ab0ce473286ec88571f8472a82ed05d2309c40a81d104a63602136c7b91735096e5648b9b03060c2c3c642118af610ac0d98efb03b9060e26f84f10306285c0c8805681d7047c075847683271f8417681d11031))) (q (ReplayFast.packedGroup 6 0x13fc1988a7080af015c008405183a20724644401d963211ea001c01d095a0144044800301f22f8438689c5011d000e0c7808900a20074256800300ce019416884030166064c11e82110e1a023e047819e8423019400e80510112063c00182d10806019c0598193095a001c10881db045e019c02f80071226270c684852719d20dac68084f50a2e2e7a0c9c3c509a212b41a7800700b2064c108c53d03bf1b6c56d419385b6001c13a891319d233dc682819303ee08c434886951dee1af442f8bd519c607646844193800e33dc67482db1dfa00140c9800704ea07640aacce30466217a032c003031e022400e84ad05b60ef4613806504260a447fd82111bb63f52032c065184e0a44085802703621ce2001c18f0112014400e84ad02aa000c17281df0e1a1294423883683bf00740288089031e055400187c7078a0b9411e82d108061344256834f000e077c29e86db17da341468481d719c6006c1c983c683bf0f141a7800712262fb416780071ff6042c3d88cd719c601bc0ac864a800700740288089031e0554168840309a2001c3aa80590bb22fb46828ce9069e12bc680803700060f24685865f20060e546814155895a0b6c1de82911ff605540ef82130423001c13a8ce919fe335c35b8cee83bf309c7ea802704a61cf20aacc2702aa0a420c7c08900a200740e0818f01f22f844e2808f0c5506d65d88117177d063e0e084d1095a0d3c16d8007031e019c0e781d300b2100c05983c50426064e67b8d051a1216945ea8ec70dd5063e0c781ed106d063e0c7853d077a001c2b4418f984e0ef444a81c1095a001c4898bed05da07440e48d0919c600d4268834f08061f1c68283c506c2197c31f83930d7a026c1fd80050b2e0e5c68583e31a050226028846d00390146258801c8053001c13a8e1f1bda34247908d90803b02240e28051003a08fc0ed8069002a042c2268d5a803b01440448029038a00741778609031e35a4629847900b2064c0d48fa48327018c05e84210cea1ed20c7cd750bde13ac0bc4051811217bc0e28051047e09a2075c4bd126d01462d385ef0a3e07140ee81b1002a0144438408981120074003818f01d608fc0ed822300d20054022810b1a1204446ab40eb831e03ac00382ef0c52157c1118fa51b9a077c2b086831c7a37b419f851b1dd9063e075800704ea063c3e3855f04460f146e681e3040a37b40388eb51dee3aec0ad81591aae3fec6c8418f8abe0792075c2d105b6001c0f6818f0c52073c0e981cb044632bc0758e091aae36c40ad872c831f07b42af822300b905560ee810b0257009c00a81b0811300a400e828f0111047e1ea8dca81130bb411d82e908f2309c44a80070abe088c07580891de6073c4fa856e8113001c70f823b05b609d4044829103c637347fd820901df364435b8dec81d70f142c983d71c7902262a88ded00e230dc0e48db1006a057479d811d0a3a3422014c47b003b0074128846f01f217ac28f8e550fc2001c0c982d10b4e3764014893303b6074c1b18177089a3fec3d6818f08de0842014c01d032617ac28f85a71bb20b440aa884b036a1f1c01484c1071a126424740298b4e0944075819305a217ac28f8dd902aa39540da87e50fc2075c3e3823f08de0ccc07c800702661eb4077876f005205941ed844d0aed00a63b780f9021600a4061867b0d721c14044811f1a0233bc002812b19c5047e2cc84850b0e1b52077c5a708de001c07788fb11a2038c08f41b58bd6147c72a81dd06c606c40bb8015021611320aac19303da0944237814781f220da077cae30ec22bdc4d986fb14d500763f084750326051c425801d0a5a12a44e281a9057211d42f587e10f2615f40aa80ef03b900760a3801d032506a603488a313ed00762d384750bd6124409984c905a2147c72a87e1000e37640d4801d047e0b940ed8f0b09da103404d876f096637ac6568daf1a9a1a0200ec4750bd6124409984c91caa1f8416d800703ba24cc1b181770b8611347e88e7f002a1eb45fd8879003a224413582fd193e0a620d4c5eb0a3e06d40d88605002a05dc2e18fd0828f1f840e880590bd6064c3f081d1039a074c168851f028e169c6ec82ef0c120d8c2d384750bd60b6c00381830826103426484ed0ede12cc135414783260a143f081d1039a074c0f685a705a2133472a859308ea17ac28f82db000e376413582ef06c6201c0d4872f028d06a623a81a9026612cc291877f180a2ed42ce8e0084d7381c6f582fd1b5d02a658c8b96800f02a480280a9000e226444740a980b602a210bc5cb0309084e36d8912838f185449c41ad8aae1f82054c1c7015211a410b81ad17c23b520d6c1ad038e2a0c05441ad838e02a42348217000e02b41938619035902b60568096835b071c13580a8815b06943a18581106606fc2e584e5069a06b419040a9842e071c0548213015a2b1a109c289034a08f4109887308fa0694273433b95fa0d145c641c78676085c0e38b19077212941c28ed48773085c0e383b916323b5404bc2b7116223bc04b834c87730cec0e3821709460e1458c82ad855a184c4d842ad855a1ffa1c2c5810b9639ea0e3c1c70b4e085a193c32717450cee1c2833b16322b1a1c2c33b000e188a19dc4b1042e08f405481a5042621cc23d42178862085a193c2ab13c9095612a842c8533230445f84b71195) (q (ReplayFast.packedGroup 6 0x862004c0b71b7a00241798f1f1b8a3ba402783690105086601880251b9202dc6de8ccf1b9e02d460d8721042314442b041e7816a00946e483cb00621ba43728ee51b2a06ec0048b0d1afa0d1c0c6c44b1ff503de674802d1b8d00c61a780251b92205c05d80b507920d441ab8dbd192e37146e6806d006219043218f1f1b2a0842030c0bb1b7a00946e483c9016a325c01886410d7e3be402480f700c2371c17b837e80c302ec6de856b1b6e018477c8df881ef00946e48393072e371c041c2f90ad60cdc6db85051bf23672018c04901060e4c1cb8dc705f200c419a844519d1020e043806183b23672018c1e7010614146ce402d827204f46be80cb10d9009605e8c1b0172325c018806d01422f0c586811d03ca33a478280c90896116408f8dcb02be03dc03086370c761b1c63d876d013e0d1c6e18db71b8a0bc4012818d00a600b207bc0bd18362c3408e8ce91e0a116c06481e517860d3c33f8053088a296c07b831f1fb1084e586811d08b2084a00dcc1b161a04746748f050896006a109cf0519d108460ac815b1b9635f45308d3283cf0cdc49e83930efa33a20f2cc1b161a04743268ce883c73e0478141b18bce17b423c4193834a2ab40f285090b76078c2fe81930361078e2e58581034a079464881e3011220120f1c2b7047a078a0f2caad0ab2079c15b808903c9079e2ac8ed483cb379c23e41e38c160ed410c41b1939211e20d7c5cb19a106662e58304826f2eb43098ba8823711ac00f410987461034237833281df178c2ed8a54818312346cc40b380620f447c58084815b11147ec407580ea06bc6b9407586a60d5c6b340578ff2279a015c017105100a63d7882e804711fc264401b813e0d2c715851b1b89006602d800700ea000c2348019047e08f417a802b08c203e4014802300ea016c0018019047e00ac11e82f505ca0b442bc832f011209b4102801a8033016c03a800300460b4402c8461003213942bc8289087202b40bb824b1df6046a00cc05b00b201d4001846101f211a40038019056e23bc014802b8be2015a00cc05b00ea000c2f880190056015e27581c5105500ae03a805b00060164230846901f2001c014c5d908ce00a200cc05b00b201d4001846101f217c4234802305a2001c05388ef0c0e180c304801909ba0fa423384bf030204cc12a80b30056015c27581c501823a72059c6ed070d015e07c83330165006605385f108d2016c00387b7080602f400c81dd038a015a00cc6030c0e082400c8e5905fe1bba00cc015003204c46f1802b0d720b12060c1d90e2e0302059c31904e6244c68040759a3a004c02d802101ea01d403b80070f5a1d92011c0230165035e0b285468167016c001802102163f8c6108f828053157c1118d088047008c014889505d20bb4304823b0f960b9c059402380b6008c6139005002606c40108469077a001c230879701ea1dc467183190f0500a60cc85f108d2309c44a83bd00b60b6c003827508c203e408485c50b72170c12980d7133a15e42c58fd50aee119c2c880290abe088c6e680ef1c3d042602d83bd08c203e461381990be20b6c6b78293026e154408482ed00530714234805b000e074423382231a120abc4d2802883bf0aac003829d1439048e09181cb000e0a74705412383be007c09141df8396016c0ef80070c420a7450441df8c42269a0e5c82d03be29b4589824715fe072c2348a1b15e20a741658f750d4a1f740f141cb8396078e2378ae48397072c0efc05b1369072e003824708d21dec57841c98ab217f2086c013021906fe28d83d71d6d06ce39a8fd8834f055c0a980cb09b5067e494816b1bbe2b1203dc07500f60efa0c7cc31186a1204607418582121d1c77d412981ca04a45a982b316f905f60ca8ca48113172c044417186a2271a083cef11d0607dc1c9804281530e947da4097960a184c584408f802a158a044c57f0815015e2af8223186e047468440518c1e03d43da8860809b0f7c2c9401d900a000e003800300a200741a7855b015211b402b81a70a7a013403281d500b203e40ef40658e86066a026c0071b9a172c13a81e503c630dc1028ded1d6a3b3431b8c69195e3c3402682b90309015e5f08aad012d00760018b1908f2007400184a1070a0224028843900ae019477980a50ac23bec3d94065800e0144044853d0006007425083850872015c0c78dcd035609d40f28c37040a37b475a8ecd0c6e019414f873f195e31a40b8810702f901962e5857f00ca202202bc4a100ae066c0479015065618a413b418f95d614f458c8007032206ac282817d01ba17e439b869904c62faa047c5cb03ba066c2bf8d4100cb316416e401d803a000a028c00300a2074c0e58c8880a3000c58c85cb00a2023c2ad836500ca03e413d84770e1a23bc0c2819e811f000c58c84790006022429e8051011e063a0c9c32b1921063e782805c811f2c640e2847b09420e140e681b303350226158800280cf15e413640518382000c58c800700a2156c1b28067011214f46848477011e1d044e2862a811f001c58c855b0a7a11dc0e088bd063a066c0e48efb1a720cfa044c1a7163211da033c00300a2019658c8bfc80a3000c58c805108f1015e368819a80a3000c00e8267000600742508385037e014417682850516015c0f381ab160e004202bc4a10b960734368873f00ae) (ReplayFast.packedGroup 6 0x846e680291b9200044518dc51ff6112c1ba81d903b618a46ce8dbd192e07fc0a540298042373400d800918360dcc0ec90150c52076c6ce8ce9192e36f403681411ece19045308dcb023e011a010c01b1ff6112c33580770012306c00085310a7a009453080211b8a047c6e48353013e0dc43678ef31f4a1c8c6ce816509ea38cc2a440219ff6112c000802514c237146e5811f06a631bc2698ee50dd22f5439283f71b7a165c1ca8dcf0692371a00dc009183600046be801b19d204ec06280251b8a00a4010801500d20d3c1b883751b92373417980371b9600b401840378792000472e853d006e0fac3458dc30fc636da01bcdcf1c6637cc2cb854a80630004014801500d20dc46e483c906ea373402d834f01aa008401380251b8a35f467480c5027605640378dcb09a6018464b80311b86043c1468003006e00e66de85a5020d00de000801500d20dd46e6805b004a371467481d51b3a13d401b866d11161d0c3b04037802a01a41ba8c8d1c0618c425287a4806301bc48687e31b7a36dc10d820703e900a600080251b8a35f46748f251b9600a41b88dc9021600b61a7813b089631bc3668ee50cd21ba479c8d1680533c946e58ce9000200946be813b1de618a402d8d9d192e05340148dcd03b636f47b38641023e06ea014cd9d1e4a371427a810b007e112c08f82f306a6027c55586c0804b228c1b58049100207547d2401b8012306c00080450192016c0348d7909b5002602f801b023e04746748b0d0192042c225805b015a371433f80370e52027a000c0a1000216fc0168c97016a306c0048139023a0794674824d00960142004c001005a325c05a8c1b004a37240048dcb0796057c0188669079e36dc0c5802901a6029408e81e519d2093402581f5011a03d2018c02d192e00a405b8dbd016a00246e580251b92000468b82e11b860a1c0f2402d8012372c0128dc909a60f2c018806d005a0fdc6ca86e4805b00946e4839b1b8a00b40128dc9014e0e4c1cb81eb1b8d00b623f802d007235f4027813d192d013e00480010b8a11fc01c879f092e35f40168139014204ec67480cd009603f41c787ba807300b409c81bd000100b601c8c97004a37240048dcb0796000401884d300a6370c0168d3300c2013c6e2406187363c4c76040538012372c0128dc909a600e464b80611a2e0b846de80bb00a6306a030c0091b96057c0128dc900da0f2c7564039804a37240048dcb0796000405b8dbd09a6057c014802d1b860b8468b86650e1206ec25c818d1af900b606982871ef500a605a8b0c8013020c0148001016a325c060802d1b8a00946e480b5192e00a40008009010e3b043208659007231cc0de8ac11a6609f46be4039817636f401480010012170c2df8bc31b860bb417088f102f20e84699810511bd00a60418139005a37140008009010e00c40128dc9017602d46de8c97007a0e6c76080610c8a191c32486690d261af40b18dcf0052370c170816f046a0fb4395402d8002002404380251b92021460d80bb016a36f464b806d079203dc0168ce90072018479e40f7800204e4060c13d037a35f2043c15d02b6370c6398d32810b017c041c0090002170c2df8bc302f22c32030c0010b7e17140528bc303ee07ec0414009810a01846e280b5192e00f40128dc90736112c63786c90dae190c0044085889601846e280251b92213c60d408385f636da030c4591a660004027c11119d200b602d80cd0159002605a8c970efa33a40428083027204f423f86771af9000600480251b92013c64b80f7017636f40168dc5073600f400083751b9a16940b886e90dce3b9436b864318de020c2258148800300946e480bb1b7a00c40008dcf0b3e072a000c0251b920f241cd803100023bfc56084d108960fdc7358c6e800300946e4839b079200c423f80611afa12346e388d508960002030c03d004a37241cd87e6805b03dc0278c9700da00946e483c9001201241b5802d07260e5c6e382f91206030419a847f1afa11140ac8ce91d92202a016c0f706d602ec6de804f192e00946e483c9006200b46ce80870c921af40b183f91b9e16940308dcc805b03dc0278c97001200c45e181b3000300946e483c900623ca456084d108fe0fdc3738ecb0dae190c041837d0efa00046e38ce9091a00b47828d7d17de04b20d9c36b0092115c22985c70a0232e4232882c81ef006c00440838efa02141be80f6809f002405a801b8426306a004c009004a37242698dca8013372c0048c97003601b40128dc9079600c40af8dd71b2a3aec78f86e5009e3ba41fb8c1b07260e5c1cd80bb1b8e37146de80490b4a37341b6808280a7057c0128dc9079600c4053804f0dd21c2c1fb83fb07260e5c1cd8dc71b8a07ac23f82de809f017c01880251b9202845e18ee5161a04740f28ce901923c1422585f108aa31bc16b8dc505e2014c22287cf0365006e0128dc90062006c6e3839703e1006e6e7804f1b7a02ec60d815f1b9e01b40128dc9079600c46eb8d951d76165c3728ee51b9a0fdc08e839319d2006c029844505f23c8a027c06d004a372401881e68013372c01880251b9202dc6de80091b8e01cc0278dcf03cf167c6eb404f9b96371c0af80b5183600946e482110c5d00260af80b71b7a00946e483cb0062079c1fb8bd5199e0e4c6e68dcf0ad636dc3b680091dca)))) (q (q (ReplayFast.packedGroup 6 0x1f5a03bcd0f00ee03843a480c10f261e42060c07300de21f41838dbb0f1e1e8c23581ad0f3603043c440a18f3a0154050885508ca20f407187df023734bc36e40a180aa1e74050883d02d61d74100852c81431f343ef408580e22204434808510b6107c037807300b6122c56487070d661b74362408582361194564803700ef038c6874071810a016c37184870dc617240388201052a2b24037806d0dba1ac43318cdd0c261da2038c07101422b2444380370f82092436e846505961ab442d86a700aa3dd2038c5eb000e01bc03880a1159200dc0c4849b00ee19f43bc40a18c3e1b8a046c6131165021e30a88b2810b22cc30a888080ef06540e4887480eb02c434740579d4e0bb2009c0131995015602a829d013e2b2404680570aba048c2348075068a274203ac613068a275202bc08d00aa0a7404f8553027627aa02ac08700ea154c02a8007149a290402a8075010a0a9c0508057010e14c4003846908de01dc2ac85531466291c41a81950b4e251a050c087000e154c50a40778aa628a202bc055010a0aac0438057026e15540ef4057810e1574091405580ea021c2ae807500ee0284091846f08d2021c003855900aa2e645244055810e14c400384e100ae28d4515805503d1015e0038057000e04046fd40a180ea021403b8087000e15640508a4b010e1574091815308d2001c23781451471054e0038a528143021c2ae81230ab211a4153800702a6138430982a5146a11bc51580e3061602820a9c0071426131c4734075800e02141558a51010a0aac03a4085810e001c0a989a1010a265c2ae809e82a7395404f4085800e021c564809f0ab211a4042899f08de266c0808998816b01a405a815282f7037c564417984ba1ff20bac605089105c62b88cd30ae905be2be820c80d71184035416384ba2b220b0cbbb0c1505760b58f77006d056662382790d49052e37f8f1a809f013c47080e3119905261d6840c828b040451741418ac22db209ec55916b504ee30989ee8273185449a80e5169104b639b869904c618643fe411f80b6000a08ac05b0072038c11180c5022903ce37e80c1090603ca08cc11f0a7e04644aa411f823e0aec0828b64823f14d429c82bb023304145184115941a2cf45a341078a7e04da051c7f7014503f602d8465003903ee0f18f5081ef0914398403186ea00c2030c5f500c103462c780d081eb06940c9819a81df184c0e5407f8bd201fa073c0b10721035606a88ff1259035629b853b125d034e073891c819b2504071896c818f1fac46740c588da1312060c5ab1d1902de19480ae8107089c13f406181060182050c5dd08363dba04fc05b1021024e02d89de811b021c14e804b00b62b22043c04b00ef01dc0038a44810b016c4d14083800e103c7ca4077800e185430f8a528097001c412805b009601dc234881080ef012c234829d00ed01464898ca88097016c2fb804b00a20a744f8804b0bee014414e8b0a80ef001c5288075800e383a028c0070bee206c025c04b000e014451a80578c2628e2028c0070682012c0288a4d0c26293a028c473068a048a027c0e101be2662025c47302460a740278473003e012c4ea861313a1012e082804b08de013c239801f01f20d0400383450daa043c666835706a60d6c6648cc706ce2f9a027c06108e617f42f3805b000e013c0288823141101460038051054e26841a2899a80a3001c50783451429013e14e82a1134e26a41a289ac8097012c02780608097016468e87c7000e02c402582d90779012e02583dd094a0f6c03085fd0b7a123c2f3800700a2029c058852904820afc744820f0ee5014602583dd016202ac20183db014e129431480691fde00547f080610bfa05342de848f1d3d012e02880750bfa179c2dd8057000e11a40878473014e02c409180771ce6012a03bc0070a51012e1de85df1de63fbc285804a80a301d42fe85e700ae0ef40038469021e11bc23985c9094a016c03b860700a6014203bc0a7016205ec3054075800e131c030c05b0559015e003821480a718a40d3404f800e013c25d82d2809f11a4003810f08d211cc23785fd0362013c028c3bd000e0f843c2404f8bfa11cc23781b1094a16ec314804f1fde029402d84db034e009c30382bf02c1013e234800708e6043c31485fd08de06c47f08123000e0b4c090838b0ce1012e00380750e220454426894d0a6e0464666404793e618544ee40418bea001c04982a2807f10246df403993c6015a01bcb39167500c6222805b0e3e156423e402d8baa03ba014ceef026d0096000851b1b0500861f783f30395006e02d8003021d003e1ba86288013032405640018002002460d801b1a6604446748025008a31946e280691b920bcc1a883c906ea016c6e680291afa031c0078c97027a0e6c0308ec10042194c01684d30c9210746de86bd06b9003e00d8d33022233a40048c1b008a00040128dc518ca3724179835100b600a46be80c700de01a41ba83c902b6003c018802d803634cc0888ce90012306c0228001004a37146328dc905e60d4403483751b9a0f240ea8d9d062e1b0c37485d0801f37340008393013207dc01681d51e1e003c6ce8db7061e0c440ba8196801f07547878d9d1b6e010427a8175001d00c6037802d80723732014c0cb01ea03ec09c81450866325c010c39b0629006e0048c1b0036) (q (ReplayFast.packedGroup 6 0x39a096c11b0226048c0cc840d0232209404b8c6303b21dba091c5f5158e05bc089900502360464412805b02460c8c1988505025a1f1407481370f66081477d8551014a3e9209bc57909ca025c1138171025e0ff426c86d3197504b608981190a0a403a091c113200a04644b7811308c2318c05785f502320644412805b191a03742a7812d0d75046e0898f6d065618b40d784fb03390466768811302320ae410b819a823310bc0894115893a0232089c1531da1041e01a8ddd0ddd040e01a806f180503ee0588182814308240bb408d957a028404684c681df0ae410b408d81de395407d808d0c262e0a07dc08d01de2af458c805b000e02843098b7f13b22a1c5f08103012e25e40ca80fa8207023407784730c2a3cda080c53b012d039e272857902e23bec0738184810705c404181f31df503be077896a819f0fc404b40c18616025a050c0c1012e033c23980a0818303040808abf0c3a03047584101819e11a4083846f022605a448581031eee239458c86d9124e248c08089248227033c234810708de040c06088411eee284436c83451575041e060811b1561040e02d80c11355033e09d80c18182028607780a0818303040038103019e2c64256809702862a1c4938b3518f22dfa067c0c108e2025c23280cf0db205145a8834516f1040e02d8ac9019f006406040a1970e030430980a08183050c06080ef170d030602d814313b2050c060846916aa033c0a18f771479033e0a180c108de2cd2060c0c1012e016c06784650bd205145648921147600dc12280551a6a0c2c08340cf8206033c046410783922dda081cb510c3e2d52067c61500b62b244908a3b048a01546cd86970d46033c36240c188e211cc2358107018202340818112820f016c08341138c2a2d42081c6150205041e2398ac881df18440464093806e038c5644035806a35d40f4406181c62d3202fc533020d00d60e58093006a076c5d8403580be072c01a8060812717242e78055179200d40498061039e00040778517026d03be01a85cf00aa2f2404985cb0a7a043c08c40938b9e015401a80610b6e16d40e7852a80c3180430185ff176206d408e8f0502c100d60e5811301de00d422c80610126405a030c0610ca200d2089c0ef00c216d42dc829681df01840e2803480c307a401a823f00c207445e487f51e9a16d42924061822600d42db81bd012e0454055806101dd04560f48bd90f8d044e01a85b7039e076c43b40938c02172c2e685ff017e01840558543082101862db85b502ca14ba01ac5c9006a2b1c2e485cb0226119c2af4035822617242e581db03ae157c22585cf012601845e08bb1006a0dbc1b481148127044c0eb823d0b9617242af85cf00aa2f042338d310b92119c0498195130104565e3835f1789024e2e484670125044e11785cb0b9217342ff85cf024604dc0e581e903d6088c01c823d022a261c0f882630d3a1c640a7820300fa044c299817d0606111c2c28b96822707ac091811283e3173c2e585c903d600e409181e9047a261c0ca81138b92172c5d1822308ce044a0f5c1cb179107a62e48ed48397173c02a41239dde172c44685b70bfe3f5c0bb844b0a6a072c5e8804d0b260f8c5e783c5179a0bdc0f486c90dae0dfc1cb8bb7040e048a0f4cbcf107e31bc1a78bb30fe62f2a0e5c535179217242e780070082103c2c389b0824716dc2ff8679081e001c5e440ef97620d645e340cf8bba0b2c140409781de20b472a8b0f0396391c4168097163220b42348af108de016c0e5861303d1025e02d80cf0b4e025c41681cb0246184c72389b70f5611bc37080e315d107a65748ebd107506762558d41065606ac0ce886317bd046608c8bbe80f7128c2a1840500f5079e351824517b6041428c828283cb28dc5b8897501ee2da2043cc9f010e07e465141e38bf21cdc34c861900e717d403941df8af2098463141bf8af2318c0eb850c837b155443b407380e6207a0ddc615126906ce0568dd4835b178420c41978ace0d5c0f741938bea2e5c30c853d000e064c7d785f8832714f400386110c3217e402d881f032611845a6419381c616a20bcc17910fd01b603681be831b01b41e6418b80da32fa0c4c06d104105e6036862682a7103c44641458c2a02320a1c613011904ee04686151571046e0b4891680ef186c03b41039eee28ea060ca2712160574597408d80b6276c0508a3f1ebe2e2c0468afb08d611c47c38b588143016c4ed8f5f1716023457d800708e211ac5448b370f9a2d62046cb89011a18645c5408d811a2d6472a834517090236232808d1702016c4ed8b370616211472a86f51712040c5c2408d8bd20722043cc9f0e1e07f46d3408587463faa03bcac913fe058a039c2a502f101c64df88db01022502037c607076e33840ab80cb015901b6037868500d901be30c806d80de01b438088ac80df185c03687f10e0201b6038807308e6007c237806d0f2a0154037875701be046c3eb406f88e6007c037406d88e6007c3d4846908e6007c036805501c6046c3a7806f857208047e1406d80da198434d865700de039421b85b100aa097a037c1e90f3501b6037806d01c2050a039c08d114d01c60428071010e016c0508077193201cc03780c11cae1224432846510a5030638386b30dba395444e80c102761f6c23287d682770d143ea40c188e2) (ReplayFast.packedGroup 6 0x1c403280d28073009c0298d6501a21f1a013c23d004e14c404c80391bc208ec7ea8066813315e401c4027807208ec11f823d00b602640cc8c4b003206ac03381c308c2009c7ea409f987207ac71540998072014c014823b00b6015400181990032019c07c86871a1200042ad81db17da07a428d8d05009a342a03ec0031e12060a02fc053013d00e60298029047a08bc02d8055032e00e4408823d00b6014c02a8003015e017c34e81771d49017e38c87130c2605ba01cc54d032e00a40018099016e064401c805f032a05dc0be81450d3a0c0c0a7820300fa212205bc0031022065c75281951c6a05da057c0b701b6027204cc197044602640608c9c8133065c40887fb1d49014e02d805508e611bc02d800300a607242ac85bb00c603e45eb89c501de032c0d7406381323422029c46900a6018a03dc1eb17d9018e239846f00b6000c16d80f9013234240318d0103e2341426c8d070b4e0f540af81eb17da3bf40ed81d9000a33dc3968ce280c711bc02d80f9000611cc04c8d090666128c03d8d0503d22fb40ed81c306c6018a03dc47308de023c199805b08d20d9c1d6807b023e06ca04cc1e31a0207940f78bed1a0a02f40e1408980b61762001c1ff00b6000c2ec4073827a061a001c0dd1fc22f84252800309ba02e409b80530766119c021809919be005415c8151106e071422a818680a7347408f84c68007014c00183bc80a7347402c87c70986047a001c2c300b6037425282b902a22f847f081ff0cd604dc0298073008613642b3800308ce02240718c9c81131ff406780f480070374252813700a62f847f082c300e605c40ff84790572010c07382c300b63a9c16c8003013208a460c81e10a62156c2aa8197005202bc2708c17193901ce06e813700a6039c02d8be103fe033425282b902a2049c0448197102206540718ef500e505c668e82150f8d014e02d8be11fc211cc23489c500a6136431480991e5a05c20ffc0dd08da07fc23084a11fc20ae431481511ff620da0ffc1ff01be11bc07541ff80b63ec2088c1111aa507f630b816482fb05dc7c0817c83f707a471b41b188f206c42fe41f98022061a0f9c115037a023204bc343012d07c61a8809683df0d5c04b41eb86aa025a0f4c359012d07961ad809683c70d4c04b41df861a025a0ebc3f5012d07461a28096839711fc265413388fe04ca0e2c47f1d3d04d623f8134811b124c04641bf892a02320dec389011906d624c808c827b10a40464119827a046207dc57b01f5021617c808480eb15ec03a41af97c217920d5c4e5037d06a627281de834b1dbc04b40d78156035a0cdc3750351056606280970a6215044048196804f009c0158dd481cb2d3c07282cb00e501de123824500ed000e0018158832f000c67940af800602ba0c9c00310350646001898680e3000c03840d38006034a066c003019901460018050830b000c19c41838006090a0b7c0031f31051600184468287000c127412980062dc208cc00316c103d600189be81cb000c51640b78006265204ec003175d01de0018a0680e7000c540406580063ddc40d40619322000e0018ed080833eec046401188460232001c8d70082016c00884611f12000a008c041002211b4020801100c2118c02040618bee174c0208011028a02dc2fc87370d3201940c8805b00ed010603080f50081018646b86110c32010454a899300c204640d5819111561e842bc818506f23b440cc893901ca04a4046807302862cac04e827b1ad901863d085f703261cdc34c8619152a01847844041808222320b1c62116cd05162fa80410e99044e548808c808301040cd811302c60c642548183057e05120b1c183033605bc0c88197033608e429e81930e6e1c5427e8309012e11b411c853d03261cdc38a84f90b5e1a6402d8162833b0c4c046419b893e22ac0c987370e2a14f408981831da2065c378819117c20c620cbcc81022717d476a81830226235a0c1c1831d2d061e247808c83073b44207853d000e064c39b88590f41040e3cf808c8083016c30c8040811709d415a8a7a80a7025c303860508de347408183bd00b2014c045821f0f6d05fe183809682b32c7c53c8a2302b226fa089c5830946044a045c46f02fe1d6c02d80f9011506067138e23090236220bfca1f1cba001c3b7408b8bb2022a031c62900c608ac1e14177832a098a06ac0d5012d05c62398097002a042c3f640f79232238c07b88be82cb2ad43098ab6806b00d47db4161806a095a054c0350151054e01a8180828b00d47df4143806a2bb209dc0350b1104de01a8c02825f00d4690412d806a0bea091c03519a1046e01a8fc0822700d473d40f1806a061a074c0350c15039e02d805481b7065437040af83ca274a041cf050216109c2244073806a036c1054011802204640ea8ef300ae3b42008c03501ce046402d81130bea139446b81ab00220dec23084450be6153c63140118226046405788d70942016c07380e9034a15e40c281ab06f213948028191104a025c00883030a0a020c16380f1091a13741f381ef0a8a01cc34e86df0c220e7459540f18f3e13640cb40838af2139404140e98c1e03c2008c011062605fc0b840af8232209402d8113065602bc0c884e31cd2078a073c1130af2046c08c805b02de048c15c812d0a0a3784191900509521f140748151025e))) (q (q (ReplayFast.packedGroup 6 0x19bc0ed8ee6808f0064015802900060044773855906661034016c05b00dd00ae15c82e905de087c00c84ad05b100a63c98018804700640e485590b76401a00fc05b00062b2200ec1e917d9006e6d6865b1c0900462d380108027395400c401180320044009836700d61104222847108de05242068e77003620da009c013003a0064014846f12fe05ac464401d8026007400c8011088a11c400f846f00d6015403081d7021e008a00ec0130052011c01580df002f184c465401380320044181802908e2007c237806b002e001c2f587e11632147c2988d23008e0074009802c808f0064003806b08e200442228d05023e07a40868bec805b24bc46c87d911d5007600c8b190fc201ac23880111caa11141818029003e11bc015801d005a075c43c402d80322c640038011088a00a40358d051b5a047c06f81950ec500ae00c8471003e11bc5644017803239540088445005211c400f846f00aa005c2ac806300562b2406f887903ae38dc08081ba8057011c06f8021838e21e200bc01908e2007c02a806b00223954181802908de005c2988021005600b44f581d113a100b6016816b125d00b60a587fb01be23a2015cac91486052c5c7402382223412010c019002e17ec238801f00aa01ac0088e550882111421f8303005211bc00e887903ae041c6d6864f03a203dc469401d8a62015456480df1a0a1fec0eb833b0231005e00c8471003e015472a8011088a0c0c014846f00c6005c0bd80d510f2075c71b401780aa004c06a892f11d2052c46c401381be011a008c019005211c400f846f0046004c31481db03b23cfc0168607056e005c008819d033600ac80a88951bb20f0c07f801d00aa021a00ec01d00aa01a200ec01d0042033c4bf40699b1a32ac6d683251bd100764b1816b1175005e00c8023005a11bc2388013021a007c038806b003a0adc01481db1e7e154c0ec807308921094213813505da015431487ad00ee021c1128dd90342005c2068069014e0a6c1cc89050c3e242203bc8c5117222dc45f88c71186091427080f280e70064238801f002601ac237810d003a3fbc05282d9112901c600c80230bf60722016c0230026076c1774013803211c4237806b002600b420684a7010620da016c01908e2007c0374013803211c400f8029002601ac08f801908e2007c01480230b4e156438e8553088600ac237802d047e383403882e90c0e00bc03740718032008c2d380290aa611c400f802b0ab21c74795802d96060bb2011c019005211c400f87e11caa17f42de85bb0b4e008c1b182ed1e7e141c2248ea70e3a00ac1104023803217f42de8e550fc200a4238801f08de01ac11f80710fde043c0ea8fef065a00b40ce840d0046015403181111592037c06a887909a638ea038c01900e21f8479540718032169c2fe85bb0b7a39543f0802908e2007c17485210c0e1124283802b0e3a0872037c055034900a600c802905721f8412c4029803212a415c8471138a00a40cd80691fba18ca033ce2b03e238e2014c019138a0ae4238846f00de00a4138841480cb01940c04029803211c40148067034901be035813f023d019e00384c68053006425482b91d120064014847108de27140e1814900a60064238801f00a900a600c855300d617ec25482b9088a207421f8471003e271408f81c300ce00a40ab806f101d019e00c806b09520ae4222881d023e140c2fd843f08e2007c08381a31b0a0582014c029182901960f5818e80c3184c4c1405f837a15ec0f981bf0b820e0a02cc1bd17a5014e02981e503de30ca029c1fb186d014603d8d00807307ac70b402d82ea143a014c0f103b9009e071817c80332e5c76a800380b6014c40880390032128c013807100b6169c029806500aa000c03380770d3a1a5c34f87190d4618d40c98051005a00a427580610ef604147ba80e5018a138c0cb81251d4a060c165809d02b207ac228402d805a0182028c0030946118403e81bd00e500b601686a300ee1dec7ba80e503ce06f40fc40398032014c02c819300a6169c013862500be01c40c2803900b6014c02a802700063de434e86df07ce01c40328df500a200141cf812708c211b46498103202a12045f2811719090166013805300ca01c400c805b09ba12840da881100b2366c0c9407d80aa019c02ccc9d0d3e1bdc4574027804e0162038c05301d50196013806505d9019e03b825e80cb016c029881100ca014c013805900b60154001801905860b6403b822d044a097c34b86a9030603ac12d857b037a15ca032c02700ca0294176801905b10196029805b1022169c029805b00aa009c176805900060b6c04d8ea501d6061404080051946004c0b383eb1962167403e82370d3a1a340c686df07a60e7a01ccea501020612013c05b00a62044029805b00aa000c01c82451ef21a5c3518275004e014c02d805500ca184c45487c709860f94094810f020a3dd43068d5880cb009c11d805b00a6015445a809d0f4e1f1c26183e5021e050c2cd40398032064a013c02708c2014c64e803900a606140018053004e016c23380650df21a8402a807d102101960bf843c804f00e4013823f00ca019c25084dd08220f6c05580d7023e096430386ca80cf014c23c4065804e016c02a800308da155403280951a121fd408f4065807208fc11e805300b6131c04d8051193a) (ReplayFast.packedGroup 6 0x2fec00a8f7a8027043c001400d80d20132001c037004a039c014805b0026000c242801f00421b540e880228007000c02d8029002603e40108cff00c6330c10a815b001a07640e98ce3000234540b9806d1a15003602d80290026051a001c05b0052004c00180f90042039c0318cc3106e18a400281d903b6074c6718cf7001a0002001c485009e0b2400180e10021004e01080130076010402d800b106d0106009803b0096014c26c8021003e00a402d88370366017404280cb008207940c7403b804a008400984a50052016c01d804b009a06942dd8035008a20dc20386ab04390116803850b0a0e336c3038fda80770094009802b0076136400f80210052039c051851503d62ffc227804501822ccc3098300808b058c02c403b804200b2009c05b00aa004a00dc0210c5200a402d8367176a006a009c03b00260084314802900b60d9c0e180091d4e07bc70f800b0056006e00d83328077008400f80ad004b00a400f80211d71004e0108029003e00ec00981db0362009400480ad01290096010801f0052076c0d880bb1fde073c01d84a5008a020401280890241004e01d80210052007c00984d918ca048404c81a900fe353c2278e26802700ec0108629094a00a402d80090116004c7f784db080e029406581a7162e0afc0fa81a90256158404380670106062c6ff408b804218a4537808a812b07c470b408b804218a401d801f0eb605340908de50732022a01cc039185901e65ff8c3518520b84227805880a7008402940498092003c03c40618c420182045c08b012a2892046c98502462c8a03fc07f0182023202bc0c102fe015a001c003018d022e001808a815b000c1f040ab80061a2200cc1090031029e3f080188143000c21a409d800603b204dc0031c0502660018670812f000c510409580060ad2049cb190031024636c8018811b000c4a6408980062132041c003128502060018c6c80ff000c4fd407d8006254a03bcfc5003101ce00182c080e311ac00c406f8bd60062034c5e90031018600188f280b3000c0b2405780062aa2026c5fd0031011615f812302ae03a40488db8807b181c6e0403b80060b4a018c57b00b1006e537889b0092023c80686070f7a3e12005c0ad176a00642fd84ff0235002600d805b00aa002c619811d0f86341400481a4803700642ae805b00aa002c6198377023a1f0c0048d0480170064001800b08e62012005c0190006016c02a801b022234140228fef0c521fbc0528cab1c0a00c423784db080e03e406584a51b1a02d415f82d503ea386c0058de88063016c02a801b0222341402287ef1c0a18a465580311aa611d42228e25007a00ec0e981d9000236b40b981b904660bcc04b8189036d00ee02d805500360444682803108ea111471281e31c6d00c600c806b08d211ac773801900b6015400d81111a0a011423587ef1c0a18a4655806b09b6030c2348d5303a6076401880011b5a38940b981b900760bcc04b818902f1006e00c805b00aa011c682804d00d617a4234846b012618a40b5816d195617f40ec81db0035013600c800300b601540238d05009a015c239809302da2104071880280af013402d8055008e34147fd8629029a1762026c01908de11c408680fd021d011e06484db00d63c1201bc003100900be0018826805311bc00c4023800607f2010c4730031007e2348018802f000c0cf40119082000e00c801f0046038c010855d0052016c00880f900aa342400180130b4616542d08cf71a16341411d804c8007000c0148011002e00dc0b58910802f005c00183ff003200bc0108011003e01fc001815d16bd00be00c802900b6008402a801f01c601fc00b88e90c72246a010c003005200bc0108019000600447738559101a00440018b9b0182004402d8029005e166421e86f90d42007c00b80551b360e04502402f8c260064011800300223b9c2ac802900b612140178047101900be00180130c3e2e52011c01100062e6a00bc01900b600a400880f9095a005c00380231a0a00bc0eb800308ea112c58c816b00c100be00c80070052004458c84ad0006007c01b88790d8a0e04060880c804700440148088802f000c014840d00460eac00b825916020adc17680fb19f5005e00c840d004605241d583a3075e001c3f08799005e33ec00b889709fe2f4a00bc2ed00520044047900d0262376400b402f803200a4206802307561e6407d40178052016c008808f201a3dcc69187ad010e005a011c019081a00a401180bd082a02c401782ef04b2076c3f0402f856e09ba011c0191caa00640378069004617ac12c8607005e02fc02b4023804601a620680290c120e9408a8f3f04b204cc1ec800700c9008e20680290046181c1b183a704b20f6400380d900a30194046402380521034011806f078200bc1ed8be3014a02fc2b0889500a206f200bc0171191014616c82ef0b4e072c038812d00e6006400385fd039a00042d38029003e016c00881530d5601a4028887900ee0aa428d813880ef18544654073802207740f6845f08e901c62e080a1063501be206802900b60ec419e80b91cda0364046805500c901a63b581eb0e65018600c801f00b60044475892f1222246c123807f0182329a023c0c11a6d010e2ae80188057156400c402985720bbc11e8019005600a415c82ef0022011c02180bb1fde)) (q (ReplayFast.packedGroup 5 0x8400180930052003419980110122001c68080c102fe278400281f11646161c00481411a150036000803700b6128c00680730275003600180370122029c00781d3002a0a4400b800c802b0084314801f00b6011c7fd814c801b00dc0018093001e006c0108629094604ec2bd800d007a0b346328015038a0532007c03709460e4c00080110006007c037851f0042001c00c830303be04ec2bd82eb007e0694011801d07ae003c52f809b0ae638bc66f802b1ff6009a015c003000e008405381eb089a2ffc6128bdd039a056c449872a801f000c003803700420c0c26c8001003e00e400781eb1fc6027403c400f806e008426c801f1ff6003c66f80279e0a0532011c0370006024400f80170b2607041488077021500760018007013d006600c8613006e000c04880010022024c02d802f0726007c001800700b60074046897313161384071894f197a06b434b401d8006029c298800701c600743fd8b9c803b000c0038027012d006600080110006024c048800700b600645d58ba51326009c4f940198002004400180910032038c01b800301220064049801f003a263c4bb8867131100760018037012602440538531003e008400387fb05c5006601b801f0042016c4f781d113a9003600080750af600dc25180030122007c0de803100be1fa42e18ffb0019000601b8035005600440018037012600a4010800700b603e4242800106663404002c0c104c900060018037005200ac02d848501f2004400f806f0a3e024c0538021000e0e4c251858300023404047802317da007400484d918ba00646838837000a340c7fd82f70f5a02cc66b402b83ee00dc014805b005600b42c185d7006e0044001802d0042007c25180010052024c1c9805b01f201bc28f80a7000e3404047802317da007400484d918ba341c019800507aa057c395402386ce0122000c05b000600a407c8093014e008400380c10ec201ec31481db03b2074c0118000805b00dc00180110126008401680c102fe015c0b48906805b00dc0108003012600a4199805b01f2001c2eb8d00805700d401b40259642074458e4011806e00a4008400b8006008400f80a700b6002c78281eb0145004e001805b014e0084003862903b607640e980870002004c02380238006001c13a8cf702aa001200bc0ab1a29004e001806f18a604bc148400f8006001c028400d800601bc0e082968007003c00180130cd61164038801f00d6003402d8f7b0c9a023c016840d01ce044c03283a901520534050400f802601a4015804c801b000c087800d000619ac02d8047001e010c087801f029a005c011800900aa075c3d680608047) (ReplayFast.packedGroup 2 0x18037003e008404880110002003400480050016030400382bd12c9001e01080030122029c298801f000e016c3fd89b903a226ea005c005006e000c0488021003e024c0068024800b000c01b809300020024002800d004200a41998011000e05fc03e8013001630ba004c01100b6038c0174005806e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24907 : (runProg 6 (evenMask 217) (s24907,get4 s24907 0) p24907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h23 h35 h64 h76 h79 h80 h84 h92 h93 h99 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24907 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4474,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5425 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,Z6755,Z2058,Z2058⟩,⟨(R u126 Z3205 126),(R Z7689 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z267,Z4667,Z267,Z267⟩,⟨Z1364,(R Z5549 u93 93),Z1364,Z1364⟩,⟨Z2310,Z6911,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R u12 Z496 12),Z5000,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1706 u99 99),(R Z5692 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2596,(R Z7129 u92 92),Z2596,Z2596⟩,Z3733⟩,⟨⟨(R u65 Z845 65),Z5296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R Z5827 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2816 126),Z7329,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1165 71),Z5454,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z6815,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7740 u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4706 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u12 Z1400 12),Z5593,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u126 Z2386 126),Z6976,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩,⟨⟨(R u12 Z560 12),Z5029,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨Z2652,(R Z7178 u92 92),Z2652,Z2652⟩,Z3795⟩,⟨⟨(R u84 Z901 84),Z5322,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5856 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2895 64),Z7498,(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1232 u120 120),Z5489,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2173 108),Z6853,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3372,Z7774,Z3372,Z3372⟩⟩,⟨⟨(R Z386 u80 80),Z4929,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1547 u93 93),(R Z5631 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2429,Z7042,Z2429,Z2429⟩,Z3633⟩,⟨⟨(R u16 Z663 16),Z5206,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u35 Z1770 35),Z5777,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2678,Z7232,Z2678,Z2678⟩,Z3875⟩,⟨⟨(R u84 Z948 84),(R Z5372 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1975,(R Z6362 u92 92),Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z7585,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4343⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4610 u120 120),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5516 u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z6889,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3454⟩,⟨⟨(R u12 Z453 12),Z4956,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u16 Z1614 16),(R Z5662 u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2509 57),Z7065,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨(R u7 Z716 7),Z5259,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1837,Z5800,Z1837,Z1837⟩,⟨(R u117 Z2746 117),Z7263,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z4096⟩,⟨⟨(R u84 Z1019 84),(R Z5402 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2018 71),Z6725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7631,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4480,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,Z5431,Z1107,Z1107⟩,⟨Z2071,Z6761,Z2071,Z2071⟩,⟨(R u126 Z3209 126),(R Z7695 u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4672 u127 127),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1384,(R (R Z5565 u93 93) u127 127),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6919,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3533⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5009 u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1724,(R Z5697 u127 127),Z1724,Z1724⟩,⟨Z2608,(R Z7135 u92 92),Z2608,Z2608⟩,Z3750⟩,⟨⟨(R u65 Z853 65),(R Z5302 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),(R (R Z5836 u120 120) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2831,(R Z7354 u92 92),Z2831,Z2831⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4516,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),Z5468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R Z6829 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,(R Z7746 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z325 71),(R Z4724 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1407,Z5602,Z1407,Z1407⟩,⟨(R u126 Z2393 126),(R Z6995 u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩,⟨⟨Z609,(R Z5039 u120 120),Z609,Z609⟩,⟨Z1752,(R Z5750 u120 120),Z1752,Z1752⟩,⟨(R Z2662 u99 99),Z7203,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3823⟩,⟨⟨(R u84 Z905 84),Z5343,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,(R Z5866 u120 120),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z7516,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4578 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1248 57),(R Z5496 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6860,Z2187,Z2187⟩,⟨Z3380,Z7785,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),(R Z4934 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R Z5637 u127 127),Z1560,Z1560⟩,⟨(R (R Z2450 u79 79) u127 127),Z7048,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3644⟩,⟨⟨Z695,(R Z5219 u120 120),Z695,Z695⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5782 u127 127),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R Z2690 u20 20),Z7242,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4059⟩,⟨⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z6562 u92 92),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7592 u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4350⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4623,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1331,(R Z5525 u93 93),Z1331,Z1331⟩,⟨(R u108 Z2274 108),Z6893,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3472⟩,⟨⟨Z473,(R Z4963 u120 120),Z473,Z473⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5671 u127 127),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2542 121),(R Z7097 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5267 u127 127),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u108 Z1858 108),Z5805,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u117 Z2758 117),Z7269,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4119 u127 127)⟩,⟨⟨Z1028,(R Z5407 u127 127),Z1028,Z1028⟩,⟨Z2031,Z6732,Z2031,Z2031⟩,⟨(R u121 Z3047 121),(R Z7647 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1123,Z5435,Z1123,Z1123⟩,⟨(R Z2079 u120 120),Z6773,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7721,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z290,Z4687,Z290,Z290⟩,⟨(R Z1388 u92 92),(R (R Z5580 u93 93) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2344 u125 125),Z6924,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3547⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z5018 u120 120),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1730,(R Z5705 u120 120),Z1730,Z1730⟩,⟨Z2613,Z7147,Z2613,Z2613⟩,Z3763⟩,⟨⟨Z864,(R Z5310 u120 120),Z864,Z864⟩,⟨Z1919,Z5841,Z1919,Z1919⟩,⟨(R u117 Z2864 117),(R Z7360 u92 92),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4271⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4543 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5475,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2128 121),(R Z6842 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R Z7757 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z332 71),(R Z4730 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5617,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,(R Z7000 u92 92),Z2404,Z2404⟩,Z3595⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5046 u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1758,(R Z5758 u120 120),Z1758,Z1758⟩,⟨Z2666,Z7212,Z2666,Z2666⟩,Z3840⟩,⟨⟨Z915,(R Z5351 u127 127),Z915,Z915⟩,⟨Z1965,(R Z5990 u92 92),Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R Z7529 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4586 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1271 121),(R Z5506 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),Z6872,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,Z7836,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),Z4940,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1584,(R Z5646 u127 127),Z1584,Z1584⟩,⟨Z2454,Z7054,Z2454,Z2454⟩,Z3651⟩,⟨⟨(R Z701 u80 80),(R (R Z5234 u93 93) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u35 Z1819 35),Z5789,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2700,(R Z7251 u92 92),Z2700,Z2700⟩,(R Z4068 u93 93)⟩,⟨⟨(R u84 Z1003 84),(R Z5387 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1992 7),Z6710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7599,Z3018,Z3018⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1339,(R (R Z5531 u93 93) u127 127),Z1339,Z1339⟩,⟨(R u108 Z2282 108),Z6899,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3500⟩,⟨⟨Z485,Z4982,Z485,Z485⟩,⟨Z1659,(R Z5677 u120 120),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7110,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3708⟩,⟨⟨Z811,Z5277,Z811,Z811⟩,⟨(R u108 Z1862 108),(R Z5814 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7284,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4211⟩,⟨⟨(R (R Z1049 u23 23) u53 53),(R Z5415 u120 120),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z2042,Z6740,Z2042,Z2042⟩,⟨(R u121 Z3060 121),Z7654,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4459 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4502 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z5441,Z1128,Z1128⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7735 u92 92),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z296,(R Z4692 u127 127),Z296,Z296⟩,⟨(R Z1392 u92 92),Z5587,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2377 126),Z6963,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3564⟩,⟨⟨(R u16 (R u12 Z552 12) 16),Z5023,(R u16 (R u12 Z552 12) 16),(R u16 (R u12 Z552 12) 16)⟩,⟨Z1736,(R Z5714 u120 120),Z1736,Z1736⟩,⟨(R u35 Z2629 35),Z7162,(R u35 Z2629 35),(R u35 Z2629 35)⟩,Z3780⟩,⟨⟨(R Z888 u20 20),Z5317,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1931,(R (R Z5851 u120 120) u127 127),Z1931,Z1931⟩,⟨Z2885,Z7385,Z2885,Z2885⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4551 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5480 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6847 u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z7762 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),Z4922,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1542 126),Z5625,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z7024,Z2423,Z2423⟩,Z3610⟩,⟨⟨Z652,(R (R Z5055 u120 120) u127 127),Z652,Z652⟩,⟨Z1762,(R Z5771 u120 120),Z1762,Z1762⟩,⟨Z2671,Z7224,Z2671,Z2671⟩,Z3861⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5364,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨(R u121 Z2953 121),Z7572,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4594,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1288,(R Z5510 u93 93),Z1288,Z1288⟩,⟨(R u108 Z2222 108),Z6884,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3441⟩,⟨⟨(R u65 Z431 65),(R Z4949 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5656,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2485 108),Z7059,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3670⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5248,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u35 Z1825 35),(R Z5795 u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u84 Z2707 84),(R Z7256 u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4084⟩,⟨⟨(R u84 Z1012 84),(R Z5394 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z7620,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4654,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1346,(R Z5540 u93 93),Z1346,Z1346⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6905,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3517⟩,⟨⟨(R Z489 u76 76),(R Z4990 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1692 65),Z5682,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7120,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3715⟩,⟨⟨(R u1 Z825 1),(R Z5289 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7314,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4227⟩,⟨⟨Z1077,(R Z5420 u93 93),Z1077,Z1077⟩,⟨(R Z2053 u8 8),Z6746,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7675,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,(R Z4467 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4475,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5426 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2061,Z6756,Z2061,Z2061⟩,⟨(R u126 Z3206 126),(R Z7691 u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z268 u8 8),Z4668,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1365,(R (R Z5550 u93 93) u127 127),Z1365,Z1365⟩,⟨Z2313,Z6912,Z2313,Z2313⟩,Z3527⟩,⟨⟨(R u12 Z499 12),(R Z5001 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨Z2598,(R Z7131 u92 92),Z2598,Z2598⟩,Z3737⟩,⟨⟨(R u65 Z847 65),(R Z5297 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5829 u120 120),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z7333 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4510 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),Z5462,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7742 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4707 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1401,(R Z5595 u120 120),Z1401,Z1401⟩,⟨(R u126 Z2388 126),(R Z6982 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3572⟩,⟨⟨(R u16 (R u12 Z563 12) 16),Z5030,(R u16 (R u12 Z563 12) 16),(R u16 (R u12 Z563 12) 16)⟩,⟨Z1746,(R Z5740 u120 120),Z1746,Z1746⟩,⟨Z2657,Z7179,Z2657,Z2657⟩,Z3799⟩,⟨⟨(R u84 Z902 84),(R Z5324 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1951,(R Z5860 u120 120),Z1951,Z1951⟩,⟨(R u64 Z2896 64),(R Z7502 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,(R Z5491 u120 120),Z1235,Z1235⟩,⟨(R u108 Z2175 108),Z6854,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3373,Z7775,Z3373,Z3373⟩⟩,⟨⟨Z387,Z4930,Z387,Z387⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨Z2432,(R Z7043 u92 92),Z2432,Z2432⟩,Z3635⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5208 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u35 Z1771 35),(R Z5778 u127 127),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2680,Z7235,Z2680,Z2680⟩,Z3881⟩,⟨⟨(R u84 Z950 84),Z5376,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1976,(R Z6410 u92 92),Z1976,Z1976⟩,⟨(R u121 Z2962 121),(R Z7588 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4618 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5519 u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2270 108),Z6890,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3456⟩,⟨⟨(R u12 Z456 12),Z4957,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u16 Z1623 16),Z5666,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u121 Z2535 121),(R Z7085 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3679⟩,⟨⟨(R u7 Z719 7),Z5261,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1844 u44 44),(R Z5801 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2748 117),Z7264,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4100⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5403,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2019 71),Z6726,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7633 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4411 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4486,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨Z2074,Z6762,Z2074,Z2074⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7696 u92 92),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z286,(R Z4682 u120 120),Z286,Z286⟩,⟨Z1385,(R (R Z5569 u93 93) u120 120),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),Z6920,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3534⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5013,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1726,(R Z5699 u120 120),Z1726,Z1726⟩,⟨Z2610,(R Z7136 u92 92),Z2610,Z2610⟩,Z3753⟩,⟨⟨(R u65 Z854 65),(R Z5304 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),(R Z5837 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2848 u23 23) u53 53),(R Z7356 u92 92),(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4520,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),(R Z5470 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z6833,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,(R Z7747 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4726 u120 120) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u12 Z1410 12),(R Z5607 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2394 126),(R Z6996 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3591⟩,⟨⟨Z620,(R Z5041 u127 127),Z620,Z620⟩,⟨Z1755,(R (R Z5751 u120 120) u127 127),Z1755,Z1755⟩,⟨(R Z2663 u99 99),Z7204,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3824⟩,⟨⟨(R u84 Z906 84),Z5344,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1961,(R (R Z5867 u120 120) u127 127),Z1961,Z1961⟩,⟨(R u57 Z2941 57),(R Z7525 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4580 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1251 57),(R Z5498 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,Z6861,Z2189,Z2189⟩,⟨Z3382,Z7789,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R Z4936 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z5640 u120 120),Z1566,Z1566⟩,⟨(R (R Z2451 u79 79) u127 127),Z7050,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3645⟩,⟨⟨Z696,(R Z5221 u127 127),Z696,Z696⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5786 u120 120),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2691 u20 20),Z7245,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4060⟩,⟨⟨(R u84 Z999 84),(R Z5381 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z6622,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7594 u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨Z194,Z4624,Z194,Z194⟩,⟨(R Z1336 u92 92),(R Z5526 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2276 108),Z6895,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3489⟩,⟨⟨Z476,(R (R Z4976 u93 93) u120 120),Z476,Z476⟩,⟨(R (R Z1656 u80 80) u128 128),Z5672,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7099,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3694⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5274 u120 120),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u108 Z1859 108),(R Z5806 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u117 Z2761 117),Z7270,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z1044 u23 23),(R Z5409 u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2033,Z6735,Z2033,Z2033⟩,⟨(R u121 Z3048 121),(R Z7649 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,Z5437,Z1124,Z1124⟩,⟨(R Z2080 u120 120),Z6776,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7722,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z293,Z4688,Z293,Z293⟩,⟨(R Z1389 u92 92),(R (R Z5584 u93 93) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2345 u125 125),Z6926,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3550⟩,⟨⟨(R u12 Z548 12),Z5019,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1732,(R (R Z5706 u120 120) u127 127),Z1732,Z1732⟩,⟨(R u35 Z2619 35),Z7149,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3775⟩,⟨⟨Z873,(R (R Z5311 u120 120) u127 127),Z873,Z873⟩,⟨Z1924,(R Z5842 u127 127),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),Z7364,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4544 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5476,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2136,(R Z6843 u92 92),Z2136,Z2136⟩,⟨Z3328,(R Z7758 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4731 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5620,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z7001,Z2407,Z2407⟩,Z3596⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5048 u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1759,(R Z5760 u127 127),Z1759,Z1759⟩,⟨Z2667,(R Z7217 u92 92),Z2667,Z2667⟩,Z3841⟩,⟨⟨Z917,Z5357,Z917,Z917⟩,⟨Z1966,Z6022,Z1966,Z1966⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7533,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4587 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),(R (R Z5507 u120 120) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2216 108),Z6875,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3388,Z7846,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),Z4943,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5650 u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u16 Z2463 16),Z7055,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3653⟩,⟨⟨(R Z702 u80 80),(R Z5244 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u35 Z1821 35),Z5791,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u84 Z2701 84),(R Z7252 u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4074⟩,⟨⟨(R u84 Z1006 84),Z5388,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z7602,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4650,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1340 u92 92),(R Z5532 u93 93),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2285 108),Z6900,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3501⟩,⟨⟨Z486,Z4984,Z486,Z486⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5679 u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2560,Z7112,Z2560,Z2560⟩,Z3710⟩,⟨⟨(R u1 Z814 1),(R Z5282 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1863,(R (R Z5815 u120 120) u127 127),Z1863,Z1863⟩,⟨(R (R u117 Z2769 117) u125 125),Z7285,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4216⟩,⟨⟨(R u117 Z1062 117),(R (R Z5416 u120 120) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,Z6742,Z2044,Z2044⟩,⟨(R Z3069 u127 127),Z7661,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4504 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),(R Z5451 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z6808 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7736 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z297,(R Z4698 u120 120),Z297,Z297⟩,⟨Z1395,Z5588,Z1395,Z1395⟩,⟨(R u126 Z2380 126),Z6965,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3566⟩,⟨⟨(R u12 Z554 12),(R Z5026 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1739,Z5715,Z1739,Z1739⟩,⟨(R u35 Z2632 35),Z7171,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3782⟩,⟨⟨(R u84 Z892 84),Z5318,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1937,(R Z5852 u127 127),Z1937,Z1937⟩,⟨(R u64 Z2886 64),Z7386,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4279⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4556,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1213 84),Z5481,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6848,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7766 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),Z4926,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1544 126),Z5627,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2425,Z7037,Z2425,Z2425⟩,Z3611⟩,⟨⟨(R u16 Z653 16),(R Z5056 u127 127),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1763,(R Z5773 u127 127),Z1763,Z1763⟩,⟨Z2672,Z7225,Z2672,Z2672⟩,Z3864⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5368,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1972,(R Z6130 u92 92),Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z7575,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4595,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1302,(R Z5511 u93 93),Z1302,Z1302⟩,⟨(R u108 Z2225 108),Z6885,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3443⟩,⟨⟨Z436,Z4950,Z436,Z436⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,⟨(R u108 Z2491 108),Z7060,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3672⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5255 u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u35 Z1828 35),Z5796,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u84 Z2708 84),Z7259,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4088⟩,⟨⟨(R u84 Z1015 84),(R Z5396 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2007 71),Z6720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z7621,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4662 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1347,(R (R Z5541 u93 93) u127 127),Z1347,Z1347⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6906,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3519⟩,⟨⟨(R Z490 u76 76),Z4992,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5686 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7122,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3716⟩,⟨⟨(R u1 Z827 1),(R Z5291 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1873,(R Z5820 u120 120),Z1873,Z1873⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7318,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4228⟩,⟨⟨Z1079,(R Z5421 u93 93),Z1079,Z1079⟩,⟨(R Z2055 u8 8),Z6748,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u108 Z3105 108),Z7676,(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4476,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R (R Z5428 u93 93) u120 120),Z1103,Z1103⟩,⟨Z2067,Z6758,Z2067,Z2067⟩,⟨(R u126 Z3207 126),(R Z7692 u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4670 u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1378,(R (R Z5558 u93 93) u127 127),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z6914,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R u12 Z503 12),Z5005,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1720,(R Z5695 u120 120),Z1720,Z1720⟩,⟨Z2602,(R Z7132 u92 92),Z2602,Z2602⟩,Z3739⟩,⟨⟨(R u65 Z849 65),(R Z5300 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R Z5831 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4512 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),(R Z5463 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z6819 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7743 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),(R Z4722 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u12 Z1404 12),(R Z5597 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2390 126),Z6986,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3574⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z5031,(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨Z1749,Z5741,Z1749,Z1749⟩,⟨(R Z2660 u99 99),Z7182,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3818⟩,⟨⟨(R u84 Z903 84),(R Z5330 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1952,(R (R Z5861 u120 120) u127 127),Z1952,Z1952⟩,⟨Z2897,Z7506,Z2897,Z2897⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1239 57),(R Z5493 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),Z6857,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z392 1),Z4931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R Z5635 u120 120),Z1554,Z1554⟩,⟨Z2438,Z7044,Z2438,Z2438⟩,Z3641⟩,⟨⟨Z683,Z5209,Z683,Z683⟩,⟨(R u35 Z1773 35),(R Z5780 u120 120),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2683,(R Z7238 u92 92),Z2683,Z2683⟩,Z3927⟩,⟨⟨(R u84 Z952 84),Z5377,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z6538 u92 92),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7589 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4346⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4619 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1319,(R Z5521 u93 93),Z1319,Z1319⟩,⟨(R u108 Z2271 108),(R Z6891 u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3469⟩,⟨⟨Z459,Z4958,Z459,Z459⟩,⟨Z1634,(R Z5669 u120 120),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7087,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3689⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z1855 108),Z5802,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u117 Z2751 117),Z7266,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4112 u120 120)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5405 u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2023 71),Z6728,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z7637,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4412 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4487,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1116,Z5433,Z1116,Z1116⟩,⟨(R Z2077 u120 120),Z6763,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 Z3220 64),Z7699,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z287,(R Z4683 u120 120),Z287,Z287⟩,⟨Z1386,(R (R Z5571 u93 93) u127 127),Z1386,Z1386⟩,⟨Z2336,(R Z6922 u92 92),Z2336,Z2336⟩,Z3545⟩,⟨⟨(R Z543 u76 76),Z5015,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1727,Z5700,Z1727,Z1727⟩,⟨Z2611,Z7137,Z2611,Z2611⟩,Z3754⟩,⟨⟨(R u65 Z856 65),Z5305,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),Z5838,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2850 u23 23),(R Z7357 u92 92),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4527,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),Z5471,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z6839 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,(R Z7754 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4727 u120 120) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u12 Z1413 12),(R Z5614 u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2401,(R Z6998 u92 92),Z2401,Z2401⟩,Z3593⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨Z1756,(R Z5752 u127 127),Z1756,Z1756⟩,⟨(R Z2664 u99 99),(R Z7205 u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3830⟩,⟨⟨Z909,Z5347,Z909,Z909⟩,⟨Z1962,(R Z5868 u127 127),Z1962,Z1962⟩,⟨(R u57 Z2945 57),(R Z7526 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1265 121),(R Z5500 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u35 Z2200 35),Z6869,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3384,Z7810,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),Z4937,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u23 23),(R Z5642 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7051,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3647⟩,⟨⟨(R Z699 u80 80),(R Z5222 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5787 u120 120) u127 127),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2694,(R Z7248 u92 92),Z2694,Z2694⟩,Z4064⟩,⟨⟨(R u84 Z1000 84),Z5382,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1987 7),Z6666,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7595 u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4640 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1337 u92 92),(R (R Z5529 u93 93) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2279 108),Z6896,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3495⟩,⟨⟨Z483,Z4979,Z483,Z483⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5673,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2548 121),Z7101,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5275,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1860,(R Z5808 u120 120),Z1860,Z1860⟩,⟨(R u117 Z2764 117),Z7278,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4196⟩,⟨⟨(R (R Z1046 u23 23) u53 53),Z5410,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z2038,(R Z6738 u92 92),Z2038,Z2038⟩,⟨(R u121 Z3058 121),(R Z7650 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4494,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,Z5438,Z1125,Z1125⟩,⟨(R Z2081 u120 120),Z6777,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7724,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z294,(R Z4690 u127 127),Z294,Z294⟩,⟨(R Z1390 u92 92),(R (R (R Z5585 u93 93) u120 120) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2346 u125 125),(R Z6949 u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3551⟩,⟨⟨(R u12 Z549 12),(R Z5020 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1734,(R Z5707 u127 127),Z1734,Z1734⟩,⟨Z2620,Z7158,Z2620,Z2620⟩,Z3776⟩,⟨⟨Z882,(R Z5312 u127 127),Z882,Z882⟩,⟨Z1925,(R Z5846 u127 127),Z1925,Z1925⟩,⟨(R u64 Z2883 64),Z7372,(R u64 Z2883 64),(R u64 Z2883 64)⟩,Z4275⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5478 u120 120),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6845 u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R Z7760 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z361 71),(R Z4732 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1539 126),(R Z5622 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2409,Z7003,Z2409,Z2409⟩,Z3608⟩,⟨⟨(R Z650 u93 93),(R Z5050 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1760,(R Z5765 u120 120),Z1760,Z1760⟩,⟨Z2668,Z7219,Z2668,Z2668⟩,Z3854⟩,⟨⟨Z932,(R Z5360 u120 120),Z932,Z932⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨(R u121 Z2949 121),Z7558,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),(R Z5508 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2219 108),Z6876,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3390,Z7852,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5651 u120 120) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u64 (R u16 Z2464 16) 64),Z7056,(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,Z3661⟩,⟨⟨Z703,(R Z5246 u127 127),Z703,Z703⟩,⟨(R u35 Z1822 35),(R Z5793 u120 120),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u84 Z2702 84),(R Z7254 u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4076⟩,⟨⟨(R u84 Z1008 84),(R Z5389 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6715,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u57 Z3020 57),Z7603,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4651,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z5533 u93 93),Z1341,Z1341⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6901,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3503⟩,⟨⟨(R Z487 u76 76),Z4985,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z7115,Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u1 Z817 1),Z5283,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1864 108),(R Z5816 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7290,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4220⟩,⟨⟨(R Z1070 u93 93),(R Z5417 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2047,Z6743,Z2047,Z2047⟩,⟨Z3071,Z7662,Z3071,Z3071⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1161 71),Z5452,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7738 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z298,(R Z4699 u120 120),Z298,Z298⟩,⟨(R u12 Z1397 12),Z5590,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2382 126),Z6968,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3568⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z5027,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1741,Z5719,Z1741,Z1741⟩,⟨Z2635,Z7174,Z2635,Z2635⟩,Z3783⟩,⟨⟨(R u84 Z894 84),Z5320,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5854 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),(R Z7491 u92 92),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4283⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4559,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1219 84),(R Z5485 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6850,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3357,(R Z7768 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z367 71),Z4927,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1545 126),(R Z5629 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2426,Z7040,Z2426,Z2426⟩,Z3613⟩,⟨⟨(R u16 Z654 16),Z5198,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1764,Z5774,Z1764,Z1764⟩,⟨Z2674,Z7227,Z2674,Z2674⟩,Z3866⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5370 u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1973,Z6150,Z1973,Z1973⟩,⟨(R u121 Z2956 121),(R Z7578 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4596,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5512 u93 93),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2234,Z6887,Z2234,Z2234⟩,Z3446⟩,⟨⟨Z440,(R Z4951 u127 127),Z440,Z440⟩,⟨Z1611,(R Z5660 u120 120),Z1611,Z1611⟩,⟨(R (R Z2504 u80 80) u128 128),Z7062,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3674⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5257 u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1830,Z5797,Z1830,Z1830⟩,⟨(R u84 Z2712 84),Z7260,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4091⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5400 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2012 71),(R Z6721 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z7622,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4663 u120 120),Z247,Z247⟩,⟨Z1349,(R Z5542 u93 93),Z1349,Z1349⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6907 u92 92),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3521⟩,⟨⟨Z491,Z4996,Z491,Z491⟩,⟨(R u65 Z1695 65),Z5687,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7125,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R u65 Z840 65),Z5293,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z5822 u127 127),Z1893,Z1893⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7322 u92 92),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4243 u120 120)⟩,⟨⟨Z1082,(R Z5422 u93 93),Z1082,Z1082⟩,⟨(R Z2056 u8 8),Z6751,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7679,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z4471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4478,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R Z5429 u93 93),Z1105,Z1105⟩,⟨Z2069,Z6759,Z2069,Z2069⟩,⟨(R u126 Z3208 126),(R Z7694 u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4671 u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1379,(R (R Z5563 u93 93) u120 120),Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),Z6918,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3531⟩,⟨⟨Z535,Z5006,Z535,Z535⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨Z2607,(R Z7134 u92 92),Z2607,Z2607⟩,Z3741⟩,⟨⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R Z5835 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2830,Z7347,Z2830,Z2830⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),Z5465,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R Z7745 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),(R Z4723 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u12 Z1406 12),Z5598,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u126 Z2391 126),(R Z6993 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3575⟩,⟨⟨Z599,(R Z5033 u120 120),Z599,Z599⟩,⟨Z1750,(R Z5742 u127 127),Z1750,Z1750⟩,⟨Z2661,Z7185,Z2661,Z2661⟩,Z3821⟩,⟨⟨(R u84 Z904 84),Z5340,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1953,(R Z5862 u127 127),Z1953,Z1953⟩,⟨(R u57 Z2939 57),(R Z7512 u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1242 57),Z5494,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z6858,Z2180,Z2180⟩,⟨Z3378,Z7784,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),Z4932,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,Z5636,Z1557,Z1557⟩,⟨(R Z2449 u79 79),Z7045,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3642⟩,⟨⟨Z684,Z5217,Z684,Z684⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5781,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R Z2689 u20 20),Z7239,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4056⟩,⟨⟨Z969,(R Z5379 u120 120),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z6550 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7591 u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4348⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4620 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1322,(R Z5522 u93 93),Z1322,Z1322⟩,⟨(R u108 Z2273 108),Z6892,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3470⟩,⟨⟨Z472,Z4960,Z472,Z472⟩,⟨(R (R Z1654 u92 92) u128 128),Z5670,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u121 Z2541 121),Z7089,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z5265 u120 120),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1857,(R Z5804 u120 120),Z1857,Z1857⟩,⟨(R u117 Z2757 117),Z7267,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4116⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z5406,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2030,Z6731,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z7646 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4490,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1118,Z5434,Z1118,Z1118⟩,⟨Z2078,(R Z6769 u92 92),Z2078,Z2078⟩,⟨Z3231,Z7720,Z3231,Z3231⟩⟩,⟨⟨Z288,(R Z4684 u120 120),Z288,Z288⟩,⟨Z1387,(R (R Z5576 u93 93) u127 127),Z1387,Z1387⟩,⟨(R Z2342 u125 125),Z6923,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3546⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5016,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1729,(R Z5701 u127 127),Z1729,Z1729⟩,⟨Z2612,Z7139,Z2612,Z2612⟩,Z3756⟩,⟨⟨Z859,(R Z5306 u127 127),Z859,Z859⟩,⟨(R u117 Z1914 117),(R Z5840 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),(R Z7359 u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4267⟩⟩,⟨⟨⟨Z35,Z4528,Z35,Z35⟩,⟨Z1182,(R Z5472 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6840 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7756 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4728 u120 120) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,(R Z5616 u127 127),Z1461,Z1461⟩,⟨Z2402,(R Z6999 u92 92),Z2402,Z2402⟩,Z3594⟩,⟨⟨Z632,(R Z5044 u120 120),Z632,Z632⟩,⟨Z1757,Z5753,Z1757,Z1757⟩,⟨(R Z2665 u99 99),Z7209,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3833⟩,⟨⟨Z910,(R Z5349 u120 120),Z910,Z910⟩,⟨Z1963,(R (R Z5872 u120 120) u127 127),Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z7528 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1270 121),(R Z5502 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u35 Z2207 35),Z6871,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),Z4939,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u23 23),(R Z5644 u120 120),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7052,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3649⟩,⟨⟨(R Z700 u80 80),(R (R Z5232 u93 93) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1818,(R Z5788 u127 127),Z1818,Z1818⟩,⟨(R u84 Z2696 84),(R Z7249 u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u84 Z1002 84),Z5383,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6682,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7596 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1338 u92 92),(R Z5530 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 Z2280 108),Z6898,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3498⟩,⟨⟨Z484,Z4981,Z484,Z484⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5675,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7108 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩,⟨⟨(R u16 (R Z782 u8 8) 16),(R Z5276 u127 127),(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨(R u108 Z1861 108),(R Z5810 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7281,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4206⟩,⟨⟨(R (R Z1047 u23 23) u53 53),(R Z5411 u127 127),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨Z2041,Z6739,Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z7651 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4458 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,(R Z5440 u120 120),Z1126,Z1126⟩,⟨(R Z2082 u120 120),Z6794,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7733 u92 92),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z295,(R Z4691 u127 127),Z295,Z295⟩,⟨(R Z1391 u92 92),(R (R Z5586 u93 93) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2347 u125 125),(R Z6961 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3563⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5021,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u35 Z2623 35),Z7160,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3778⟩,⟨⟨(R Z887 u20 20),Z5315,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,(R Z5850 u120 120),Z1928,Z1928⟩,⟨Z2884,Z7383,Z2884,Z2884⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4548,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5479,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6846 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7761 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),Z4921,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),(R Z5624 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,Z7011,Z2413,Z2413⟩,Z3609⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5054 u120 120),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1761,(R Z5767 u127 127),Z1761,Z1761⟩,⟨Z2669,Z7221,Z2669,Z2669⟩,Z3859⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5362 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R u121 Z2951 121),(R Z7568 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4328⟩⟩,⟨⟨⟨Z87,Z4592,Z87,Z87⟩,⟨(R Z1282 u93 93),(R Z5509 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2221 108),Z6881,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3437⟩,⟨⟨(R u65 Z430 65),Z4947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5652 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u64 (R u16 Z2474 16) 64),(R Z7058 u92 92),(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,Z3663⟩,⟨⟨(R Z704 u80 80),Z5247,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u35 Z1824 35),Z5794,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2706,(R Z7255 u92 92),Z2706,Z2706⟩,Z4083⟩,⟨⟨(R u84 Z1009 84),Z5390,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6717,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z3021 57),Z7618,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4652,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1343,(R Z5537 u93 93),Z1343,Z1343⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6903,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3505⟩,⟨⟨(R Z488 u76 76),(R Z4988 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5681,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7118 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R u1 Z823 1),(R Z5284 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u99 99),Z5817,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7310 u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4224⟩,⟨⟨Z1076,(R Z5419 u93 93),Z1076,Z1076⟩,⟨(R Z2052 u8 8),Z6745,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u64 Z3089 64),Z7673,(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4507,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1163 71),(R Z5453 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7739 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),Z4704,(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,⟨Z1398,Z5592,Z1398,Z1398⟩,⟨(R u126 Z2384 126),(R Z6972 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3569⟩,⟨⟨(R u16 (R u12 Z558 12) 16),(R Z5028 u127 127),(R u16 (R u12 Z558 12) 16),(R u16 (R u12 Z558 12) 16)⟩,⟨Z1743,Z5723,Z1743,Z1743⟩,⟨Z2643,Z7175,Z2643,Z2643⟩,Z3784⟩,⟨⟨Z899,Z5321,Z899,Z899⟩,⟨(R (R Z1948 u46 46) u54 54),Z5855,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z7495,Z2888,Z2888⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4562,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1225 84),(R Z5487 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2164 108),Z6851,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3359,Z7771,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z370 71),Z4928,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),Z5630,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2428,Z7041,Z2428,Z2428⟩,Z3620⟩,⟨⟨Z657,(R Z5205 u120 120),Z657,Z657⟩,⟨(R u35 Z1767 35),(R Z5776 u120 120),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2677,(R Z7228 u92 92),Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u84 Z945 84),Z5371,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1974,(R Z6194 u92 92),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z7582,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4342⟩⟩,⟨⟨⟨Z141,Z4602,Z141,Z141⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5515 u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2241 u99 99),Z6888,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3447⟩,⟨⟨(R u12 Z452 12),Z4953,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u16 Z1612 16),Z5661,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2507,Z7063,Z2507,Z2507⟩,Z3675⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5258,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1831,(R Z5799 u120 120),Z1831,Z1831⟩,⟨(R Z2713 u120 120),Z7262,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4092⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5401,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2013 71),Z6723,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z7630,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z266,Z4666,Z266,Z266⟩,⟨Z1358,(R Z5546 u93 93),Z1358,Z1358⟩,⟨Z2295,Z6909,Z2295,Z2295⟩,Z3522⟩,⟨⟨(R Z492 u76 76),Z4997,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5690 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z7128 u92 92),Z2589,Z2589⟩,Z3722⟩,⟨⟨(R u65 Z843 65),(R Z5295 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u53 53),(R Z5825 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2815 126),Z7326,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4244 u120 120)⟩,⟨⟨Z1088,(R Z5424 u93 93),Z1088,Z1088⟩,⟨Z2057,(R Z6754 u92 92),Z2057,Z2057⟩,⟨(R u126 Z3204 126),(R Z7688 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24907 ok24907)
