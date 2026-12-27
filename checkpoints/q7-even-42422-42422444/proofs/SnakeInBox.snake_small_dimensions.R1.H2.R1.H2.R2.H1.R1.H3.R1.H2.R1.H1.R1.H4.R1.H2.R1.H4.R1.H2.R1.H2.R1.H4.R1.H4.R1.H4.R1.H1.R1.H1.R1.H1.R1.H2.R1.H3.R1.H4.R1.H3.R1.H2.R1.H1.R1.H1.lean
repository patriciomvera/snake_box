import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s34992 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918817895927611416) (lf 7231871364596804927524) (lf 155653)) (node (lf 59926672416781) (lf 8486421091800106762264) (lf 59926672416781) (lf 59926672416781)) (node (lf 936861435992506508) (lf 7527172407557188288576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007699) (lf 6051225685288554807304) (lf 1007699) (lf 1007699))) (node (node (lf 352267) (lf 900819985864507399) (lf 936857586492899398) (lf 352267)) (node (lf 100067571941522) (lf 954873077803057192) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531274456747122770) (lf 954875277900152908) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1153061708850118846) (lf 5682272791614206427148) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 954846693886673028) (lf 1116998270033264704) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287591070) (lf 8486403088396713525292) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832853197) (lf 1103489669972656136) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 747687708029403172) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 136348502524004) (lf 2885984291) (lf 2885984291)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 15504007367) (lf 134701180977188) (lf 15504007367) (lf 15504007367)) (node (lf 3391835) (lf 7453223280784909303834) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 100064886702120) (lf 936849888569327652) (lf 1597587)) (node (lf 792728653582860428) (lf 9371954879332323426328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 8265096213702441074752) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 7010501413119470108680) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7527046280383705464964) (lf 1035927978913873974) (lf 999906875724726340) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 116554944118824) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577519767) (lf 9371981929517390020684) (lf 16577519767) (lf 16577519767)) (node (lf 3252619) (lf 114358605185036) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 1144024265844047944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1153027620231151800) (lf 981879283478380588) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862815) (lf 134700241944598) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424565) (lf 999890386674237478) (lf 3424565) (lf 3424565))) (node (node (lf 6778363941) (lf 954846689523728408) (lf 6778363941) (lf 6778363941)) (node (lf 114912455614661) (lf 1144014369366769718) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644882632) (lf 1103492971191943216) (lf 16644882632) (lf 16644882632)) (node (lf 3539301) (lf 107763145932836) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 9060515880) (lf 7453250308979743342630) (lf 13221601413)) (node (lf 11879702695) (lf 1116987273641295912) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 1144019866924908608) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 7305703361494888349704) (lf 2023655) (lf 2023655))) (node (node (lf 1695919) (lf 119852807700491) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 1117019159478976552) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426767385) (lf 9372062998708729348180) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 7453367388276404027404) (lf 3244301) (lf 3244301))) (node (node (lf 3959676955) (lf 1008922874092453972) (lf 3959676955) (lf 3959676955)) (node (lf 14161633475) (lf 954863182198292534) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 16442900502) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 936856484565352516) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 9371720692151699734552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 1008916274136809530) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1648378493358686254) (lf 1103503967650562116) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3408249) (lf 107763951239216) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926016521) (lf 954857684640038923) (lf 101166478983210) (lf 40134926016521)) (node (lf 11215908654132681310224) (lf 116553870164008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107603027) (lf 981894676641169480) (lf 6107603027) (lf 6107603027)) (node (lf 208915397443676) (lf 7674737322161552801800) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1204243) (lf 900825487650652224) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 1008900880973905964) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253801626) (lf 9372063005305799114848) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 101165405732890) (lf 3244315) (lf 3244315))) (node (node (lf 156136825372684) (lf 1117012563415990362) (lf 156136825372684) (lf 156136825372684)) (node (lf 117111478853765) (lf 7527172402059630149686) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520101) (lf 16443113520) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244363) (lf 7453232285785140805654) (lf 3244363) (lf 3244363))) (node (node (lf 32438747504683) (lf 7822284261949826400280) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 1117009263874179130) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105583) (lf 693635715602530312) (lf 2105583) (lf 2105583)) (node (lf 3383707) (lf 108864805060676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 1008889888475185176) (lf 828755800930730020) (lf 1106053)) (node (lf 11068532857727317475340) (lf 8265096191712208519192) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 900825485301841984) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 96766150443016) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 918834388870463542) (lf 7305793463174249873470) (lf 1400971)) (node (lf 2523172) (lf 1035937872303685672) (lf 2523172) (lf 2523172)) (node (lf 121510330671253) (lf 8265123241897275113548) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105599) (lf 6125012663782550487052) (lf 2105599) (lf 2105599))) (node (node (lf 30238650343447) (lf 918844284475113544) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028272) (lf 8043699245025388494892) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008927827197329612) (lf 134699301928968) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309867) (lf 891802896105521188) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 139647305891940) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 9371900852629469298742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 1103486373450989606) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 105562176487464) (lf 855774095059959844) (lf 872488965)) (node (lf 1433647) (lf 9150620972045170425880) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 9371900858127027437632) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 738665111585325064) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 105562176487482) (lf 999907975236354118) (lf 1187975)) (node (lf 9076653869361651925158) (lf 1008926169741606952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254024700054) (lf 8486484175180238897236) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262856) (lf 1008918473160097803) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1597507) (lf 1008900881242652716) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 134701315686438) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 93468421193770) (lf 3359031) (lf 3359031))) (node (node (lf 11544076450) (lf 1035911484024356888) (lf 11544076450) (lf 11544076450)) (node (lf 114912455614601) (lf 900825483422728250) (lf 114912455614601) (lf 114912455614601)) (node (lf 15235375275) (lf 1103512762401538096) (lf 15235375275) (lf 15235375275)) (node (lf 3539303) (lf 130852890460196) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1105927) (lf 126453166161960) (lf 7453277330577507614758) (lf 1105927)) (node (lf 12819226795) (lf 900819985864507432) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 7822338331533634011208) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 909828288926007304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473613) (lf 9060515898) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 7379517379178834346028) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 9371954915616207143002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 693636815919464470) (lf 3211535) (lf 3211535))) (node (node (lf 6107389979) (lf 1035944471588290644) (lf 6107389979) (lf 6107389979)) (node (lf 46734412161093) (lf 1035927976698921014) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 1103489670912180246) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506497) (lf 936859783100235850) (lf 3506497) (lf 3506497))) (node (node (lf 1035923583015338118) (lf 9150404799263056248856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 1144024264971190330) (lf 13758980291) (lf 13758980291)) (node (lf 2089199) (lf 1103496271471706186) (lf 2089199) (lf 2089199)) (node (lf 3506553) (lf 11811881008) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605864921497911300) (lf 1008900883859898412) (lf 891806190613872682) (lf 79791760605864921497911300)) (node (lf 12953460909) (lf 126450682773544) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 1008916274405441608) (lf 1745107) (lf 1745107)) (node (lf 2007261) (lf 7674755336560062316552) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 954868679756480519) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 7379562415175108132908) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321755) (lf 9372063008604333998182) (lf 6510321755) (lf 6510321755)) (node (lf 3473693) (lf 11007066148) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 1144034161448697946) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 900819987743703094) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1603336999258325028) (lf 2007128) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490125) (lf 8781559988681230073878) (lf 3490125) (lf 3490125))) (node (node (lf 10994520702001000833034) (lf 9150449835259330035736) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 100344827939109294114897932) (lf 1035947767908483130) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936113) (lf 792714907404861448) (lf 17248936113) (lf 17248936113)) (node (lf 3506559) (lf 111063962566726) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 1116976279532273688) (lf 7231916400593078714404) (lf 1597573)) (node (lf 97318390292621) (lf 9371900836136794882072) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 7822338327135587500096) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 108860778528776) (lf 2007251) (lf 2007251))) (node (node (lf 42334217674757) (lf 981884780365135883) (lf 891817185730150462) (lf 42334217674757)) (node (lf 11437512784544503578646) (lf 981896874993221672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 9371927886321861476428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 7010456379322219577356) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856673923078) (lf 1008916276754251848) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691421873) (lf 9371864818334892130348) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701903) (lf 1103473177566429196) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 792724803814817830) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 1144050653854679160) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 9150566945342316298294) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1103496269055787046) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 909828290133966874) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 116553870016519) (lf 882795692824231972) (lf 4630618117)) (node (lf 7449485359) (lf 864785690750451752) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9150566950839874437184) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 7305658325498614562824) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 109960491499578) (lf 1071971067906162768) (lf 1302667)) (node (lf 9076653868811560468630) (lf 1144034160575987752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 8486511196778003169364) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 8781388846397831544844) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462601) (lf 1117004866834595916) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033746499) (lf 1116987273641754668) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 134703328952388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359035) (lf 96766956077104) (lf 3359035) (lf 3359035))) (node (node (lf 11544076420) (lf 7379472332187444281368) (lf 11544076420) (lf 11544076420)) (node (lf 13490495625) (lf 1008911876090232890) (lf 13490495625) (lf 13490495625)) (node (lf 15168258218) (lf 134704134553680) (lf 15168258218) (lf 15168258218)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 7305793449980110340134) (lf 581639)) (node (lf 16040583343) (lf 1008906378532012072) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 9150503904843137646664) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130745) (lf 7305766411889671651336) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436219409) (lf 126450682773515) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 9150621008329054142554) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 765694409957523478) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 1117009265149542484) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042086981) (lf 7527136373262611120182) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1103503964563554326) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 91269531746326) (lf 3195205) (lf 3195205))) (node (node (lf 26940786663461) (lf 954846689523875864) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504387) (lf 112156897542202) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 134705073340504) (lf 17114718415) (lf 17114718415)) (node (lf 3375485) (lf 13557497930) (lf 3375485) (lf 3375485)))) (node (node (node (lf 684626317392527492) (lf 1116987273641295883) (lf 7305793455477668479024) (lf 684626317392527492)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1035937872303915080) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 1071931485487562760) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 981890281211904064) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117047) (lf 8486367059599694495788) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 134700107628552) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 1507476) (lf 3227941) (lf 3227941))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 7822338321638029361206) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 1103478676735262756) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 12349292570) (lf 3342673) (lf 3342673))) (node (node (lf 783720904639398026) (lf 8043681219631762702360) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849541) (lf 1035951066443415610) (lf 121509793849541) (lf 121509793849541)) (node (lf 1712305) (lf 891794099207192584) (lf 1712305) (lf 1712305)) (node (lf 83571943735320) (lf 13556711498) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 1204363) (lf 94560953106443) (lf 855785095276511268) (lf 1204363)) (node (lf 97318390243469) (lf 9150566928849641881624) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 8486421113790339317824) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 130851011411976) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 1008906381418037302) (lf 891820484265033796) (lf 112711552868493)) (node (lf 101717107957911) (lf 1117004865827602472) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 1035940071327170636) (lf 14161600663) (lf 14161600663)) (node (lf 17248821441) (lf 91268860657676) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671562903) (lf 1117002667811340360) (lf 10671562903) (lf 10671562903)) (node (lf 106115557171377) (lf 8486457131592242069548) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321423) (lf 1103492968776024076) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 891803995617148966) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 83566776352792) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 9150593966940080570422) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 134702523875376) (lf 2040039) (lf 2040039)) (node (lf 3391845) (lf 93469494558756) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 119852807553035) (lf 7674755351953225105444) (lf 11074084997)) (node (lf 4228243495) (lf 981879282806915112) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 9150593972437638709312) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 112159514787898) (lf 1433735) (lf 1433735)) (node (lf 136902151184537) (lf 1144037459110920232) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865689) (lf 1117009263874310228) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 936849886958714892) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 981901276059746388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235326147) (lf 9372062976718496792620) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348696) (lf 134704134258768) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 909831588266197054) (lf 3506491) (lf 3506491))) (node (node (lf 56628540153895) (lf 8264916047727113371672) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 1144019866924613690) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 134702925807678) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 122056931524646) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 900814488306286599) (lf 891803991590617126) (lf 1630343)) (node (lf 91880723694654925561987088) (lf 1144014369366392872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027399313) (lf 954873078876897352) (lf 14027399313) (lf 14027399313)) (node (lf 1007707) (lf 7453367386077380771848) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 136347495383051) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956091) (lf 864785690750566444) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 1117015860944076896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 10335977498) (lf 3408153) (lf 3408153))) (node (node (lf 119857170497674) (lf 1008926172627337306) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111478853827) (lf 864791190724673590) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 134700509888538) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 10067050518) (lf 3227975) (lf 3227975))) (node (node (lf 1333091880732508196) (lf 1035911484024504344) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921869) (lf 981901273039798330) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 7231754255613330292744) (lf 16040911023) (lf 16040911023)) (node (lf 3473789) (lf 111063425695806) (lf 3473789) (lf 3473789)))) (node (node (node (lf 900803498022609030) (lf 100059450884103) (lf 104465953390654) (lf 900803498022609030)) (node (lf 417811) (lf 1035933474257109032) (lf 417811) (lf 417811)) (node (lf 14698569875) (lf 9371981927318366765128) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 101165003014156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108257235077) (lf 105559827677195) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551833759) (lf 7822320301741961707564) (lf 140200551833759) (lf 140200551833759)) (node (lf 761941) (lf 1103473177297993736) (lf 761941) (lf 761941)) (node (lf 3260711) (lf 13557203018) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 1144037459715145824) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 8486421108292781178934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 1103490771363348516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 6272631660065350516762) (lf 3473749) (lf 3473749))) (node (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 139646433263674) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947)) (node (lf 83571943882776) (lf 15972810840) (lf 83571943882776) (lf 83571943882776)))))) (node (node (node (node (node (lf 286725) (lf 954846692946640920) (lf 7305658340891777351716) (lf 286725)) (node (lf 59926403915789) (lf 9150503878454858579992) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769868) (lf 7822320312737077985344) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007667) (lf 6125012661583527231496) (lf 1007667) (lf 1007667))) (node (node (lf 614411) (lf 900819990092513334) (lf 108863999901766) (lf 614411)) (node (lf 20669939748) (lf 981894675969933352) (lf 20669939748) (lf 20669939748)) (node (lf 1531272257522516036) (lf 8486457149184428113996) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153061708849987774) (lf 6051207673089068548108) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 116558232961156) (lf 1144019867797536832) (lf 116558232961156) (lf 116558232961156)) (node (lf 9371810785588483047582) (lf 9150485875051465343020) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 1103490769484300296) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 765702106538917924) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 136347495727115) (lf 2886000675) (lf 2886000675)) (node (lf 15503794375) (lf 954863183272247350) (lf 15503794375) (lf 15503794375)) (node (lf 15504007335) (lf 1103503965503078436) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 6494001596149522546714) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 9060171816) (lf 101166076330020) (lf 1597603)) (node (lf 846773498580123788) (lf 1035911484024848408) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966989007) (lf 954868680830386240) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 7231862342004387381256) (lf 2040053) (lf 2040053))) (node (node (lf 918828891648401546) (lf 1116992772206690358) (lf 1071964470836396100) (lf 918828891648401546)) (node (lf 135802102669479) (lf 1035944469373550632) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 9372062994310682837068) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260675) (lf 9395961868) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 954875276826345483) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 8486484153190006341676) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967070927) (lf 2007188) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 1071947980712296486) (lf 3473717) (lf 3473717))) (node (node (lf 6778298373) (lf 981868287690604568) (lf 6778298373) (lf 6778298373)) (node (lf 13490512069) (lf 9150620988537844842550) (lf 13490512069) (lf 13490512069)) (node (lf 16040878283) (lf 1103496269726875696) (lf 16040878283) (lf 16040878283)) (node (lf 3359079) (lf 111061680865316) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 6711214091) (lf 765703202024013862) (lf 11074183301)) (node (lf 12819243183) (lf 1144008871808172072) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 9150620994035402981440) (lf 14027448525) (lf 14027448525)) (node (lf 16577781943) (lf 792708307113869320) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 119856096297018) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1116998273120780440) (lf 1144050653250650152) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1794139) (lf 1008926170010091610) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453))) (node (node (lf 6107160603) (lf 116557293060180) (lf 6107160603) (lf 6107160603)) (node (lf 8338874188302428700867) (lf 981884780365168694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490641) (lf 1103472078725873686) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 107762072354884) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 7379517368183718068248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 109957874253882) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740299874350) (lf 1103496271203270726) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424633) (lf 108863462883376) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926082057) (lf 954857688331354156) (lf 855777393594843178) (lf 40134926082057)) (node (lf 11879702701) (lf 119852807700520) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 8486484168583169130568) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 891787498916200456) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 900825487919087680) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705591) (lf 94564711350316) (lf 69823216705591) (lf 69823216705591)) (node (lf 990912328639266970) (lf 1117019159478976612) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 855768601528352794) (lf 3375389) (lf 3375389))) (node (node (lf 156136825372684) (lf 1117012562409111563) (lf 156136825372684) (lf 156136825372684)) (node (lf 117111747289221) (lf 7822320307239519846454) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162274341) (lf 2007224) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293515) (lf 7453277321781414592534) (lf 3293515) (lf 3293515))) (node (node (lf 32438613270563) (lf 8043645190834743672856) (lf 32438613270563) (lf 32438613270563)) (node (lf 59928820162573) (lf 1144030862041055290) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958097) (lf 9933225992) (lf 1958097) (lf 1958097)) (node (lf 3408255) (lf 111063828348996) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 83571944226840) (lf 7010528450110397169700) (lf 1138821)) (node (lf 11068532859376786243596) (lf 954846690597830680) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 8486403099391829803072) (lf 5436465227) (lf 5436465227)) (node (lf 13651140118577370775602) (lf 12349145096) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1663115) (lf 954863185621057590) (lf 7674728344649111994430) (lf 1663115)) (node (lf 1499191) (lf 1117002666804314152) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 981896875664425036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249067233) (lf 6272586616372495335436) (lf 17249067233) (lf 17249067233))) (node (node (lf 84022336846697872777953286) (lf 954873081225707592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475369022) (lf 8265060173910305767468) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 16442818572) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 936838892379308068) (lf 3326251) (lf 3326251))) (node (node (lf 15235063971) (lf 1117019160485757030) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8265123229802647207990) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1103489671985922086) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 828755800259641370) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 105557411561483) (lf 7305793448880598712356) (lf 2483101701)) (node (lf 3288719403) (lf 9372062965723380514840) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 105557411708939) (lf 1071965570348023878) (lf 1302673)) (node (lf 9076653869361651925142) (lf 119853479051304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830006422) (lf 9150566961834990714964) (lf 135254830006422) (lf 135254830006422)) (node (lf 3514795) (lf 7010501415318493364236) (lf 3514795) (lf 3514795))) (node (node (lf 153937533673480) (lf 1008918476045942860) (lf 153937533673480) (lf 153937533673480)) (node (lf 4765294659) (lf 8486511174787770613804) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 134701986775088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408183) (lf 882802293920530480) (lf 3408183) (lf 3408183))) (node (node (lf 94569074278532) (lf 1116976278524985368) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 918839882200645690) (lf 13490512009) (lf 13490512009)) (node (lf 15973761226) (lf 134702926594110) (lf 15973761226) (lf 15973761226)) (node (lf 3285391) (lf 96768163708966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 136348502523944) (lf 792724799788285990) (lf 73735)) (node (lf 16040452267) (lf 918834384642424872) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 8043699260418551283784) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924214) (lf 936849886690279432) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 6711361547) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 7527091331768779194412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 1035947767908565082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 10067542038) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1035944471856726100) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 1116992771199549494) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668560) (lf 1103492969447112726) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 6051225692985136201750) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981061849222) (lf 864774695634288664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 954875276826345530) (lf 14698520779) (lf 14698520779)) (node (lf 1958095) (lf 134703731114058) (lf 1958095) (lf 1958095)) (node (lf 3539321) (lf 12752191550) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605869320014209030) (lf 94564711235595) (lf 909828291610361904) (lf 79791760605869320014209030)) (node (lf 11879686289) (lf 136347495383080) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 909801897425715208) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 954868679756480523) (lf 14161191059) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 7822284272944942678060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869909) (lf 134701181263908) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 11141283878) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 123154362826848) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 8486403093894271664182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134568224772871192612) (lf 16443490398) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178833) (lf 936831191771381782) (lf 3178833) (lf 3178833))) (node (node (lf 10994520702000933650442) (lf 9371810764144247308312) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 1117012562409111610) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040730801) (lf 101165002981384) (lf 16040730801) (lf 16040730801)) (node (lf 3539327) (lf 114362497499206) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 1116976279800709144) (lf 7305703376888051138596) (lf 1204359)) (node (lf 103915460059301) (lf 8265123213309972791320) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 8043699256020504772672) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 111059801817096) (lf 2007219) (lf 2007219))) (node (node (lf 5167751181) (lf 981884783653765174) (lf 909831584239665214) (lf 5167751181)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653250196) (lf 1008918473428697164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856606773254) (lf 109960223293512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 8043735273822407524396) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 1103478675124649996) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 101166211039270) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 1144050653250650123) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 9371927874227233570870) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 134701315194918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 101165405241370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 116557292929064) (lf 7453376408669798318116) (lf 4630814725)) (node (lf 3154468903) (lf 900814488306286632) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 9371927879724791709760) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 112155286781959) (lf 1433739) (lf 1433739)) (node (lf 106115288719513) (lf 123152013983784) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 9150593983432754987092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 1117004865827602443) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 1144008871808630828) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 107762072641604) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 108864000393286) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 105559827677242) (lf 14027399305) (lf 14027399305)) (node (lf 130857051963562) (lf 16443179096) (lf 130857051963562) (lf 130857051963562)) (node (lf 3359091) (lf 111061815083046) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 94561892663307) (lf 7674728331454972461094) (lf 1122439)) (node (lf 8781505959783715651750) (lf 100062269456424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 9371864833728054919240) (lf 14027432081) (lf 14027432081)) (node (lf 17249018041) (lf 7674701293364533772296) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940489) (lf 126453166161978) (lf 9731940489) (lf 9731940489)) (node (lf 12886450348) (lf 819749696892747820) (lf 12886450348) (lf 12886450348)) (node (lf 122610379350171) (lf 9371981937213971415130) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 855766402505097238) (lf 3227927) (lf 3227927))) (node (node (lf 86871821664394) (lf 1144030862041055243) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 7822284278442500816950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806339) (lf 1103472078994309146) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 96767089967126) (lf 3227973) (lf 3227973))) (node (node (lf 22542605918217) (lf 981868287690752024) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 1035940071326974010) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 134706147213400) (lf 17114718383) (lf 17114718383)) (node (lf 3391869) (lf 13960151120) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7379382255801213173892) (lf 1116987274916986924) (lf 882802289893998640) (lf 7379382255801213173892)) (node (lf 450611) (lf 981890277923356712) (lf 450611) (lf 450611)) (node (lf 1728707) (lf 1117002666804543560) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 9933258764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 1008911876090232843) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117039) (lf 9150449846254446313516) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 1103464381204840456) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 12751896638) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 1035951068926492768) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 8043699250522946633782) (lf 56629748359235) (lf 56629748359235)) (node (lf 65428391780391) (lf 134702523777060) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375445) (lf 111061009776666) (lf 3375445) (lf 3375445))) (node (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1117015860944044090) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248690353) (lf 81372987981832) (lf 17248690353) (lf 17248690353)) (node (lf 774702701744422923) (lf 122059347443786) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 1335435) (lf 94567328481320) (lf 882806693040783396) (lf 1335435)) (node (lf 103915728511117) (lf 9371927857734559154200) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 9150503900445091135552) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 6125057697579801018376) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 100064618643510) (lf 8191246189211708604484) (lf 112711552835717)) (node (lf 105015777091751) (lf 1144026463994478632) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 1117004865827799116) (lf 16577716423) (lf 16577716423)) (node (lf 3162371) (lf 96766418878476) (lf 3162371) (lf 3162371))) (node (node (lf 12282175639) (lf 1117002668079775816) (lf 12282175639) (lf 12282175639)) (node (lf 141300197695665) (lf 9150539918246993887276) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114603743) (lf 1103496267310956556) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 909818394126663718) (lf 3309873) (lf 3309873))) (node (node (lf 3020234789) (lf 864774695634141208) (lf 3020234789) (lf 3020234789)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 1103486374122078256) (lf 1892553) (lf 1892553)) (node (lf 3424613) (lf 96768029491236) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 119856096297000) (lf 8781559996377811468324) (lf 13221568645)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 9371954901322555981888) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 765686709349597192) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 116557292929082) (lf 1695879) (lf 1695879)) (node (lf 105565532897432) (lf 126450683117608) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769417) (lf 1144030862041186388) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 101164465717260) (lf 3326217) (lf 3326217))) (node (node (lf 101165338640520) (lf 981901273039798283) (lf 101165338640520) (lf 101165338640520)) (node (lf 13624729795) (lf 864791188308705334) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348688) (lf 16442884184) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522875) (lf 104463537471550) (lf 3522875) (lf 3522875))) (node (node (lf 56628540137507) (lf 774702705502683160) (lf 56628540137507) (lf 56628540137507)) (node (lf 50032947060803) (lf 918844280247222330) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1103490773510832196) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 12349423658) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1122313) (lf 900814492534374444) (lf 936839987864404006) (lf 1122313)) (node (lf 11215908654132681343016) (lf 105557411708968) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206673) (lf 9150539933640156676168) (lf 15101206673) (lf 15101206673)) (node (lf 1007675) (lf 7674728314962298044424) (lf 1007675) (lf 1007675))) (node (node (lf 14026940553) (lf 136348770959418) (lf 14026940553) (lf 14026940553)) (node (lf 35738356211759) (lf 900814488306401324) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 1144037459110953056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 738675011216506906) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 119855827943514) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 8486367065097252634678) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 16443015204) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 6272631657866327261206) (lf 3293511) (lf 3293511))) (node (node (lf 1333088032240467976) (lf 1116976278525132824) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 59928551710789) (lf 1008922871206674490) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 7453115184498247565320) (lf 17114718415) (lf 17114718415)) (node (lf 3506557) (lf 114361960628286) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 100059450884107) (lf 891820490707484740) (lf 1138699)) (node (lf 3959873587) (lf 1116998268757737512) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 882786900220870668) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83572884127876) (lf 105562445217856) (lf 83572884127876) (lf 83572884127876)) (node (lf 864796144030826654) (lf 8043681230626878980140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 761933) (lf 1103478674856214536) (lf 761933) (lf 761933)) (node (lf 3309863) (lf 13959856208) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 1144037459110920203) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106405347334) (lf 9150503894947532996662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13208400238163494748198) (lf 1103492970386636836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 6493992588950267789338) (lf 3490133) (lf 3490133))) (node (node (lf 59926403964941) (lf 7822338305145354944536) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 1117019159478976570) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 82472499068936) (lf 974931) (lf 974931)) (node (lf 83566776221707) (lf 6272640672762163413028) (lf 83566776221707) (lf 83566776221707)))))) (node (node (node (node (node (lf 286739) (lf 981868287690473483) (lf 7453232293481722200100) (lf 286739)) (node (lf 11068262641749675245580) (lf 9371864807339775852568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990904631520952460) (lf 8043681241621995257920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 90169080578056) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 900819990360948790) (lf 936859785516154954) (lf 1155211)) (node (lf 2523186) (lf 1008916274136809512) (lf 2523186) (lf 2523186)) (node (lf 1531274456545771588) (lf 9150539935839179931724) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1153061708313116862) (lf 7453160222693544607756) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 116558434312324) (lf 918844280247222279) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019320927797406) (lf 9371846803936382615596) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305037) (lf 1103492968507588616) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 792723704303190052) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 136348770959460) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8486457137089800208438) (lf 15503777987) (lf 15503777987)) (node (lf 16040911047) (lf 1103512761596231716) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 828753601236353050) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 3892641803) (lf 1071957877390688292) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 1116976278525476888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730831) (lf 8486457142587358347328) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 936857580050448454) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 1117009263874179112) (lf 105015642841255) (lf 105015642841255)) (node (lf 122059885166742) (lf 8265123246295321624660) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293443) (lf 6125057699778824273932) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 954875280517398604) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231119024) (lf 9150566939844758159404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114587355) (lf 1212539) (lf 17114587355) (lf 17114587355)) (node (lf 3506485) (lf 792727002838073386) (lf 3506485) (lf 3506485))) (node (node (lf 88255274378863047984037892) (lf 1008889885857480728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 9371981917422762115126) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040878251) (lf 134701986283568) (lf 16040878251) (lf 16040878251)) (node (lf 3408231) (lf 114360215797796) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 9328951336) (lf 828759099599880230) (lf 13221666949)) (node (lf 16040468655) (lf 100059450884136) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 9371981922920320254016) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023607) (lf 882806691161735176) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 123154362794042) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 819749694074175532) (lf 136352328261784) (lf 136352328261784)) (node (lf 52232909905947) (lf 8486511200076538052698) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7674755338759085572108) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 116554944118795) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1008906378532044854) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 1103478675795738646) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 1071964473386713156) (lf 3408193) (lf 3408193))) (node (node (lf 127005875298467) (lf 7527091320773662916632) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 1035937872303685690) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 134703462678598) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 111062486171696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79790579942186610048679940) (lf 981879286095626284) (lf 7305793452179133595690) (lf 79790579942186610048679940)) (node (lf 12953460911) (lf 123151745237032) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 9150566955237920948296) (lf 5704933395) (lf 5704933395)) (node (lf 2105565) (lf 8191246156226359771144) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 918839882200645643) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 1116987273641410604) (lf 69823216705583) (lf 69823216705583)) (node (lf 999919527894007962) (lf 1144040757645852772) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 909811797056897050) (lf 3391773) (lf 3391773))) (node (node (lf 19059671052) (lf 1117012563684425818) (lf 19059671052) (lf 19059671052)) (node (lf 954875284611965122) (lf 8043681236124437119030) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1603340847750594628) (lf 16443277380) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3342667) (lf 909828289865531414) (lf 3342667) (lf 3342667))) (node (node (lf 90067113590792198824411146) (lf 8265006119719660945432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 1008926169741606970) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958065) (lf 738671711876317192) (lf 1958065) (lf 1958065)) (node (lf 3441023) (lf 114362363281476) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 83569594793995) (lf 828759099465662500) (lf 1204357)) (node (lf 97318390292645) (lf 8486457120597125791768) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9150485886046581620800) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 104462731952136) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 954863182198259723) (lf 882809986475393086) (lf 1155085)) (node (lf 34638307581975) (lf 1144024264971190312) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 8486484170782192386124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067201) (lf 6493947545257412608012) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256524826167014998022) (lf 981894678989979720) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 21475369008) (lf 918828888695078956) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034767) (lf 1103472078054785036) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391789) (lf 90169886310436) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 981884781036519478) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 1103490771497566246) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 7453277323980437848090) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 109960223064104) (lf 7453367401470543560740) (lf 4630585349)) (node (lf 3288719399) (lf 819749693805658152) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 981890278594658368) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7010510420318724866056) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 105562444922938) (lf 999910174259609674) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1035947767908483112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 9371927890719907987540) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 7305649320498383061004) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 112159514984524) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 17114587343) (lf 16443179156) (lf 17114587343) (lf 17114587343)) (node (lf 3424567) (lf 891809493175287856) (lf 3424567) (lf 3424567))) (node (node (lf 11074289796) (lf 1143997876691861528) (lf 11074289796) (lf 11074289796)) (node (lf 14027399365) (lf 954868679756480570) (lf 14027399365) (lf 14027399365)) (node (lf 15973761194) (lf 134703329247300) (lf 15973761194) (lf 15973761194)) (node (lf 3309935) (lf 12349390886) (lf 3309935) (lf 3309935)))) (node (node (node (lf 188423) (lf 136348770959400) (lf 855785095410728998) (lf 188423)) (node (lf 12819226791) (lf 954863182198259752) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 8265060189303468556360) (lf 14027432137) (lf 14027432137)) (node (lf 206716307161176) (lf 101164197281800) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 9328951354) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 7822239236948668891180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 1117012562409193562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 738672812193251350) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 1144014369366425654) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589652176) (lf 1103496267982045206) (lf 140752589652176) (lf 140752589652176)) (node (lf 3547567) (lf 828747003898052630) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 900803493190123544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198019) (lf 981896874993221690) (lf 13893198019) (lf 13893198019)) (node (lf 1958063) (lf 134704133767248) (lf 1958063) (lf 1958063)) (node (lf 3187075) (lf 13154844740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370117) (lf 94567328940076) (lf 101166881636400) (lf 110511187370117)) (node (lf 12953460881) (lf 139646432919592) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 9150593976835685220424) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 936823495189987336) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 954868683447631936) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372719) (lf 8043645201829859950636) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 134703328747588) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 11409719338) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 123152013983755) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 9150485880549023481910) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603340847750348836) (lf 1103473179177041956) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3211601) (lf 90170288537626) (lf 3211601) (lf 3211601))) (node (node (lf 11745468587) (lf 7527172385566955733016) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 1144034160575987770) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105553) (lf 855765302188163080) (lf 2105553) (lf 2105553)) (node (lf 9328607239) (lf 13288276038) (lf 9328607239) (lf 9328607239))))) (node (node (node (node (lf 1335431) (lf 1143997877296545816) (lf 7674638258362913259556) (lf 1335431)) (node (lf 95119232770189) (lf 981868288362102808) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8265060184905422045248) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 114358336749576) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 936853182003937342) (lf 81000834017446539126980612)) (node (lf 105015777091763) (lf 112156897542184) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 9150593979034708475980) (lf 14967005383) (lf 14967005383)) (node (lf 2105569) (lf 693631314334793740) (lf 2105569) (lf 2105569))) (node (node (lf 100615582834835) (lf 109960491728968) (lf 100615582834835) (lf 100615582834835)) (node (lf 141300197744825) (lf 8265096202707324796972) (lf 141300197744825) (lf 141300197744825)) (node (lf 140202833862875) (lf 134702523580428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 855775198598119462) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 1144050654123114616) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1008906378800791606) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 1103503965637296166) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539297) (lf 999900282681540634) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 116553870016523) (lf 7674737337554715590692) (lf 9463472261)) (node (lf 4228243499) (lf 918828887084204072) (lf 4228243499) (lf 4228243499)) (node (lf 44535523156041) (lf 1008911876358930496) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 747672310840082440) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 112159246352442) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 1035951066443415592) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 9371954912317672259668) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 882806691430170636) (lf 3227913) (lf 3227913))) (node (node (lf 84122707067016) (lf 1117004867103031372) (lf 84122707067016) (lf 84122707067016)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 134703463170118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 111063023648842) (lf 3440955) (lf 3440955))) (node (node (lf 30239321546787) (lf 7822194189957278826520) (lf 30239321546787) (lf 30239321546787)) (node (lf 936859236700815496) (lf 1035933474257109050) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693645) (lf 134705074077790) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 114360350015526) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 94567328596012) (lf 882796792335859750) (lf 1237127)) (node (lf 1450033) (lf 1035927976698888232) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 8043735289215570313288) (lf 15101206729) (lf 15101206729)) (node (lf 1153058410315284664) (lf 855758701897170952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456909) (lf 136347495383047) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 9372063002007264231514) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277079) (lf 909809598033641494) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 1144030862913814612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 8043645207327418089526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 1103489671180615706) (lf 6778806307) (lf 6778806307)) (node (lf 3162439) (lf 12349259798) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663433) (lf 1008889885857628184) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1117004865827602490) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 5682227753418909384712) (lf 17114718439) (lf 17114718439)) (node (lf 3416479) (lf 1507416) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900799099506311300) (lf 1144008871808172043) (lf 891809489148756016) (lf 900799099506311300)) (node (lf 483379) (lf 1008911876090232872) (lf 483379) (lf 483379)) (node (lf 1728659) (lf 1144024264971419720) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 738671712144752652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 1008911878976176192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 9371810775139363586092) (lf 140200686117023) (lf 140200686117023)) (node (lf 794717) (lf 16442785800) (lf 794717) (lf 794717)) (node (lf 3211559) (lf 13154549828) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 8265060179407863906358) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 1103486373316771876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 10335485978) (lf 3391829) (lf 3391829))) (node (node (lf 26941055131685) (lf 900803495069286424) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 1144037459110920250) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753461969072) (lf 999880490264281096) (lf 140753461969072) (lf 140753461969072)) (node (lf 819738704125280280) (lf 130855440597066) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1597579) (lf 100064618266664) (lf 891813892295540772) (lf 1597579)) (node (lf 103915460010125) (lf 1008889886126374936) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 9371864829330008408128) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 6493992579054663139336) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 100062269456395) (lf 8781541999571487998020) (lf 774698310208405636)) (node (lf 105015777091735) (lf 981901273039798312) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966907031) (lf 1144026463994675276) (lf 14966907031) (lf 14966907031)) (node (lf 3195139) (lf 12349177868) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 1144024265575612488) (lf 12282159251) (lf 12282159251)) (node (lf 869299194305118384) (lf 9371900847131911159852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 1103503963892465676) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 936839991890935846) (lf 3375413) (lf 3375413))) (node (node (lf 55528357437477) (lf 900803493189976088) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 1035927976699265078) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 1103489672657010736) (lf 16711999689) (lf 16711999689)) (node (lf 3457381) (lf 12349374500) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 123154362794024) (lf 936838888352776228) (lf 10000375941)) (node (lf 7449600047) (lf 94564711235624) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 1035933474257403968) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2089207) (lf 828759097586614280) (lf 2089207) (lf 2089207))) (node (node (lf 1433759) (lf 116553870163979) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 136347495727144) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 9150621005030519259220) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 7453340366678639755276) (lf 3178765) (lf 3178765))) (node (node (lf 101165338624136) (lf 981901276328181844) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161600707) (lf 900819985864540214) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 134705073782878) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211583) (lf 891820488291565636) (lf 3211583) (lf 3211583))) (node (node (lf 56628540203047) (lf 8486276976612030644248) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 954873077803057210) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1103496271069052996) (lf 69826438291535) (lf 69826438291535)) (node (lf 3252619) (lf 111062083518506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 900814488306286603) (lf 1071947978161979430) (lf 22541666230281)) (node (lf 11215841098488869093392) (lf 109955995090984) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8265082710607389065360) (lf 9371900862525073948744) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007725) (lf 882780299661443080) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 139646432919563) (lf 14027202705) (lf 14027202705)) (node (lf 69823350956087) (lf 918828887084318764) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867210) (lf 9150621011627589025888) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522841) (lf 747682210471264282) (lf 3522841) (lf 3522841))) (node (node (lf 19059130380) (lf 119853479051275) (lf 19059130380) (lf 19059130380)) (node (lf 117111747322053) (lf 9150449851752004452406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859779) (lf 16443031590) (lf 1859779) (lf 1859779)) (node (lf 3342663) (lf 828752501456273430) (lf 3342663) (lf 3342663))) (node (node (lf 1333091880732491784) (lf 1143997876692008984) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 116554944118842) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7674476113383164837896) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539325) (lf 12751405118) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 100064886734902) (lf 909834889216999492) (lf 106507)) (node (lf 12282388643) (lf 1144019866924613672) (lf 12282388643) (lf 12282388643)) (node (lf 51132995625029) (lf 8043735291414593568844) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773386943) (lf 909808497985142796) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954846693886673028) (lf 1035933476472012864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287656622) (lf 8265042159511796252716) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305051) (lf 134702523547656) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 1212504) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552459926) (lf 1144037459983581280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 113812943986883) (lf 9371864823832450269238) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400242012120989734) (lf 1103496268921569316) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539285) (lf 828752501724708890) (lf 3539285) (lf 3539285))) (node (node (lf 26941055082509) (lf 8265060162915189489688) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1144040757645852730) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 675614716802023432) (lf 974899) (lf 974899)) (node (lf 83572212318232) (lf 828753601907441700) (lf 83572212318232) (lf 83572212318232)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981868290979348504) (lf 747687704002871332) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 8043735262827291246616) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990906280989720716) (lf 8265042170506912530496) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811059) (lf 91268592222216) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 918834388602028086) (lf 114361558040656) (lf 1269899)) (node (lf 20669939748) (lf 109957874253864) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456747122756) (lf 9371900864724097204300) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 17249067257) (lf 6051225687487578062860) (lf 17249067257) (lf 17249067257))) (node (node (lf 1237015) (lf 918844284206678088) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1103496267042521096) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 882795696850763812) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 139646433263627) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1103478676869480486) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 7453232287984164061210) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 9328607272) (lf 7453340379872779288612) (lf 1089541)) (node (lf 846773498580074636) (lf 1143997876692353048) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7674584199774221926408) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 1144014370239397942) (lf 8191291226307494019142) (lf 1187979)) (node (lf 7010591510958326464662) (lf 1144030862041055272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830104726) (lf 981901273710936148) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 6272631652368769122316) (lf 3318163) (lf 3318163))) (node (node (lf 153937533673494) (lf 981896878281670732) (lf 153937533673494) (lf 153937533673494)) (node (lf 1153027620096901296) (lf 9371927868729675431980) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967070879) (lf 134701181468708) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 882798995385647146) (lf 3522869) (lf 3522869))) (node (node (lf 94569074278532) (lf 83569594925080) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 9372062982216054931510) (lf 14027399367) (lf 14027399367)) (node (lf 16040681643) (lf 1103503966308384816) (lf 16040681643) (lf 16040681643)) (node (lf 3457383) (lf 11006574628) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 126452897726504) (lf 7305703377987562766374) (lf 13221798021)) (node (lf 11745452199) (lf 864791188308672552) (lf 11745452199) (lf 11745452199)) (node (lf 14027448521) (lf 9372062987713613070400) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 123154631229498) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 7084369473998944649260) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 9150593986731289870426) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 8781559983183671934988) (lf 3162383) (lf 3162383))) (node (node (lf 6107127827) (lf 116557561495636) (lf 6107127827) (lf 6107127827)) (node (lf 55530236715075) (lf 100062269489206) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709958095056) (lf 134702523662358) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440961) (lf 936857584076980294) (lf 3440961) (lf 3440961))) (node (node (lf 819750800901554310) (lf 8043600154838469885976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 1117002666804314170) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958119) (lf 1103503967784779846) (lf 1958119) (lf 1958119)) (node (lf 3473785) (lf 114361021104176) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791243) (lf 882798991359115306) (lf 79791760533807327459983364)) (node (lf 106114751766673) (lf 6711361576) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 9371927884122838220872) (lf 6107586579) (lf 6107586579)) (node (lf 2105533) (lf 8781541966586139164680) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 918839886428602432) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 1144008871808286764) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1144050653250650212) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 84672328171546) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1144034160575987723) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 8265042165009354391606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603340847750594596) (lf 16443375696) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457357) (lf 7453340372176197894166) (lf 3457357) (lf 3457357))) (node (node (lf 10994466657705893576714) (lf 864774698050256920) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 119853479051322) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936145) (lf 747678911131074568) (lf 17248936145) (lf 17248936145)) (node (lf 3473791) (lf 13154058308) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 1035911486239457304) (lf 7010555471708161441828) (lf 1335429)) (node (lf 103915728511147) (lf 9150539907251877609496) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 9371846814931498893376) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 107761266884616) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 954863185889493046) (lf 7674737351848366751806) (lf 42334217707533)) (node (lf 11437512784544503578662) (lf 954875276826345512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098995421161226388) (lf 9150566957436944203852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105593) (lf 828747003226963980) (lf 2105593) (lf 2105593))) (node (node (lf 10256632912558071889926) (lf 981894679258415176) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691421881) (lf 9150503889449974857772) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701915) (lf 738667312957390860) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440941) (lf 1071946881200668708) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1144040758250029158) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 8486484158687564480566) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 1103492970520854566) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 855785094605422618) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 109955994943499) (lf 7674728330355460833316) (lf 2483134469)) (node (lf 4228259887) (lf 94561892663336) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8486484164185122619456) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 7231871349203642138632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 109960223064122) (lf 1071967769371279434) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1117012562409111592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1008922871475208276) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7453223273088327909388) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 1035940073541779532) (lf 101715094462613) (lf 101715094462613)) (node (lf 5570601027) (lf 9371954890327439704108) (lf 5570601027) (lf 5570601027)) (node (lf 17114587295) (lf 134702926299198) (lf 17114587295) (lf 17114587295)) (node (lf 3522871) (lf 909823891684802608) (lf 3522871) (lf 3522871))) (node (node (lf 94569074278532) (lf 774702702684110872) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 981890277923356730) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973564586) (lf 134703463465030) (lf 15973564586) (lf 15973564586)) (node (lf 3342703) (lf 107763280150566) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 139646432772107) (lf 855775194571587622) (lf 319495)) (node (lf 16040452263) (lf 981884780365135912) (lf 16040452263) (lf 16040452263)) (node (lf 15101206733) (lf 918844281857867848) (lf 15101206733) (lf 15101206733)) (node (lf 25233924184) (lf 7231979435594699227144) (lf 25233924184) (lf 25233924184))) (node (node (lf 5435957257) (lf 126452897726522) (lf 5435957257) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 8043600165833586163756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 1144034160576069722) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 747680011448008726) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715013) (lf 7379562420672666271798) (lf 55530236715013) (lf 55530236715013)) (node (lf 1859683) (lf 134700241453078) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 90170020102166) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 918817891968040984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 1008918473160097850) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 1103512764549021776) (lf 17114718439) (lf 17114718439)) (node (lf 3219847) (lf 13289062470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187435657) (lf 1035922481624170540) (lf 855780692129726512) (lf 110511187435657)) (node (lf 864788446912544912) (lf 900825483422728232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 9371954905720602493000) (lf 14295916691) (lf 14295916691)) (node (lf 140753864720572) (lf 999873890375893000) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372703) (lf 864785693166534700) (lf 106115691372703) (lf 106115691372703)) (node (lf 761947) (lf 1103458883646619656) (lf 761947) (lf 761947)) (node (lf 3195173) (lf 11812372528) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 123154631262304) (lf 6375858207) (lf 6375858207)) (node (lf 954875284611965060) (lf 9371846809433940754486) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 1103475378200330276) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 91269800181786) (lf 3244369) (lf 3244369))) (node (node (lf 11611234467) (lf 7822320290746845429784) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 123152013983802) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105521) (lf 882786899952435208) (lf 2105521) (lf 2105521)) (node (lf 136348770959367) (lf 114362765934666) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1597575) (lf 1143997877564981272) (lf 792723700276658212) (lf 1597575)) (node (lf 103915460059277) (lf 8486484142194890063896) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 918839883811356736) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 9127526408) (lf 2023635) (lf 2023635))) (node (node (lf 95117487743109) (lf 1008906378532012043) (lf 7674737355146901635140) (lf 95117487743109)) (node (lf 101717107957927) (lf 1035940071326973992) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005335) (lf 9371954907919625748556) (lf 14967005335) (lf 14967005335)) (node (lf 2105537) (lf 90169349013516) (lf 2105537) (lf 2105537))) (node (node (lf 10268893331) (lf 1035937874518523976) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744817) (lf 954857685714108460) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195679) (lf 1103490769752735756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 882796796362391590) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 774702701744554008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 8486511180285328752694) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 1103492970789290026) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 91270471270436) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 116557561364520) (lf 891802892078989348) (lf 10000343173)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8486511185782886891584) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 7231889363602151653384) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 112155286781963) (lf 1302663) (lf 1302663)) (node (lf 136901614297241) (lf 1117015860944044072) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 1035944469373681748) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681))) (node (node (lf 101165338640532) (lf 1144026464867303500) (lf 101165338640532) (lf 101165338640532)) (node (lf 14161584323) (lf 9371981911925203976236) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 134703731605578) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 891817189756682302) (lf 3473723) (lf 3473723))) (node (node (lf 30239724216359) (lf 8043555118842196099096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1116998268757737530) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1103492972131467326) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 11140792358) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 864785690750451723) (lf 7674737338654227218470) (lf 1368199)) (node (lf 35737416605737) (lf 1116992771199516712) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 8265096218100487585864) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040507) (lf 7305793433487435923464) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 136348502523962) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 9371765739143089799212) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1035951066443448416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 82473304915990) (lf 3293463) (lf 3293463))) (node (node (lf 119857371897994) (lf 1008926169741606923) (lf 119857371897994) (lf 119857371897994)) (node (lf 112713432342723) (lf 8265006136212335362102) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892579) (lf 1103492969715548186) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 111060741341206) (lf 3211591) (lf 3211591))) (node (node (lf 26940786647049) (lf 83569595072536) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 1144026463994478650) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 76974940848136) (lf 16040911055) (lf 16040911055)) (node (lf 3441021) (lf 14899675230) (lf 3441021) (lf 3441021)))) (node (node (node (lf 900803497552822404) (lf 1144008872681259052) (lf 936853188446388286) (lf 900803497552822404)) (node (lf 417827) (lf 105559827677224) (lf 417827) (lf 417827)) (node (lf 14698569923) (lf 9150620998433449492552) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 747678911399510028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108257235091) (lf 105562176782400) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833775) (lf 7527172396562072010796) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 1103472077786349576) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 13288767558) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1117015860944044043) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 918834386253217846) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208400242012121219142) (lf 1103489671851704356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 6125057707475405668378) (lf 3424597) (lf 3424597))) (node (node (lf 26941055131661) (lf 9150485864056349065240) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 136347495727162) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007735) (lf 1071938084302340104) (lf 1007735) (lf 1007735)) (node (lf 819738704393715736) (lf 13959364688) (lf 819738704393715736) (lf 819738704393715736))))) (node (node (node (node (lf 1335443) (lf 100059182333963) (lf 909828290805055524) (lf 1335443)) (node (lf 846773498580123812) (lf 9150593950447406153752) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448523) (lf 8043735284817523802176) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 100064887078966) (lf 936856480538820676) (lf 918813498284261508)) (node (lf 135802505339063) (lf 1008922871206674472) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716375) (lf 9150621000632472748108) (lf 16577716375) (lf 16577716375)) (node (lf 3227907) (lf 111060070252556) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 1144024264971190283) (lf 12282224791) (lf 12282224791)) (node (lf 9445602264933595545776) (lf 8265123224305089069100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862863) (lf 1103512759985618956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391797) (lf 91269397938214) (lf 3391797) (lf 3391797))) (node (node (lf 6778331173) (lf 918817891967893528) (lf 6778331173) (lf 6778331173)) (node (lf 48933703852041) (lf 1116992771199893558) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040009) (lf 1103490772168654896) (lf 2040009) (lf 2040009)) (node (lf 3506533) (lf 104464611000356) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 123151745089547) (lf 828755801064947750) (lf 11074117765)) (node (lf 11879702699) (lf 1035922479140667432) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 1116998268758032448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 7231916385199915925512) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695903) (lf 116557561364538) (lf 1695903) (lf 1695903)) (node (lf 1116998273120780440) (lf 139646433263656) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769369) (lf 9371981933915436531796) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7305793435686459179020) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1008922873824018516) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 918834384642457654) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401323098192) (lf 134706147524718) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277119) (lf 909834886801080388) (lf 3277119) (lf 3277119))) (node (node (lf 88858040197222780681601030) (lf 9150359763266782461976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 981894675969933370) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826438291503) (lf 134703328460868) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375481) (lf 11409227818) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40133852274697) (lf 918828891312324652) (lf 7453277332776530870314) (lf 40133852274697)) (node (lf 11215908654132681342992) (lf 112155286781992) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 8781532959386884407304) (lf 893021) (lf 893021))) (node (node (lf 936845489248239752) (lf 139647305891898) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823350956079) (lf 981879282807029804) (lf 69823350956079) (lf 69823350956079)) (node (lf 999920078253867162) (lf 9371981940512506298464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 792718206745051162) (lf 3162395) (lf 3162395))) (node (node (lf 19059671066) (lf 119856096378970) (lf 19059671066) (lf 19059671066)) (node (lf 112713432342661) (lf 9371810780636921724982) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859747) (lf 16443064362) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 7453223278585886048278) (lf 3195211) (lf 3195211))) (node (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1035944469373550650) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 630578720528236552) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359103) (lf 122058542137406) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 864791193341919286) (lf 936856486981271620) (lf 221195)) (node (lf 12282388627) (lf 918844280247222312) (lf 12282388627) (lf 12282388627)) (node (lf 12544200349672429731908) (lf 8265096220299510841420) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153061708850118878) (lf 936830095749414924) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 116558434312338) (lf 1116998269764829248) (lf 116558434312338) (lf 116558434312338)) (node (lf 1144019871287656606) (lf 900814490185564204) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832853205) (lf 1103486371437723656) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 15973122158) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 126452897726564) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 8043735279319965663286) (lf 13490512067) (lf 13490512067)) (node (lf 16040911075) (lf 936838890701586468) (lf 16040911075) (lf 16040911075)) (node (lf 3359067) (lf 7010501423015074758682) (lf 3359067) (lf 3359067))) (node (node (lf 59926672416805) (lf 918817893578801176) (lf 59926672416805) (lf 59926672416805)) (node (lf 990906280989769924) (lf 1144050653250650170) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1007715) (lf 84671522357256) (lf 1007715) (lf 1007715)) (node (lf 900803497418096664) (lf 7010510435711887654948) (lf 900803497418096664) (lf 900803497418096664)))))))
set_option maxRecDepth 524288 in
private def p34992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e928b8c23322e1486e3ab875f8f9e1d7a90cc089047e030a90bc26b018548561cd84388d9b00a404a45c5814a1b343c487ad0b89484e8dd8706a1f7075487d91708d971b2c052476b8f9a1dac21d5173a2e60292908c4530185483e06b82268d971b2c8dd8068a3eb1b1c05250fba1f609823dac7d50f6a182a8bdd1f50df51eae16c8a448daf012c0e9802b00c9001616382ea800746ec38c4001809600043c486fb037e0014001917a8003012c35c86d700011cfe3d5873ea30b001c05291850d391c263c487088ea71ef43a9520d830e088a905c0e5238d1d763a0875ca34f469c0525209807e08540c381a6a40f1b240525205a3de0c32901c0d504dd48068dd86c08217038c08541e5858e07928ffc243060147f60b982b08e031c043e351698faa45a28fdc257061947e616c83088e031ec438081d8a3ef1f8c399c7d50e651c7e3e087d50e3e1c0a8fac7890d8547ce06a821904dd47c604280d5043245fa8f7c7c30e8d47b63e082fea3d71e2435251e98c96479e33087c10faa1f4a8f2c72323c71ec438051d1810e47428f0c27523bb477414251dfa3620a128ccc0ab016e46628eec7270e9a1f2c17f464d88c212e4275864ca303460438347818faa1e028edc50b094d44d68ca87068e6344d439847c38f8a1f0a8ecc6cd014943e622a854c8eeb1f543ba470384ea0a1212cc70321f2096289cc30922721cc28ebc44f0be9475613a8282a3a705cc18251d181ce05628e7c27b05c60b2a3efc7e10fbe45328acc27522b1473621280c2a39710c429851c981a6464a8e3c05502ee0a7409051b984ea46e28e2c0a5230a1c128e1c7cd0e0547060698070a37f014c06d83b300f146f63de86f6a3771ef435a410d809a043238dc04d0e3546e61419127059546de3f08730a36b02fc18251b3850646c68a5864aa3371c148cd825ca2d31c7c14146bf8f9e1afa38ac71504b943163058661218a1eca33cd1690cf146be8b4914c8d5f1abc3ef912aa2eb159c30591750f2d46b637a91ab8f9e1c128d4c04f2341469e36387cd0d79469606481fd04b9464e0429192a3471b2c05247598f7a1d623adc6fb0f121d6a8d0c1830381000603280010215467e01c90d8a33b1afc8cdc7cf0e2d466601b8070a32f022c20f80c2a32b1ef4369471b814a1b2c350c6a10da6044a12fc0a50d9a097c353c6a70e3545be042916e8d9f1f343675193806a02728c8c12300e1463e1d08368a2ef04c425446f3a2ee1bca8c6c1690215462e3e686f2a313014c03847558f9a1d528c3c0a50d961a843ac8376a30b1f3c3645173a2e61b328c1c0ab04dd460635086d3021945fe01f809ca2fb04cc03846d58daa1eac37c517b821601948bcc6cf22ef1f3435851758fc21eca8b9c1bf03631a9c37d41a98352003c0d84157810e055a0adc08702b545c60c181be82b703b40ad4715814a1c543e686c6a2df00f404e516d815602b4182407780a601da8b5c629228e19da1d7c03b075d45a63ef86af0fa31f443305167810e056a8b2c371095142f631490bca2c710b42a242ff8c52192a17ec2ff017a0bf28b0c0bf0601457e2759120a2bb1a242e78680a2b71914159811b04fa0aaa397c62506ba141c24546ad8d5a1cba8acc2cb0e621abc3df864aa24f449c39851578c4a1952355c18f03221882326c4810ef6193435587c8a28f451c3ef515589ea14e28a9c11b055945463158648a29f05240af514d8c5244aa88ad1150e61452e3e091498faa1c7a8a3c6af0f7e19328a2c2550611450e21985f4a25b198429d912d0fa5450631c86230d260ad432a513f8f221aac3a4830aa27b18a4326513b8312009289cc6af0e8544de3188678a26b1abc3a1830aa2670c2c14891318e861ca63f08728a25f1dd4896c7d50f1944ae32b86788e4318b432546a98e420c2c3548746a2531f7c893c7e10e39449614290e58cc24394390512384e60a12890c4610901447e13981b9051d1ede3db860aa23b114c2fa47778f8a1dda88dc6350d011b6e35586daa233010c0d551178f0a1e4c39c477f8fc21dfa88ac7e10f7d444e354872d05214446373910f8f8a1c82132c26d04ca030a3a7c24903e11a6e1a980070e9e1f3434d510d8a020f2c1ff510b8a6e44263e187c50f1d441e31882dd051d4416006802106cd440e02980d900e144061688adca1a30cec86850ff81f6007c0d650fd84ba43ee37990f98f9a1c5287bc0ab015e14c431e84a8a1eb1a34879c2d10cdd43c63d586d4a1df016421390ed871216042c48620a1d702d405d8024a1d315b4873c6610f3643963e287d6831306240c58620894b19042528059084e0e22871c431018543862828402a1bf185430d84a6a1bb143c29d50db8a0a101a86cc053076601d286bc6230c6a195286ac05301b201d2869c053076201d2868c08b084e0f4a255c4ab0c2e12922a1c5430a8219ba865c08b066a432a867c42100b20e841998388875f014c06d83af00e90ea6029842107520e22866c05301b60ebc03950cb87d6107c1e950c98cc20c243e987d50e89431e26486610efe43163f087d0a18706340f850c18c96159c3e087998faa1e6285fc5050cdd115e27484ca888b111422b80c2a17b192c33b87bf02ab1f843ef40f381e6055285dc4bb0c9d42e6316864ca16f11b42378024a16b196c13d82d7059142ce0c68247039d) (ReplayFast.packedGroup 6 0xfe47f1802d21fd43ee0718169073e43ec0354f6183063d828fac189035d473e8dd8068a38310bc8dcc333071146be066822b03ea45e28d3c6a50e393fa62068fe8a33f0bf417d863d1dab094433f425984b2032474f8e131fa241240998ef88da718f433f42599f66060c11580810da63a7c70981f703ce09643838307237a06fc1458ef9233e3b528d0c0e5024104360b480e30219467e0998fd08da73ecc0c18e130da645aa8cdc1a7031616c28ccc33307460daa8c9c67d04a20c0a8c8c18322d708ac8b5518da1ce15aa8c0c3a32179182e14786ad0c1545fe199836aa2fb00f407d801f035d45e60c0802b03ce484c0324f619ec2079a8b8c22b030245ae8cd81e6a2b319843a5830a866f0ce419b8620a2af45e482f50d78d0e435a89bc68b0c7a146c33f50ff80ca43ee35886cf02193af6394871c800b00147e241e9806e4622002cfbd1f6600141458183045a07a475e8707237a06fc877c1d503a2384c7e88ef91f4604cc3e94ebd83ce3af40fb8e929d7b07ac0f382c703ee3af20f4c1e91f8941ae0728f63825e03ea0f4c1e91f793cbe06b809c855f191415841e99f6607a40028fd9055e075470942af830608b414590b30dea46ac0f582c71ee5044e8ca811283d307a47979049026641aa0f4cf6303d23f62153c2a70c320aba3adc75b06f143b6071811284b308ac12c50d580fa469a33cc6570cf1430e3169158a17b016487647e1845a43ea252c4a5094d1f7619d90ee83cb02040f247db819e48523ecc657235d1f5632b90bc8fa7010c87f47cf80a6489a3e6c05924451f1602c92208d9b01f436647bd8cb646e23dbc65b239d1ec632b916a8f5f195c89b4069809601a2032c04b00c9019e025806680d7012c03544cd8cb21332264c659099106fe02781be812b01f404a41e78102079a0a7c07f029d0de60288378877f020c1df437780a20dda1bdc05106f5070e02781c28383013c0e04113809a044a087c04d021d04460268110877b020c1de41eb810207aa1e0c083078119d632b86748593196c16444cf8cb2133a265c6590995115e32c8456859f196c16742cd8cb60b32165c65b059519de32b86768cf7195c33d407180aa01c23d6c7c50f6d1cb63e2872c8f371f143cd47938faa1f4a386c7d50e191b963ea86e48d3f1ef434f46f18f7a1bc23a6c7cd23e91d2e3a6874a8e771d3439d47278e9a1c9a389c74d0e251bb63a686ec8dbb1d3436e47918f261e423c2c7930f091dee3c9877a8ed31e4c3b446eb8f261baa3d3c7b10f4d1d9e3d887668f3b1ec43ce46a58fc21a923d1c7e10f451d063a087ae8ee31d043b847898f121eb234ec7cf0d391d463e787508ddf1f3c37746618fba19823ebc7db0cc11f4e3e986608f771f6433047b98fae1982305c7bb0c151ece3dc860a8d4b1ecc30540078d4a001a351c6a3000d1a7e34f80068d3b1a7400350b3809e45c282fc0e3009a4632824c0d3006a4622820c63722ad1d3e044874e87a7022c1e940a1810a02820e3c057038d073e02b81ce8397015c0e541c980ae07220e6c057039907c604481f09f0f0224861448d8c4a12321c4c0590711048602a812080e7014c039407980a601e204fc085013d0276042809c8147021405144938c4a124a247c625091d122e312848a89231894248407580a601d232ac6230ca903ce04380f282a7021c0a94159810e0562772c12f24151c4601c90d48e0b036c8cf46f780ae42ca20cc68b0cdd00160028fd884b309640f340059f0e00147e28f731f663ef403f822f058e060c0f587050f9e1c5c70981d5019a3a7c0fb825c814b013c032802701f5001600280a520d63cbc09784191e5d02960528fbc8d93157401246b58f621c42052cf87000a029477c812f1fa102967d980a51dca1066072923c814b060c0278081045e01540b582c703d61c1c38287bd0f9e1ad437b86c91df2039409081791c2603340ea80a5234215bc7f9922508323fbc7f490cf1fe23f8c016839d00d14016168821e9f2319bc7c6c60f0b613e1e0028fd11eca0154098812123323be27b2c0e51df13d8e06980550e7a01c479a473d806a01548e04005800a3f62369c0d323251a860e8825c800b00147c6904920be3d8c03f816b058e038c027823903060a3435040059f663ef47ab8f73051a05b40c18081045e0b1c0f587070e0a1ef43e786d30e7a042c0028123060e3b5615d8fd083d307a47de8ed5006a034c7c8805322fa3b9276ac183010208bc16381eb0e0e1ef4369803501a6014c8c8803501a6014c0858f6522fa3b52085c16b009e0a3408541e983d23e1a7b0c04d230107a601a80d300a646447b080e3009a05ac82082c701a608bc8c08081010a07ac0f4818103e645fc802523d807a03ea350c1eb0d421c1a91dc531247311c427143258d121a1218ec3250cce0c723b2c7410ec948de01c910280e300dc03851eb889a0ffa36fc7cd0dbd1bee00391eb0df548d6010836ca467167c15e4587830a093c02b8587039148c609684a8a45f06140d64115822a03d2916c383095147168e281eaa19b00ec866522b80a600e403a5229884617d2913c59b00e94896068840f0149470609891c0a32707cc8c95223875601d2910c0dd0842030a90fc0dd0846030a8d3d1a7012901c609680708ed71d5435846c7814a1dac36350fb809643ea90ec5770f6a)) (q (ReplayFast.packedGroup 6 0x405295cc62f0ced4ade11f820d030e07c295ac7df0f7d4ace239849b067e1882956c05525594ac61ec83d71cf5479e8f390b8a55f0aec32a52ad80b212aa955c42f0cfd3c8e11682311e454aa60218100a54f090c17d52a5848609ba951c7910fad4a86044824901851a76196869d0d654a7e3a2830aa53b011c0d6529b8a360bf2133c26705a202641115299818202bc0e4800f00e94a262139288a52f05cc12482fa8dd313ec04983e90dd2058a94ad10f0e8d40e62819038a09b06e482652938aa2159a8bac55122e94a46349866ea51f140c33741058a06122a07fc105001a03fa946c46b0e5d4a2e235848aa5130cec1c452878dda058a81cc54d0a920c9c911832091a340e439a926111a10dbe14386070ad50d961b2801106dd4a16347866e8143035c050528384e61c9c14152818ef61f5a93fc50f09d214e293ec4ff08d6123293dc6070ac949e63ba87990aca181423f527788d6124293ac2d9059949ce32284aca4e31914155526f88d2123a87cc69521f149b62858674a4d709cc16e8290a4d311a4246526781ce054a932c3cb1c91498e39a9261a21e1c0a92fc64502360aaa92ec6090509496e28083cb09b9496637587d6a4af1e3429b52538c8a046c253524d84e20a12925c50f099949263c187770901491630482cea487092418052178f821922903c6970cdd47ce3e184810bf619228f8c47109bd40e603f80812071474e1319216a38b3fcc2fa4fef89d63fba8e1c5d3018546f68f7830aa35718f481d51798796183c2d55173a36e1b8a8b8c785099945be33085f70c91434e32d87d104ea46dc167503b8b921a0281cc8d1206709d4167502da3ce1922813c4f51feb01fc03e81609fe7108c22d80c29fdf11842674fe98492474a374c7670dd13f6628084e29f7b010404f4f73808606b27b4c6cf0d793d9e2ab85aa86f300b41c883790ed6019a7b2cf6520ea0e748384f6587220e5c8394f5f806a027a7abc52308e2137226cc17101da054a079c4d901e5152e31e86808a8f152c33285469e73036401d90d29d8304bc0904e4988e213f428984dc8b23032c01883e1012907ae0fa9170800300047de400580fe013c11c816b22e5000600285911d82001477c81eb1c9216440628f39000116462c88f729d8b00ac0344591800a00047d992490be21642364c55f0d9116467628ef91eae3b947e8458d8b1a16443104ec5a486060c0278f571eca3f640c1804f1ebe3b127b2d243093a3fa47628fd89eaf3d5c0928ff09ebf3fbc2078ff29e73048c0f44f358c7e19fa763c51b0a890cf619f833d0c413b160408235058e4712761c50507fd00060009249019e3b0c0024ec1819e3b0a384c42107111b0e234848a886b1eb43c184c883d7493470940019f7a3ecc002924900023dcc7e881eb24a2492a0f5c2330306013c0f584351fa1170e1d18388886b10d405586c30626090c04091d923461e248ca925105f60c04145867120be170c2f28f688d8703747f784110bca3fd221ac3130486020413781f303ce1c1c8d587092376481c3618ec100521b3403384351d8717c47f74ec18be2179476284111d8d1026872828683d708cc0f586b10306470c0f381f308123cd406a916e9d0b01540bb80c2881307ac35882330306470c0f381f301aa090c189826e83d7090c36b81eb062647c480f41eb81aa08cc0c18081009e47cc13781f30be217940f3903924a640ea000c0011ee5042e18c866e814b18f4345851b0d0500069248fb3000a000406a8fd9248608cc0c182c703d61c1c052919503a6042a1bac6bb0ee210fa000cfd91f66492400081d30466060c16381eb0e0e4654085c10b1df23d5c7d18fd1008641aa10cc179024100069218000814b08cc040804f0e0e46ac8dd91bd240e019403591a9081200b4014838b06ea15bc76091b91d8500060028fb32492000410c8fd90466060c1638f6503d63be438391bb00ca00a475b812f014908661198e8504323ce2742c2330306020402782c703d61c1c8d591f1237646f490386d700ca01ac8d48409005a0e2c1ba856f205a46e481940018466060c0008f67058e07ac38391bb0dae01947af80291d090006922823300020a347ec4e85a3e23a1210cd16f03e608648bc9026a493492400252558bb619fa926c0d91d3d4926924924d1c25494e8d58411240d49369268fd09fd33fa47f7525182ee090c189829d05f5493e2e485aea49b3be474fc0371d3d492e0b48f56a4930364709524789d21ee2922c16b02d23d9a921c16b1fb149063839195021548fe2a8856aa47b030422e522782f60bea912c5070cdd17ce2f9866ea447090c0bd921e9f8b05ec7e252218aae16c290ac4690e5d484e1958376a417172c06150e3866e0daa7e2c25121c500160028fc4a35f09d41645191a3aa449c16450d981b643628bec507091900167b980051f7945ae01181aca1ff0a0c8a48745061143ee210845ca1df17b43374fe381ae0fec04f4f61a36e1f4218ac3150cdd3b5601183689d3f04cc8c442599daa0bea002cfb321de0012089c16901c6044a002cfb30306096406680051d3e07dc8b5400584b203347d9800502463be48c881f303ea45f47d1400584b23ecc0028ef91fa246bc7d1803f019a08ac7728f5702d2038c7f88f6103e63f8c06b90fb1fdd3f8e7728f570142038c0b490fb1fde) (ReplayFast.packedGroup 6 0x4b9c00c800b01f613f440b92ff016602c41828f8912f9205e05980b11dc64bfc18288171f130b8c7794ee389663bf24cac2db11b62294771814912ca09ec0458087050a1c740aa92ff08e2265427282e325a13dee2408f79850a3dde393877c9d173a2c0fe8f889d0f021404480871d0e3de40fb8f7a9e9711ac2714ee39e963b8c426819b0f793d2e77188a50166006c0438f4b038e21340cd89209e9707cc005801b034d3b8e98788729bf30214044822492433ddc1468f4a90ff0a346fc81d31e95125e989828d1d910b6e05980b1010a00640448121092e0b6c43f8f931dc60c1497f892124a20ae4426896502921ef40cc819b044221ca490cf93016602c424b82db10fe3b8c182868d25fe18f496788a512ca09ec277814905961ce43c289210bf618cc265898d0a16173c33f4921892e21fc16d80b11f264b3c452827b01663b8c18292ff1242259298ac10705214c460148064a6131a343414f9390fe3e4a968c50b0f5d23c63478fd690ff0b6c24b801901620484043930911e20524968887f26221a1c7eb812f1db14c4e0438edca623229416b8900a5a30b6c24b93110d261a349685311892e02c400c812105b60b5448188a505c646ac4ca4f618cb63d84167530f85a24c36042800b0112006c985c1ad04494c2600c80b102424b9c97f866510fe240c968c8a505c62652481c2b91fad23c64b2889325c60b5c7eb82b911e1229e3dd879d0ac90b6e16d92d105aa022c04488a712064c1e2f285ae920719b43328322914f125c96892f110ff240c45382d910fd240e16b82e312054c164b482e311254c0e005801b03594bfe045808708e2149427252fd811621947248868a5a30b6c05980b11f264b4497cc30525e3022c044924ea5a3006405881211de619b4332812f06413b8e00c80b11dc544ce3a29061a29247527c9c0b101660bec00c8ee382423bcc0978fca9243041c7c942db81624b9c24b810701660b6c9348921112609ec771906105aa0c1489992df0c5a4be2899c68d11e94186973889324d23bcc1718969014a4b7c7738089058e3ca2771c4971126041c89988f0924302c416d9269092e02cc043892105f6418443f814925a2029445382d91dc5418697e92ff05ae0b8c9789060a5ff05240438ee2924302c416d9269092e02cc97f86990a9223d42858305260605244908ee6a227444c3f24921810e0524490895505c63b8a490c14909de118425a84cb0f0e1cec3db90f912414c0e44781491dce12d487c8884a6034b8414852ff85b649a424b92fb25a34b4497ec1491dcd4bee316827b23bd3b9e0438ee6a5f30a4432492e18d5a1f2a7c9c1490596444c39a489f89d21184258848085b702c400c92e7092e048408380b3025e0b6c16a830505f61a3447a8f9325ee11a42458fd50cb64b8444c84ef029212ec13a82cb110a1cec1ae8661111216d444f52f78032002c08152f58cb613a40a48f6105953e4e970889291eb146c2a442db803202c4090812f25ce125c32d8107001623d497a889305b609ec1688865020611a424592e105c63e4c14289690e4e02944ac84f50976198448785b90b6e0d7464552f5892e052400c80b1024204bc7b852f38b6e227a978c0a5120523d647a8fbb0cdd4bbe2779124a5db09d489252eb8a160b8c3ec42db803202c4090812f05b6224a7ddc0190016189408148f5a5ce3eec47a42db85b623c247ac0190162048409792eb05b61a5c34a88f4a5d71a5444c52e98a1e132a971c2d725c54b9e045808724713eee045808701620064005810308d2138c2458121025e125c0838f9309763eec44982db25c24b8e47882e30d1a25a27ddc08909d24b8c9708f71058e3eea972c02900ce480436652e384ea196c0428089110a05241ae8889113e16d43eb87b90dd6443c0b18287012606641128850a5c318b413d82851d7a0a4296fc93d09622562968c88f09622262830d061096223b416b888ea0c323d416b88989f2702240438f9320c20b1c83c51338c5a09ec16b91329faf18dc32a4497892e3f5c34b92d0a5b31eb43f252d18162125c7eb80b325a20c1496c885525bb0b441348326a5b34b7496c88c6a5bb44dc28d85470a9217ac96dc66d064d4b6696788db1faa23340f980850016006c25d84b1116222fc234872f1172024c0d781a11d514b5e2e485f4a5ab19243e092d38f321e4c2ff8566a5a3125c7eb88270016006c19082d110aa069c0cd8f9ca59f18dc966c6930ca9125e00c80b1024202cc96688db05720bec24b88aca59b21f48c3c62d11bf09cc8ef457f8b6a47a224bc01901620484097887d0166006c3118637104e071c1408ef305ba237c343911b0d06125c310857f11a606e47754fd7915a21f4058808b01660bec05a80871fae236c31b86550cca1a4434388c711be48ec16e8fdf09c2143c4614fd7915a21f400c80b1024202cc17d808b010e0b6c7e5847109ca0b7429288de85b73f2c16b88c31ee2050c3f6808b010a01ec16d82dd11be02944638e9d1fa2131c7788fd7025a12747058fd51f9e031c25d83310826461a7b8c0871ee14b2e123818d03914b2612092bca58f2a84547834b15014b1608d84690916129c254842d0b854b0e21690bc840745243c9820305114b063e891b705914afe0c981950c414af60c281c88b870ccc2e1437b8aea0dea95dc0cd019e))) (q (q (ReplayFast.packedGroup 6 0x2144403885f12b2140c24b85b91dda24b224bc8070a0621a4776849690d3196c97648638e4e1c0a42fc0b3010a022400d808709de052413d865b1f163a3c7a681fb0cc21cec165828d038e3e12428c1a7039e196c428894109f225bc2db82c78cc21c9c1634851834e0004428808b010a021c42f8863128e24942db809309f63a3c0a4893d1dce1384975895490cb112c2a6485f834e000442884f910c609ec316865b0116021404480870b5e16c42dd861b0a9e138c42f85b901263a3c2e487d102924c144b481550ced218e0458085003a002c7bf4851834e073c428850509fa139c13d862d0cb6000404580850016022400d85b10a9e06ac42f8093108a3aa242fc92d124a4314230892690a3139c13d862d0cb6022c044894110a214044ac84610b6225bc2a785b721892146000892b01262504042801d001625bc1b683511d691ece3d985b38ef611fa163c1a123a9073e00082c7039e223c403889302923dc2272c8890126058a0e7c2c709ea14cc0d3865b000209ec42885b70cc21e4c39d87c10b6642e427292df02924bd43db82d5039e2552272c08b010e4bfc238895525d613922d9c2db0002069c16384f50cb621442db87d102aa198439d827b0c5a02cc058808b0112217c16581490b660c14234863d094e19f42d745b3900e14cc05a80b101160224431853112d2437c33b85bb0b65218e34691aa90bf201c16a885f02924c1497191aa90bf000416384f510a20b54403853305b602d4058808b0112073c29890df0b61073e0d3827b0b6e3d8416d80b3010a002c00d80870d1a18f434085d5039e06ac74448518a6602d40588087128e201c978895f0a6226240a4850f1f290b1e0d38001058d20ee2dd86768fef1e4c1efc7c10c9d0b1e27a84b1058e1dec23d865b010a00640058103090217ec3248e7904061f02163c65b0f921f5c85c92f2834f00040d380190016040c77841a7800202cc00d880710ca071c40d885105b602cc058808b0112021c0a48f4d1f0a06e4146886f1f1e0c142e785ae80030b6c3fb8995107622fc987885104f602cc053800b0036021c0e3881b00023b6c1ef830f034e0b1c74f92f7050a201c38e8865236e0524165892110fe3e0c0eb8e0287bf09ec7ad88690d320f7c42f88630c4a19ba42fc86909f24bf40a4827b0cb6198439d87b7059621dc16a80a487bf022c042801d00160f7c337885f0c4a3dfe202840308960daa7adc62d1eb6218c2588f4a9eb718949034edf8c5a47a276dc27b0c5a196c2738edb10c6141c42f83df23d13b6e40d800b0036021c23d92f71e9612c497e81a702924c4c76f81d11db53d2e1428e818e4e1f2c32440018166006c0e3930f10a20c6c189831900023d2a1efc5b510d9000604580850112021c1638fbb25ee19bc403850710ca217c0a48e8107be00027a5d30f01660c4c00d81c710a209ec32d82c725ee201c97788649dc7443c142449789f613bc49342c79dc63bcc16384969da7021404482229ceb159c710c79d0e4522fe41d930f10a920ee3fb899505b602cc00d883b10fa071c73a88270c5a388446384f50e421f043c986591186201c45f88cd0962067496a4e838c8248b273ac5b71199388671092f71d063b4c34c882703e6002c00d866f0a0a22e404981a70336021473a4ed38016006c0d688451a4d3a0e41381f30016006c18781a71de6066c766828d1e01388634c882703e60214005801b0c4a140c337830f0632069c0cd8ed31c423bb445c80931d060a347524ed18a0649a21ddc4170b890ee61dc83bb23093a46044808b0b5d20ee0458089260e20ea744ce8103f224847bf4e819d023a241468e909d574a1c3304497810e125c779483b907619b433280b301624be41914e8da1ca475241dc2db10761a5c7684e8ba0c21f0241dc0850112021c18c8f4b10763a2c042808703f207d4746483b861e052441d8eab1dc53d2e187831903e6002c00d81a71d0e0524769883b1d570b1c7794e219d5607dc807483b83e6002c00d81a706320c3c05981c7014e4bdc74f88071126388441d4845833606844224eed8116021422784029dcf022c043851509c13b8e0448eec9da702247cc4ed1811602247c84ec989e212c43eb87b90ef647ca496c5b712593886044819b1d0e37841638fff1c4207548074de1a0163d6c1468ffa92fb12cc89047f78036006414082b905b61fdc00c800b01f602d400e862308d218dc93791810951201e045808709fe3d2a3fbc0190572002c07d80a723120b6c403887d0fee223c13a828509f21c943bd8ecb12fa022c23088931c923b8c44c48179c92224a403c81709f2201a40bc0190572002c07d80b30036071c16d88370572029c00591891dd6378c765828d03aa3bcc1898eee900f006415c800b01f6029c8c482db100e1ff413982850e4a1dec40b808b1d963924461846112fb12040928de2902f1ff477188c6900f006415c800b01f602cc00d81c7014e462416d8817100e25f47658de102923b8c4ac4de1810e37840928ee692fb0b6c059801b038e0ae440380a70016462405a801d12fa44dc28d84ab0a8e16141d3838892fb0b6c05980b10112021c1828ec912fa3b4a764c0871da20a3476493049da337b40928f3a9d93052476e497d9da20b1c764480784f6021c403828502921c747648edd236e0a3416548178572) (ReplayFast.packedGroup 6 0x245a1bcc53d00b2015c3ca89391f62167c20680cf08f6182c02c8055110624fc31b84a908e2117c02b8017001200540d6891306d63eec0cf900106560de249cc53d0c16015c0298009002a167c0d68913033e386a47bc19f11ed1e562cf87949117400c0eb90468f2b14f43058f991215182e02c805700a60e4c1cf8e308a7b016402b80531eba4ab431b853d056e1e547c18f711ffe40243058e3320ae0e5c2cf8f851215182e31b8f550d0e166422f85e322360b547c28525111625244a189390c66154413986590c15402631b805900aa12a27ffc63700b2015425486371eaa3e0c7b88599201222547ff8970a01318dc7aa8f830b3e16647b884af1106245c7ffc52508be002400a81ad0b3e11ec02b801700120dac7dd84af12d6067c1a690009f7718cc489890d04e6067c2a88659234e0a0a7c1c637107a3e0c7c9c59f10593e0e2578f8510653dc67018f710b323e0c2578f8512913dc62b781b91f0612bc7c2888a9c0716642cf8e029ed7067c44d81b912fd1e567ae853d056e048c9568f710b3e1e52447c1d103a6390a40ece2105051e5602b8053001200540d687951c6a416c80385f10bc600ac447904b20ba075c06682311ff601923cac009002a18dc0d6859900a620743ca81d31f251e560298e29207a07543ca481d80b2207442381bd1ed6178c80485f11f763ffc83a500980b2014c73885751cc53ffe0048015035a01640668fbb206e223c36b8ffb800609727ddc82d002e00241c8857521463e467c2836a9ed702dc02c80551ed642941468575212a464c8584f8b9f223e1449f453d8a7a3e2a7c8c8090ffe3e1425788029f173e447cc8f8a9eab02ec05b805900aa3d542984f918fe2014c7c88f939cda015c0298e35001200542f88e43035a07447144f918fe2002400a8f9103a607543ca81ad20791e5600480150be206b480b453d9ee23d7415d863700a6002400a81ad1f263eec7d38e1700ae01540e9883d105214f43c6879522921d2c142830b04e20b541584fbb9f32167c49f4f998c6e3e127c9c00900263e547c98f889f2b015c7db4f718c6e3d7402b801300120ae47b88f8f1e3e3e4e7c281009f231fc402b8009002a06b4405819f200d3e3e00980091f0a04047c48f8b9012200c257859f0ffd3e2602b80551d9e015c02981251bcd3dc631b8f5d056a0ae47b88e8f1f0b016402a8f7f88d212a2747ce8f0b3a24fc4048803095e1ffa49fc93f096e12cc488493f927e12f44854e8f9d1e3dfc7c184b3129206e44454f83912a06e44b84f7f907a12cc4194f7b820237ca7b8cf5d0572016402a8013001218dc25484691ec3040477e4e8f8fe23a3c3fa4f5da55a3d6e05d80b700b201547eb86870a6218dc7aac47109513bb602a8eed1faa3d360928f549ddb014c7054ee7802600240804edb8f2213d429b4eb385ba1ebc1848ea98e961faa748d14905091e3e887878e9d1f06e44074e899eee1c0a743c1d503a6403273cc82d1c07220c0dc89169bc3002400a81ac932b015c02a82f1054d2626335930a92df0ea4322833c8ecb44c4185476186560e3c1bb475382fe1b1611d81c0882b031c20a84c7065a0f741de87610eca46ec3a986c500d20d540ce809492ab473c3b74951806a034c039493d8022005c00e8023216e123a49ac40b07ae0ef41a9892d8ea61d82495d0eb071110be2178388924f16ec74849258d124952490c33507a51e2631f86808ec71aac0e345c1877e17043c4876291eb05a487641c38466070a1e1c50107863d5a3a0c0d300e91c2e0f3870b0e821702469d1bd0c9d22fe34588f49133005c00486951127153487c844f06d1223e0d0819b1081222602b81c90036030a437c7c10f32159242ac5cf0c7619fa428c469109b191431043e98b6a0fa2413c69921e51fbe01b807686df0d341b784830c0a18242b58e2105090dbe3bc877d0f3a1c9c1b747ed8c0e0a1a3b3c645094d13962fd85fd1ef5125e31f82f12611101623884dd251212b21f4c34b0ac90eee1e58404877307b42d641e38b72024c0f0c7bb0ece0fa20dbc645094506be887879b24f60a120d5c4e90a1e13220d3c00d2469053616e830a8297022c044922081234c3c000408f818e00a486a407b8a1614ea000c001011e215443e82db0166029c042800b0036071c4138091036e06e446987cf119a06ac0ce8e1f1d52031c7ae80871efa022c80f88d30fda21f405980b100f60a3480c830502d219c42e783bb2049024642a80850016022400d903f1d6607e40d58ffc811f069c24b800109ca213449a880712ca21cc3f7808b010a01ec00580890036021c4c281af03423df4754901f2012052c0a68091011e07840f183b8909b201c4b288730116021400580890036141c2d78985080617ac0d7814903423a1a272c1a7092e214443984e505b602cc058808b010a002c044801b010e21bc201850112ca0524978898503560c140e3884d033a3a246f0487f85aa21de31d915c90df022c04485e30b5d214600081a7092e213449a895110e60074005801b130a0db40d58351033a406a40bc19d0ad913960d388a5092f000496741cfa54614e20d3c0010116069c0e784971132214440b888f09f24bcc32d81490cc21bb4272885f8a0a3bb2428c807112605240458085001602240438f8b1d1e07e48cd8f7c892f0b6c00081a7039e)) (q (ReplayFast.packedGroup 6 0x1b3606386cc8eaf1a3497745838b061d5a984c6911fad1d063448854806b00d43a0530785724b3a079c17501e53f8e01e8fe2a2371a1c88d4f87848e3e1a48fc59b123d4c1603f808120654bfe218824b01854bf68888284a5f3195c32c8966a5ef196c3dd52f58342082240cc19f10314bce2898544a5df0bc43c452eb833a16dc94952e38482073296fc01f001a06b296ac0e5001a00841b5871706d14b4614b81caa58b06140e552a38c3e0ab2928c0d7014548d6218817b0cfa14c20e1c183038548b631e84710a4a128a8f9c52523e1473e0218102a35713bc50351a986a20d3453f46d5997a0d4464f41118daa04428d3c17f047206fa7afc0d31ebd466e23584dea32705d493351858196104486a514f89de453a8c0c621066e45ee2ad8024a14318a4850515d8d2e17d21dec32d07ae0ef281fc585085d222e44581d5207d3cd61808f3505f5136e21484db0a61452e07691c6a28f15741e485aaa243004407d4ec181ca0a64760476182ee0c0a3abc6150c1e186c35587518482072221cc04101390d4e1cc83e10062032c206832b0ec21d5c3ac87510ede0d4c2598438a1ff0cac20685910d821d641bb50ed8b6a1592437c62b0aa221bc32548099012016402a84b1102212ac28583788d8b15d436246f18d821bc40d250eb8a0e1242853c4eb08c211fa850d1470ce9426e344867ea10f3dac1bc507b89ea14fa7b8c05500b212ac05d80b724fa3dc429850618d1219ba82ec75f077d415e16c901aa08f0fec877503f83a6404a00ac059001200540d68d78863707f404a410b8636042a812c17f037d40263938288809301247b5c50b25593cb68a582849e170e548434899873e4202024c38b1e1601247b58899072a0e441cb90091e59402e2ba8752a013402c8508541213d3cb602486950a9a3dac44c839707223f9c7969008a03f16dc0d09019851239a6710856c91333c2c0248f6b0d2a0e2c02c88991cd20e741cf9019212d39a602c838b214a0e6c80c9098913301647f68f6b073a01247858e690a8222627f0c6452589226602c88991fc139a634a838b00b242a41ce839f2136429c73485489ed70124785838b00b2014c7b590251cc639841cc901f1cad4096029838b204a39b41c6901f1cb94096029838b07260e3c72d901f8d2a406280dd2b505fd40662a6900b802e0024244850506cd3dae7968f6b0716005c00483692015403e0fe8714a01b0e3c720500b80a6383c0298059071e3842804c38b1ef7005c00483689e8b11a40824f2d889e0122734c01700120fdc24483669bbb39a41ee8ddc9d033a0438140499e16012480049798a0e1b0a44ac5fd05090126024837912ea3dc47c289790c8a0bfc44a8f2b8f823c9e8a491229e4707cc18382d29e173c2c02c8ef69e173c2c1cb8efc9e17014c6f140498a6601223c7c72323c6076a024c0491ef60de47b584bb095e25347c2864509ea228c29d878f22453be630d861509513b6e26d916684bb0b4490340499ef609741cb8edb00913bbe2a88564809309741cb80491ef60de402b80151ee6212c73dce7b03a6075c82d85f1209539ee803903d03aa17c480b425d86f2097425d84af129a3dc47c289910c8a228c891871d02aa1ebc17188d684bb3dec1bc805900ae429482c85f104ba41d273bc6411f0917068a4828880933dec1c58379017602a402c80491e8e11742e084bb095e253438bc50724d1170602b80591e323d1c2f88f2d04bb075412e40499ef60e2c1c88397009217046f08f0a8b83015c78e81d306f2097676d884a809302ec054845d0bc6012402b8f171e8a15d411d841b07aa09748048f3e84bb015c78b85f11e5607540668f4504760f5405c801507de39ec12e81f11e4e07dc8d4917b0d9901261ea85f107d60fe42e0804884bb07cc77780cd03aa08b412e87170d7e1b347394049816e015c02a804900263c447678f1b1cee0334791841300523be40f990d502a605a47b74ef9817200540f885ae8b833bfc77c8413066208ec2ba85c0a0130cc42e04edb8c9e3b6c3e45003872241fa800c0130012040a7ffc6290ce93eee2ab85969f1f0f2c2d54f7b9f1e0e6c1cf8f7b07160de402c8017001242641b58f851f2319042d04f8f9ef601640298e109f170b648a64f838026002407d4f7b872a0e4c7b54f718c7a3e127b5c0531c2d3d768b487c09eb7067c8ea4e8f8e3e193a732c1a10b6e15b2701c7551c8d24fe3548702927313c429c490385ae3bca40bc5b7102d1e560808ef08eab0e541cd907a8a7b1ac43aa837686f314f43ca8379120514f629e8f929207002400a8f9503a606b47d347958f2a0de431b8053002600247c28f7a8a7b0de429e863712060e2c02c8053002e0024731838d1f223972481c059072a3fb23cac3790a7a4ab431b8f851eb60adc3ca883310823e4c02c8053002e00241c5834d06d639741ca90988f2b016402b8009002a1e54481839520b2074c0d690369207015c0298009002a38d40d68e290b323daa3cac057001200540d68e03200e167c329c19f12250de67c183790d26240c31b91411f1e3e64747437986f218e4329859f1f15194e02a8053056e04ea1bcc59f06f1194613990fe86f30de429e80b9016e01640298009002a06b43ca8393073e391c7328e250ca2194c7aa81d11c82179417d911a8f2b220c0dc860b8b32) (q (ReplayFast.packedGroup 6 0x18a495a54c1834240228fac04723e952fe1db84c8840f095410354bd8d121a02a5dc52d0cfd52e63448788a96f03441188714a96b3ddc24253ff83424ffaa20c19f288152ce25993658f7244943bb9364a9634c2ca57d12927b550dea1b8678a95b0684a308208a9570adc32a47138e261e82a54c30b294f4a5414254a58512528e8a486d886fb06e42bc434386fa0d0aa50c19b150d527e15d8fd6a93b129c254842d0a61526e01e8100a93309cc7bc5497897a316aa4ac0bf08b9524e31d8680a92316ec16a911aa91f1d148fd548d88e64e4aa45c47306fe0d0a85cd0b90cc152263bf84ca9ef33de44be54878f261f8c33d45378866142c29b548589724d9aa41c4cb2903142c341510ba2161922a3fc46108ad0abe08d82ae86cf003c0118366a2df45bc39382830c0617f481652e988c24ba2a3dd47b28d551f625884b5097227caa3dc4b3096e31b2a3cccb509763172a3bccb5097e2842a3acb99095e2db2a37d46f184151ce12b8308a8e3331c2308cb2a8df12ec601546d970212d45b3546b943e27dc2578a0e8fff01243ff4fdf8c5218b43158ba49fb73f7c29a8fdaa2df1f2c8b754698c523d2aa33d25d099551960cd8282a8c706648d95461a6aa1c3aa2fc19b27b551763c9945b8e8a0c32a2cd45102c9460631d9180a8af07f414453e58d0e4f929b7c46926dd1fde3fb85f70c063d2aa2ad3f705fd20762fe881ca8a74d3432754518dce1bb488786610c060a129f1c1a10b6e4f8aa27c4f502bd512e2db944aa82b16dca0a544d8342067c51d544b83424a0a2adc6430ab61882a24c1a1033e2902a23c4f509de331aa22c0630255510ea218c1509da30aaa21c4e909e6304aa20c1a1147150fe8878286a5fb09cc97e8162a87b13fc235848b24fa50ee19a9439808a0da2a1bc7b90bfa3b8aa1ac6290c563282a19c19b156550c673a8288a85f13ec27a8c94a85b13d427d8c92a85713d427d8c96a853336c2798c9ca84f13fc235804700861242a12ccaf162a4bac54f5423995a13b4643542183425012a0fc4ef09ea3292a0ed3b7197d194616e8650a40b481489e541b8b6e1e4aa0cc5b30f3d505e0d0819f146150560d090e8a827071c2cb447f895e0d3423f541189d613dc648540f8f361d1aa06c04706d5502e1a89278a81312c462f54078b6e4022787cf011e1e15d478453d789f24f5a9eac4f927a94fa628293e8a80b066c550540388aa151aa00cf79090d4ffe0cf8a42a7fb1c8c3ce9292a7f709cc31986a4a7f30b548a253f78f824524141860721814fd60cf8a36a7e7388414450b98e9647ea7aecf5d21714fc632b8660a7df03fc69353ed889a2db29f5d10f112b1f0c44a53e9889e15129f3c6410706128a9f2c6350cfd4f8e2a88e7527b54f8631991e8a7bf10cc2dd85f4a7bb06849edc27305054f660d086572013402433053d7a77a2cba9ead3bd19b543b61a890eca7a7037413753d18f721e6c876514384aa450a941d2830cc14f3e30884dea79b012444153cb89f213d427d8c7ea79300fc04f53c789f632129e2c2dd22b14f0e0cf8a7aa7831e7c3d087270ef64ee414353bf84aa087a9dec4b126cd4eee2389272a6bf0b749af53b98c1212129dbc62b0c954ed631588de89cb13949cc53b3827e47c29d8c41f085617d29d7c19f252515fe32b86290afd4eb60468226a7571c94393877b0cc2180424253a98b6a21ba9d3c63f0d054a069408486a6cf13949b353a58dca1d129d1d0e70acd3d761398f5ca7431904310539f8e060a141398b46a73b48542d0539b8bde089a9ccd34d0c914e5e25d84bf13e94e562fd912aa72718f4310539185a24a429c7c0e701f54c76343931ca71b012448e538b80922462470c04911c14e2616e9330a70f0524819538581b601d29c1c021002204029c0c6230d2219ba9bfc47300494df69028648a6f70b146b953798c620b7433b5377a3a617d29bac68d0cfd4dce32084a2a6e319042cb536f8c6e128a893d127235d4db616c82ff222a46ba9b5c63b0b2d4cbe99787e4a6d3448c894867682b705c40ad53678c921f04989d1490eea4c4a9b2c60909014d8e3c8853ea6c33d74327535f8d52448a993c657264d4d763e1864ea6b71e4c3dc87c1221e225644a864aa6b31dec2425357a50212129aad10f05114d4e38e8282a6a30bfc9a7c19f269b17043e0534b88c206aa9a4d25d09094d1e891929506194d1606886c6a687143c80d5341861a47bc325478b8efe1e2a99fd10f0f054a163119284a67b00440d652918c464a4299dc043044d4426884864ea67340cc89391d4a66f44e48d752b5a56a192299ac2d917ed4cce1398f2d21714cc68de90b8a65f1f0c17f532d84d24572995c7b92653443c89153278f2647b2992c2d90f794c8e25784b118e54c862438f770511242e024890aa63f12bc77e531d8c6a1a0a98dc0e702054c660c381ac9ad735a429a8d6aa62f0b8c8615313a4ba1202968c6570c5240b2925c2bd1b65078e27d81e2882b00ac20a50c38cb6430a49ac32d12691ba62dc86e88fc303343f0431b805e0c6a4bec4eb12f90eee28083ba90a31894428437b88360dea11ac4e92495079611a81e4a1bb13a486e418f831e4b421dec40b0779136e0ba84da9db705d476d4f719da23dc296ec69725b94b3615c92cca6170b743d752ef81ae027a3e6c0d90f99) (ReplayFast.packedGroup 6 0x400616a94809ef703340344f71a4c60b2a7b5c4f12779244e13a9468914744440af40a98c6e02a441e8913114612fc2588013001219147b580fb1ee2200a7b5c05500a63cb615e813a932344a438148a381523cb4322863d11464d7c4c849138152244c7968f6b06f202e405b86450c7a228c4c8830305ba0af483c4f2d8c6e23fa78ac2d7110d244e7b5891292eb13cc3c9492f81a20c32489c83d0c4e19243e4879122a91b1620d817f0d89241e1db85aa91431ccc443480ba752202a443c2750595216e13d828e8feb04fc3db40a98fea02a431b8645114609cc41e863d1322195c9c59215126213cc4c085b5224902a63fa863d0c82191441e80490152263c45089170cae485449784f312fe16d499540a98c2e1fd448980a90177141c24540a98fea18f40248887123a20f430680bb0152117448384f312ea216c1688697265a19bc2dd84ff29b6143c48649758b724c9a489c8870c1a3dec1a280490a0e244c43785b704ba216a443c63d0c8a02ec05b9215255a14c49458345276a221a44dcf2d276d221e44393a911351fd641e89751e2a4ab4285863d0c8a3d843fa8803102a12c495a82e30ff13d8602a80530026002479bc10302693c5641e89750026002409184bf1ec125d680086370c8a18f4320898b1146264405c80b700b2015c46b83050e060b8c38e8f151e6e05542ba92b892e30b0477844ad8c7a016402a84710a4a12b2488c4f9090d231632d82750d4920f641e88c512ea01242cf891092d709ec16b828e918b25acaa489710c56192c3e091491eb62312aa4c0490b362442aa1c2b10c3e12a237dc17f0df6469a1aec50706b9507e27c941e8637032418d54ab89fa5522a2dc6572a854a2e27f928aa07318e434894aa8eb71a6481c46c58aea1d6c3625457873600b40334203a8ae080632e82010406516aa2bc7930f721d148879457061955de27687b8aaeb140c45f5573806e01ca2efc63b0bbe1a02ab8d14f2adf444438151c3a37a192a2e8c5d1238555b628f8924aad70bd417980c2a94f529ca4b55698a1e1ebaab3c03b00ed3e1e2d68f870b2d5596043808b09c5558e08e8ef8aac30474aafc4a92abb5404253555b853e1882aacc11b24a6187c938555784ea0b6435440f58c2e186407a411382261b82aaac6450951554e30e8615055551d62308484a8db51b4a3a446f88d611bc8b354e7a9ce311aaa8d36d2a2d553e10685f4aa9b12fc63f554b8a161522aa4c51323e1551e13a90aea267066c89955458a261522aa1c6590cb62fb2aa0c5c70b5954fe0fa91aeaa57022ca9550ad85ba0b645625093a12642b2857c2d90595424e8578673212554f6278853eaa77029c059826e85530aa415782c4aa735414426c471109954de91d84e0aa5b0304a965535847e09142d65533847e07c2a98c2c320f152560559494aa5f095c0ee5183817a460a952d50f254954b6057826e82e305c40768120aa570cd40125529866a4ec41e9552787a610a42555517aa2e2f0425a8bdaaa2f12c4a8b55258a16406aa91ca9f037232c2a90c269044d547e25889d086830d041e9546da8da12ec98046a98d520a0a822d12b0f5e4112262c7330f6a1314165551d8236454c938951b849a0722a80c42d071149ae318926aa9cf2ffc16b8ba6a92f0b641855133a26651ca75ed3db1d7a49aa980cb6316ce12c45b64ffd8c524c0489e4e878c8654143104e2ba9ce525a53ec2d9167924ae199892a948f296453682d714f91eaea8087ab148d387e7158e1f1d0e3ff2a8cc19b03b1545e25d8bbcaa2b066c8ea5513984e0b645f0551182f612aaa87c0ad01560c02a86c2990951542e2d885cd03e1542657e84b115f140b67ef902caa0b09f4a82541180ae02e4a08550796062cb42578b1a9c7b02fc1c44e2b9c5638f2a82c27f0049540e211845caa030b741718a5aa9ff012441654fd849e07224f9c9f313de12fc62b49f3897212c44f954fb8cea19ec3178bfb05b2310aa3dc4f328f5525e5db82e316b951ee21b853ea8d751eca35949719650b3616c912b23ee0b32715c1d703a238aaa7cc64508ea09fc31054f18cee53e433a54ef8a16536aa3cd4f129de51e2a7cd37905b22d142878b42a2a719148a954f7a3aa2f8aa7ac6450c3e0aa2a3ad475170d53ce2588b40a8df51bc6068c27095e30e2a37d46f096a12c460354f198f633042578ce0a9df12d42588c6ea08b18bc5d14e3da08a3a1c71e54ed85020cdaa75c045020153a65d682e316a5539e16e82d9169549ce08f9272a9cb30c42878c388fcb1cb43f254e381d203ac3105127a3aa0b6489354e184ea09cc5a254df9d160bfaa57d4af26f153760dc9106a823015405b8301054d1a16342941129b74cbc7ff5423943612dc6335411a822508a00bc009002e014c02c836d076950c60d09430a9b3536425a84b91361536657c84c11369535e7348282a9ab12a410c84a2a8ab0684a2a54d3943213b450154d1815a02ac18154cf83422cd2a66c50b2615532e1218302a993146c3a053f583424fd2763c68b1d8d5226a4487d084171c4c10554c79d5219da3afc75f0ed91a1634284eb09da3212342ccab09ee323a228c51f0d091106228844101851abe28586aea3d71a5c191481d903a159a8bdc6410c4215662ac917a86bb0d748f554c586b61242a61c609099553062db94c0a56b))))) (q (q (q (ReplayFast.packedGroup 6 0x18941ec83e11af635dc19a836d008a349a3a6c62326f500561088d0d018e01f43358225009619a4311862504d609540f9838b0b4217c42f296191b0a0e6c1ca84111aee35e400a83650b160f542018d6d0d9a109c11d86bd2432059c3a6443b887641743b6505f84aa58626acc045020508461088d558c1e17942d64d4f807a040a0d3c3d72b21043e96f8d5b2312008400686251a9e069c1b5844d021e033c6b3410f8c4a353c006802106d657cc31182692cd60b141c582bd0516048c072918901c2043a6a7d18904d2188cb3582bd051657cc162812301ce0394b128d4f1ab235546a4905f21e21adc2f88dbd2b79589606791578be2359a6acc2690c4659ac15e828b058a048caf980e5231203846a7839d021f56f435886cf021e35026a7c2690c4659ac15e828b058a048caf980e701ca46246ac96251a9e455cade566babe603948c4805b0c4a04ec07f5625a3120084006862507160dac2f88dbf07363732925c623249557ce8c4805b00260064306861104d25844af981172c4a474ab08c6232cd54626006826b04d2462467a87cd022e5842b3bc19f156d59d631182bd19f946268c4966eace74b2c9648224ace30b14938566f8c460b1467e566d8c4a048c07f966b858a34b2269c17509a6055ab34c0d707f6540a924c46124921322b33c2d905ba2d12b32c53103f2030ab31c623054559860788152aae7036cab94a7d85ba29f2b2fcb8917c60b5c614565da82e29dab2dc6570cb62f22b2cc5b515ed595e01d8074acab036403c43f187e213444905653801e008c1b553b9a7724492641c4f909f6320ab28c14926494e8623493a0ac9f196432d88c2aa6f09d47bc4ea99d524c2a0fcc0b50162022c043953683ef07e40fb8f04ac9b445c267564b89ea4562a53c275294d47968f291d4ac9302cc058800105f5591e04580890b611e3e3c78286ac8b4d3417f564380460084140564189ea13e45ed55a5804211dc7ec95a509b958fe27a8c20ac7b197caf0563b89de13e45ec563989de13d45f2563789ea13bc6155635844a035404f56338a4a1b4aa63c2d9298e525ab18c2790509160e96585830b5958be27a8792ac5b0b644509496ac5719a4331854ca403480436656298a16496ab13c3c50b555896253842d0951588e3358089010a088c000498980360224005808513120002b10c3ab095145a68b486070ad1587e1c084a8ac3b16d440e561b819e03346d156199afa17c46b8561785b22982b0ac62d23624f6a8b5c04722d60daaa19d44d28662ca2b07c19f0f795086a1086252c1e28daa10c6252841584e01c81ad030e06a433580350e22088ab08c60d0c2212a2b07c19f162d1dae3b58376a42f16dc90b560d82f64a826dec39d073e36f20e0c22d0381582e1fc8fbcac1315444535607874636b2a2bc0cf28ad57c600e95f0ac0b14742a456038c5a470ab00c52d124957fe22d854cabfb188c3129507034257ee65c932319b157de25a95f6abf331a49918c58abef12ec65755f5807645faaf9c119026957c633486250016022c201836cabdf0d9468055ed8c860ac2af5c5570b5957a60cf94deabcf141c948437d8c660df2a8cd1e52a314efe2ab85d50b593b6e0738edaa16b0b5c85a830903be4efaaf2c4f92249432632d90c8a32309d48c855e39fb249e68c984dca42f068440e4597a4f2485a0e3c6210b2e1aac0e34ed59c4e0e5c81a42a5801e3b520e3c24d054a071aae4d5c924d157860cf881cabbf17549f255dd8c7a14bc34152e185c618b442d92e105fd576e21884291ecd5766238834090b706e442d55d784ee0a127b9c1851ee5515631485b728a90c76178831cabab11a4ae9c645023612a2ae8c62509fe19ba911d3e52446446a496c50f1ffd0efe336822286ab0cb41df892d06a9573e571819f145d3d8e23492691ec6122aae6c46924a5572e76885032b93011424555c785c609ec16455418aae550287ec1fd019243f2ae2c0e701d6137a761c44f1d85570e2e38f66988b31145da82e316b525ae31981b912d53aa6754814cab8313e43c955bf833e066c56946f1805e07f4378831aab5f00acad755bd8056019aaddc39720250a8e0e681c905461aaaadcc01f01f556dea7180fa9ec703940228f62ab6b011407d55b3a57e07c2490c4291241459e2619166ab634afc3a755af83ae0192ad6c02900cd56ae34c95a98a061532ad1c00d2b45569e13d82caab4b05d40a954378cae50daad1c02106d153b6011802129d93f6e348854c848f3f6c7ee418d831a091c0e355a1806e0402acfccd7196e12c4671559d88d2129aacdc3cb1fb1566612781ccab2f13fc8f953f7823604ea40ed3f70bf220729fbd3f70c95565627c9366ab2703347fd8068ab23102c21d558f89ea073a96cd2d92255563631e867f0a4a562e21483d2ab13187c30c84a6937356244dc84b113692cb658d8b2d096626faac4c4bf09722c52ac3cbef05c62e522e5d3b10b9616aaac2c2ef0639560e2dd932cab0311d4254557f89f64c9aabec2d104d247aaabdc27b09ea058416b86e3236e0b2a75ec6311d79444e31891130f5d1a8e19680330d451b2e02586caaaf31aac0e555498b16170aa40c089048e030a1bbc41306620dda0cac1f1032a16aa076c0ed1db54ae606b841f07de027c00883d2914322843a2519b8b9216b283cc4ff2335) (ReplayFast.packedGroup 6 0x28cc57b8ac904e6216442e96d50e461c748f187a70e52166457f8b01033e15440dc86330f1e07641be857b05260a3c11780cd0b76106c0b682d504be446ca6e8b04adab2bdc8918ac895ef51ac07f8a3315ee166457f8b012d9f067cb66d3f325252bdeb6796cd15ed51ae31c82b70d1e19529a2c41126890aae15582ad049a51aab69c2fd1f955b462a890ecad9f16d457f52cd8c6a4b32760c46924d2122c022836900420ce419984a3095205e409781211d822142b66ca330b322c0457f96cb8aa2141c36183452d1d44c6898828ead930b8c57256c78dfe076ab62c19f2d795b0e29296c188e2496ab5ec7bb0cc21e7439396bcad7f16dc0d0879922925af63f68566ad77153c2fc883b0b595ae6ac8861b2b3504a6026804b02515ade25f913cad6b04fcb164e8b9d1644f2b59cc272d5a2782b58c7eb225552ce27894b2ad5f12ec89e56ad856e3f5ab55d5e114b95aa60d4920d03595a9e36485b08bd317a433754d784ea535a248c46b0796578c24854c3aad61bd42e845dd8bba19fa8d9c62b23650c863468320a58f45343f187330f02530c165415382a605640ba84dc9cb3396c1ec8e58a35346a49638a94a70701149c1836aa58f4b1c8d48349150d46a68d492c6ad4b13e499056a38b921d5a12cc2590d055a86868937f076951ce16b82e3181d4dfe20f83d2a4830e9c87d453da8e6103429e41e5830649040f240eb81d64dfab4fc5190a8e1084255569d8d1e4102b4dc2d12ba149e693c9238a4b349648a752ef807a4bba04fc03d013d5a6634a866ead2f1724a5ec63d29795a567158ba6ad2716e42da8b20ad23008c0f8824b228d5a3e0cf968105115a361e5924e9f57157cac84f9b9f365a3470481d31f555a360eb81d11c0d3e6e7cd8e0503aa3e5ab45c03900ed082e1058566ad1305ec43b5687833e09d48d956858a0e4a1285fc695217d4a3e34a928eacf707b4061520b8b9a482a8c0c36321d543062ff90c092b319942034105ad0604143158cc512b221da644c46924d2575424580f901ee0e14a82918092b35a0c55496832d0a330c31696831716041417c82f712b220f4b3d86270b6e16d458f8c890d1258048e9911d20b95a16b4195e119855a0e082967b226d041631586290bfa17e46648cd3199e2ac40cf82830e461e742b481050b36319ab40ce210ad159f60cf8ab0820b0d34b3e8104acff11cc1c284a8ac0b199c3369604acfb11a4656567b8b9218a431585c719a504161a2834d020a32b2b3cc221044e19b42d38402a243008489056738896436ab37c1251bd559b64fd89fd0962280ab35d4fd0b590c7e134831e9cdf39bc73886731ca95896736839b1cc557fe345956d2bfe030ab0bc2731e9557ce27c95bd9d12121a894d1290f5d56be872945eab230f2c2d8551189f213d465954f381fe3bc2a73c0412a55028e1f780a2a8fb0f147b341bf851a06fa359c02d07361acaa39c3950e150dd61cf853506ea1c2a3b5c76b00d1007602c80c3003a0e22a35c6ab03914a6603a9299021d4dee1d392890e1242b619f85aa911309044444d37866642b2122c0dd0489165669b81c88b1f163c2ca8620a66b19fc30a85aaa39b07547bd4245848a4732909c38d24254b9614691a6a5630334ad7529582ee54428c4c0cf0d950ea68c483a8a4530eac2c592990711486602980d901851c2e06780688d4307d43504237846e1c2a8c4c01121b1455e9318886a15b0e8c81f509fa8e64a54a32505fa4ce123282ec6890186174491489249cdb39b472e8395213d39b61c683911cd927cea3589f328fa130425d8a08a01726ec7a6c5b913fd3a7e2db8e9e9e9332ec9b38ce69d3f16d45884e7f8b6a26ca73ec4b9097e32ba6e7cc3f186a12c46114d85ac2e2a9a622d335187d2e966228bfd05ae2e926b1cba118820b5c5fc4d3f95ea2d641718bb295eb0b7416c8b4695cf311416e82d916912b665738ac715b20b8c57a4ae7a15a2b5c16b8ae69a6f125424d86aa8b27164cacc4d1f9faa3d347054d1b9c56539a688ce2b1a220b64b3382dd29e53446a7484b11a172d5c1718bb0965b30a461d84b1188d26e60928eca92ab35f46bb83e11a191d4e23884a68e9b26e459646f58d125772379d2b11e811bbe3778f4907ba39fa377c3e107ae39f2359c0cf12aa069a00ac01519ea348c1358e9f1ac516460388d2c842300dc08141a5acde046cb3a410f80220e2200ac2111a161bbc0d281f322ae033c00a802b00ce1acc35f8591021e18943798103008a3592379c6ef034a07cc8ab80cf25ca0f641ea80150056019c35986bf0b221ac48c5866b033208943128d311a6e0d942d38d3f0746166c69a96731a52074c80546d78c4a1b5a377c2690c4659b236bc0ff2c21069600a862303e60e2c2f885e50b4215bc3798d1b1b9e06946c8858b1b860e5c6e641a5818e0e2c015862503a605fc3a986f523161afc37786b10d9a069436b83d50696048c1b280ff1a611bce311838b0b42179400a8269019e0e7c1ca86f30e9a344409182c51b65344631185a10dae364c2c58dc48e9b0e7c1cd838b0c4a07cc35986bf0d9a0f541b28dbe8de715bc3a68d1f1a2e048c2c58d1103a61b5c37987529aab011c1b64d15818e4b923b6d5410b411d3631182c51a29005600a820d1aa9005682f82111a1a005406382690e9a048c0f992e507aa)) (q (ReplayFast.packedGroup 6 0x566cae1813f09b25984938889b2cbe2f8c5c490c31981226e8f994e119be226c67051f39ed6513c5d38c1da6521b9a464c4710a4a5bdc8f944998cce19ac33682d101de11c44648c1d09322f5c5be93b384e60b5ca544c1da3ba3072464c2d101de19b44648b51175609cc17182850e3a05548db87af0f6e142c9d948c981de2324b7fd4a7167d56263fa94aa919309cc14282dd0c6211c4336866b0cce1c748a481550e521d14985867724d60c2428585bb020e095426e85f52b1212ac1d387dc89331494b1988c909315bf62c782acadf711c49348f2d2baa49e42ad928890b3216433683cb08e2578c38b567b8a4a565c31e868302e6096242cc0ef05a219b43338858a7ab474c110485988e2122c93e885924f250f41d196f92db63d249ea967aadb718dcb6d9040adf349f423886452baa12a40729096acf730748f08baaa7ab4f545eb935f167d4f5613a91e123be18b45be4f4997aa306ca538ca29e5b11c4ab292692a8a56946e7c0a91f09129623884a523e1358e14a82fc988b107411b48c98b46137224fc2d925691266238852523e618f4341939302e659820a9d12f122103be79680ef093e148c2898525214211c433695650a4e199c16885b51192474c0a992390a161264b7a8d63188a339a6b1c7030e3a1c940aa87911ac630d46e791549ac73e2c481d3d51975126608385b50b3e3f5c24c92af025e34fc17e8d6304e6444c620890317f1358e5ca8b83263e2da269fcd3f1ac512661ea859f06ca5ab414c80ff0932168c2fa845d01ae39cc1f28ef481df3d24796852308e219b4ab285270a26149485091d302a648e4168866707a2598c25483890b8e55042fa8213042e03bab31c6410c6e16827a4cf2d0a4611c433695650a4e144c29290a123a6054c91c850b119216d4168859f2dea3d24b3186150c8259ec2dd8991229959ee8e986670bea16b422c967aacc7167c238866709520e0cb3196b1874e17d2b31c2d10cd616ec2d1914d0c421f8c8a4924ca14302a47aa44db876617d20a9cf2d0a4e148c29285130a1623242da84710cda0b4409f84db09b2054cb30802124e25bd42da90a11e9149c633586370b3e42f425450a1a14230d4ae182d92a8e335c39d862f2d61428613a96f92b86498c3db82cb20662d6416a81df0c8a49c415885af049e598c2dd8c3f1b9e4282b7cd44f22e6551a796c8c907aa11c433691f109ba136425590df2b121d9c21384991e5a0b4498dc2bd1de13cb633691f109b2437c238958905a21d9c25584dd084e126498d80ff006e3cb2464c47111921494acb96f78c7a563626c84a69193199c336927d2a8a0f542389279287a122cac6850b0a46149c464558d8cda47c426c83a3095547762e49632919316d41ea84710cda49f493c943d1e9211c4336848b24fa49e402282d123ba23242cf8c3ea3bb0b4446491e11765232619a84710cda559433586671d52529c5a388c92a72474c2d183ad0be93d262da865f17f2336c38187250dd61e440b283e30a7531165fb8c3f188a24fa077d54107aa0e1cae195d921a2171c1c18557070a5bdc06e845b01b6089c333866b0cda5634a87858b0b3250f41ea96f90b6a0d94320862104e2197c07782bd24a6142c8ee94791e9147768ee901b2bf63f728eed1dd18895be61b282c501dd5bdeaa081ed07aa0e1cae190d102960e0c02c80c321f6149c34a84fd0a915bd65ee8bef1ed62fda955c52d25554da61719368ade7054c271569b81e20562ad2c0f701f20092a05c5b5281506fe11c81be88ff13c423f524989d649229d0c62527410f1e1e395a4ad0713e40b1562589ea0582b05c6992dbd580634b969aa427103490955f18a665a0a81dc6892075531628394c4ab5b031cad6500584d24012a40c057290156161599584ab9718f4b00552188d2572aa7dc0852be152de06b960a898b196c26254ad8cae4f128a6cfff29f543fe1c690fea08b453482252af8d1e4aba208c411296d139627c84e4a5eb16dc97a52e98b6e52b2951c2d12a4121962828864a27713ac974455b84fa156a1dfc1a9035a061c1df5099808644ea84bc0fb01fe01149455081826655ca807c041066a0fcc1b443178192403a188c311062e19ba736c617254517160b786730b8939867308e6d072e0e4c1c78e5a9cc3420484b839d0732398284bd097073e395a840d6252131380e7019080ade309340e6518f8666463a2cbc4f306a212c42cb5109897e44248aa56b7a92e47bcb5b56ef8c120b2ab76d6a9044d452e7609040880b18dc29291f3263a452c202485b8c66216a492c5cf0ead14a62948924add709a4b549520add316eca6d540f81f20d8424751fba5d6503c8fd56e7896624e2b72c4ef02925222a05c4f728155b8e2a8837cadc312dc7a150e78aa216d487383e8adbf140c2a4528f8c4a4a3ab6ed1ef292d4fa634a93e8adb73d8c2545625ac4a429218fc2d10d2e0c7ab6cc4f902bd43861b2836b00824382b6bc1a1252559a62b38e2123a953d60a48cd4a1fb074487e45898c8212a22a1c5430cde59a411344998c4618dcaec862081df387c2d085572dae4dc42c494f509320e1485e92bf01de0a02a7ad4f5091646a47e656d78276347c4cf89a7133a0d2c7e656d588d6144ca558e49066a129626c84a4a9bb590c19e4af789520394a6a4859a45a58cc69b928a8837) (q (ReplayFast.packedGroup 6 0x2ffc3ecc4f510d1104633684711f16137c2859239078e0b4489480ef03e61f647a4914323ee428496884111e5a5bdca538b4a882349f4238909701ca12a432b84f5294e235446c89db097a1e4c3dc912d178e45643a287e3221e0e0c170830d229a0a245fb819f08214b46a538bf29e5b49f4238866d0916011419a95650cd654e4333855f1e5947de336847101de0f1c26f850b0cae529cac7514398722edc32b90c989ea4bb27a4c6570cda11c426f83c705a203bca8887b9221e3d243818bb69e930b4407783c70a16195ca88866723ee3d24a8990c917c13d2616884710cda559407783c72252142c7a490a123ee195ca8887930fc64c2c3c685270a46199cb7384af22865b745a589db178e10cc08d8e83229a16ec9bb51438cae544416c90c9a90e16eca88912d228643228fbc6572a221ee4887870317e53d2632b958f0cae544497647d985a203bc8fb8f4901e24b4433684711f16137c28580ef078e0b44894865723ee3d2407887930fc63ffc2dd87d92df6149c29195650cce12fc258946f1a2242844f0811b0952474cb584f49adf647dc32b866d08e23e2c26f850b24720b4407795650cd6199cb7e88a909ea1f6499582d516763d2425f927d09165be44e58335008a1274a828f2d0d560ac2b7ed6fb04ea13d432b80ef22495bee8fb862905a22ec474082d123ee2ec413a86570cda3e2c077866b0cce1f7caf28c208fbf2ec423884df0a1648e424583350fbe5be41d18c072df613044f247df84ea2d5c14282e30fbe1c72b4ac6ab055d47de8fb84f50cda11c47c584df0a16415c3368f8b247247dc27d83cb179d47de07793269f1703bc09f96950a16464cb7e9703264e0b4427a84f91f1649f46104f8b9f1649f4b204f8b9f1647dcaa35703ad2a464c894970309ea13e493e8cb4ae075a548c983c722525c0c5fa927d20895c0eb4a9193027e0b4489480ef0cb65c0c3eb86eb24fa5b6461457038cb603bc7468199027e434c0ef87d70dd60584a2e808d04aa0882b7ed695232604fc1e3912901de5bf46708bff09ea196c3eb86eb24fa5b6466056fdad2a464c09f83c701de49f4b7e558fab1e2fcab7ec6572a221ee43eb910f0dd61c0ca278bf2adbb14ec5f9569589b21d4ab1fcbff1982054e32d8152ab1b13d45f95469abc229b27b4cf6901294ee633596fca6cb4d945a59695110d4d969b287b71e2a311a9b2cbff029a2eda8f3d2d123ce2d327a4c4f525a10f1e24c9129078d126631b84712956144cac643c785a203bc1e393650cce19b47a4849917c6199c3368f492c8203bc32b86610e4e1bb43a582d1175a18dc238866b061a09540b2815f224a0a24046813f04e2066411092390b5218823ddc59f17511266333866d1e924d94b20847127721eecaf2879d0c0e1264b569469179e43b45f75469ac82579430487d70ef61204a5984af0b3e27329dcd4510cae180c5eb8bf5050a513c39293ab02ca04fc3c883e100f6137a24cc6610fae5794393877b04e64ee424c8351273d4d96333866d0cb63d2413a93cb22493d2631b84710d8649a482096db24f23b0421383830b852166a4b965f06151d9e27c9364894b187415543c78b320f1a24fc47109490f1e336859f07860f1c31b8471071212a426c959a82a713e497640f189f258fa077c1530b3e054c3b385130a1603c4894885901de11c41689469093e3d24aa6966d02363a0ca1a956f2dba30442588c14adbb192c3df81551f1649c2ab7cbcb09622f3a24fcf49093e3dac608956f1795127e60a849f179d553625c954c893f127c9385551a9fa0ac2a34c1530ece149c29180f10c8a11c4335959b07965b7426c84a90cda170c1d383fe82a703c432284712e06046c254866d05a221643b3970524724a242c2850b0a265c1c13886672d5a44a4077959b2bd6077caa8946902a55546a3794792aa2325464284af18a15c1e238866b0fb95c1629385230c8a11c43359661067a42f2b81c7670a4e03c432284710cd65c0c26c96610952213419e85812a015c0e238959b0ece144c42c80ef2e0627f463f8c49097a27ea4fec9fd189a12cc4f649fd895e12dc4fe570390b25c0607f8efcadff0d34af956dd88e2155cacd96611099054e64d8c95190a31441a6815322a95ad632385a0a8d351a4938556fa22649c664b8f6b190d163e335858f05611d9e07884710cda47c426c8766a25319b44645113adba44f23fac63105c619b495a86490a161f048f887330fe942beab796d8a08b2f8c7b58bfe96bb44a438144a5894a13725a2c50b020e444a44dc991261512665be96ff16a103c6238866d09320f1c1e1889b16ba5c0493292712cce2d141e5925b2b365384b7995c30a1604fc26c90af01e24112938c85911362d74b8096b509314116938873b0fd64112b5ac4712e062d04b5a959aae070f0c33683c708e23daca538b4b2b3618dc2cf859909b20e24254570196ba226c24c847124b65bde2858ea896bb1264238959b113612641e1866d078e0b4423884d92dee2cec13a83cb2de6570c0788b5b24e218bc8ef8b5cadef13641e1866d078e11c4168863104e647cc1e596f301e249c48ef8bb6a3e718c426c813f0cda0f1c238866705c61edc39d87eb0f5e19dc28585bb09ba1294255844d0bea0e8c10d8406913712641e1866d078e0b4442c88c908e25b0428985270796) (ReplayFast.packedGroup 6 0x13bc5d749eb84ea13bc4f5433986720cfa4f5cc3111db04148ef4893aa023be219ccf452a4219b433383391125226e19995d48fd33d14234863726125b6c7b183a30666129c2cc9500867f0cfc1e34783829242ba19fc04d01de0b44285833f0f06278c60f84b9096e30c42cf8c048f071e0c0738bac8f072d7c4e584b9096e1eec5db46a3829227aa19fc51b009a0b44333885911365ab419f8c29188e12d422a8c0e867f0b44026889b0cce5ab442c80ef067e30c460f84b508aa301219fc4ef16ba199c44d96ad0236191428582d10f06117c30484610952309c0a492c705aa1fa426683b705a223b4333889b2d5a309c5ae851d0a36087442c850b0d460b3c39d87eb1ffe16ec2d785ab1ece07b419f84450e111a8e1db88ed0a3a077c3518ff28fd30b44333889b2d5a309c5ae811b0c8a216407785190a161e1c3c2873b0fd240cc7ff81df0b7657ac2d790cf25721a74b3992888f072d74333889b2d5a03bc28d945b0a160b4460a8c270c5209d40a484cb0f061e1c3c287ad0e761fa42a790331ffe077c2dd85ac982b2d74333889b2d5a0b44026851b10b203bca2d850b08aa113c0a496e509961e0c3c387770dda305425a8c1b0692121260acc012d060f942424b5d8cce226cb5682d1009a305442c489b81de146ca2d850b05a2226c5ae8b3b175e58ec5d686d10c6209cc230871d02aa1dfc35284c90cea0edc2a785bb0b552d765ae8b5516a62d7e277814916bd2d761718b5c982b2edc5d684b508aa2ea25afc46113d7132c46ad2610f05226e5af8bb9186630a423084eb0292132c994878290b319b4333854c8ecf0bfc3e0914923c21b468918b3a8d7f191c15e46b7829213bc96346a38b6216bc30e824f055d01363368667009a153234ed0d1068212a22c6d6b3082230c210ec11b0c8a015c02c80b909520c0430f82ae83cb34dc3b385ac8303011c8cc40e782921f62071c2e31e7503860818138809b03bcb028157009a3dd2047d29b233d01360f2804d1d76023c073804d0cce038c09d813d022e353a026c1e500fe039c047812301de01340258ea31dfa4ae410b821d0436353ca5b8ff11f7e3e9c7e480e11fce0604015869d2561013604781e50099038e7af88650069013609180ef0b1a0434878804d01c604cc6ef8217043a38ec0c08e2881c739cc10b821d1e520604786404d8b1a038c026807f0d4604cc77e46a39bbe4ae410e94b71cd638a43518e5c83cb039c04780ef03e607947ea458d8b1a04bc0998dfc8b1b3b5c0988df283cb3bf4091812f02663d6470b810d0da243c435f86b70d9a56b41ea838b03ca3f9c1ee83911fe243447f641e5a20a3562073c08f05a219b40f980e71ec63f52073cf451da2199cb6f957501ce3b440998fd481cf11a4336866b0cce04ec42c81e501cd126e063931083cb11a402c849b219e0ccc2c6813b01ee048c6b1889b2b4a1aac95f81e49137006c0448281052e07967ac8fdd1f7e07947db4859a3263dd2073d6db2baa0af2047d7012a423b4407d80e71eea5c047688f8301de0b440f9808e8b1b11a49d085810b11023e768952101f603a407280191e8a11a433686670a92153428e90cb219a52dc42c918f07aa11041148f591fe2385c751804d02d2163404748599da2548407d80e508d25b6c7bf8645057e3f523efc3d90fbd1fd612785ae8b1b19ac20984171fda3fe42c690ce8fbf102c86a47d989de057c37386e3221e1dfca3347678b02170a2c7c12b00c62aba208ce8922bd0f1e33686670a91054e451870281df199c336954505a20f1c07781530c8a163c3b3841109ea4c9a208c76705a203bc1e381530c8a10442c786410cda19ac33387d917622d5c43487f509f61f7c8f98c148fb319b423894a717e2122c1a2886f17dd1d9e16880ef078e054c322858f0c4e1d9ca7091de8ecf054c32282d1225203bc1e386270b1e13d443488df1699163e894858f19c2311c5ff8ba709ea44b22c7c66d1c56163c5f98c391732538444d850b23e204fc7b8458f9c56195c2c790c9176d163e32b964a8823054c32286410c4e0f1c16880ef0b1e44a42088657225219b427a87930fa21d148db87670fb219e428591f1027e4d94443902d09622eb23ecc6571c56344481647678cae13d43c987452c96525c7158d1123cd163e0a9864505a20f1c07791290c82104432b94e10b1e57945ed458f82a61914a7082d1078e03bc89486410822195caf281530c8a0b441e380ef225219042088cb319622e049708a9e882310445fa8cb529c2196caf24411ac7e104432d9044882310447648c28882313d481691590962597a0a9c3c705a244a407784710cda3e2c26f850b0822163cb1f912908e21d9c3ec8bf502a632d23ecd0450cb613d43c987450f1a1f047648c2917c6455442c947902363a0ca0e4767a25203fc6928f2d144232d425c87668b1f104433684711f16137c1e382d101de23543ec912908e249f4890909701ca03a425489eb1e5a2fd432d870304ea4524892874528560c2c90a82d505ae54042c78b9a9e5b13d43fb84bf10d227724f5cc3b13d613d425f87f68fb30b44077866d1f1648e423884df0822149c29191292aca19ac93480f701f24284245952b1e5a4afc0c48f4918761f645dc512d8cb60b5c8ac4f499e922fd49d98b9a9e9313d4a288165011a4f5246ad12919c2)))) (q (q (ReplayFast.packedGroup 6 0x157c428433f85b2091219cc78d0e8a0c2c8008538857f032c3ef428191420c2a127c2d52d2d087628786b683cb0b540a9d6972cbd040e2e4850b0da501ce15e8136809b10ac1e9401d803a0ce408182d704f619b445f804d01de01cc142871d236e569ca5394f482731c9c3e587208207199c3368339009a22fc00e807317fe448c38e854902aa5332039d187003b199c3368549067200740778073009a040c5a58b430cda22fc5a6850b0a3a4cbc7ff81530f82452492e813882a70bfc5a641398b76142c277887d0cce1e0426483b70b5e083c0f691c4820719b445f813905b20f1c2859057172213bc0a481032a8d04e6ab88b9281cf05240a9408f8dd6057a026c01d01de0b44336866701ce013445f8b4d0a92146428582751726052427787030e3a1dfc8db84cb059640cc22f846103be597c7a281e52db50136073801d067203bc168804d0cce581404780a504f604e455881491e2a3b8c39a413985ae166409c872b12d6334c67281492c1d04e613d8e90809b039c02683c70a36167c5fc8bc914da067c9ed872323c61e9c09c859917f904e631981b90aa215ec1cb81da81cf19b4333954b003a4c2431b866d0cd6199c07384691da23d142a48f6309520e8ca7685190b8634dc85e80e905024afcaf540e786723aa400e833901ce0b645a08a4505b2167c53e85991692249c5a340e7803a0ce407780e70e061c740aa91b72256551c31781490b322e3a081c7390e761e143f593950995039e5a18b412c761184a1b80e70e3a1dcc14484850ac62d1a073c1550efe19ec89584c90b7618bc1db8f67169101ce00e82d10cce01cc00980091f32040c02a8053026a527a039c0e7043a039c168801d00aa014c09c8072843b0154029813b1f05039e168801d057901ce15f8ef0803b01cc00e8859089e112432280ef01ce1a74ae1401d803a01cc073c66d21f20134333811b023a11142a4851b0a16136410e80ef1db2039c0a4942281cf3b440734073843a529c19c401d8c8a01cc28c801d1e8a170c7bf40738a8a12aa00ec64505a219b433388bf0a921534b4f851d08b601cc00e83010952187c158948111120cfa039c0ef009a5a7c322866d0cce1534227869d0a92147445f88c3049e087419c82d10fea01cc2548ef90c3e165415840738cda199c2a6845b0a9243e445f80ff0cd61c2400892b300e625bc2208149143525be07f896f052a3bc24b7c2d91de51fd6077969f0c8a19b4333854d089e1a7422d85490a3a52043fa48c38cda43e433396ad0b41165692185b0849f093c25586450952216422a80f31efe199c2d096ad01fe3b6219fc0571fe64af40428220849f19b4333824f0a990b3e11680d128ae07547fd424f849e03bc32285450a3a055c28d87f9043a0b443358455003a1c2413192b304e2433c7a284550e121fa47708d630bc6094c0ef9263059d093e07786450a8a14740ab87f90cce1654131824f0bea433c22a833f1e8a1c2414b87e91dc1165633586450b2a151200ec45b08aa00722a2c66d0cce1514253845508e61c223fcc66d0cce10848b1444b86025562122c30b23de0bfa073c0e71959087607786670cd619b4026821d2d5a152428d945b0a16091422580ff2c76167c2cc88c30ff226644ec89d7139a249e2a88901869a5a3a461ca6117ba2f7c5de855121ce5a3c5e5834507320e3c2278ec325123d1a3fcc4b7177e2f1452e8bc308c21544b62819f2d1e16d4144834517761c74761877f297d15662da96c488975ab4984864508d254847688f451f0a3d8c25396db22420e8c28c95052179111607f952101f511064dc8de2867f19ac24a83a7256642f2122c66d0cce002c00c80fb0a9a249c2f18efe843b03bc10e964f11b6230c277935b119a16d442f88b8843b156408d82d1009a58141e3851b043a19b4333854d0a32091409a80db018619b4333854d01b6046c32280ef03da0cfca9a85b125721a74110886524550cfe08d866b0c3a3be42ab896e848b1564168804d2c0a0f1c28d821d0cda199c2a6866b048a54847a295d51136155c86742458cd6013433686670a9a0b44b0283c70a3608742ac8519067e04cc08d864501de1fa4122801f08ea53e413f92df0952155c1c490cf08961114b5092ef03da1fe42d742458cda01341e3851b067e1564333854d05a2581410e85190fd204cc08d864501de040c6a78d59239e003c122861d1df2155c3fc838908961114b5083b983da16ba122c51901de0ee4122822103da3fca1dcc5ab0772110434e47f985a20914a7e822124860aba3f4c0210022040a2acc2d1058a0cfa10ec6451f0a22ec46b821d09721fe219fc33f0c8a0b44336866b0cce152428d94110ab211a4a908ed11e8a448407d889b2a0a0394ab193b905551566a79833f85a219b43359605067e156413f821081c30024009805301c1084608d813704224fda2acd25f22a6093445f8300867f046c32284692a423b447a28f8501ee226c2ac84a486730b4419f83391a22199c335866d01de1fa47688f452aea548429989eb050a1c7439391b70f9634946ef8c31120230526efc2850e4e1f2c38e877f05fe30cc0a485490a16132c2fd91de9a4b2ee417f8bb69a2309c4139827510a22cea60acc4711fe05244438e2b113753e442880fb113654125afcc0502924edc8198c0b16bb077caa049eb93d6) (ReplayFast.packedGroup 6 0x9d400e80ef2c6e1ee49e1943e83cb199c335866d05a200bc265858d11662eb40a4859f180629c43a396b31846067c3de94e903c91636168858d095e1b443c187ba8da300bc00e80ef05a2199c5db81491186221c16a88cd0c8a1b42466c2d1005e2edc0a4847b1186221c16a801d01de199c7158b2d0c7a1b4646688d528fd16360f982d101de0074017963708f6199c4dc86d90f1a1b441458b3b02465ab42c68bb6967719648af877d0ef61bb439387d70e060a2445089ca8da3104436889eb9eee457a4dcc77522bd22ce45989b892df052444d48b3ad5a18dc23486c32db622cca76896e937311a493486c32db622cc890896f87465402493c2d70eca25aa487c59f121d22ce31b84691165243e31b84690d865b6c8208f631d820d6caae48f5a53e115e39987810596182422b48cd8a1653943418c4691871ce437596d89173196c92c44cb85a200bc2cc84cb176e03bc6188149003a30e445c8c470b8e57ac7b381df076e40cc88b823491730b44017859909962edc0778c3102920074a2386410cce21dc16a88870e72175433f8f670a160edc8b844cb805e166446184cb16964d7c89188cd17fd132e0778599005e230c5f58659003a2fcc46d88d71172511c26589db121e2ffc47a87250e4e1bac3c8866102ca49fc86e84bd07c62f1c90a8bd4921f22e446688f5850a09c4473c5572741230e01780ef0b3255c4a5388e68a1b55c4663435588c2457ca3f8fef090a12bc28683db0ac600cc1aa48b9803a00bc0778599288e190445c8bf317d62f8447a87450f1a230c5f08beb208a49fc257859b178d23d6230865922921dd43c98289090a158c5fb48b98cce1c0c38e872522921dfc8db86eb0e8a22e40a4949711cf335438188cda2921d14461c87f061522e64439547289e0b546708cc728e2520a459d0411ec6129a456c3b72b85226e16b87311e291d1e38194a30a8b12f4a2244cb8cda19ac234855b0fbd01ee234807a842318f419992ab071101ee24595d50f165732017c07b005e09d400e80ef0cce1c0c38e877f236e08448f091df0bf6189c315810509de052416590330996133c16a81df0a160edc341922119bd084638187270f9642ea03dc02f01de1d1c10892fb00f615122cac3a32ba901ee234870322921d1439287910dd609d432d866d0cd6199c27a830b292e453c892816505aa01ec486890f16ca319c32286830a1614e425f9269091616544f8407b8cce485444d8b8d0c8a01ea44dc5b52d2e324203dcccf19161a0c1f1807a8a8b00bc1088747003a03bca0f93bd0e0645243a287250dd60c2ca4b914f05aa5a5c65642118e8e00bc00e80ef05a258dc38193bd0e3a1c9c8db87cb0a8a084460f8149276e40cc5ae8c248a8b1c0c39387cb0e3a46dc5af4211805e1c0c39387cb0e3a46dc00e80ef05a258dc13a865b224a19b433586c306c249a490a8dcf25f6084444d8c2d11f615140a489e705960b542ca489b8b6a4edc4738c190aae226a108cb590b6a2d42074c11b026e084400f847501d23a0ca8e488984ea477a3a3c02f003a03bc38187250e4e1bac3e593b70e8e453c6624747805e1c0c38e91b7003a03bc3a381490b36317a3a3cb5d206500be00e80ef2c7200bc5f2865926b600bc00e8889005e00743a3488997de16d44448bce86370594117831b233a4692444c88908d20074017883d118e19b4335926909160d141b1835b115a5384322889b078e155cab180e52ab922b68ef85f92d1e2992444c01d005e03bcb1c8bdb26ce545c3a3c59b17e22fbc532934f276d00be444874701de0074b1c802f0962191c4568bdf2dea4edc458c7c122920a240cf8a60915b1d1c077801d2c722224017859b2a2d22263a380ef003a58e416893bd17591e2e19995008e8f03bc00e963905a219b43358747175e19643c5888926662cea444c0ef003a58e4335866d05a21d1c5d786590f161fdc45688a903e60a2c4448bb50c564e643248f4b0f821f2468886e50db61e4445089cb0abe1f7a450c12b024e057c0b2853f019e00ac47a83e31ed12226335866d05a203bc3a38baf115a22a4234855b0fbe22244e54895858a3bc2444c8890a164422444d1090e82143c5dc47df88d249a4aea95a50666122a3c5c8ad115211a425f84bb24d2122c4e58ba9068a48541ac8bab176656942da93a926562ed42ad8b3a8e8f03bc00e96390e8e00be017830d26fa1d142fe8e90805f234c11782550fee199c0f9864f28a61f043e481990dca1e440af816522aa14fc0b5808d005e0324219840f07c6435445996790be91d1e077801d2c7212ec3a3964f11621f7c90a8255117223342da945c8e8f1e2c12a874706191e2e33684bf0976222400e8dcf0f160c2c3a3c7450e8e452444a488988d2122c1a29269008a273407d921501ca273c4eb93a91d0627623efc0ef003a58e404480852c9e22c41109215033222e446685b52d791e2e16a84690cda122c93480ef003a58e433585950f16059404687f50c7a1f7c43eca7d17911fd607b866b29da4264ad292bf04411f7e336926908d2122c07b804501de48541ac95a50cce54a40f796a68f174fac373469d8d061e4428591548cf71134203459581f211a432295d511360ccc30e96952b49151625f914f26ba1b9a28ec5d51ecd1116a3f878b22a910aeb4d815702e6497a1e3d505004a)) (q (ReplayFast.packedGroup 6 0xd142da83b5089a24c4b4388b48f8f1e843ce87270f8e3d6c9db88d6922f194c00bcdfd002d202e02c80550c9e0bfc4c784ab2baa146c4058948905b166c329480b896220f2329c049105a194c05b8379056e016402b880b0c86171c7dd480b80924e2c48b86bfa69a4eda1bcc0491016220c35f8919009220b44148049255a142c1bc851b123a194ca5848ff8cb255da40ac5512d1d005e34a8865002d203e3459492802f115400b45978b6a165a405d233016d1afe35f80b6900316d42a893d08173016402a9554816f02e405b8eed102a23f4408880311fe48547a28e7710020d14405880e91ff3bb440a88fd1b9e200a47ec05300aa04ea070c05501c1205605b8eed08f6015440a80e110212056956850b00b2015477c847b1ed620f428d80e100b2015c0098009020220547998f131cba203c2ba94da91ef015402c88fc817302e402a805911ee23f63228f7e91ef3bc4773805501c202e402c95d486070154029813b1a3e1ffa05cc049110602dc8c3938a816f02dc86b9410816f20a405c80b70b3e435c18188f70b3223f416e938c91fb012402b8917209a20b247bc59f2799238671f900d1c8522a634a84550be920a6470859b11fa38ac47f882911ee46cc13a88a89cd7075c71a4e5d80b2015cb7493709c57167c4704dfd8a0643e26fdc5ab0b62092cad94ddf8b8e16826b1d3ab050a180c30493569a4b197c9904d1185f21bd2670d4c32ad652f2662c14921a530e6331866b064d307e2ca9506884f109caec4c15803a089a5fec07d01063a4a5f2c62109af135c214834097bf140c2494bb9ab4a123a5afc039245d11e6310847908ee009259dc03903592cb63478599121d284e1fe8fbc937300fc0d6497d88b617d2493c5b529ad236e32b865b17fd23562da90d2919b060c11981e69167157c0f785ac914304947db428d89f240220dfc3ab2452162c0119299015a0722088c16d051a04440df489381124bfa3fac551033e15a23bbc55d0abe569229bd10d0a6e496a368c625244919ee44990de8b2b12d42588afc8b1b195c941450d89f24f1a0fbc1f71ce5134ea82955a8873020411591a287d34eac14243e594a2295c2588a4c86ef06848d94355a4360dda105c5b704ae067410540f381e6464c269848c83cb100c21c83fe822b045464d85b9166104562db85b5161d03be0cf93fd1eb5039e2a883e8819309fc08a402f83de157c0cb401d803a00bc07780c901ce14345f940e7805e03bc06481e501ce054c5f540e781ce11841aa81490cb2007401780ef0192511c336858d0e4a1c9c375877b0cc205948af8485011a12bc1a283e5178e19ec5ea458d86aa052401780c914d6039c23d801d0512067cb7a435581ce11ec0f2801d005e03bc06494470cce5b6437386e30dda1bac88787770efe1d24891830b05aa163432c947f22761984285835516964e9c822435586aa47522c6c70317d5132e317850f2255039e00e802f01de0324a2384cb05a219b433580e70b1a2fac53586590b2a276c1628ef10da20a1489287250db615145e3921517ee16d45ea46d188d209c41398b4b0c8a0aac08e80fb008a1b0a2cac0c9005e11a4265866d09161b441398b4b0b2a01ea368c66d24d211a424580ef019200bc46d88d703ca0074a2384cb1fc20a145a5872526be4d1c3758bff04aa059431e808d0fe9163606481e5005e03bcab8815384ea52a4a5382d52d2e3352073c1e5005e03bc0648cab17c20524140962d05aa5a5c66040c983ca132c00e80ef05a219b4335866703e622cca0f80e70b1a1b44064815313a22f7c53096ad168209cc31981b90f760b5416e969717c51eee898830a82a7199c16880ef003a132c0f2866b0cda22cc073858d03e6507c36880c902920a04b1682d502a65ab4b4b8a1082a7052414082d52c5a054a064c78308c21b4432c87bb0e4a1c9c8a486eb0ef619843a281652db2457c242830d011a0324257834500620f947eb80951a2a1b048ca810d1142233409781331bf5233676581311bc5228607f89cf1bc646fc20347bba2460a243dd82892d5a29140cf939e8f7726640cf89d68da31964091957101fe3bc415d828b0da252cc4be84b30efa1dd436e86ed0e4e1e3445082888da329843688289033e2f72368c7250db615142cf8bbc8b1b039c333866b0cda132c45981e501de16345ec8ca90b3e315454e86670e8e281cb56892716fd163607381e501de0074333866b0cda132c459941f0b1a5ab47eb86d10f761c0c8a4874506160b5c2cf8b648f77167c5df46d1895e4c7c0998e170da22d0c5f48a63268e06e40eb8fb7258a3e9a368c4af0e0657cc392839b26c51636333866b0cda22cca0f863701fe167c98f8bbf13e21c0ca5384b322920ce463340e781de0074333866b0cda132c459941f03ca039c6628be515523294381871d0e5225ac5c596ad01fe284c368859f18bd039e333866b0cda22cc0738bdb17e229942c68bee8da312dc77e458d8aa25a3c1a6859f17810796265802f003a0b44336866b0cce07945d88c39186e22cc6108c350aa229d40cf91d50e461e742cf8569069a301a0f2c0ef05a2132c017866d0cd6199c0f28c31185e2ebc4598c1f185a29cc2a8819f23aa1c8c3ce859f0ad20d3460241e5805e07941688c3f0996163461386d10b6a4e7460d46d183ca1964168802f176e) (q (ReplayFast.packedGroup 6 0x596202ac61f00a9212eaf08a8487bf13f445f410389720f7a02ac00900aa040cb5180912b963384229826d107b17248ae483383324a8a408c19f0aa209cc9fd93528207040c31a881118aa2ef462c81491502067c40487bc9023040c408878318c230145418275033e093c354482da6521cd2408c63517862ea452e819f051245243a2830b10130b5481d47f18012217c22786890a42474c96b47579c424baa222d517178d10d65e18bc715b616dcb55430380124c3c13485c90b96457487a845308860fb4ab587570b55040e0818c5918b6202490b8af880a713bc3e891b702921d0443b850b05aa5bbc029410386061fc44048103183e20b42db84352812319221ac4610c7a1a2405c85c90869040ea0f80b9020631846328afb18be16dcb1787c11022073a081c4450d1222e42db810315f911163448c69020705240818444905b4c8c634480980aa002434485c925e2172c41688090bea114c1f6924f0b564cd40f6861520ba05ec81d482d803a19ba2e5c00925e21724344860d0c1e005481d867f2336172c2fa817b04924842408c50b22a21d04631480bab861682404c00904d616843a088772b865504214960c9007155c7c347ff8b9244da3f8c5fd00a90c0e5e38055060617f622785051d8d10d633f850b2dc901563e380550c6a188c34485c925e240ec9f282f505e60cac26b939109da142202ac7c7086a31240048c01189613ac48486350c461a242e4903b27ca0b540bd832b04920bec26b84ed189a572cb5691d313fa17d4219805489db0024344956d1fe64dda26bc249032a135cad844358f8e10d462a8c5909da16d45de85c927ca0cac0ef863520760b5413a80b9258110d63e3843506a216d427b86350b92071c81d93e505aa0cac0ef85fd0fe21e5c8db91ae8fe30d442da8eef0ada067c54445fd977e2f142308eef26b21e7a21ac4f71786318431a86890b9240ec9f282d502f6142c19581df086a09242fe82fb05921ce4b5691370f2227d4b738c68886b17249f2850b0c6a40ec16a8bc308c202e413a84350592153c39c85ab0f0a52fa195d24f0656466a3e3c5a1038f00243a0887702f6173c31d86890aae570caa095db21a2135c1e992a126d63e1c0e3801104d648bc335920f0be910d63d684350e6a0edc16481df249d1e562ab95c32bb643441e9802328251d5e30a903a8d930b5416546c585ae2daa1efd40b07bd135e30b834109ae49521e0c2d1064d0d561aa83c08c9b4384886461f8d124772305c6210b3b002436444ad8a0219ba208d12f22a90cae2ae958a8633149498e40b98c063a443d2865b01722f1cb2d86870cb619645df85f70bfe48b4292963306e2577c2dd85771789038629284a6817302e432d80e106073dac5e040e18cb2196c5df84fd117e596a05cc6590cb62efcb2d8bbd016f13fc4644055a27e14fa029c4ef2911012632c90c6802f0d6c05d40139cb23762004c01700923e4c00b80490172182c05c8303001202dc00b930700263e640808de100aa014c2ce897f033e379476681251e1902e618c801701724c242b7859f01c10c661818009016e005c98380131f3204044054303802e02dc983882c81c3012405b8017056a39e205cd087002d02a671785751cad015e19586c4802f005c425801700ae3d8441980590fe1015e18c94ff002f005c02b938a80b312e4aca405780ae02a4091801705820c0a02bc017015223dc024890b097222bc02b8059014a244c48e40598972012405b82d505e2247431492b50a16245c326890c80af191405b805900ae015495684a91eaa187c3e340a9802e02dc05488fd01720acc31693cc817302dc47e82b30092237c44140a98ffe005e00b80a91f0a3d8405c8017015220447c288031012565205cc0170152048c07082c1095a3e1405c84e7107a104445d894d097e3a3a208c4b3277a235c2088960895b005c2568f55122d038600b80a90026002407081231f0a1e52070c017015202e4273883d1f0a038440193bd102102e605c8319802e373a07ec1d119f102e69568017016e015c02a80130012246432280b901fa24c47aa82f10eae378415888cf0c260c642f44931816e26547aa40b9816e015c02a82b31cda02e248cc05500a6004c0048f370026002407e8970922f016402a93ba919f015c02988cf122e379c0e88de8922f074c0eb8f10919f015c0298f011bca075478248b59e2237a40e98f04908f13ec8f444198c4a140c20c480b80ae3e2478f47c785e20ac2220c4fd2d310de627f9276816f202c1bc80b71f06110205bc7c700a6385c77e8f95016e074c7d348419c123d4c0928fc8816f0de405b801325523e64162480b90160de4416c59f0ffd20a68c586b12399208e0ff915890170de416280b68f8f1f1c405884a8883015402984409017167ca7f47c7816e191c1bc82c48ca7110477e4379905a02dc1bc82b70ca6212c4208847276e18ac2a887bf1046196c13a86a508be02e2329c379016e0adc405864500ae015405c861f05620b544c0819f10521f1c32985fd0d51202e3e3837900b2015c02a93b70f821e0440584ab2baa191405c84711df2142c4a1845f0c3e256c15884eb09920edc48b92350b55202e3e3862b0ca51f1e41680b706f20adc4bf898b10161f048a48f5b119d194e1bc8653016e0adc02c80530aa2067c3e387f50ace) (ReplayFast.packedGroup 6 0x125e35b8497117223d462489158b6a55fa47ac8b909f24c9c2da9317027e0524a558c4a892f014c47a84970f6d23d609f94ab1cd922e634a89488d6f1a545e18bbd09f24c9c2da8949177514ae0f3818300a62f24607947904663c5424bc7350f86125a119c13f029252ac63341e78306014c02a8b6f16d22cf45b1930109f214ac5b286b70a164fa42bf8b608307014c02a88b90c5a245432487c10f7e1ccc3948a7d024623d4487827b0f6e571c7fe828f030608cc4b791130c5a19243e080b901e2506c0f39135021929f6029805505fa54c248ac8b900a624524b7d3891811252622785050a99245602a88f5227a1f04399890f0f6e4e2409f814929563012487d389175123d69988c0e9173014c5b78b3d22262d3a43fd5e9150521f60ef90048a87014c5b78b690a862cf2425c4b91d011fc65b687c78d8a1c7413d82848d8b0b8c0aa91b70f5e142cad3813f20f1147e0a484ef0a3d176634c83268a8757a4524452ba8da13f4a5585131c92127c26c833b0955147e3e891b70f6d125e32582ff0c5a2dba18ec5d70bb2030a02ac055169e0154a398ba880ab21f416b8a7d16dd014e029831d2282125c0298635063a024402a83110c3e1fc2188d03b05e60bd42e486890c4a141c16383111291125e18e805300aa0b442cc82690c6a4b3434486250b924f94996937b0a864b7c23494d4863b014c02a831d0c6a1894b4e84692b9640ec14a829d272622ec85e8ef8863b0154344967b063a015402982d32d0a125a26bc6890b92135c81d431d80aa014c18e80b70b3255d4344851f0b32376429595711506312c6318551033e16d4b34452b81722eec2ac8a5c8a3f141c48744978c6a172481d93e502f60bec195c24906550dde31a85c920764f940bd851f0b924bc481d832b049213b218ec01d00a617249f2850b0c6a40ec16a8c0900aa1a2460f8c6917865744630814911e9014e02986c4858f09b488e405380a61a2402a831d058e16dc2da8377092e220c45c8afa892f580416886d118950dde029831d058e16dc1bb8adb2d4605242958ac886ef130c02980550d12125a163c0530f8e0b1c60f831d00a6015443f891506ee13d442580b929822b221bbcc5f06ee2d9a48ac0b9167a3774995487f80aa189405c960121ea2d942738ede909702e499543779bc20dda163c053058e1f1e1788bb8858f1f1c18e80b91096052427782c70fa246dcad382d510ee4f8405c944b16010dde13d8afd03420ddc43f87bc858f02e41638ac886ef2bf41bb8c6a9097014c3e380550c4a43d4273814901721f448db88870fef0b54abe47f18b92189431e84692d2e4dd4ad8832a8f8f5aac18e452984e646ca18ec05317860c742948aff0b72313cb5196c316d231840a4852bad2e0b54861452980aa1a240299601092f0b4436887c6863b2f0c48a80530172307c63484f50fa246dc3f887f718c20c749958b68863b18fc24b82b30a5214ac132831c8fef09d40a4824f05951fc663484f51c561fda029c0530d8b31cc3448055183e1b142db85b51606233c62846c5978e02e463684f50a2b19843938f5b1515014e344805500a6302472c95e114dd014e344805512de014c3ff85151cf2220a28ac6890b6a145446785b50cbe172405b86890d8a312c3c4814918a9145634488cf1775014e4b780550fe2014c344862505a6397405c87930f824edc7438e8d03422bf473b8b0080a71fc44b780550c4a02e41698515217e37a43c987c1276e5aac74681a115f6014c58047f192de01543f8884b0d123a2400e95d09d1302e43c987c1276e3a1caf08a890172014c5414e8781722f045e28e7790fe592a3f8c05512de145473b8de927d2147e28f87f09cef02e433087270e065aaa4b7c0550d1225bc73b8aff0b72313c73cc2d30da139de5e1868900aa0074ae8957118c139b60a48c6092df2f0c13a80b9183e31a427a9124919f007436846c58d8a16d46258bbb12de2d82362c0b90f261f049db88cf2c960b5443b86c51789233e4678b669cb316dc72c801d15d13976273866e9cb316d43688c0089af135c1954e5785660c82715cc73272e31a228ac5030d1614542a44e09ab8a425a6f4c4ef09f6312a425c4f51095378609f95969bbb13d45e04ddb89de2efa6ecc4fb09ea31326e7ce051f4e04947a74cf999f2373c1ec83d71d69373e83e83e11d6d004e0098ddd07ae0f846ed4cf99d7242141ee907e99c30bc4b2489188bbb18f429685dc991306845194c598796147262ac2d50501307eaba805488a31a34290845106452ee643b85a088a309b4346845092c3572c4b0445184ca174422840ed81da12a2449ce210fe90026004889288f3002423c4af980122ee23bbc0090eed1f7e00487de878f00241e349f5801242624cac0092b49134e00484d2931f0024b53498b80123222075c00901d52606004917a92ff0024aff49718012482a4b0c00919c1256e0049196929b0024a734949801241724a1c0091d0d24c60049664923b00249114919801255aa2e8c0090ba1245e004952a921b0024a82490b80124a823adc0090eb5242600491d291fb00247e248f78012487a132c00904c9030e00480c2804b002401248df801242da46bc2d52979233e05c8ede851b16dc14648bb8aba5232146c1a1051922e62e483cb2d1a3e3c0ca8615115f092481d48838b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e562778cac9f2713ec5e849e593ca12fc25c8c209f1749ec8ef4375881e0dd27c4c4b52b293e1e8ea8b4281c311c431e80e09dbf196c76f4f85806a089a7c1c60509093dfe90a96d51e893dde48485f49eeb13ec76f4f718a16500a7b4c50b27d127964f084b113c93d868a48f59833e4f6a7aac28903ae04aa46bd2e32b3217d2184c2550bca235c184424d839a566412694bc8da707543694f53870a16827a7c05318b90156323805492fb1a544be4f298bee3ca22a1c8070a85055e0b981569e93113c86d4c7580a631d259ec68b16792ff603f8bfc9e8f11b4a624f3b845a43f24c5c62513151bee02786fa9e67195c96c4f2d8c6e452a1bac0cf06e93cae11893448a7b0e5429e4f298cba4302248c50109213c5623892788d4308ac350446f88de417a746c5012bc5165632d8e8c8aa71654a834347868e154c2b24595aa12165425d8b149e270d341a589fa9e2312d42608a10862f01f418b4981a5ce2602782c3830c8211a457b926e9dff13ec64e4e5989f63962779c69910c93bb627d84ef15213b9e27d8a949dc713ec5bb4ee184e63a4276cc13d01ca04ea766c4691d991b4e11695928d0705dc341452f8a5e1b4a5d2c62d0c562e72573cae717493b36766863d01863a1429784a69daf1164136806f01bd3b3634495dd0ba252f257dc4f915f5114633e845099bf32ec25c8a26972f32fc2588cde970b2e5c2588b849d97008423994d49d932e6c2588b889d8313d427d8b749d7713e427d8c869d7313ec27a8a928b8b10742e24c6989f231a275bc4fb182d3ad627a84f9195d3a4e27c84f5153d0fa6139835107d13a4627c94009d1752dc113496f92de49f2744c14926713a1e06b93c89cef26549344e6d89f613bc5b94e5d88d213fc26e84e310b2149cb304e5989de322a72bc2dd151938ae38e8729220d37a63d58676930311c44c04de1860a0c8a603cc07043d3776316827309723d2a6edc349193925fe17b86890c7e140c59e897e98ef035404f4315a5960c52635c09908050bde17b85d3297131a627d8a8e862b0724120821e861f0c3c18a4c6389de13ec6464c0f981e03ea630c45b08923a1260fc6c309fe307c2534c5f82f614c262ad2cb2cd5307e0bd949c981f1914ab04c07a792088a151c24105452dbe229844301852cf631f82f90a421a0a580d13d0f961d2c3e0873305b23a2ca9f91f88a8749f42a1928a92eb16d44ba4afd89fa19ba57dc4fb19012a0e58b8a7d9ed62ca24e1c4fb152d26e60ca85ae826f04dc09d8037270925be23584ff24f1243e238852724e523d659980931939226e05580af0a61221616896ea90ff0be417b844690b318942358620888f111c22c80c2908f0d7c04d8400892700f4113448d803a0892245c50709261234245835b1329124e283846d11be26541b184928fe3087c4dc82228f8f00548c146b78c5213a4287910a8d4754841b48f448cf313bc351454386b22652295c2f11cad147e17780c28a2b0e0caea41e784e6518a047c0530172015463d8c7316da2f1c0f3808f18da13d428a845718ca58043628b030b6e1f4222bc2e32ad2143c0a484570fc5145602a805318f631cc5b68bc703ce023c6368c5b05c609ec2958c6500a631ec171847109ea448c28a871d02aa58a43d7408f8d2e2f1c0298c7b18e6147c281808f2a8a3192047c4ef02921edc04787388a3f316c28f8c6522461c748db95888a3f09ec31880b9029211843db87350e721eb43c285510a3e3fba28acc73017231442da85148a5718c405c95690a1e11843f192d90f0215449a5851f915a31da24bc4eb08c252d438141e780aa2f1c5b68c7300a631ec60681e718da0b8c05c964b1d52226c2da850f027e3144632823388e2566a0f3c055178e2db413d8c7300a631ec11986250a06079c2da8c51089e2164b4c42338172316caf285b51172314210ec44f10b1079e5b680b90a3e1fc4632405580aa150c0f38233092e14ac33c87c710fe0b8c34b80b9043a147c2da85b7189a2bf416886d08cf30b8c634821d0f8e31822bfc71d224514ae05c8bc317823774a258adb2c022efc3fb9342892f01542a181e70466125c34b82e32a4a5b7a24fc5032a89125e28186971786125caa28dda892f140c31291ed0172506c4138ada888b1fdcab4423383ce08cc8f08bc3177a111427c88b90afe2eea119c54303ce3cac89e41e78a8618b402a805301722f2463a81e7046631bc27a91e90c4a1a5c2da85b718a62c1428390f28467014c5e486970a0608ccaa28c6709de30740af41e780a618b40f394792c2d079e0298c5d04f631d405c88b918a616d4af241838a261d4a02ac05300aa060c0f3862d092e14ac33c849f048a238c6048c0709ea12fc234932713be16d42db8c0115d21c5c05d835b132a22cc2dd9368893f02e45e18ba91782592c754850f0b6a142c5df8bbb09fe127c1ad928a8cf344f448787c10f7e1f2c39986c50e96569c0a49497180914ae02980550a061a54a928548892f014c05c8bc918ea303c24b8c6f2c9611a42da889b18a604fc0a4959b18cd125e31680b91172314c2da884683cf014c02a80b916de2da44428b3d169e18a40f38b672c965adc2da85b7298e270c5b08ac90b761c5c8a388b31329079e31486950a0622e42a48b610a1616d427d86788307014c02a818303ce14ac24b824528dd) (ReplayFast.packedGroup 6 0x13cc17f87c90f221f04372865723820aac4dd84bf07c614fa155c86d05661894234864502365754a0782ab20170dfc4864f8b9cca2c3417f87c90f222bfc8ce8e6d965212eca3d4e65ad6a08de5868b1709ee55fca42919f1cfd06d60da8e6523a62a5431482ff1cda1f043df83450f3245447c582369ccb3dd45538a43157e2a6c52c8351201638847324f7598d245420dac1b522c6485c0cf8f2910b22b5c7ba8b10a2c706d45d091631665478e1a8834b1e9d39b63148657251639b28eed12315a5474e5219217157d471675c9150a38350b43c941b5836a0bfc3e09149193257828dac64728aa154a805ca4327ba2afa0c8c1910b5914a60cf852899333d6472c4a9599322a527a6c6990a9139fe8058f4d1cfd46b622a84fd25e529f62da8b070b7229f2483c5bb120d46ae2348af8a33b140c03d919c87c70f8c0b245ef8bde57428d2cbe3270e32b28d1c63f2075458606091609c63222c7188e24894b186c252519f856603a2607c46924d25724607519d9da254842348c0fa242303a2ecc2b30bb133166628ab086430bc4190519996a2378659f936d16f933860dc8cbe907b1a5c1688269254640140f68fbd296e02ac41e8de0814b146c05295cb19c23b6622d85469ab30ec409e8ed91ab1465ea5a9122a32b0364113517ba24628b2836c64b0f824524a2f94651d82180c8f450238c06477a726d0231c9a075c8364e6d8c961f048a48e6d23d11a0e32d8a6c8937480424d432b8d060caa8b8c1750185458e0cd9614a2131a5424f4e6da24639b2212c42503c928862588a20a14f13648fe92669e233c4462e84b913f136166c28a709f274b2c70f4afd8d322bf2771c4b5214d39662da85b7159532662da85b7146910762879108836b0bfc3df86290cae08dc8f49159036a2b4c2dc8b76836b0b8c0da42379cb23e4c57d86c51dc506d617f87bf0e521f0439987d52036107431492e104f6571c14781df036a550411b85b9193145665e885b915c54546314865705fe47a43e08a95283616d451a514f89fa137a54aca3d0b722a528a6cfdd22974344ae151438bc6398289fc50120c13cd64848f34a23b179488e513789f64e8a89ac44d076944c6824923704450c962ae85c9064a493a859d0b3225346b44664e31911638c40e88e40a23b178c06f85d09e6b172434485f5088e16822efc4bf2a3d0cae2e486890c7a0cacb4b459794c229942cb8a5e86573cd4195867e85e71a3417985dea22f12e44ea4c95992a32142598a0287f702b41318249180e088c1fd85f490ab18ec2ea88550a3943d627d84ef191d215642a90f4a22706749d1480186a2200230cc61d0c323cd40f6919aa2175a5c2e482f585e60bd4882c447265943f627784f9153921562689374901f32cc1a88c948a431a2c2ea95eb10aa203c0f6852097cb18ec2ab885517ca1472878c6590cb6274a870c4f519b1437e12a93ac915f22bc79a50dd89f6327a79ac6890b923cd481d50db8cb2196c5d750d583de4212869ccb909663362290c52105f5431e4f489c993b60b5c4e440eb804a03ac07284a69e6b489c33f4f0383ee3c0a763c4551d8d313e4b885ac9107313c44148599d3e431a192c6892b160f4c19280bf1e69201e40388589f2b17e49d14b8589f23e5236fc6df029d2326315862d17091a0e292863d11920384332868304b1135e34485c909ae19fa866c3450921342e2da866097372e6cb338d0a961716d42db8b0aa19350f44b750c7993a16e459950c18cae196466a4ddb9bb631d285dd693191521662ce8858a16f303463d94ad16d942be94491c10b553f9e7f38ff70736385a850d289085e008c850507f9c1641fc7e64f57aae6153261dc55d2d223d5a5cdcbf518760b5c5cd50a18aba41f284cd5f92bee57ea627c115096a2c1e84c85b50b6e2c1a441c883189e16e457f5085ac6a087a1a4d085069232e284ccb170b72320284bc4f909de32aa843d65f29d20b6416e8b4086930d241a68c9aa10b0d2c1a68c849e9b16dc7a650838c36591c46f507f87223f3a217c389085e4a2406089b89f6f3edc705507daa1616aa1e8c02109fe0f44b79505f8c7a176ca5d505d8cb2196c5f5505789f246aa7abc3c90b61288625c8a20945328a465e84b319b90f3e1e78f56a09b3f7c325504586960d3463f502d8a32151a351cf4506661a8a806caa714da2ae44d695371561400e0bd83049ff33fe42534fbf81560c12500c391206927164e281b9140138ce7198fbe9fff540c2554e6b9cd6378a79fc1d320b51bce1ce8de28ddf1bbc3798f3e9ffb37940e88de69ff7536458d84b7137d3fe605f91a09fe734dc2fa4ff180420daa3e2d4950f893f762e388029cd73ba40e98eea9133226473547558eaa023a785c503104d38be718838f1c5d38ce7858e33073a414a785c39f073238ba735d0831e163932447ce6b111e38a40ea90169cd7412c73590069f9338a481e8395206d39ee73d81d3073640c27e2c04506d5019611680649f7f38d482a839b20b53ede7db8fd29c97392c71a4065819a0754001c26100060192725d05507224162723ce251c4e0e347114e03873a0e5c7b281d720551d5670187552006392a44cc8991c960e4c7234899872e2262722c0db00f11d563aa838d1c893eee06091b49f6f0e6c7e64f99aa360ab20eec6ff03b9060e322811b0305)) (q (ReplayFast.packedGroup 6 0xdfc60440c9ab9a5754234926f24fa03241998921078e570c1b0950091eb461c5ac488980aa04e44f38731186a12fc7478bb28e6308dc31285030a5a015409c8eb715de16e460f423780aa04e475b82371765106600e82d2846f308c9b38703096a1c9c60487cb0b364edc61e417786a2121209cc4190272578475c8c1e827323d402a8d0f083208dc09c8177111213fc49b863f140a2b7431f82f720760c9416a81df0e6246ba56ec1c720762f4c16a91bd276d28165d58c13038e40ec0a48c1905aa221c88a93b6926f24dc5eb4889846e189456e8d0f17ae325c4448937aae23242444cd0f17ae24dc11b8625027211ac1e88889286a156c2cd8e771cca28143a38a9a95bb0074830417785a63a7c31f817691eb343c02a82ff0f82452447a8adc94bf12ec79548f5a3c20bfc3e086e50c522eac2cbd34104aa197c00e8227011a059220ccd0f046e165c281862500aa14b4169841911e9165e6878597264e0bfc3e091492c7a1c0c52f45979a1e08dc17f87c12292140c3128add0a5b0074b4c4237846e4f2c60f8597046e4f2c687813900aa49c431f86890b920bdc978903b0cfe0b5417c852d182224fc5e5452d8d123dac0528b0b189a111c2968f768b2f165c11bcd0f046e2cf475d84ef09f20f7c63e4b3d85fe1f048a484f90e062f2a11bcd0f02722df460f8e0909da08dc5ae8e8889db1a5431f8b3d0b924bc42764e8995362f5ca1a96869ccb014c6294e098ffe21625f2c2890ac64d225bec2ff0f8245249938d0f16fa1c0c3ba914926922f2a5bec2ff0f8245242b1828895bb16dc56e4209833a08224a1c557128505de344817689db0bdc276867e82ef1894ae884d6827339947048b7d02ee015432382bd033e57846b981390c331a2430c8b3f17ca09d48d98b789cdb130c8684b7d9cca3824736817716f939b67048e6505fe1f048a48f591c1257a459f4e658b6a5784704cd0f230e292a687c4fb0b6a307a192c32523350fa627d85b507d12b763818adc99bf195c3dc4cc58696535a650c4332b05317e2168c5e993309cc32b9124983f4d6c2fb902297734c3c996897d08922464abe43d188d60f42571c69523590b1e34b82c6802f11b400b488388d2307a3cac5c70f2921b6ae58ecc8b8b199496d423d847a1712100c65f04010c469788310907b13fc704927c88a30e446df42a385460ac20dac68d20bd05de0cf9614814b12d49b3405580aa02942e492a3261e4cb406b896082074c3c16881030b9e1144a0185a082074c3c134932d12fa112422a89191771029602a96a3014a040c0da8a951d7205da155c61f038d06d609c95e082ef485c5178edf145904e664c81391cb1040e02a96a3014a50b40818a9514ce3b7c5294103a85a040c3168b7715a656fc5a385b90b29040e081942d23d241b40bb40a5814a01520bbc65b15c5040e8ac864b04ea1f048a4946523b9015602a82ab285605dc0da900503be040cb00883d0b6a51a4af08cc4907b2a6c5eb8c91033e3a22081d27111062a9c7b58ab880ab0aac0da8b1102ee0b44134900503be3aec11b805515362f5c643819f0e06388443640558d3220f4650819f154e040c1a89367135a125c25a85d9156246b402a4ca184ea535c8d991e306a2166c65f483d94da2f8c0cf8351203108de2da8a9b17ae067c13a933923be04fc0a494ab2be105de15581b502ee336ca1490052546077c0468bf91ed632ecb008ccf029240cc39c86eb02c105de1558c9d036a0b44134900525464a3c0f68cbb09ee08dc2ec957d1ebe32841828177026910766848da503ae3602155ccdf05fe1f0439981b5200a077c155841d0b2e580477385b526a239922cbce6d0b2d1076687960105fe1f048a4870313ae2fbc20e8be68557337c155883d1dcf4c9caf08eb8907b0aac0da900503be337c17f87c10e6645242da85972c0220f4732ca5f270e2a4241ec5b5036a57a496e8f5905662cfa2cbc2ff0f8245243148f0b107a1c0c2cb483dabd2067cab784e48557337c17f87c10e6606d4951900503be07b496e82b3194220f493782ab1ed62f74ae38b8299bf0bfc3e09149036a337c7328ee7162218a477f8f0b0972212c9cc819f14bd3c2e5e595e9151d3bfe38189ce9dcf39940da8b111cdb16d4af08c69264d39960da8cdf1622343e57d91e113ae52145ee4cdfa5463d7c987900504d21a64abe82d504921f542dd85f525de318409a4ca1813e3efcabe4b118c4a3c2a586c0ad1f7e0c8a521c5f51fc6123a51ac92d27be1ada155cb952b8e2fba0dac1b50556216490b95e1148524567948f9523d123d690b8b1090db4a4c2b68ca1069a166c62942ab836a0aac4369455238a57a456e88838b6a5782436c50328aa189448a8a352bd2440490342ab836a4d447ba42379976337c9b341b5846e2ccc0da8abf0336216477f82ab10da220c66d916f097612fc63a8515144d220e0da82371dfe0aac47a8b33157e066c42c83e31a1e4d6a436c2371dfe2ccc55f885919ca18ac32591e90f82180c8a4946487c74944ad542ab99764d9c66f84b5233e31d211bc1b505560f8c17f87c90f2208dc2cd8b0d0c862bfc7368697093e453211bcb0d09f655fc3238b1726ce08dc44142ab836a0aac1f1c2ff0f824524314865710da47a41f18ee690db2a54a8a915887c7066c14442ab9cca3e2c5868dfd1652) (q (ReplayFast.packedGroup 6 0x4afc842476789de268a35fc6970da10eee1e5910d077641f40078f2e8d4b0f144dc467f81b6101a17cc2f916dd1936a7e92c90be9186696f91ce8c2f25c488245d7abd616c42eb83408bdb0d341a58c108bcf1a242e492d7207619fc0bd8b6e85c3185c30d82e0863b0c74a3e43c9879619321abc3c906ae1574a4545df944251da2b0c3e513e911de29891cb2c4d11462288dc487cb008c99e43c38c8e5534b3643b98bbe445c5ed42fb83520152170c8af233509761e5896e842f16dc8894103829244ea06ac69705a228d2000c1030002085c06a85cb048b1a242e4801d2d2e14bc83083fb05f5085e12e8217048a461c5c995711699091608183d50c520bfc3e087bf0f921b948a481550f220ee41e194f109ea1c0c122902726820b7417086730a7621e452f9154878700043b343b985fe1f2c3a5800117360c2c5d88b5718560524861421784ba040c06a821706bb0f2c28081f908e20f0c91c925b02ea0d742018099126225c41dc435d8bce0ee45b7421784ba040c06a850103f2007451a420f8d2a21920f2c44f0d2a171caa085f5002a083c85f41ab8aa24fea0a8c85f089e1a5428283cb146a443420180410132086c10b85f52d72263c0a8897081ab040c00080d50d1239e40d581e50b360d7432788c90c950d76000810301aa17240f292170d1211342fa87cb0e960c2456394172c2907960d5810301aa5b0ca0f8647242e154c32787c1229218647ac86470aa61a242e4863d2d6a19fc28e850b076e28dc9248a3883571ffc06aca0502060354000894904ba192c3e0878122921efc32b945503ca248499383e506ba49741db81ab2c2a09cc2b086a483572b440d58ace87cb192c3e48791230e2b445648acf097649fa0f2c46b24b6142c56c901a81ab25241f284770002252412e864b0f821dd48a4810328aa0354891879281ab113428083cb2b86100c0f291c9015a035432382bd0352073470f917a88ef097447d80011292097432587cb0e961f043ba945508ee1e4c2f6814d15d517b68da959488ef040c28083cb0bda4434201804106d6157423b86be8bdb000408185ed05a624524a4c6290c5a252243ec6951cf10f9632587c12292485c8918ad684bb22e4081400187ca189400081030a0e09721f2c00102060c0c081872f05a21a5c9878a3507ca507c53e862d10f929f67649367171121f6a0f83e50c961f048a4887d26ce448c764487d8e664524a7b91a5033221f251ac501079612b4308860f09ba3f647c781750b9a25c45b78c6a8e5f0c0c227932d0b9a55f480193e8800300040818647146a0c4430b863b0e5e168251ac3e5140b25249ff961491f7485c502400191f600041f28103242e24dc502d3d71639252690b8ad6926f17241638960920f24b448381aa924313bc27a8b1e8f272b44566889f159d18669b38acc87cb1a5c47d810305fe1f0432b861905a21b4448a83e5283e1e4a1f2c1030d2e186416889150da223ec17f87c12292197c89182690d2e0bfc3df81550206191c49083e5170228d4496946d0b76113499643e58c8e4d9c9a883e492432dfc7b58b8a922b12b4308860f0d7d186647d82ff0f82195c30c8793103a13d4a2648fb8206225634c894890b311ac35fcf8f24b616eca774619820616dc30c82ff0f821cccb0a95cf2b8e1edc0ef813f02925ae4a2046198c5228b4b438ac48a430d3477141e78cae196455841038272079c08180b70332585405b8199242e2dd45a88acb1ed62dc4312885916f255040ef86191bc1079e290862d03ce02da290c103027202dc5ba86bf2a82570c2e381a924124cb47b5888516e20044a13937e820704e408180b70332585405b8199103a396444a8b792a8214840ef9198912b02dc0cc8859a36609d459f4103816e191c42c95412b86171c0d4920905a209a4081932d03da22144be895b00224dfcabe84fd15fa145c7f493ce90b304e405b81992c2a02dc35fc1990d7e2de2398c5bb2dc5165e2da80b7033224521e3d10b035104e605b81992c3902de0648139078e32742cb8c931ed6320405b8c8b2ae22f422cbc0c902720f1c3ff8c9c878f04e406482ff0e3e2f4211bc68925ad032639880c9027250b460f40c981920f1c312864711f6191411b80b709ae4bc444a423781920f1c09c873110b2165c66d8bf92ae23a3c66784bf046e289a2cbc62905fe1f04372859690b3216419f915891f70154195813900aa23ec5d08d3f2c0523ee09c805505fe1f2c3a58d3f0615225605b82f72b9634440e38f34907b060c289883c8e630f1c02a8419251d0f6e00e928e878f0f1c09c8afb183d0f1e09c8afb0e620f1c53e801d261a0f6c44a8cbb05ee1a24ae58d111212030c11380d725ad22563238f6b26ce336c84c82f70d12572c688844712124b5a1edc2ff0f8245243818bdd1ed62fba1e3c731078e060c09c8afb0ffe0f6c65d8ccf014a118463a8bf91ee219e21edc13915f618a417f87c122921dd43c0870317ba04e405291df269218241ed8be717863dc42644731819204e457d8731014a461c5b488898b362e948ef8275168d1cc609c8b0717060074316864b0f821f2c399874b216a2f721e3c0ff00aa191c44a4237803a11a427f927d25163c54ae480f721aa245a064c055027208dc5d98731186a222447d88f52baa573407980c901ee03e474783c70976) (ReplayFast.packedGroup 6 0x2f6c5648cb5195e2cd40ef93bf196218acb438a9e966b32cc5608c2117b62b2465a8caf0c7e250459a85b518fe0bdca5c85e705aa095499b4b35996632bcaf08a9e95930cfc5ed4ac5a2923d6a560cbdb19665a8c8f08cb4940b2f6c0f98a05153e09d4a3287230f3a1664a128cb0940b32cc90b8cae9143228470349bbad16378a4c6c39d073e40448679014927f26ec0cd89a69187141405b48a38c563aea443cd1b1f9520ee5538ce117111ede26190ca8f5b09cc71591228d9307f424d4561a60615822dcc6d90255153e343863527ca489c34044d984aa44e4164449f85ee030a078ceb509ce03c494295112c7a3a4a1ddd3f325d503c624f80f105a23ad4b208a052796507c32f81a123aa1c8c3ce8e93102e159c1a2854f0775127e791801d140910263a586ed061a437c0b2424f97f6093c621840927662e8a204c40905aa093c49f8c42881310248d18ce88813093ca538c42849f2fec2dc8cd109b22e8c13d865b0292127c65e8461049e33a431882e30f6e1cd439c873b0f5a1e143f5854f1fde0edc41d85aa849f093c20482690b922ee2127c49f197a16e4668814909b22e8c66e845719d2230c1278886893f16e4668840919c60b4426c8ba31622337422b8ce90d1a1b4464f85b5093d16e620485b92c0232f22dcc40919c6263406a8c9f0b6a13dc564449f89b22e8c47f910f1eb22b02204cce3081216e464f8bfb0d92127c66e8b3509b22e8c4c685b7114624dc67448a389ea115c3e886c519a11b5627a8ac5224516e62dc86c98cb62fea2dccb350b72127c66e84f521ca2cd426c86c91745127e67194cf166a16dc26c8ba304e61a644518c9f0daa3b2424f8cd09d932cd426c8ba31146327c04990dd17f6052497e48a397f6338ca6784d9174609cc9328cd109de0524451828688132fec32d8ce3299e2cd42db84d9174609cc65e84f908111b5627d83d5197a1b542b5c28727821c942b58d258ef63e0a56ec5b90f711b26a2f8ac089b32fec26c8c9f0d922cd42dc90dd0cb643943648b3517f609d469246c98d9228a615992dc8d932fec13a84d921ba327c381871d0e4a46dc37587910d9204fc0a48cd12c0232f4a558cdd145254f456e95f28d931b2476444d997f613641688edf19a21a5c368878319793b7e26c898d01a92b26564859489b32fec6718b35299e16dc26c81df267204fc0a4823319a113665fd8edf19a23eacb5c9591079604fc26c861d0c2a16bc3de82d52aa13b7e5fd8ed589de1652766c69709593b260b180932afa2cd2692d46515810dbe692836e9caf395c5244ebb8c6618bc5d34c97a69a325a75ccaa5155e125c5354eb78bca089a202c501080907de0fb8f029d3f003cadc4e119c223a7c70a83931c2d3a7e1ca83971fed38467f58e11073e3fb274dd4491d1f2af40cd8b309d1345ccb414e8782f6242a73cce59253d1f96318828f0fca1eba57dc4b315f513c60dc945f04ae546219cc4f109664c4c19c4e598eea4524ae08be589f22f92649cc93063d3876171885a9c133f246f0ced5073e0e4c7124dc59c3a404c1cb90169a1f498c8d74c9da3aa2f2264bc64b05fe18ac63c4c93aafa0af2151c6150c3a0a8caa94c8bad922b52644c22d03a24092640c6452a8507060bf8f3b03a20702577d4172cba066c5774c7d895212ac238889a87630ec4ab34c17a80a2c5a5ebc19f19112296042808b080517ce60b8b87173e229456a96c3174e195c2f983cb2b862e8c2a885b717ae46341a2834d27da443260bc8a515aa5b0c5d386570be60f2cae18ba309220d145cf85510b6e2f5c8c648a5ad864994452835c8be713d427785f31731304613482d10446401499685af07de3a1a5fcc14923aa4cfc7f7489391263d6a5ebc19d14ad1d7e0d0923e8be749945c8440b803a17cc11343bd88161d7c1de4bd3854a4a725e8c7c10f7e1e040aa89068fb7525c52e440b88160f5c3ed4bb38e2e3ef25d2cc9d16ee0b7460b4b8b87da19ba1a9cfc71d363f041a98fc2948f07b411247ab8f56291a5bfce3b20d20e448334b7da37e3f6a110c18d25c608825bcc00d1fe12dc627c89a08fbf1f7c53b4b5da092465403c4b57815a48f246fc8df091d2d46b789599223524762f5891c969b546ca7e911a967f3bd477e838f1ded24f6890893c967b156c7f0479383121e4a583c50127212bee93f912f22bd2b761f0816495b313e427784fb197233349468c9a94bf297ca884ad78a020f2cb794ad18ab601ea565cb6f080d19360c2864c9593067c5604ac7a78215b2562d11102c929f627a8ab694bf511c946942e900716dc9ec444ba07202d405980b10116021cb5690d70cca48ec22545d58baa200a510c09901bd0c861688320940b13d427c8b148fbf29c41a68a6e8ab711a42ad87de8d0712f425789e085df195c34141f79ce607dc0fe8f24854f0bbc08f82a69293267c1a889a0924306840cf8996922b052444348fb91f647540cc8227043e02340ef816522e646ba47dc71d0e4a46dc37591af02ca077c0468222884b02bc1e2842513710f368908f4686870f341ac8342919312dc243480189ee20021b4d17d06d2123a457c5b7115d0f2622783c886bb00741ae8a34915f06849d146018aba19ea2ffd2810bfe1804a0c856a8acb15442b296090f3e18049ac487999460d44660485fa05640bc1ca8e468f27)))) (q (q (ReplayFast.packedGroup 6 0x67c2ca85b513da5a1406a89ef0f0627c23b3c6bf00a627e4aab89cc8d7f067c19f46678b6a13ccb6245fd8f32067c8b44597897a12dc3c745659a3e387c19fc52d067e139c59685968a5b26ac19f865f134e14b44d4886f068a15942cbcb71067d159619f928b0ecd14b64d5833f0cbe269c29689ad103a066419f80b718b21d9a296c9ab067e197c4d3881d033202dc19f89ab0a5a26842ab88590ecd14b619f847b09ee13ac078899f24ca268a19fc52d067e269c2cb89491342267c2da85990aca26a22cbc8ff0a5b26ac4d3833f0b2e267a208d2690cca410219fc41113560cfc33186650cce26648f0906113590cfe4cc841113561afc4cd89a7242e265c19f89a51ed6233c4d0433f934e000490b899709da0cfc4d644118c4610444d285050a5a17f44d68657134e265c2f994068bfb10442fe89a48823104435f89ad1336529c4cc44118b3e23fc084841113411afe35f89ab0d2627ac4d6863514ba265c1688b070da2268c4d082b5133129962cf810894bb26644d38a49834216dc2ca49eb934e29244cb85f30b6e27aa524c6bf13562c1c4d182d12bce224c4d089a508c2143c33c89988d7f269c52489ad0cae0bfca2a87c1132e396416886bf134129264d38a33ad4600024f5c595133110464d3861f0b92268c9f284610a16104247fc8ff1702267a47fc9a70b3226a42cf81090d1e0f542da80e71e5a1e6c27f88ff134511b69f9846c900f03e407b83d1121a201a49bc9eb22451d7e978893688db16dc3af4221a58a088218ec0b506390d0e23683428c03155c300444b856e112a06ad30f01a905de27b8176894b1854252499dac8e313a1bbc3df06ed028e06b80a2910713aca3a482f836639ea3edcf451105129630784a48dab13e48cb43c387863252328ce7d21a50c7e1c58ffa856b11840a486792002455a148c4090ef907fe27a81fd03fe516209bc66515a104260848a6f00a604dc546410985222a144ea91411492448c38e91b70e461e742cc882d1512154415a810917ae159a084c053151a042480281df2b8e297215ac82d0b6e16d4519872f14fd0a464ea91411492014c546810909ea1b5404692a3105a200c519410980a6042209bd4a714b9042654681a90212066409b8a4926be29bc31882890e3a46dc0aa8a5d05c6571c33b81df0b76304209bc28922921d144ea82b50fb629ba084c053151a0a4409b810885232754b4e8a80826f275434786390ca904263388a4902120b5472b8a6f063e06a2084c19904e60a1c39287910e3a1ca40aa863108f627544178137133a5a2c07f828f052237acb37810926125a942cc8a85005a2a243d7851120f606f48c4413793aa04dc9838a6e826f275434794af0ca23af42dd8255020e04dc2fa49d59516014c54682ff0e3e2972414c02b105232224c5cc7b18de3dac62e49819ed62ef2416cbc318ea20b4a538c08905b262c41691d50e3a1ca48a0898b18ea2da45438e1d0b3231c2416c98118ea27545b482e3033240140ef882d235d27560cc82b5150e16640cd8aff04d24a8c80280351f25262e63a91e118e52606a508afe814b03c4052878e86430ad419049018292593493a43fbab96007434485c9207614bc1fd89090bcd232681d93f90bcd22eeb2188ba857f012c15f467f92a201e4ab3867e918f07142cf8bf317de2b840e293b70b362fc20e2c8c717de2f3c4808bf3000223244ea8a652a2e122c3128507001e007c13e807b02365754ae6898b1302071462f95ec94cb24045f9864f0f8229945f74ae18f82299662185c091932f044808bf3098223245d8864f0f821f2c3a587c90db645241868f5514c923264808bf3178213045f78001179e1a5c63f8ae105a25a8c5fa82ff0f821dd436888c898ff5154b5f8bf50f822494324862b17e123263c780f1069a2322480c59917822fbc5e78a6517e25b2c48041dd833e095cb5f81dc92031544480878e98af0d2c2da819f1cd23d625e7cbc117de2f3c1a585b514ca067c80c4c43833e2992610c2c51f312fee666819f155d2f6ea239124977328945d1c19f135503261ea80c89703141c5964b6f8a063cb259ac4330a8d2cce50c8cab096e319258ac5e30a992b7627d8adc9583066405b4a9f8c8a0aa2504d5bf145a0684529493fa7fe2afc0cd8b328be7248449f43cd89160f3223fc5f317211046257841108fd24be497953c940b18947a2952108d248541ad894323391a76469864f05aa1a743e4496b807a4e3a3c4c2f71a222dba17cc2f70d1217d417c8788928306e47d648938a0a4e023c7ccaf166a315c560896b184216646588a050f1e2a7c17b819f158218e44a0903b17b60b548ea8893229241143a291450bcd28165608a9f18ae25ac61085991962067c0788cb50cae439c63f8bdb224e4c940ef813f02925ae4652496b958245043c7ca9f140a2c545608b8112d60b445d19523195e067c134878f043e089c0c6859f1f5a315c01a82b91c36018c5044b5dad162d724b5cac10b3232bc5c08a9f12d63d84395496b98422e0454f8cb112d62f6a5d1c59915812b26139828f1e4e1caa3c7c78f22822b023c7ca9f1702548c5648a0904e62cd462b80630f1d2cd62cf8ac095932e04a9192c515820ae47d64ac199661f548c38b808fab32cc5608c2117b62b242dd87d50b9232d23eac2d90fa92b266598ac11842) (ReplayFast.packedGroup 6 0xd142cc819102e20a0c5518a4d1542448c2a8901f0e4628dc3ce93910ad20ff4419428385720cfc141832c82e305c4119432d9556293c80f827314723a4400e84b311262aa2141c461092e1b545224191a59e0ae41d8833f01ce4504329810f8c6e188c07f84c708d2485405d836305061604adb40e7a59e0ae419f80e7021e12f4532410f8b324b3c31b82b92282043c2cf8282821f18dc2cf810f06ca46a47a1410f850649bc08780bd2b460a940c842838de6131a073c32d22820ef41418a9322461c8c3ce80e6877b167c34992cf057245045b780ff18d229345478aa106ca46a42da8d3326550d4e7108eee865b4b3c15c833f08f603fc2cf810906ca46a4b704177a1da18140bb40e78b32167c55a8ab301ce0422087c469021e535203bc59900ed08861b58041044d08661a68766828f343c1e4403188f60864110835317fa383c7038dff1c2a375c7098031009e05fc49a832d028e1a6a1a9c1d31f5e3a647b78fb31106105424e8fb88443067c4ff42198026074c7d78e9907ba3eca0fbc3bf044d01de2cf8076832319ec495410f88ea00840068368817b11a493784a90f16129a04ec6f70322072a03bc637259e0ae48a0810f0dee072c96281cd25c6003c00f80231d3e02b405e80c100ee04841c484a90956117c238850b013a08840fb8653079219e44db409d813a007410f410f877a043c8a092cf057218dc2638353043239ac2b5c269035108668a092cf057218dc2638353116a08642b584aa84334b3c31b91410572131c76592cf0572450496f886f0432503432986ef092115ae31b869322824b3c15c856b08ea471c19182d1035115ae96f94d486a75954ab389512d1639141a98b3f09210d4e1a981d11dd1043e31b92cf05724504379810f0ad51bce89080ff071254042348ff88ad718dc2b59141259e1bcc45080211335228696782b9238e55f2379c2b90c461bcc09080bf0ea753741c446f3804210ba33dc00d002238f4090456b8ca64b3c15c9141077a15ac31b86230cf51bbe77a86f31df919ee93792890cf60234a6e87090dde10044e2467b87921c0c39286eb29ba0e24a80969f0ea603c40b18149142e06e44e3456b8c6e4b3c15c91410b860ccc05a80bf085a15ac33d8121094e11a40c08e6a8cf711d496a84a68ad73a7c02280ea877b18dc96782b90c460ef42b583331dd619ecada456ba59e0ae431b91410ad50ef631b92cf057245041de856b9dd6131e45080fe877b0ef4087c07900ee02bc08743bda51215ac248899f0e120e24a8080bf077a03fc8d0959c877b3c5c6f38f1f1e3a3c6c79081250a6a3b3c1de8171098e3b724cfd1211dd515ae719870922423c5c6f3839d1e3d13de27b819f0b6a0d442b5442788e2109ca9347a384e618cc39487a327f60a4c2bd845f020e45924cdd03f0e124cb233dc0e50cf6538a4ccc22700720efa4cbd2df25511ff63fe95a292934294858857520b5249e7258e2f073a0e5c82848e191c242ac85183911ce12386470909d072e397a470c38f073a399a467c8fd064522fe38188c68ba317440618681048617d245ac8b51ffa075c0ea8f00914311a457b435386a63cc2441c8a11ea11fb67f387ed1c2921be38b8bd324dd1fb61ce8fe4819f1fb406780cb1bad1fb670a80c71d41153e2f2911b0486153a303c27329620b7475981d10fc90a0e5ba8b9510de2d9c44182828c070ec43f7926e85070d2c141436f869a0dba2b6c7270fd90a0e2da83d51d8215b43d087270506181c301918c915f47544634883833e2942437c0010b3e2e6240ecf6511c11ff600f801909162de21e6c0851a9e0f3404f46bf8aa222ba1e4c5cb067e0f2446386bf13ba195c4eb8667139e167c2488b8110dd0f262e5859f13ae1afc4ee86570ffa53041e487fd867a172a1e4c7fd03e630ec40e847b09d60f244e9481d8ffa274412e84ef13a51ff64e784fb139e12444eb834b0d7e277432b85cb282a0cf235fc6bf0ffe231a35fc4f50b961afc4e7859f0b3212444ec89d721ce187c87846bf8b9616644ec86870c6a5b0c2cf85c9207643c424893e505aa275c19f850b0aa21d7c27a89cb042e26bc18587490f22455425788cf13a1172e4eb85cb13ba276c17f87c90f221f0432b87fd28aa26bc0008e5913a21afc90a8491140a231c1ae84bb24fe274a35fc139139d172e4ed89d70d7e172a24fd5cb1a22127a2e5d217135e007431e87fd2c3a273c1fd85cb20c11fe62a88f59033e39d219ec491103a220c34886230b3226f419f81a9124218dc45f89c116fa195c3179285067a38242f8844f13663cb41b2834b1c46380c818433d937a4a243fc8e490b860e244db8ec31e8a0cf473f89b504e211848ba48838a0a140c27e8f13136626d44db88830ef21e7407385991379207640e88ff8a062cb240ec33f0922067c40e88ff06ca3c4c07f85991e0e5a2c1f28f431bde0e7c1cb8f410e123cf247fc33f033e21bc47f89e106ee05445089651140d23fe0cf91d50e4a1dec391879d069a535c2b4865f1f0521be4e8834d10b313e43b3481d89220cfc0cf862305a2110482b88931e261d9c4fd892713a11d9e0cf82892d1e34943924491905a1d9c4d885b7034202e4b5e89cd29ae0a3427d84ef068a27bc4f6849113e11d9e02989f90ece27dc4e695e9067d1d9e3b389df05a24a44273833f139a)) (q (ReplayFast.packedGroup 6 0x1405880b50016007413480ce81d7483411340cf85820c9a05ac0b1001600141618625016a091469f96d2816b02c405a800b000a0b0c312824505fa221a05ac005000102c6058800b000a11a40038637293e199493483a315ed02c693780b100161f4a058c6c30cca002c00280eb293e00140058f05242a49bc0678c77091a1bdc075928b224202d4868958b07a602c4b5040b598ee02dc05a828301ba07a2075c269019f0074361921524de1994002800b1e0a087c11386f71ebe027c05591a10aca033c00382c10ac9033ea4f82c2816b0af41278cf9153225045bd40b1895602bc038400b88d2002c945926f281e4854002801d0032167c986877723560dfc1a180b1016a098c135890910da0af40d69295016e221a05ac00b24de48549458019003a4c343bb91ab29160dfc36180b50b4e088c6038fe3031902d600586c30cca11a4a07801d148607da058c00b24de4854945801908d2007498687772356522c3618665281e09a43f888850b4e290a00cc0230031002e06784ff0a06001400580b1016a591c97885310c2a0b6cace400b8b3e48541ac80cf09fe0064244800b08d2503c0028025022e01ca00cc55f0031033e1ac801d0c4a19bc9868e770bc222ca005c01d0c4a481cabe835908d2503c90a801d09fe1224067801b0015033e00e80cf210a07bc0ab8025022e04d407a830e819f06b40c5801983de0062026c045004100c642f8e4707362802010c21701f5004e7db907f16ae1f12005c1ad1bf10016002827d04fe002c00980210116009419d95d501f50086002861d04fa09fc005801308d216c4044802500420cccae980fa8043001413f800b08d2189401086450ac1008601080050c3a16c4044801304fa09fc01286450016201cae68f450b5600742e4889b079a3ada010c00504fe002c07d8013801618940228043007a004c283840b080d004e0058005008a010c30e803d0026007411380210d8619948208299052e0a5464090d10bca16aa010c00b008602dc00280450c3a00f407c8013003a089c01b801125460b142f285f10b563edcb5080ea802700742f782268017001413f827d0c3a191400e8013001639741bc95d1284e25349cd400b80160014009861d08d24604868926f06c2570c857400b8026002c023926e8017004c005804124dd00662d6804d0b61002e23480132302001405b8019019e0074523822724de002c322846906c200ec07581b70952047c14c88f7113100660028013001609fc13e861d0c8a007427f8e5d121e0de41e79427129a24241134013800a09f413f801d002637e401280210666033caea861d122e16ac00c8f47016e0f4401880ea819f1914234950d082100c601885eb1d1500c62f2822712a23842010c00504fa00740098df911bd00661ac926e8027001413e81ac801b537c5e6400580260034428855d0abe239c145801d03e649bc93e92690cca006408e811f02b64a746fc8025004e0d84020803b044e12342d285a912120c5482f91ff0be2033c15f8efb1cd60424002839f1df90066006846924de2144322801d0c4a180412d8361261a182a009c00d10a2157c937929d001a49bc2348645003a18946fc801304b60d843054013a282239c2d0400d80421914428855f0aba003400c88e7003a11a40f986250ac20c546fc89950c16009c0228037007a572405d848d0cca429c2d285a9050641042f882f11dca0cb415f80131c2a074c7da401388d202ec0098e331f5e3a6401890ff1f61004e02781d31bae38646ff80131c1a08ec0b59184857f3db47cf8e971c0a3e8c7cb8fa502d608e415f432d88d202ec1418bfd065a3db47cf8fa71c0a3e8c7cb8fa11f523e940b58239073a105c8c4432d819e0a2c0028a651fce0e7c3f640059c0e38647098dff1c1a05fc20b800485e311a405d82830b3e1802141c0b7058a3eb47e68f9d1c163f4474e81d307ba2a6200cc01d08d218947698995003100860068645004103ae6329571178d008600e84690c4a15846fc860b007a4a8a006c8510abe239c322801d023a085c00680210c8a0bc43ed402185623dcc18a40199da644844fa849301f5003608e80210032007c234800d04b62be4741859f0505003608e827f0042003400c801f08d21894322958106d24b0c075430f874a560215cc02b0a790a0e08e827f003e19146109670842f096c10b84750042003400c8fc52b4618942838943181d096e08e86450746560210bc01f003200844ca811d0c8a56041d18b78837b22d475c419183a640ba0c6c0d30769039e0738caa82e3154410b40a7815602b4053826d021f111c11b40e7943212cc66340e39a5a19ba03bc18d25c6087a003c077259e0ae40739141021e1c5c0b8859901c62a8c5268aa122461c8c38e879d000e28dc2db96d6800f1c5c9679141149a2a845518551106a20c431b82b9067e0c1c0f9801d160e2a7432c93fb0f460cbc23381bb037a167c084834f04d2001c44986a70b2e096c79840e38b3205c496782b9067e039c8a0810f01c60074583819114a62aaca4c8893156506461a68a6481c7167c96781a905720cfc8a08623021212dc1a68f0d14a624dc5558501080a0c3c49f80e314cd05c68a092cf0572039c087833f02e23d0c0c884b714c9064638b8aa1203e28dc00e88930b2e29920b8d2cf0572039c8a0810f0e2e) (q (ReplayFast.packedGroup 6 0x20c17f80a32d46213a0c6c00101062274316864b0061058699c88dc816b4edc468408381461f04041873302a258040da87330e1a01f404080b482a31ccc0db86e50319020e3e081510f821ccc3c081f70332452403f8083040a5a8c0da81e9251e058446088dd046a231a102c03100024f6c44e41f78e6605440da869703ed06d698288ca82a31e04399807f010606d4982815083ef00c40b181e98e661c3403e808105a202d697a80b4836b1ccc0db41638da202da0b0c7c10e664c120a8cfef118102d69828852814701fc04080a311f2067c41540a3a67222aa018c1b50062058441580b510ae028c2cc88f911a2082438992ea814700c40b080b510ae16dc47c4031806202d4435807f00fa0574373910f10320a22018c07f00fa0574373910f014600c440f93dd1085028e0cd825700fa0204a308204806300c40d0819b108500c60da8599016a06a40da808300fa020446880311d4e3abc9658ea50b4e3ac42ba8ead0b3e4a22018c0b50352054403f808302c600c47c0896b1dd100c605a91c9014600c20b1c59f036900c603e8081201e4a2401892e910590546a3581b4816b06d405a80cf02c606d405a86870c6a05440b081f703d224ecab888bc83d307a44ab88ef067220120fbc1b5016a1a1cb56816302a2058403f807d03ee1e3c475888d2af622f20fbc07f00fa5a0c0f486e7265222420b1c16302a207dc27788c082c702d4aba807f01063fd4371877f236e058c7f781b7a60a22f20b1c151260a230205ac15100fe020c03e81b712ce02d410b8952816b06d40b181b712f61a4405a41b782c606dc0a882450f1e255c277816111e606d403f80830102231c16c927512021cd422f85fb0c121cb41668637000a142c2539315112d09164ab81e980fe020c0f441b782a2058403f8081036e23bc4ae88c124ea1cd48878f5b107106de0da869102a24be4311807f010601f40db8245003a19bc281821712890916277807f010601f42da87d10fae1dfc3b484cd07ce142c59a41b7848a1e1c376801d00fe01f4b4181b6848b01fc0418fef003a06de0da86910c4619bc4498503124502d628180b482c705440b090270dc613d4122415182c6054460e902682c706dc1ef81f7118d05460a8816303ee23720dbc1f702a223720b1c1f707be231c0da80cf036a1a1c31a81f702c222ac43d88bd067209fa0a8c16102a200740da807f00fa1a3cae888eb11563a24982415182a2195c03f808109ea409c37186ed236e49d40b188b71a16232a0b1c01d036a1404942415182c201fc03e815111564c1439c86eb2d0623ac12e88e509f6058a0a8c1b502a21264463415180fe020493a87390dd61cd4887807f00fa5a0c0da81b712da25142cf8151219106de7ad883f036a167c0a890c9106906d60db8977036a409a0dbc1b7129e18940b0828312c61104169828312c6260c03f808102a2236449984fb11a90a0e34a807f00fa13bc14192870f0d0a0e277807f01063fbc266894f0a165b7a0c9c1932a6509feb5687fa81430fbc050426382f624c2122c07f010246dc12288ef12ce49d44604245a36e1dfc03f8083010208d4267924511b905860038160831b01fc0c6420980fa0204104416182c221c403e808111b24c1439b86b525ea260a0b0c161162206dc4a742179fde1e1c376968283d33fbc3c386ed031b01f4b414161831a07a4003896309d201fc03e81b502c107de931930483d3001c4bb418d800e25dc27a818d1326195c03f807d03d23aac43885b7130507a60db9601129d06de03f807d2d0606d637191b7260a23620c6c07f00fa063400388d9260a1ce43759624831b01fc03e8977031a219c1908b07112e24a427d92fc831b063403f80812672231a0c6c19b107d062e05b81990bf250d42da913682b7045454c8c1b21722c3a09dc62513e636ca096c2ed0a3d02c6a1c83cb1d19004e00282bd0025006600c81ac8027045c05880fb00160014096943b1e8a004c4168dd9027600042da90b68027002ca1d8f45011600740ad841f08ba036c009907f01d6089c19d804325be00920adc15b1fa504b60588e9d022e002c0028fd1025a3f4c1ec813b02b7056c7e783931fa9056e7e981571f9a0e647ea4157866650e2096cfd101623a7408b80fb0016001400e812d1f9e1a8c87d80dd29a2036c1138fcb1c16010c8c78fcd07ba2e940008c51073a3f52096cfd101623a7408b800b000a00741ed837102ae55cc09680db1ffd055e1b8862521de12247e6907f07ba04ee416800118a1045e002931a81633d7c07d800b000a02c404f92ef0156055c09d91a102b63edc4168001022d056ea1c8d1f06662264248413b8162055c9778f5f0016001409d943906662264047413b800a02c40ab8f5f027603dc07d809f25de00f4042800b003a11a43128f452516226c0ad84a30f265374012415b89421d520abc0fb000a027c055800b08d20b0c09781571e8a4a2c7c8949c82af0014161812f013e002c00e943906664a3c25584690016432487b40b1810a03ec005800508d23b4477882c324fa49bc05887fd054a010444d802506664dcc2d04117981a31ec9af8b6c81f71894002824501eb189400288bb019e002c00e868d036a1b44ae883d30a3a1682067c625000a001c12240b5803a1b440058f2c81632ecc937400b803a189405a92070cca) (ReplayFast.packedGroup 6 0xd8e0188f2a86c300c437d435980621b2a1a7c0310d8d0d0e01891d8867300c434f432f80621c6a196c0310e29097e018825e842707942d0417382e6067c0844173865a05cc109814b140a02da196d6450246014c78894528427014c64b420d993a537c56d4173ad6a1a5409195412b86171c0c383e5035206b410981e503da083402185f512fa4dfc4ad84410a2e18448a7817323d65842010d52100410c9e5748b05292e2b6a192d191118d01de9628076863313f42898f4c857f339c66c845717ed084615f81a90b3251041088aad057e084451c85b725261e8439391d514c5084618c8671000e0afca9d91832a5a04e4108891d0d0e18d42e880d91c11084618c82bf000e54b43388139064a0e2c34382110712008c0088b4d0f9a401c4178e28864b0c6400382bf0ce204e41c586870c6a16642f285f1035254eca9691830ba203646f08389251242b2190c98d2b750c6615f944106320c842db96cc86430c8433882bf064a28e4a2081a902720e2c86b82b7136e018c1b78e290c062c4a192c6710272435c15b89b7097a1ffc58f43218ce20afc51c944103520c642a881390b322d445678f610c66085c0dc87a50af60e5c80343198b32001c15f8671027230bc59181a103522ab40ee825700b6405c4c68dc4861f5a243a042bf8c6a4bc415f85c9207605ec9f242bf857e0be6ae586351212179c48486870c6a188c05685d30ba2446c124801d208e088a15fc7ff057d0bc65be866d16b90bb6ae586f50ea64a5215fc0fb057d0b363ff82bf803a142494242a5800e4aba14bc4b706dd0a0e8208007057509163ce93ae84171c7432e87a2827307dc09c80530b3e333414b859f0532082c07892f10b36093c2e4868920ba572cb4b852f050608dc43f824485334bc40538960852f014c2cf8ccd1bfa167c66392f10b362abc0cf82971862091431f82f717d641748ea86672292323c3a288c8848b093412242978b3e2abc0cf92f10b36093c88596a3164a1d5c11a428392ca24245928171155d0a063ce93af155d09fe0498164848b093c55782bd12822e4209cc139048a014c5198cc31ed6329c90a895f078e02da122c0530417115428d85468273082c029813917ce2b048ea87270f9604e40e393b7199504e609c8c130b6a436c5d782452886166c8f4862b185d04e613f8139179909fe13a80010c7e0bdc978903b064a0b5443f81df09b208da122d5f10c961f048a48ac123a9082e0299215048a2f9c2cd8be90c56082c104424584ea09741228a9d0b36067c8d98ca884bb329c122cf6b11d908d69ed8f868413192c3e0914923aa08245ec420b833e298a103cf6b153907de0fb8cd5040e167c63341f783ee2c9c90b8cce83ef07dc66742099ed60a2408291b083ef59f40fb9615195a00145c94207840e2ac41048cd50c9e1f048a48ccf033e47545f642098b322ac410480631436082ca358b928417082c5584209999e2ac466982091726085e0dc8f61033e5b1a104cccf1562067c1048b27199e2ac466982890e461e743fa834d000a32b2104cccf1562334c97587a10e4e54545f64207840e335425a84bb195a33247a28345199e000480f8005164d081e1048ab1040e2e4c105cccf03ee32b462b8b811921081e3118969207218e415b820684132ac41c58a1b2846018c26084bd195a33546648007199e4c246198ab1057600140ee8b26840f332432a84af0cca2cf465642058b4e10020fbc47b03ee2e1410241f788f607da102cab10b3e086463341f7995a2e1466a8f6b020a307c325865d03d339643e041b78542164a0dac0eb1675038686b80e1053a0c620c6c42322e1058667383df19b1020669d8cf1024a348203eca251772020450f807d140613cc1e481038b6a165203ecbb90b9601f44df852d23aa1c8c393879d02060f2cae1824f25d62892081c65b137e020450f8a1909d219842db8a2480fb020450f807d13d21a5c40982d1146a0c0c3688a191456283c1e491d50e3a1dfc081408180fa27a444a808082a316dc975824f2a82171c0ef820722b902065128a030b6a14b41e4819f23aa1c8c3ce93af049e166c662849080fb172c040807d29a6280c51285b51746165203ec07d145617240b083c904ea020450c814902a2095489c82ca82c30b54a5c89c882a3020450c83c902920c1c40982f9218e0a0205ac14922ad020e16294f2810301f430f8a2a80ff196c13a88c50f66431438e856323a901f62e589ab05b209d484f89bf060e0b1433894f3000a0bf41618fca806302d401880810f8201fc32585f905fe01f404189870416213a041c0b5006202043e080830c9618ac468864f2992485c4b684b1097e12ec4a2880d0a2a014a05ac03101021f04041864b0c56234432782ff016a21d4a648867096212fc25d88610fe6145442e40b582a200c404087c10c9618ac46894c9016a166c0294151806202043e080830c9618ac468864f05fe00144a984b5123d02d6018808301021f0432784bb096a191c051c0050fa9020e04087c100621c84018800111390206399930502a24524040885301064f6c002887a81071ccc98281b5033e2092040c7330e1a01f404092f5036901fe05a80a3010600c403f8081031a000417f96a302c1063605a807f01024ce446540b5806206340db803101060bfc0518987124a02d20dbc19f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x7140cc837d1752050c0818c00828702e40e28ba911c604240cc808f105a1544317862325be0f948ea87230e3a1e7439488c50fea387422f8345169e2b5c31c8c0513ea11848758c02817304240a1817317520e940a18053017205cc471835d2ae2301205cc82d02860df405c81730ab230020a1c08f105a0e941be8623017204240cf81432d8a00742da889308822eecb288c4a8287023c416868f0c5e0e941be819f003a0b7c5c083632d5a0d0c0a1436381fe3ba216fc08f105a0df405c96c50b6a0e9400e868f0c5e2414626834302860014b568c49092227f498986d90e8a1e34093830b125e24e429f816d05be14441a741c582120d8c1a181c486c700741d241c58212023c416868f0c5e0df40a1882d0aa218bc1d2837d038908362308f32838b023c416819901724e8c2da9285021207141068363000a31221b1cc4b0f062eea106c4ff18921d9ca53820c838b023c347862311261b4425681c5294e2efa0e2c1c52ca22ef20e2c08f0d1e11840e282890e3a231446341c5811e2bec0e24143811e188c05c88812d8a16d45b088930da212b45b38b6316ca396428787450f1a1f8c29d87d9061a19d40a18362874b0df441680b9021205c4047819f0352106c774434383721eb20d8c1b106850df632f882d2d9e0422193c599011d08365dd835117790716b56849082e7001c047c82d011e0004047837d02e6083408787c301720ec43dc81c5105a16d43e583a5089e0c9c4318434874b218c5dd4327811e1a542d081e50b8e5504aa780b6838b20b4047810f0f961d2c0298327011e043c3e5874b074a525c00281c4874b023c1d28ba88763023c416963d13a90836029808f06fa2c1405c882d021e1f0472c80051e9d05ce047837d021e1f0c416805301721a5c0b9820d05a20eec3dc83b10b6a262c3688e648777139c078862521e50ec6047882d26a20422106c08f00a620b41be810f0f8245241064173821e1f048a4817309220acc96e820d97ae08321d2d5e913a90df690b882c838b26040e2428d89f2358a047c08f06fa2c0c1468bc718ca1e0c0028c5a86fb2f1c1468c65105a16dc0d08ed4851b0df458180b9105a0e941468c5b298213d427d8c6d10fa31421d2c37d160620b40d080b929824d5427a84fb0e1e2f1c6368c5123aa113c391879d02a204221bec37d18a213ec5e380b9105a218c685437d80a6246c1aed26506b90cae3ff837919720ec403083a506fa0e2c5c18aa10c46251c31e859905da32dc2788b1705f20caa1d8c379000e32e21bec37906fa32e21d2c37919721a1cb568bdd0f1e282c550837919721d1c1bec59f00a50de61be80910c7a0de41d28061196e18ac40491c2874b1ffc1bc837d074a3dac5ca93b519ad0e963ff837f1ed6231a1bfc71f021d0de63ff8001021e1f048a488bf0002043c3e5874b0f824524048863d1ed601841bf865b1eb625d441b8379151d0dfe7b580011162043a1bec7ff0b36014c0a580910c7a0df43c780610d121a721bec7ff0b36014c0a580f126cd0de617b88c886df066445742f38bb61a920a5c4b502950a66408865d0ff1024614c809085e350cc4574221a81a0882048d6b506de02443a082f30c760bc43ca409186de5ad404885cf0c761a342ee82c686df2494b5a4369a3ae02da163c68d0d020b1c48c42f18a4a18f42e4937483e307c400f8ad685d3043c826425f971617d2102c5e3040908c69a6810e842f12ec2578caa83b737dc6f686731be9076601a92a2838744a40e1418ba3ca076a0c1c659248d01865388c23033e0da4612806116a60004613818327b61c743948a710c66421c88f418386d2309419d8a7080c3062c613868f00c2060cb59418b821e1f048a491d5175901865388061184e062c5a98c2306fe13b41b7418b80c2309c61183690a523092030c18b184629c41b4837f05e240e46128b530372067c31981f30aa223a419d82171ec230a403086ff0e561e940ec911f06fa08c417485bd04bd0bc61bf859f05e227845388c0300c6308c1b48c250aa2067c1d2837907620e3cb4743b19c4a265c6f84379a5120ec41f2833306f10ec638495010a8d0e9671489971be50de6761837886ff308c57581a106d230941dd8a7086f317b4711436f985257a45d6436998460dbc5d68599184e043c3e0914906d247521b7cc23000216646134369833e29c219dc5510c663d8439587a5223e52441be418b8b3e300a0c1cbad04ea048c0c58c2713ca060c2cd8c250c563d2a0c1ca7103061e3a0c5ca71175a1e3c2cf81838e8e300a0b1c0f10f1e56f4463414b89761e3a087c163021e192c17f814b0c5633942fb88b90315052e0b1810f0c9e0bfc2cd95c302960da4788811b0676060c45c84268307060cae195d31172434219dc4730676574a1b4c62508d2140c76895211286156c89041638ffe043e08796a302c5043e087816382c60014327864b0c560bfc1b484bb06de166c59b921719c90dbe416921716090da666d9217165d058e327864b0c560bfc32394790b362e5a087c64f0c9618ac17b8d1102c6043c3c784b500a6166c66b8973242e127c2238b2b04d608da087cd112b960bdc327864b0c560bfc25884bb1e9e166c4a583691212043a1b4c6472b3e485c58c4163800a192c3138469047a1a241698162847b18940c491f52232123a018c0310479) (ReplayFast.packedGroup 6 0x18442549099203e154c01e81011ac904ee312862313e6127469a812f1b5d015600a866b2dd900f600a866b007a4cea022c0530c4a0d9402240318c1a184401884a2808b11441ce83971b7500c633486630a92050c02a816f027606942f18045027a108401886231ea500c6029860d0c4618943088389094e15bc2c58031073a27cc0978d308063033402586231b7e364c6e9802d006236e414e82c1057a048c1838064834b04ec00a866b0c4a0ccc7e2940d0442349c0638d3a828704ec029816f00aa10cc00a866b0c4a36941cb81431b3e0d9419981812c32113c11080c6827b374400a8da70276014c0b780550c4a0e741cb8dc11b8e0d941fc8421030255241ea844f1a3a360c07e81a48277183430884a3074e0152022c055008a0e9c0eb404580a605bc33486630c4618946d98549073a0e5c09d8dad1b5e011409e41a58b2e1b22001c0cd000505be3068611094e01540b78d09002a33ec33586230c4a33c4072949b255233bc1138cf703fa1d3418f845500a505be0e28cfc80ab05bc02a8d0882df015400a86630bea1834308961b034a07246e681cd002a188c02981d7074636946e88db31b7e103c16081b7005a0a746c9816f1b71075e3068611094505be0b7822f03aa0d620e9c0151b1207546cd41c9802a069408d80552496072461c41cd873636fc69b84a2839304bc69d41c1802a368c67d86b31b4106963068611094d04762c285a081a3005420e40558c1a184402a8107094d015600a8055023a586c0688cfa80ab353469c80e50c4a0694a758054834b04bc6d84055802a19a433586230c4a4aa4a4d8db11afa101c11382c500aa3a6a08ec625023a33cc0d28cf101fe00540978c38823b0e7c029811d03821dbc8dd81c90246515c0e68d23025e35020e6c6251ab236b20e4c39f00a6005430686250c22129c25181c91b3234b4b0380e5255200b40d98d7283930054331866b0c460b14160829d0645047600a839f0cc617d430686230c4a18446d38d51039236d425182c1036e0a2c08e8d3d1b2a4aa44148d82839336d40978d3c834b069467941c5825e33c20e0c535081e189421f843d07160e7c1cc83d52bdd03f60e080fd19ee07546b640fd83ae03f20e0c01519f635c40e98d868367075c7bd415b802a35c40668623239a019c6b68123024a35cc16082a11a85050e00a8cfb073a3672084cd29038239ca063c0530c4a052cafe40579b5200546ce8d9f1ae2015c6c34075802a03340638d12806701d4680803319ed040631283a122fd01d6016802b1aed01c61a885fe802b0404038860f0286056c03a80150202042408f811b00e219a433186230c4a0e1c1c1849d00a609a42a481a90be209944f98d81108a206ca7d882f1b25056e00a8109023601c433486630c4618940ad8383093a59542a489f31a11056e08080710c1e050e2f293708213040400a807500e2183430982ad062657b2080c0710c22162c2c4801500ea0a84080856b1ae5040600a82a10202048c03a8623021209a409d8e9b112a0bea084c59b00e1040600a81b300ea0954311814302360404084414380e2162c3088588821301f419f8701021d040613485f2802b01d4311801504da06a44c489610bca17c4b158d5b1d360154000893f0c463a6c17f87c122f245243ba8625141250cc60b889f1556517c59040b19a36000469f407580ea00543e38623057a18940d48d731d362bbc5048379299624fc16e8daa80eb1f1c30686130c4601d41218241055101d600a952d2a76486467a801527a61b5c308807102363a0c02981a904aa188c3128d5b1ace3a6c577839f06f2481449f40718162036403a80150cd2183431186110be23ce42f285a103520eac25480711a5a04c439e82c5080e0bec1278e9b1e1d02e674d8d26816302c436b860f04da02e4b2389608173188c05880150352189405c8e9b27dd02e600a81a91ab6005403a80b1017224fca1080b1051601d467a81091f5a0a9c0804109802a17cc25c828b00ea183430983130562047c6c98101802a17cc25c862905f60c1c0e9810129b61ec40b78239234e1be439f884b05d504060e9802b0476409437e918b0eba1ac433486230be21684452838b04ca0dec38583811b8502e631181a90c4a0b0467e8d731f5a3a6c50485f303a600046ee8aa08163005405c81a90162262413689610c46040474d8d5a820300047ef864b0f8245249cf40b9816201d400a82550be202e2022c04522fd02e6311862503520af4b3a8fad1b6235cc74d8a090056074c577924b06f20dd4759893e816301d400a86690c2618448a982af03520acc121953b2306480c9e9952d2c56574c2e18acb0c4a03c431180b71d3633ac4aa815a80eb005405882410c1a18443a880d9001e006c03a9103039a09bc08d915b2c3e04b2058d2c90482005431281cd0392003c00f80b1054202e408086530be6349a05cc62501620a8479b40b18c4a34b49fb8100811f05349d2944e802f4a2c00b80b080a7050c05c808f00a60c9c8a08c0a80a7014c05c83271789014e05c808f00a620b40848f5b22921d14a4b859918f105ce287820c8287023c2cc80b916d605cc605882d00a631e4084810384e60b740cf86a88173042405c8053179220b41d2808f01de16d43478c53003a023c31184ad0da204e43c18c5c8173023c003882d0172)) (q (ReplayFast.packedGroup 6 0xf601880030cd2198c311862513e63d5c6964033802a198c26d4031800600b406d83b3000601e40198db2805b00a400a86630be900a6001866b005200b40d48039035a184400a80eb0e7a18342538003005219ac01681a9007206b40c3913102660054075873d01a64c0c5af80310c1a184c47e82b1007900ce0198002805b00c401680290006183430883ab22ee000c00a866b0c46189482480ff044e02e2018c003002a19ac01d8f85006100eeb0980028063000c01a8003005200c40998131005a00ec00a8d271a5607f4739403b80a6000c30686230c4a18445988b1b069a34c401d917f095100c601680290006005433586232d1625441138031017100f6001806f005204c400a866b0cc6188c0399623119d00b601480030cd2198c312802d00a600f40998d3b162a052a01ec0030cd25a2c33f80b6805b00b4285862506f200a42dd80030cd2198c0188d3b007a536c1d9854d0bbd00f601480030262000c30686112c4100ce0998d3a805b00b4001860d0c220eac25140318006189409980fe805b00b402985e30c4a052c6e68d6b014900b633486630a9100a601480030c1a189430883ab005a12a469680e52b4100b600183ab0cd2183433586630c2248c407140298bc636c40168daf005236ca016cdb100a600b41c68dac805b000c334862500760d941b58335006a100a015c0030c4a57d2014c0031a6e0eac6d680098732014a001c669007a43e4018800902f600f400a860f0cc6000c2fa842308b2009e48585ac800700c4004817b000619a421880450cfa094491d85a7060a543c183828b002a33d46b080651aba1f846af4009801201943098623004e2a7c0164027802a00246cd80651b1208b467f80cd03a600f41c58625060e098438c91bb1d8a01ac6ba8123132e34ba004c027297a178c00440278c1a01943098623004e0aa400a866b0cc60c8a013c66b002a198c19180668013005411b400380620024001860d0c2203b2004c027007a002400183b4804f00f400480270066019407e80c50062021c001838b002a1164226818d0bc608a4014925103e6564c02b402980ca03f4001803d0716005403a81090ed6367c6bc81011a2d009e01e8f8d018a01941c580150cd648240d496a903e6009c02180690da634a2004c03d1f1a0eb4334862501020054331803d075a17d42dd80c500ca03f4001838b0062142c0048d9f1b1a35e4116802b2b2607cc02a4009802a00f41d68237006205d47c686630bea002412580c52c3619a43078611005203442a68477144207c2014c06501fa00f41c581090ed600a40158d0c8213019407e803d071600546d08d8f1af63464116802b020307f4ac940d1802a00f41d68237006205d47c686630bea002403280fd018a0e2c334862500820db42a683291136130c0688dc9057235ea068c41306a903160188175010e000c01e838b0c1e18946818d0508260cc42d58971018a1164683843b07aa0f641eb8cef1a0201041b687e919e102061f2920908063552034c0151a55019601e806508b200c421180030c1e183430884a902f252044ce40678c4602c2032c003007a0e2c018850b002a19ac33186250bea166c2c385bb29fa235c965821f001e008c02a8cf71afa35c46bc92bb1ade35cc025840d04560a8414d8d431aea05b421c834f0eb20f541b692131aed015631186251d360de4034400399ea00f41d38002808b19f41288262805b0af46d54003807a0e8c0018dbf1b9a00b40228d8101a21acc0808dca808b00546d2803d0b360e2c33181a90c9a07cc3698d92800700f41d18625000600b401986191a61000e01e80150746166cb0d8663008a189402a86b10d9e000c0d492df0c9a07cc03291cf002a02046958d39059e34a2001c00300ce040600a86630bea16ec018850b0cd6188c2e485a7043e3a6c034d4db127d019e00180450062349c6a18125021a3b6c6a94055807a0e2c00a862500ce048c09280811a8a265c0d9815a8007005433185f50b7600f41d180450cd20ffc0848055002a00f4b0d838b0c4a000c3b791bb0202019c03481230102265c07e4109807a00c428586690c4618940788ae31d8e1a1202ac03d0b36183c96585b08007005401e961b0716000c0d481f30202019402a803d071600546d181a71b41019601e838b002a0192080c02d1ac901966ce86d31b1501563698d8f034e3642001c0152c3600cc07e80030382015401e838b01fa01a435c86a70d62462c3678d4b1af6363c092810d10521a8497280651aae0a2c6cb8db7060e4a5a001c03d07160054b0d803301fa01a4358918b1b3a33b46c58d771a9208b436992e5024a208c0014055807a0e2c00a961b01fa01a435d87710d62462c31181c1034e36446be8d4d045a1b4c9728829024a000c0f996031d35011624e8030807b015401e8d6900a633d41cb839f008a113c6e140559ad2014c67a839d0c4a00f402a844f06ca359202ac0150cc6015201ecd6900a633d41cb8031002a18343318611027612a401e80558bea34dc6de403d8c1a35a431286230c2200c40298cf5072e04ec2549099073a04041b292411a62035c80f8553007a0152080cd6900a633d430686250c2200c41cb813b0952108c1ce8015020234c469583f923720604aa4856f0212349a080cd6900a633d4018839702760e7430686250c46) (q (ReplayFast.packedGroup 6 0xb4433788c303322c440008053005658545c1402b896a1392014c27305ba1aa2010c4bd00a500562da8657231a15b4685400d805600343ff81f6801b00ac0148015199a008481c8599155600cc006401580560054010802900622abc81c8211149e079c99590fd17023bb2018c0150052067c018803b049e4fcc9d7403b807a00ec2cd8052807700c40148965002a00ac022897f218200ecb6240458052425c10c8caa807b00c40cf802917220054015803d0b1a53240fb403d805200ac01dc8b921e900c60cf800d002a00840159039042216640fb865700622e3c9e294b11ed2318a018c02b004240e400a87f901de2d0a006c015004200a4015800d186240e45aa8599185a30bc3fc8a72802b00ac01888b9002900ce5c68343199500c60068031185a000c006802b0b6a00cc6094031800600a40158031199a16d46478033803a42fa018c02b0066008481c8031007616646658b8f0b6a181c7b48c8c806300ac01980310077000c0158aab0b6a2a4410e90be80630084015903900620d0c5a1403386ee07da018c02b004240e443182d90c5e1fac895850b27d20d0c5c685b516e500860108a15004200a4015807d067e00344f1859f0b320cf48fd8a16805b0d340294029805200b4087871f17ce043c3e0837903ee195c01d4029805200c4000810f0f825afc01583db15bd00c6016810f0f96218c5f340218042014c0188033242a02dc0cc8231005900ce01e8033006100f60188001004204e408787c12292014c02c828926a2066405b9215153900c601080530b3e008409c800d1862529c5f54021805600c41ed8021007a33340068c31164a2abc03181dc807b00ac29981050982011402a939911a64df432493331d023d2c0cc87c10f9209dc13c80c90dca452436d8f55024e1bc40b6803d02b901560068c2c808b13040158533020a00040878e810f821f243cc86e522925afc2e086db2c62575c0cc81a3019204a4095812700be011419c83470cbe05940af809502d21b7c35e40458d821b84366815d02d2053a01ec113029d00c60918021071600c4599909719564c4c36c858e806300ac299810509820de40fb8657227a3a043e08031007739645ec4031898200c2019c059194d00c6aca8ca6804300ac01885030d22048c0198021050500ce0158ed10063048c07f800d1dfa12dc0308ca7042207dca538bd880430084361402b807607dc01980310056529c1e4402b807607dc01894a7118e00c401d81f7294e00f4015805314c6067ca5285448057167c015403da94e2f9a01dc02b006619c4108813919862854555874717cd00ce018802b006651ac5c6827315561664665863303721eec16b8be6806700ac34796ad006645243a2802b042207dc018814d03ee00c4a4b8b428067448c11a819f149d00c6015800d185a1664617803116aa00cc53987f91eb20a642da872308be304c3ce80bb068a1fd2019c00d00c200340158c2d2c6e167c029821914e500c6006802b0b3230bc616821103ee195cb1b8c2b14e605c45768baf185a1a3c002859f2d5a018402986832dfd00ae006802b185630c47b58061185a00b490b800515d900ae0158cc7020a192c015871f118d00ae0158beb005600b45f38f6b242e2f640028ade805700ac8ea87270f96054c087802c80572fec014c37f005900360198007005602440fb8031005202dc0cc961d001900c6003802b012200ec0fb402980523da401e4029806200a4003802b021e02440fb86570f82330c72c80a2807b001c015809103ee1fdc80d4031806200ce003802b012207dc0199455007747845f34033800e00ac04881f723c22b7a018c029000e00ac04881f70c5200141048031033e081a018c00700562f9c13a825c80572abc01580311622000c0158ccd17d600c41688275195613dc85f8c8e806300a4b518ccd288e331c5f5827520ba00ac1688029051607dc34b8269006201f45ed87030b6a1c9464786db0dd61e4447d86d102be05940b582e51956039c0a2953d0a72049c20780cb065d00c60158a29005100ae5f58ccd0056093c59285b703424754140872280572c940148beb006233340d091d50e461e7435a8ccd0c862c947ee8aaf0056452a018cbeb288e29246664029800e00a40168b91199a425c65582730062331c01d8b250066014c09c865707d2396464787a5089a166c9968aaf0e62093a01dc5b703420a1c393803327e204e2019c217069a3a42018c00719562e44139909700622c942db81a1050e2b1c391834d0f3a014c949859b049d00c60038b9122461c8c392879d0ef605dc3978c8e805300a4016c001230e2e32014c0071722333401482d1199a1a5c5578f590e4e2c44a2386d120ba342c6474029800e2e4459281a100522abc9ed87230f3a1ad40168dfd00a500b60d08c57191e00ae22781508053001c5928b91288e16dc55787f9049e00a4338863b0272315c1888c8e80534304ad74027833a54ba00ad0bb2d2616dc5844003800600a40198027000600b4840803b1a4e19ac0018029002a198c01a803b044e00c43118e9b06d2031a013c0530062000c0158db1004e36bc1c783af1b59009e001802b1b62036c01e84210e0a00546cc8d73000606fc7d681d102fe048c014860f0c1a18442c88d47094e04446d5817b004d00ae029803107260e646d7802b1b59) (ReplayFast.packedGroup 6 0x408787c1080e0d142fe82ef1cb2043638f8a6081ab48541bc8001021e1efc0aa87c1229205a422688b9021a0354134915d001a16ec2e088bf033e24b4806410d8002043c3e083d50b82067c08787c122921c0c07888c707723dac086806082d714040fc835c82d3485c000810f0f8245240b487032b9d05a6118800082cb13740064161a0f2003209cc00103d2043a02bc057021d043608787cb0e961f0437288d306360c32079c10f0f821dd48a48be509f2307a074c61b0219005e8c38889002d03862cd8016804f1a1c3ff8597000e166401380e119ae2ca461a8a1d09e25ab45ca40e1804e1ffc3c780f10431009e00384af00c20cac2cc87ff01d2165c07881a90d0e0384b56802716320cec56640278b6e095c96986ff0e8a009c184832081c3001c19585990c6a4abc4da8a0d01c24bac2db800d0f36060a074d433095e067c1954093a45a03ec00e930d05f20b32048d677064901960328cb909f202440b4406582c230fc032800d2c022cc40f981a91d1e2af40498bf700fa1c0c88780e90a06024409c8ce70cae1ee456e8ad91936014c0b880630cfe3792049cbf702d600340a48165166203a40b08c3f2c1603ccad5850321f222e422d805319360f8c0498e9502da0d141ce8bdf1baa03e43e785a082db56ac21986e882d7059459880e902c230fcad584330272339c32b928b12de0d141f581e3193505960748161187e2fdc13a813919ce2614168875b05662e7c1719157050a052438e86c50019024604880e997ee09d40b08c3f19b203a403e816b21c255c4142800d02da1c94b008c9b0dd61dec3c88cb90ca2059424383e120f505ae5fb90e110d205b408a40e982ee2e7c09c82bf001a11c45fb8ce705c618c4074817909fe05aa0bcc05302722fdc6738cb9213257cc0b58501069105de07485a102ee03a40298cd917ee261423890e102f232e484c87032be61c941a283490f2214da0bcc4ff021505de0b08c3f056619145fb800d08561e0c0a48cb908d2001411e8e8f1ef903a60bb811b01d20e0c7418ef908e205e2074c161187e05dc159811b094a03a40bcc00d17ee26143c18cb908d25754a07900b10a103a608d8161187e0acc25280a304fa150c074417782722fdc6738b9f0c620b8c15f800d02ee093c55e81b9159105de5fb813919ce2e7c171827508e24f9c5a28e8282eb211c012416182ea04e60bb816102f2336409c8c3f01f65a5c30f811505aa003432c964a82f31a2431e8161027205e401d852502ff0074284806a82f304e464d816119b213cc598811528a209fa0b0d5750d160f7c006817917ed04e60b08177083204e20b7c16f040651620bcccb90c7a0ad20bbc1770c7a187c3af80ea82ef26142e483032afa0bd42d080fd038d05d65fb94a719cd01be03781ac82e301f490a8053157a1fbc03183db1d1e06a40b88f7f001905c62618bf723a20524700416f8cbe08040b286e70dd6443c3a4828903fe0c32048c09102c32fdcab8800c81230244299816117ee1c0c38e86c5107a2e7a048c533197205bc0b084fd17ee1c0c38e8725229246dc37587452956525c09f8c3f20665a0c04881fb166105be0068bf70f0632e20b6c275050a1c943758cd92ae2513c006813f046505ae8ab8703027e1c7435784de82d321a45fb415f83320a420aec01d00d5056e34895a882a71b542308151893200320a7c14f02a2054c0fa902b072e40c20a9d065072e2dfa0a8c14f073a0e445bf81f5206d053e0a8814f03ea38ec1c78e3882a3388c0fa8e36829f38941c78e28828704cc3f7413d9cc20ed4029413b834211b2001c00304bd04e6001913e826f000c176412980061e4a092c00329b9044e00181368223000c3ee410d80060a8a085c0030ab504260019206820b000c57e41018006182a07ec00310a903be001844081db000c83040eb8006135a073c003095903960018dfa81c7000c23c40d1800627d2066c00309a5032e00190be8193000c2f440c7800653b2062c0032b61030600195b28173000cabc40b58006438a052c00329f1028e001884c812b000c08540918006209a043c0030d550206001876280f3000c877407580060cda039c003217901be001818880d7000c337406980061882033d00926562822032d57117ed016613a8bfe80af1f048a482f080ab4fd460b404580061914a868620807b4e1c5f140338a020032018c7c90f2249fa00bc001002e23d401880332aea461c5a3803100a600cc8c380fb172a09d425d8a0926c100ee2e4909a8067461c0198ba10062014c00b8ad300062d1c58084bb172a140c20c9698806700c4029918717422d1c38f96af07b62e52018c053230e3e245c1402b8182109200bc031006611ac0158501002e49a2019c03100a600cc18c814a80674ccc0009595170500c601588b900a600340008091006212ec4638cdb2b0e02d2018c00101224ccc5d08913168d00ae17d800100a600ac01880b7033200cc25d9615172900ce05b8199012200040198f5d174100ce05b8199000244f43e0914909ca4f6c5ca8b77170610dcb0086b7001900c604880010062461c5d0403180a600cc015803100765804006403b897644f43df81550d6e32844964033805600048c38b9480630294001814b0122000448182d11ed62e0c0188ecd001900c689e87bf02aa1112015c0030d32)))) (q (q (ReplayFast.packedGroup 6 0x43405b912d01a9024603285b500d607dc9fe8065012e3d64048409780ca16d403581f70aa2159c3ce87ff034e043427992f6812347540a5406b80d60aaa03ec7ff038d01ae43b806b04860c3c03e826b003a4c3418e80c280fb21dc03582430c761d04aa080c1092a1752035c877061e173c34485f50886114c485954080bb06840db4059886e014a00cce790369004600888952afa09a434b80590bea00646ef405980220b4498782690892116c603812d04923184168801125ba0414018801900fa0b042d081352b861fa49bf4011803209a434b8091002200645ab949500621a5c168806b0a12016413485a101fa570c4ad83c105662c32008c01900fa0b4413486970022017403583ed10150046018801905a209a434b822100222214a5b80919bbe17d203ec2d10146076202ec5f5023a04f202cc0310032014c03282d10d2e01f44f98b5d00d603fc6f9806300e20a5c1a681991e864a8c1fe836480630014168928f2c02006413486972afa00c42fa85a10b0a48d4021403180320b4434b957d01ea00c2021c46926e500c67dd916d0da2117200cd57d00624a8c00c809703da010c05f82d102124c3c09692dd1d0a016499683b31fc604d416040598bc6025c2dd8099003207b402180bf261e0b4496e859b03ee017409680311d0a3a1c16a92a303be01942a881090d2e0b0400088a31426074c053813d026a0dc404f857707aa039c3d3800d0fce0244265846100b24872053c3ab0955026600c809703da010c05f8e87280500c600c805d05a24c3c134869700621154454832311fa151a02ed30f2215010e98786168063002c032859b05a204242738199014e1a5c1348097042a011c066805d03ee077c01881d30072010c2a8838b03e6079c069812306a239cc04c8d15056637aa069d3c10ad101760bc81f102da16d4563403180ca01f4018805d03e22052066c44d040a17d202ec07d03a61544018805d03ca205202ec07d274616d40e0816b0786396499c81411a1e0b940a286d90f1a0b8c095812722aa0174288832e8063069c079803100e1029e04b8215110900c62da803081330a24804871d0b6a46dc0df95c702d5025e00c82d102124c3c1348223043e301c01f83f525be263a00cc0a70132034c13482d10446025c96e957d043e042498787f107ca006496f916d0abe033426a898e81a702b405580a701a60c1464940d384d20b44084930f0d2e034c22c859b013207bc2fa85a5259603bc06f82d1012e0f04191829f052a01a407190830a11034e069899881df09a4168810900ca03bc28185d901fe06f47af8998837b037c10a88b5037a03cc1a88070813309a434b84590bea099c04c820506be22120f3c06503fa16d40f381b300ca01c43fc859b03ed079e0328071033e07f42da82d104d214ac2ec81d303ce5af20fec00b05a24c3c134869703823bcc3c7810901ce442c006809105661712048c0910a0e06cc0b68457027102460bc81bf08ae05aa000c00101210196000806480b3000402c41fb800211fa03ec00100f906f600081bc83f3000464541f78002093a0fac0011d3507c6000887883d3000453e41e78002297a0f2c001101d078e00090f483bb0004ac641d78002425a0e9c00111b50746000850c822b000408a41cd8002544a0e4c001288d071e000942e838b00045db41c1800232120dfc00116f506de0008b0e836b000460d41b380022e1a0d3c001156d06960008ac2833b000458d418d80022bca0c4c0011671061e0008872830700045cc41818002311a0bcc001194505de0008bfe82e300045d3416d800233020b5c00117a905a60008ae4829700045a5413980022f82087c00115a904360008a6a81e7000454c40e18002290206ac00114f502de0008a5680e30004552403189e612cc03840178a0a01aa000c001002e043c3e091490062035405b4031821e1f048a48031000a0074000870317ba3dac06588c6814700d438881b480af143c01e4031806203840cd80a306f2015c9a682e881c3028c0d480b700022c5c5418f890d2a219402940a3835202dc90a86470b42015e070810f0f82452492680570aae028c00693a10c8601a422f810f06f21efc0aa87c10f0245240008903120e22fa02bc0f303ca03cc2ab93a10146190c034845f021a22e402b410d8aae00341bc810f000214cc5e8890281e703cc2ab80a3001a4e841bc864300d2117c08787bf02aa1f043c091490002240c05b890706dd03ce2ab80a30c8601a42eb80b7256e570c34a93b1068103560cc8288810b142c01ed6c1001900c6018800106fe299a018c001230e294a000c001007a0004079810f0f8203540cc91490062587404240d5806202da042d1d5179500f60028168806305a40008005010a05a43238213010a014c0a583790002043c3e087750e66191c3b685a103be570c1e5800d0a421f54018803c810b0004118816902da48541bc8001021e067c042821b0196043409c816a810b083c000816901aa05b40428099089a05c490a837902ee05ae0b5800c82e305c48ae4177a42a067c1bc8001021e1f2c3a5813900c23614185416d81aa05a4000844d02da4c3c134915d1dae05c6ac2897082db05b4000810f0f8245243368501001a0a2490a8001021e1f2c3a581690332089c12a8139061a018209cc659027105b6226921506f2) (ReplayFast.packedGroup 6 0x4e0b4818d294e0622006c033018a0ffa005c13f00660314285800c800b01140188011008a01240228031003a001400584690086004c08b897906b603dc986966301a1010e0228011006306a4002c04500ca002c2348027012e0134002834500d602ec07e4005806201340228065004e001402185b700ce043a026c04500ba00c4009801d1bf2045c4bc804d0915019e2db818d26be062202ec05d006300c4219804500161684008876d11ce171c0c9915c80bb0114024c0050586009c05896d28063017402480310a0e106403c405d80920114018806512f20d141f580270022570c0fb80430aa216dcb4780e0809301140058109004e0124032809701fa01ac04b81af19be0472026cdf903de1ddc11283f30b61010e02281d3012e01340324031804e00c40228005057a019a018c045008600c40fa4043808625e4283800b008a11a481085a11ec61a5c2c480951fe5010e02480450016025c02186c3017e196402e804502110176032805d00d601d202ec05d2d7901d60fa902e8087010c024c04502120452021c345008a025c0248043021201ea021c07d008501260228097068a019428580750cb2229cb04860503ee22b40244075801602fc934943b00e901f600581571a6e49a405f8e6d1ecd01ee03281f72c12009c32b8d7f0342062203ac469017e030423780c680cf0bf405890768017166c022802703ee001490a800b022a019404b812d0cae019a026c1f521d101162cf804d082201142cc8637017a01d4098802a80eb013493480bf0e2e49bcad180450c6e166405e811922ce009c76890cf0f6e4dbc2118074808b0114026c0050c6e0a94026801d01f211a431b8005165a2e04b4e930d091204a409791ab024a12a203ac0cf017e48ea026cb2d009a001427380bf0a0e196454a8066809b23fc0028007004e01ec03a804c80f72bbca19893f2b7e023c754813f0a16143c0b04075804e11a431b8007230654b4596969d017e04bc06784a6809b013409988f0809b06a431b800508d201d4026807b0b3202e203dc0270b3e18dc2348e1f025e129c254842d00f61b0c05d80bf292a033a03dc59f00f501d60d484690b3e18dc03a8e1f111e04bc06a80090952388c03dcb8102ad01d607c84690b3e18dc00280b90102021c0598995014e0e14835901d01de3932026c59f1c4e40f4071902f09122cb2022c007000a0aec208402b9dfa378c06a8efa800b19140028469005619942738503017e141c32c804d2d5a08f402280270b3e180c03d807528662c2cb5e407b924239fcb5e40758cb200847d38e1727fe018c2878a95039d01160158665009a5ab4322859f0c0616640138469000a08f482080070a0e02fc281804500d201d4300811f054201ec217952d019e128a022c6450c3a011473680e480eb01d449e407b9f3601fa026c00503ea00ac2838005022a02fc32c84e7201100ae934802b0d86013405196ad2baa0e8c089402b80fa025c03d9269009a3d1401381d3012e001403294c1012e05a4ab88869022a00ac05b80c52326030491d407b804e074c03280052982061c03d407d804e074c03292690d86013428a81f70aa20d140029215022a025c03e41378292133209ac177118e4d2c09c412d82e21fe40d2412b8182030c49840b7818a02da08ec18902f201ac80f410b812e21a204cc55101321afa084c031002504164e18c9881fb06dc401817881f7222c073888e816f02dc0b240f580660314006405386e6014a079c38d00a503be1c9805281db0e4402940eb872a014a073c39700a5017e02f805281c70e74029406380c6014a06fc4b700a503661c7805281ab0e7c02940d3895e014a067c4c30a6103362618158801b138400640c789c60032062c3cb0019030e291800c8183149c00640bf89fe003205bc4710019029e320967e81474c1c225409f865632ea02bc50b00ad01ee085807a8133197ca1840978132025c04f910903c5027e04c80971efe13bc006409983a2025c93281d6812f01940e380f10392197c0ee81e9033e4334a6b40378b320ea486c80370766014c1d78b3e812715d48034091954e054c52c403b976a5b445d540278076009a035c34b00a500ee04882f70c7e01ac34485c925e25a8c81d803b13720b4c0bd83b7085203b406184e707e2134400680eb0bce1b443c480d90126167c850813c812719640fb806503ea15449d185b702d22fe40ce40918d12057404992f107f6009c3ff86890c3e0242049c63f004d0246002817e80ff55c4533407d83ea4632013c07d0c6a0a9403e859f00a6027c048861f001a18d403586891fae2d4404b813704b2026404980a309520b6c098802706ca031c1b58041223a10642fa83f700f1009e0d480270ffe03c431a806b124e450c40e911b11c203140a78a37147e28f45178a3b08c215c42b984af00fd028e04882e0813f187c03e8635019e2e040754099824a540204bc0910a9e01f2048c00700f9009e013888e80fb01ac344807d2b325bc42a5407d812e01ac0fb809100220af47d6807d0132043403887832d86003204cc1b9029606cc3c181fa812f03ec048c63d25e2172403e806b007640ec0bd85a1089a08dc12192a705e60b1a03ec06b03ee01f407981bf0122250415e8011036e517c391879d25d60192048c06b049901f603285b5012207d403e819f0022)) (q (ReplayFast.packedGroup 6 0x9c048808d00da594c09e80dd08a6035c00f85e300360a8463e401b8c36003c011801b121a02bc05681972bb230540ca401f801e008c00d890d0122007c08040979db2008c00280af009a0e2405285410a0a025a052c45b0149033e0769074812f0d9c09e4043811a009c0578023009a0e2400f8005011e025cb29813d08b6010a066c0d901c63902055ce3f20e2039c8394043815631f4090812f0085005600a8162819740f40739034818b00149c140078196031400340cb800a00f40638efa800f001477d803d018e009c00340c78fd23f1201ac0270025001e01e8019006a025400280111fca00b400340c5800a00f477d808d006a006404a804d11ae050c30c80c5018e385201ac0351df50326053802d016d031e0718f3f2079031672d819120a5005606f878e800f001c00a403b800e00ea000c15b000103060039160817f001c3ef40bd800e1eaa05dc007173502e60038de8816f001c69f40b3800e2b9a058c00715dd029e0039086814b3f6c00040a3800e4a9204fc0072485026e0038760812f3f5c0004095856e0002048c6390001023e31b8000811b1a3c0004087800e30da042c00714ed018600380608107001c60c4081800e0c0203fc00705f901f600389e680f7001c61e4079800e2d6a03bc00716b101d600382ba80e3001c53a406f800e29e2036c655000101a60038a3080cf001c5784065800e310202ec00714b501160038bb4806b001407f402181be00843c7401781d640da009c017000200d455c8abf00260cfc347859f2d5a034c0224057800e0bf43d5908c806b00d454d8057157d00d6000803d157e004c19f805d089e3d242cc8ec3006a4a2409e405d800240e41a280050121015e00b85b506a20a32009c0010b3e0014553802d01be004a00bc005154d004eaf98a6c8023004407884ef00ad00460088007013e0184a538bdc80230004009878f0ffe004400b8aa7033e0a242cc8723048a32fa008c00700ae196403088b900225b142da94a7179500460008a8f0b3e16640088aa280af0544000401780021ffc34885b50b6e321c58e801d002d004e000801300ae009c347859f154e5ab40cf80ff14223ba403189ba80af000431b80270b322e245538cbf10763d642a8820b0ff1004e003865700c2004c02b819f00ca00a402e8acc80cb506ca47405d800206a434796ad06c5015e00380130cae01840b78a368027001c0308057002601740cf955716810176000801d0b3e1a3cb568b5d00ba001c0309497158a1d1202ec0ff0792018c6f14013800e0004030859f00ba004c547405d800e000400e92850b3219c4030803300b20c2c3a1815509962a8a02cc0071b09004e32b806b00b216d468581e100261d2c0468199061a095460a4057800e01840a68ea9295a1d142da91491eb2015c5474055800a0152003c007000101362cc8000809300b43b3404594b200b47704037806e0002021cef51dee03b46f1403d8b3e0002018d3130b7100be01780311ca2038c848403181b203b472a402fa11a393c0739088803323c4000401594ee294c9af8abe802316d4008401380d613cc00a4001800a0002008c06b2c11003613c83608007031420140018002042c01381d3012e00043dc910f00ca0a240cf810c8003000408a8001001a000c00080270cba01942da81c102f20b640088018800700440008003036900360b580038b6a0192000c8b9001a009c001806504ea00040b69479005a3a42000c00d04ea22e4032865f002600bc0fb95412b86077c1db80c500020b2428787390e761e143f593950991004e006800304ea004c00888b900ca197c0e682d9005a51bca00402f8c5e00340178031132244aa018c13f0a16052407a402f8c5e003413a88b905961cd439d910f0fd622fc26580852255004e45c800d000601942db865f033a154c01695bc801b0034065801d00ca16dc0b4400d80ca16dc0b4800300ca197c00881c50272231c01680d32d4a244400e815e8007000c013859b03ee228c0098011016200340b881a502ee09ec0c081b90f750036009801d0196000c013801105fa02c42cd81f71146113403b800d006600f406088a5005e030c48485cd03da094a006c1f7001a07140868343029500360fb827500ca1544018800d030605cc0d94031834e05cc038402f818a00f4635812a8027009c00180650b3607dc45185510b6e05a40c481f9021e0384006c27b0372216c3f2872b0a16131401e400380ca16dc0018027089a166c00881f7031207d42a8862f00ca16dc0708169033a0a24b47871d068a2314230800c800701942db8003004e004a001c01d261a11341ab8031014a000c2d881ef02e9000e00e80cb004e0edc0628003116607bc0178185044a087c1fa80c8805f09f40178a9f03320b54144871d0efe46dc48a81348007007401880a501064c342268357004a026c1af806d12b244d400185a70bca1fc2001c01d004e029406280cd078a0edc065808302364c3432f85ad0006077c48492b7008605f416a8d0f038a04d420487868087191432f850b092a01a413882850e3a1dfc09b81348063186c00e80cb0b36113401380832ba6494c08d83810062026c1af840112b200342d180cf000605ec07440318c36574c1c092530abe187400e930d0196166c22680270c8a01bc2ce831504b62a7c006817b019d) (q (ReplayFast.packedGroup 6 0x195c2dd8003149a2084529802d1002292c8a380170032031c1b58041003628b450486bf001e113c078401b824607cc24d8e728033293432b8801149600b4338813d089e29440698056802f15bc2dd916b03524b7c00b81f3116600942ba849b007e3afa001c015000e00242b7805b0ce2000c8b58017027a07542f8801e800716ec2b780150076001c004809d00b619c407d85f1027a003c1b28a09000609ac05b807f0071005e02d92c500fe00bc064905101ce4152007c0cb01aa005a001c5bb228e0054003800900b619c403f800f027a008c1a2836b22d6029c020819f0fea000c065879f09d6118406a85b2801f0054338807f0ade001c004805b086617c422780f1001e00bc33980c9014e02ec2fe80d324ad003e02d965322d60372004c56f007a16ec00a800700b64a249bd85ab0c0201d4057802a800f00f42dd856f002a001c03a9289011a19c49bd85ab0b5e17d42ae8601047e540405780cd0136076a003c5bb0ce200ec00a8007007a003c004807f0ade16ec50480bd116639440e5806c8013023401b85f51e7201fc05e8008801f00f40038015011a16ec00780370bea3ce4338807f0012067c05b400f800e005401d856f0ce216ec0078077141222cc0e5807f15ea0342007c19f000f001c01e8015003619c40d4856f258a16ec459929d00fe00bc05480050191001e00a8075007a023c00780ad006e3c247d380ef000d003e2b78e2900ba38940e5801901b2003c7118005016900562b785bb012a005400e803d009e06a48508033067e17cc021802100b9010e0d480e301aa039c81580cb0be238c496585af07d6010a019c56f002a00f400e90a10352025406f80550066038c0738f09018a40aa019c015003a00f406f80550b7615bc85081a9009e01740678dce803b00f400a80950ade00742f981a90066428481b40338ade16ec2ba900700434b2c06786010b59007600a85bb009e06a400e802100c638a40cd95ce8043007400a8657145e0264533401d802a06a42dd804f0b7a16fc2b786712142007416c80b1206e38a4076806300d204ec042401d8ade42842dd804f0042018c00e40219cc639542ba80ab1c6900762b790a1035216ec027808d0096017c00e80ab014a028c2fa8021012640da010c5bb00421d3c124809f001e26e40b3884101420c5c7514021804215d483a81eb20d1008682581eb208500762b78023212240a42f8857520de413c0f592cb20c500562b785bb007a00740278033008e4dec00292890b56186c30e855d0c0201cca8080a5205a0084737909300c6016416c8247212a1acc00a405980c202fcaf940478b76013c00e803d116615bc023806301ae398c2ba80711c6901460028010808f16ec01d8033009e007401e81f30ade020402380df00a201648598d0e80b3025470380e301ce3c64062905080a319c40028058808f16ec2b7803d006616fc2de8081008e15d40284081916601c6067860118a90146028804f003a00f40f98e3500be03ac4a485f120960cb4173904f014a220a023c0330b7616fc2de803b009e007401e81f30ade19c4731804b00be020482c80470182424433982d9215214640618275000a01c47bc8058810302ac2c1909120ea0b9c1964047809e07cc0468671216641a404481ed008e17c483a832d02ce0b9c0409090808f04f42fa8047121240dc0b381b12049013e01e8095011a46fcb2a85f4806716ec00e803d011a00cc002815d09ce299c0318bdd01be00c2019c0e1007a15bc2dd85ab251222cc62a85ad003a0234338800502ba00cc04584e7013e3204083804e81c316ec00e803d011a00140ae860109ce041c027808b805a0042027c04f01be121c3be86dd024d013e2a8968f14c1007604a83c9012a22cc02785ad0b5e00f430e861b0222022c047801d0c02128c3f8811f08522422027c1df067e013c16c8146809f013c03e40d7800a037c00840d19ca201b62ba8e2c80bb386c2ba8e24809f15440cf91d50e461e740728568807718bc32b827301ae1544047803b05ba1d94068926a8077195c06b803b053206ac38e870300b900ee036808f01c2035c2a886570b7600ec2ba87a30afd00ee22f808f0aa209cc317856f0cae013c3d1857b0f2e1ea4356828f05260b8c083803b007a451caaf404f8aa206e40dd803d005a013c231846504e603a40d183390e0e2334142871d236e571c02e40f38cbe11f41a9828481d35a049ed40e5800a00f40168060807715bc01d40e1a7c6035a06ec1cb01f5035e06b828b037218bc33880db816e2b2206bc085011e0b74139862f0cae1d94883926b0ae203460838ea90a160c2c3a287b508be129a023c047263100660c78018819f0a8400c40cd82620062057c12f003102b60998018812b025400c40ab85360062052c29d003101d603a8018812f00b46ed4091805a2442036c00500c1010e00283648073008cb2b8008803748ac01c801b035900ce94a811f1901008e019802301aa03bc72840339ca6423c07390948047395407590908037008c057801b01b601341c480190286010a001c033000500260049091212a03cc84640098012423c06c908a80130024077908880873bf477b80ef1df5007e05580cd019e390a00dc005001e008c057804d0712594c09e80dd01ae006cb54801d0351006e02680af00460e240218005012e) (ReplayFast.packedGroup 5 0x3d0016000c0068001000e009c04a8051009a003c0028c82800f0014000800d06ca03fc00884f9005a012419f80050022037c7a140018002000c00980050022000c00b804d157500060028011001a002c04a80270012448c003871d012e05540009378800f002c00191230daa1c7422f81550e5201340038ce480270134511400d800a005404a800d0022000c0099700802b0034001800b004e0024026935f19c9002600180088027034c02688b919ad0036005804d1172001401380f10022003404a800f8092000c009935f14a9003600280f1002200b407f87671dfa037c19f400b800a0184005800d007a00b442c400d80060134037400b8006013403d4003800a0054007800b00c2003427c91230e461c943d3877b000a01840138065000600f40dc863300310056002800b00c2003c006807709f2025403e8015007a018c01840198af215f4302848101b21212005c00f001a009c00c800b012a2e8431981b901b5002e0028019004e0044007800d144e00540054019800a004427c800d003245243ba9123050a1c0c3048481168e025400d4019800618bc00687e30cee0b6400c809515e900660028011001e006400dc015079100661e480050022002e005803d00c5003e006800f0069005e00a806300150036028800d007a1544016968e801b006c19f8015001a197c01e802d1dde1e7c3bd80170c12120a006c01b067e009c0098019007a000c3178551005a037c24387790ee61e743d381550ad215dc2bc81a300a6500400686768037009c00980030c5e195c04a8e590fc602e200cc03d005a006479380030c6615443d287e30aee0dc436a808f08be49b42514019805a15440138013033e03a200bc02d090603cca004015807a037a007c085294e299a005c4f90061001e047926b2616041c8ed4001809a001c001800126be01ea000c007000616ec000800b00ea22cc534800f152e16d4082400f909200f4431877d09162a8c04880d311722ad2005c0010006001c338800f0b6a00540418f59033e1c74059804502aa46dc3de891500161eba00ac103000d003e08181f3000619c47ac819f0e461c743ce8155236e159c05980450aaa1ebc62295c68003000c0038657001e040c0338f590b6e1c8c3ce8001010e13d4ad74001807a205c016806b00c2020c2278000801f01bc51f81a10051001e0018007001301345ce4007800616ec338807f009a295403c8b490166067c7ad9133224e1c8c38e81df0f3a055401e81c32d760274827818b01c615a2001c03d000a00ec00a8007001201d4091805b0ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34992 : (runProg 6 (evenMask 217) (s34992,get4 s34992 0) p34992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h16 h26 h28 h30 h64 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34992 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,Z7493,(R u1 Z5 1)⟩,⟨Z1092,Z4854,Z1092,Z1092⟩,⟨(R Z1973 u118 118),Z5587,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2943 57),Z6765,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4321,(R Z7749 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5128 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z5711 u114 114),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R Z3259 u125 125),Z6901,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z490 u90 90),Z4464,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1603 u93 93),Z5253,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2382 126),Z5998,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,(R Z7082 u10 10),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R Z4686 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1796 107),Z5466,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2642 116),(R Z6386 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3735,Z7314,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4132 u84 84),(R Z7526 u28 28),(R u65 Z32 65)⟩,⟨(R Z1125 u118 118),Z4888,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2010 71),Z5610,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6797,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z296,Z4350,(R Z7812 u108 108),Z296⟩,⟨Z1375,(R (R Z5151 u84 84) u114 114),Z1375,Z1375⟩,⟨(R u107 Z2235 107),Z5746,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R (R Z6941 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z540,Z4512,Z540,Z540⟩,⟨(R Z1655 u80 80),(R Z5286 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2437,(R Z6102 u10 10),Z2437,Z2437⟩,⟨Z3566,(R Z7104 u10 10),Z3566,Z3566⟩⟩,⟨⟨(R u26 Z882 26),(R Z4758 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1845,(R Z5498 u114 114),Z1845,Z1845⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6510,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3783,(R (R Z7403 u16 16) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4166 u84 84) u114 114),Z7572,(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5071 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R Z5642 u114 114),Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6832,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4391 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5185 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2262,Z5788,Z2262,Z2262⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z602 14),Z4564,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1703 65),(R Z5421 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R (R Z6174 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3613,(R Z7147 u10 10),Z3613,Z3613⟩⟩,⟨⟨Z940,Z4783,Z940,Z940⟩,⟨(R Z1897 u53 53),(R Z5525 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6618,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3859,(R (R Z7436 u16 16) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z160,Z4215,(R (R Z7648 u28 28) u108 108),Z160⟩,⟨(R Z1207 u56 56),(R (R Z5105 u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2089 57),(R Z5681 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6864,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z387,Z4422,Z387,Z387⟩,⟨Z1563,(R Z5228 u93 93),Z1563,Z1563⟩,⟨(R Z2345 u125 125),Z5852,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R (R Z7058 u10 10) u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4642,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1753,Z5443,Z1753,Z1753⟩,⟨Z2567,(R (R Z6306 u16 16) u80 80),Z2567,Z2567⟩,⟨Z3665,Z7221,Z3665,Z3665⟩⟩,⟨⟨Z1025,Z4828,Z1025,Z1025⟩,⟨Z1937,(R Z5549 u93 93),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6732 u10 10),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3881,(R (R Z7461 u16 16) u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4022,(R Z7502 u28 28),(R u65 Z19 65)⟩,⟨(R Z1101 u30 30),Z4861,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R Z5592 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R (R Z6782 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,Z7769,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5133 u84 84),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,Z5725,Z2180,Z2180⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6919,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z499,Z4472,Z499,Z499⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5260,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2396 u78 78),(R Z6014 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3524,(R Z7088 u10 10),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R Z4692 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5472,Z1814,Z1814⟩,⟨(R u116 Z2647 116),Z6414,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3756,Z7332,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4138 u84 84),(R Z7535 u108 108),(R u1 Z36 1)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5616,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6802 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4370 u93 93),(R Z7827 u108 108),(R u71 Z319 71)⟩,⟨Z1389,(R Z5165 u84 84),Z1389,Z1389⟩,⟨(R (R u107 Z2239 107) u108 108),Z5763,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,(R Z6949 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4527,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1659,(R Z5292 u114 114),Z1659,Z1659⟩,⟨Z2441,(R Z6118 u10 10),Z2441,Z2441⟩,⟨Z3572,(R (R Z7114 u10 10) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4763 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1851,(R Z5509 u93 93),Z1851,Z1851⟩,⟨(R u117 Z2764 117),Z6530,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3792,(R (R Z7410 u16 16) u80 80),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z88,(R Z4172 u84 84),Z7582,Z88⟩,⟨(R u71 Z1169 71),(R Z5090 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2064 120),Z5653,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4398 u93 93) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),Z5210,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,Z5822,Z2316,Z2316⟩,⟨Z3384,(R Z7037 u10 10),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z609 14),Z4570,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1723,(R Z5426 u93 93),Z1723,Z1723⟩,⟨(R (R Z2503 u80 80) u108 108),Z6202,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3618,(R Z7158 u10 10),Z3618,Z3618⟩⟩,⟨⟨(R Z966 u84 84),Z4811,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),(R Z5531 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6654,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3863,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z164,Z4228,(R Z7669 u108 108),Z164⟩,⟨(R u120 Z1223 120),(R (R Z5110 u84 84) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5687 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3205 126),Z6869,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4429,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,Z5235,Z1572,Z1572⟩,⟨(R u62 Z2351 62),Z5868,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3455,(R (R (R Z7068 u10 10) u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),Z4648,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u114 114),(R Z5448 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z6334 u16 16) u80 80) u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3677,Z7282,Z3677,Z3677⟩⟩,⟨⟨(R Z1047 u53 53),Z4836,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1950,(R Z5561 u93 93),Z1950,Z1950⟩,⟨(R u120 Z2913 120),(R Z6737 u10 10),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3885,(R (R Z7468 u16 16) u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,Z7514,(R u65 Z23 65)⟩,⟨Z1105,Z4867,Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5598,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R (R Z6786 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z266,Z4339,(R Z7778 u108 108),Z266⟩,⟨(R Z1364 u28 28),(R Z5140 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2187,Z5731,Z2187,Z2187⟩,⟨(R u126 Z3302 126),Z6923,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4486,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1634,Z5267,Z1634,Z1634⟩,⟨Z2409,Z6050,Z2409,Z2409⟩,⟨Z3531,(R Z7096 u10 10),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),Z4730,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5486,Z1822,Z1822⟩,⟨Z2656,Z6430,Z2656,Z2656⟩,⟨Z3762,(R Z7356 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4149 u84 84),(R Z7542 u108 108),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5060 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5630,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z6811,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4376 u93 93),(R Z7845 u108 108),(R u71 Z324 71)⟩,⟨Z1393,(R Z5171 u84 84),Z1393,Z1393⟩,⟨Z2254,Z5769,Z2254,Z2254⟩,⟨Z3351,Z6958,Z3351,Z3351⟩⟩,⟨⟨Z580,Z4546,Z580,Z580⟩,⟨(R u1 Z1672 1),(R Z5301 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,(R Z6138 u10 10),Z2451,Z2451⟩,⟨Z3589,(R (R Z7124 u10 10) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4772,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u116 Z1860 116),(R Z5514 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6550 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3830,(R (R Z7416 u16 16) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,Z7605,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5095 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z5661,Z2071,Z2071⟩,⟨(R u116 Z3106 116),Z6849,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4403 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),Z5215,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,Z5830,Z2323,Z2323⟩,⟨Z3424,(R Z7041 u10 10),Z3424,Z3424⟩⟩,⟨⟨Z638,Z4584,Z638,Z638⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6222,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R (R Z7189 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z971,(R Z4816 u93 93),Z971,Z971⟩,⟨(R u117 Z1914 117),(R (R Z5536 u93 93) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2859 120),(R Z6690 u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3873,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4247,Z7705,(R Z188 u84 84)⟩,⟨Z1235,(R Z5117 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5693 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3211,(R Z6880 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),Z4440,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1586,Z5242,Z1586,Z1586⟩,⟨(R u62 Z2360 62),(R Z5958 u10 10),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3491,(R (R (R (R Z7072 u10 10) u16 16) u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨Z2626,Z6358,Z2626,Z2626⟩,⟨Z3696,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z1070 u93 93),Z4841,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1955,(R Z5567 u93 93),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6741 u10 10),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z3978 u84 84),(R (R (R Z7475 u16 16) u80 80) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R Z7522 u28 28),(R u65 Z28 65)⟩,⟨Z1114,Z4881,Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z5603,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R (R Z6792 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4344,(R Z7799 u108 108),Z289⟩,⟨Z1370,(R Z5146 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R Z5738 u114 114),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3306 126),(R (R Z6933 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4506,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1643,Z5272,Z1643,Z1643⟩,⟨(R u107 Z2432 107),Z6078,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R Z7100 u10 10),Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R Z4754 u84 84) u93 93),Z864,Z864⟩,⟨Z1829,Z5492,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6494 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3776,(R (R Z7399 u16 16) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4159 u84 84),Z7552,(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z5065 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z5636,Z2052,Z2052⟩,⟨(R u121 Z3048 121),Z6822,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4380 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1439,(R Z5177 u84 84),Z1439,Z1439⟩,⟨Z2258,(R Z5777 u114 114),Z2258,Z2258⟩,⟨Z3357,(R Z6996 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z596 u108 108),Z4558,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1695 65),Z5312,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6150 u10 10),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3595,(R Z7139 u10 10),Z3595,Z3595⟩⟩,⟨⟨Z926,Z4777,Z926,Z926⟩,⟨Z1873,(R Z5520 u93 93),Z1873,Z1873⟩,⟨(R u62 Z2792 62),(R Z6586 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3840,(R (R Z7420 u16 16) u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4205,(R Z7614 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1203,(R Z5101 u84 84),Z1203,Z1203⟩,⟨(R u120 Z2075 120),(R Z5666 u114 114),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6857,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4415 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1557,(R Z5222 u93 93),Z1557,Z1557⟩,⟨Z2334,(R Z5841 u114 114),Z2334,Z2334⟩,⟨Z3433,(R (R (R Z7053 u10 10) u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4624,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1740,(R Z5437 u114 114),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z6278 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R (R (R Z7198 u16 16) u80 80) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4821 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1928,(R Z5543 u93 93),Z1928,Z1928⟩,⟨(R u117 Z2864 117),Z6723,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3877,(R (R Z7455 u16 16) u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4313 u93 93),(R (R Z7737 u28 28) u108 108),(R Z192 u84 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5122 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2128 121),Z5701,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R (R Z6891 u10 10) u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z481,(R Z4447 u114 114),Z481,Z481⟩,⟨Z1598,Z5248,Z1598,Z1598⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5978,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3503,(R (R (R Z7076 u10 10) u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),Z4670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5459,Z1788,Z1788⟩,⟨(R Z2635 u52 52),Z6374,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z7308,Z3712,Z3712⟩⟩,⟨⟨Z1082,Z4848,Z1082,Z1082⟩,⟨Z1963,(R (R Z5576 u93 93) u114 114),Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3994 u93 93),(R (R (R Z7485 u16 16) u80 80) u108 108),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,Z7494,(R u1 Z6 1)⟩,⟨Z1095,Z4857,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z5588,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2944 57),Z6766,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5130 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2160 u10 10) u58 58),Z5712,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R Z3260 u125 125),Z6903,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4468,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1604,Z5256,Z1604,Z1604⟩,⟨(R u126 Z2386 126),Z6002,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7083 u10 10),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R Z4687 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1799 107),(R Z5467 u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2643 116),Z6390,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3737,Z7321,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4134 u84 84) u93 93),(R (R Z7527 u28 28) u108 108),(R u65 Z33 65)⟩,⟨(R Z1126 u118 118),(R Z4889 u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2012 71),(R Z5611 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6798,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4362,(R Z7814 u108 108),(R Z297 u78 78)⟩,⟨Z1376,(R Z5152 u84 84),Z1376,Z1376⟩,⟨(R (R u107 Z2236 107) u108 108),Z5752,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3323,(R (R (R Z6942 u16 16) u80 80) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z546,Z4515,Z546,Z546⟩,⟨(R Z1656 u80 80),Z5287,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2438 107),(R (R (R Z6110 u10 10) u16 16) u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,(R Z7106 u10 10),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z884 26),(R Z4760 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u116 Z1847 116),Z5501,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2757 117),Z6514,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3784,(R (R Z7405 u16 16) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4167 u84 84) u114 114),(R Z7574 u108 108),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5072 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2059 120),Z5645,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3059 121),(R Z6835 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4392 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1445 u84 84),(R Z5192 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2295,(R Z5817 u114 114),Z2295,Z2295⟩,⟨Z3378,Z7016,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z603 14),(R Z4566 u114 114),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1706,(R Z5423 u93 93),Z1706,Z1706⟩,⟨Z2488,Z6178,Z2488,Z2488⟩,⟨Z3614,(R (R Z7148 u10 10) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z943,Z4801,Z943,Z943⟩,⟨Z1899,(R (R Z5526 u93 93) u114 114),Z1899,Z1899⟩,⟨(R (R Z2849 u53 53) u56 56),Z6634,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3860,(R (R Z7437 u16 16) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z161,Z4216,(R Z7656 u108 108),Z161⟩,⟨(R u120 Z1212 120),(R (R Z5107 u84 84) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2091 57),Z5682,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z6865 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4424,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1566,(R (R Z5229 u93 93) u114 114),Z1566,Z1566⟩,⟨(R Z2346 u125 125),(R Z5855 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,(R Z7059 u10 10),Z3451,Z3451⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4643,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨Z1756,Z5444,Z1756,Z1756⟩,⟨Z2579,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2579,Z2579⟩,⟨Z3668,Z7242,Z3668,Z3668⟩⟩,⟨⟨Z1028,Z4830,Z1028,Z1028⟩,⟨Z1940,(R Z5550 u93 93),Z1940,Z1940⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R (R Z6733 u10 10) u16 16) u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3882,(R (R Z7462 u16 16) u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u114 114),Z7503,(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R Z4862 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z5593,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R (R Z6783 u16 16) u28 28) u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4330,Z7771,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5136 u84 84),Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R Z5726 u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3293 126),Z6920,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z514,Z4474,Z514,Z514⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5261,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z6042 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3525,(R Z7090 u10 10),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z847 65),Z4702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5481,Z1818,Z1818⟩,⟨(R u116 Z2649 116),Z6418,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3758,(R Z7333 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4139 u84 84),Z7539,(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z4903,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4371 u93 93),(R Z7829 u108 108),(R u71 Z320 71)⟩,⟨Z1390,(R (R Z5166 u84 84) u114 114),Z1390,Z1390⟩,⟨(R (R u107 Z2240 107) u108 108),Z5766,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),Z4528,(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R u1 Z1663 1),Z5293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,(R Z6126 u10 10),Z2443,Z2443⟩,⟨Z3574,(R Z7120 u10 10),Z3574,Z3574⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4766 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u116 Z1854 116),(R Z5510 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6534 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3823,(R (R Z7412 u16 16) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),(R Z7584 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5091 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z5655,Z2067,Z2067⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4399 u93 93) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),Z5211,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,(R Z5823 u114 114),Z2318,Z2318⟩,⟨Z3385,(R (R (R Z7038 u10 10) u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z615,Z4572,Z615,Z615⟩,⟨Z1724,(R Z5429 u93 93),Z1724,Z1724⟩,⟨(R (R Z2505 u80 80) u108 108),Z6210,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3619,Z7174,Z3619,Z3619⟩⟩,⟨⟨(R Z967 u84 84),(R Z4813 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1905 117),(R Z5532 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6658 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3864,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z166,(R Z4231 u114 114),(R Z7691 u28 28),Z166⟩,⟨(R u120 Z1224 120),(R (R Z5113 u84 84) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),Z5688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R Z6870 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4431,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1574,Z5237,Z1574,Z1574⟩,⟨(R u62 Z2354 62),Z5899,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R (R (R Z7069 u10 10) u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R Z4650 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u114 114),Z5449,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2585 u58 58),(R (R Z6338 u16 16) u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3689,(R Z7283 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z1049 u53 53),Z4837,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,(R Z5564 u93 93),Z1951,Z1951⟩,⟨(R u120 Z2914 120),(R (R Z6738 u10 10) u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3886,(R (R Z7469 u16 16) u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,Z7515,(R u65 Z25 65)⟩,⟨Z1107,Z4876,Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z5600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4340,(R Z7783 u108 108),(R u14 Z267 14)⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2188 u108 108),(R Z5732 u114 114),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4490 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,Z5269,Z1637,Z1637⟩,⟨(R u107 Z2428 107),Z6058,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R (R Z7097 u10 10) u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),Z4731,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5487,Z1823,Z1823⟩,⟨Z2658,(R Z6434 u108 108),Z2658,Z2658⟩,⟨Z3763,(R (R Z7358 u28 28) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4150 u84 84),Z7546,(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5061 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5631,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6813,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4377 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1426,(R (R Z5172 u84 84) u114 114),Z1426,Z1426⟩,⟨Z2255,Z5772,Z2255,Z2255⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z586,Z4547,Z586,Z586⟩,⟨(R u65 Z1689 65),(R Z5302 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6139 u10 10),Z2454,Z2454⟩,⟨Z3591,(R (R Z7130 u10 10) u28 28),Z3591,Z3591⟩⟩,⟨⟨Z917,Z4773,Z917,Z917⟩,⟨(R u116 Z1863 116),(R (R Z5515 u93 93) u114 114),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6554 u28 28) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3833,(R (R Z7417 u16 16) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4199 u93 93),Z7607,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1177,(R (R Z5096 u84 84) u114 114),Z1177,Z1177⟩,⟨(R u120 Z2072 120),Z5662,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u116 Z3115 116),Z6851,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4404 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5216 u114 114),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2325,Z5831,Z2325,Z2325⟩,⟨Z3425,(R Z7044 u10 10),Z3425,Z3425⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4587,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨(R u57 Z2515 57),Z6238,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R (R Z7191 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z973,(R Z4818 u93 93),Z973,Z973⟩,⟨Z1919,(R Z5537 u93 93),Z1919,Z1919⟩,⟨(R u120 Z2860 120),(R Z6698 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3874,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z189,Z4248,(R Z7708 u108 108),Z189⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5119 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5696 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,(R (R (R Z6886 u10 10) u16 16) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),Z4443,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1588,Z5245,Z1588,Z1588⟩,⟨(R u62 Z2362 62),Z5962,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3498,(R (R (R Z7073 u10 10) u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),Z4656,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,Z5456,Z1768,Z1768⟩,⟨Z2631,(R Z6362 u28 28),Z2631,Z2631⟩,⟨Z3707,(R (R Z7301 u16 16) u80 80),Z3707,Z3707⟩⟩,⟨⟨Z1076,Z4842,Z1076,Z1076⟩,⟨Z1957,(R Z5570 u93 93),Z1957,Z1957⟩,⟨(R u120 Z2924 120),(R (R Z6744 u10 10) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3983,(R (R Z7476 u16 16) u80 80),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),(R Z7523 u28 28),(R u65 Z29 65)⟩,⟨Z1116,Z4882,Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z5606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6793,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4346 u114 114),Z7800,Z292⟩,⟨Z1372,(R Z5147 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2232 107),(R Z5741 u114 114),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3317,(R (R Z6935 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z529 107),Z4508,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1650,Z5275,Z1650,Z1650⟩,⟨(R u107 Z2433 107),Z6082,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,(R Z7101 u10 10),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z875 26),(R Z4755 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1831,Z5493,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6498,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3778,(R (R Z7400 u16 16) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u84 84),Z7556,(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),Z5637,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3055 121),(R Z6825 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4382 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5178 u84 84) u114 114),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2259,(R Z5778 u114 114),Z2259,Z2259⟩,⟨Z3359,(R (R Z6997 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4559,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1698 65),(R Z5418 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6154 u10 10) u108 108),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3596,(R (R Z7141 u10 10) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z932,(R Z4778 u114 114),Z932,Z932⟩,⟨Z1876,(R Z5521 u93 93),Z1876,Z1876⟩,⟨Z2825,Z6602,Z2825,Z2825⟩,⟨Z3841,(R (R (R Z7424 u16 16) u28 28) u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z141,Z4206,(R Z7623 u108 108),Z141⟩,⟨(R Z1204 u56 56),(R (R Z5102 u84 84) u93 93),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u120 Z2076 120),Z5670,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6858,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4416 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1558,(R Z5223 u93 93),Z1558,Z1558⟩,⟨Z2336,(R Z5842 u114 114),Z2336,Z2336⟩,⟨Z3437,(R Z7054 u10 10),Z3437,Z3437⟩⟩,⟨⟨(R Z651 u93 93),(R Z4626 u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,Z5438,Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R (R Z6294 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7203,Z3649,Z3649⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z4824 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1930,(R Z5544 u93 93),Z1930,Z1930⟩,⟨(R u117 Z2865 117),Z6725,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3878,(R (R Z7456 u16 16) u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,(R Z4315 u93 93),(R Z7741 u28 28),Z194⟩,⟨(R u57 Z1248 57),(R Z5125 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R Z6893 u10 10),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4448 u114 114),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1600 u93 93),Z5250,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5986,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3505,(R (R (R Z7077 u10 10) u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),Z4671,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u43 43),Z5462,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2637 u52 52),Z6378,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z7309,Z3713,Z3713⟩⟩,⟨⟨Z1086,Z4849,Z1086,Z1086⟩,⟨Z1965,(R Z5579 u93 93),Z1965,Z1965⟩,⟨(R u57 Z2940 57),(R (R Z6749 u16 16) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3995 u93 93),Z7489,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4019,Z7495,(R u1 Z15 1)⟩,⟨(R Z1097 u30 30),Z4858,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1975 u118 118),Z5590,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2945 57),(R (R Z6779 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4324,(R Z7754 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R Z5131 u84 84),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u10 10) u58 58),Z5715,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R Z3261 u125 125),Z6911,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4469,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1605 u93 93),Z5257,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2388 126),Z6006,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z7084 u10 10),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4688 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),Z5468,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2645 116),Z6398,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3739,(R Z7322 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4135 u84 84) u93 93),(R Z7530 u28 28),(R u65 Z34 65)⟩,⟨(R Z1127 u118 118),(R Z4892 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2013 71),Z5612,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6799,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R Z7823 u108 108),(R u7 Z317 7)⟩,⟨Z1378,(R Z5155 u84 84),Z1378,Z1378⟩,⟨(R (R u107 Z2237 107) u108 108),Z5761,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3325,Z6946,Z3325,Z3325⟩⟩,⟨⟨Z555,Z4516,Z555,Z555⟩,⟨(R Z1657 u80 80),Z5290,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2439 107),(R (R (R Z6111 u10 10) u16 16) u80 80),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3569,(R Z7107 u10 10),Z3569,Z3569⟩⟩,⟨⟨Z887,(R Z4761 u84 84),Z887,Z887⟩,⟨Z1848,Z5502,Z1848,Z1848⟩,⟨(R u117 Z2758 117),(R Z6518 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3786,(R (R Z7406 u16 16) u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4168 u84 84) u114 114),(R Z7578 u28 28),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z5646,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z334,(R Z4394 u93 93),Z334,Z334⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5208 u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2308,Z5818,Z2308,Z2308⟩,⟨Z3380,Z7022,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z605 14),(R Z4567 u114 114),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1712,(R Z5424 u93 93),Z1712,Z1712⟩,⟨(R Z2501 u108 108),Z6190,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3615,(R Z7151 u10 10),Z3615,Z3615⟩⟩,⟨⟨Z958,Z4802,Z958,Z958⟩,⟨(R u117 Z1900 117),(R Z5527 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2850 u56 56),(R Z6638 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,(R (R Z7438 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z162,Z4224,Z7660,Z162⟩,⟨(R u120 Z1217 120),(R (R Z5108 u84 84) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2093 57),Z5685,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3202 126),Z6866,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4427,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R Z5233 u93 93),Z1568,Z1568⟩,⟨(R Z2347 u125 125),(R Z5856 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,(R Z7062 u10 10),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30),Z4644,(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30)⟩,⟨(R Z1759 u114 114),Z5446,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z6318 u16 16) u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3670,(R Z7251 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z1044,Z4831,Z1044,Z1044⟩,⟨Z1943,(R Z5559 u93 93),Z1943,Z1943⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6734 u10 10),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3883,(R (R Z7463 u16 16) u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u114 114),(R Z7512 u28 28),(R u65 Z21 65)⟩,⟨Z1103,Z4863,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5596,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R (R Z6784 u16 16) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,Z4331,(R Z7772 u108 108),Z247⟩,⟨Z1358,(R Z5137 u84 84),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5727,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3294 126),Z6921,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4482,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5262 u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6046,Z2403,Z2403⟩,⟨Z3528,(R (R Z7091 u10 10) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z5482 u114 114),Z1819,Z1819⟩,⟨Z2651,Z6422,Z2651,Z2651⟩,⟨Z3759,Z7347,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4142 u84 84),Z7540,(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5058 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5626 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6809,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4372 u93 93),(R Z7837 u108 108),(R u71 Z321 71)⟩,⟨Z1391,(R Z5167 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z5767,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,Z6952,Z3339,Z3339⟩⟩,⟨⟨Z574,(R Z4532 u114 114),Z574,Z574⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2444 107),(R (R Z6130 u10 10) u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3575,(R Z7121 u10 10),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4767 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u116 Z1856 116),(R Z5511 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6538 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3824,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4184 u84 84),(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5092 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),Z5656,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4400 u93 93) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),Z5212,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,(R Z5826 u114 114),Z2319,Z2319⟩,⟨Z3388,(R Z7039 u10 10),Z3388,Z3388⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1726,(R Z5430 u93 93),Z1726,Z1726⟩,⟨(R (R Z2506 u80 80) u108 108),Z6214,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3620,(R Z7178 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z968 u84 84),(R Z4814 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1909 117),(R Z5534 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6674 u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3866,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z182,(R Z4232 u114 114),(R (R Z7693 u28 28) u108 108),Z182⟩,⟨(R u120 Z1228 120),(R (R Z5114 u84 84) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2117 121),Z5691,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z6874 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4432,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1584,Z5239,Z1584,Z1584⟩,⟨(R u62 Z2356 62),Z5923,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R (R (R Z7070 u10 10) u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R Z4651 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u114 114),Z5452,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6350,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3690,(R (R Z7293 u16 16) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u117 Z1053 117),Z4838,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,(R Z5565 u93 93),Z1952,Z1952⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6739 u10 10),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨(R Z3918 u93 93),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,Z7517,(R u65 Z26 65)⟩,⟨Z1108,(R Z4877 u114 114),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5601,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4342,(R Z7787 u108 108),Z270⟩,⟨Z1368,(R (R Z5142 u84 84) u114 114),Z1368,Z1368⟩,⟨(R u107 Z2226 107),Z5736,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6928 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z522,(R Z4492 u114 114),Z522,Z522⟩,⟨Z1639,Z5270,Z1639,Z1639⟩,⟨Z2430,(R Z6062 u28 28),Z2430,Z2430⟩,⟨Z3545,(R Z7098 u10 10),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),Z4732,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5488 u114 114),Z1825,Z1825⟩,⟨Z2659,Z6438,Z2659,Z2659⟩,⟨Z3764,(R Z7359 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4151 u84 84),Z7547,(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5062 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2031,(R Z5632 u114 114),Z2031,Z2031⟩,⟨(R u121 Z3045 121),(R Z6814 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4378 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R Z5173 u84 84),Z1427,Z1427⟩,⟨Z2256,Z5773,Z2256,Z2256⟩,⟨Z3353,(R Z6993 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4548,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R Z6142 u10 10),Z2459,Z2459⟩,⟨Z3593,(R (R Z7131 u10 10) u28 28),Z3593,Z3593⟩⟩,⟨⟨Z919,Z4774,Z919,Z919⟩,⟨(R Z1866 u108 108),(R Z5516 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2789 62),(R Z6558 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,(R (R Z7418 u16 16) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4200 u93 93),(R Z7608 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5097 u84 84),Z1182,Z1182⟩,⟨(R u120 Z2073 120),Z5664,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3120 u108 108),(R Z6852 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4413 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨Z2326,Z5837,Z2326,Z2326⟩,⟨Z3427,(R Z7047 u10 10),Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),Z4588,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1735,Z5435,Z1735,Z1735⟩,⟨(R u57 Z2516 57),Z6262,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3642,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z976,(R Z4819 u93 93),Z976,Z976⟩,⟨Z1924,(R Z5540 u93 93),Z1924,Z1924⟩,⟨(R u117 Z2862 117),Z6715,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3875,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4251,(R Z7714 u108 108),(R Z190 u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5120 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5697 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3232 u64 64),(R Z6887 u10 10),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,Z4444,Z436,Z436⟩,⟨Z1589,Z5246,Z1589,Z1589⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z5970 u16 16) u80 80),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3500,(R (R (R Z7074 u10 10) u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z5457,Z1771,Z1771⟩,⟨Z2632,Z6366,Z2632,Z2632⟩,⟨Z3708,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z1077,(R Z4843 u114 114),Z1077,Z1077⟩,⟨Z1959,(R Z5571 u93 93),Z1959,Z1959⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6745 u10 10),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3990,(R (R Z7478 u16 16) u80 80),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4130 u84 84),(R Z7524 u28 28),(R u65 Z30 65)⟩,⟨Z1119,(R Z4883 u114 114),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z5607,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6795,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4347 u114 114),Z7802,(R Z294 u78 78)⟩,⟨Z1373,(R Z5149 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2233 107),(R Z5742 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z535 107),Z4510,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1653 u80 80),Z5276,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2434 107),Z6090,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3563,(R Z7102 u10 10),Z3563,Z3563⟩⟩,⟨⟨Z877,(R Z4756 u84 84),Z877,Z877⟩,⟨Z1833,(R Z5494 u114 114),Z1833,Z1833⟩,⟨(R u116 Z2700 116),Z6502,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3780,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u84 84),(R Z7557 u108 108),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R Z5067 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),(R Z5638 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4383 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5181 u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z5781,Z2260,Z2260⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4560,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1700 65),(R Z5419 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6158 u10 10),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3608,(R Z7145 u10 10),Z3608,Z3608⟩⟩,⟨⟨Z935,Z4779,Z935,Z935⟩,⟨Z1893,(R Z5522 u93 93),Z1893,Z1893⟩,⟨Z2842,Z6610,Z2842,Z2842⟩,⟨Z3854,(R (R Z7428 u16 16) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z158,Z4207,(R Z7629 u108 108),Z158⟩,⟨(R Z1205 u56 56),(R (R Z5103 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2078,Z5671,Z2078,Z2078⟩,⟨(R u62 Z3181 62),(R Z6859 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4419 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1560,(R Z5224 u93 93),Z1560,Z1560⟩,⟨(R Z2342 u125 125),Z5845,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3439,(R Z7055 u10 10),Z3439,Z3439⟩⟩,⟨⟨(R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30),(R Z4627 u114 114),(R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30)⟩,⟨Z1749,Z5441,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6298 u16 16) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3651,(R Z7205 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z4825 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,(R (R Z5545 u93 93) u114 114),Z1931,Z1931⟩,⟨Z2868,Z6726,Z2868,Z2868⟩,⟨Z3879,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4316 u93 93),(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5126 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2141,Z5709,Z2141,Z2141⟩,⟨Z3257,(R Z6895 u10 10),Z3257,Z3257⟩⟩,⟨⟨(R Z488 u78 78),Z4450,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1601 u93 93),Z5251,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2377 126),(R Z5990 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,(R (R (R (R Z7078 u10 10) u16 16) u80 80) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z754 u80 80),Z4672,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1792,Z5463,Z1792,Z1792⟩,⟨(R Z2638 u52 52),Z6382,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3715,(R Z7310 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z1088,Z4852,Z1088,Z1088⟩,⟨Z1968,(R Z5580 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z6760 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3996 u93 93),(R Z7491 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4020,(R Z7497 u108 108),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),Z4860,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1976 u118 118),Z5591,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2946 57),(R (R Z6780 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4326,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R Z5132 u84 84) u114 114),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R (R Z2162 u10 10) u58 58),Z5716,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u126 Z3291 126),Z6918,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z493,Z4470,Z493,Z493⟩,⟨Z1606,Z5258,Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z6010,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z7087 u10 10),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R Z4691 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),Z5471,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2646 116),Z6406,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3741,Z7326,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4136 u84 84) u93 93),Z7533,Z35⟩,⟨(R Z1128 u118 118),(R Z4893 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z6801,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4368,Z7824,(R u71 Z318 71)⟩,⟨Z1388,(R Z5156 u84 84),Z1388,Z1388⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5762 u114 114),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,Z6947,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),Z4524,(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨(R Z1658 u80 80),Z5291,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2440 107),(R Z6114 u10 10),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R Z7110 u10 10),Z3570,Z3570⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4762 u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z5508,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u117 Z2761 117),Z6522,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3789,(R (R (R Z7407 u16 16) u80 80) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u84 84),Z7581,(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5089 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2062 120),Z5652,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3071,(R Z6841 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4396 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z5209,Z1461,Z1461⟩,⟨Z2310,Z5821,Z2310,Z2310⟩,⟨Z3382,Z7026,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z606 14),(R Z4568 u114 114),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1715,(R (R Z5425 u93 93) u114 114),Z1715,Z1715⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6194 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3616,(R Z7153 u10 10),Z3616,Z3616⟩⟩,⟨⟨(R Z964 u84 84),Z4805,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z5530 u93 93),Z1902,Z1902⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6642,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3862,(R (R Z7439 u16 16) u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,Z4227,(R Z7663 u108 108),Z163⟩,⟨Z1222,(R (R (R Z5109 u84 84) u93 93) u114 114),Z1222,Z1222⟩,⟨(R u57 Z2102 57),Z5686,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3203 126),Z6868,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4428,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1569,(R Z5234 u93 93),Z1569,Z1569⟩,⟨Z2348,(R Z5862 u114 114),Z2348,Z2348⟩,⟨Z3454,(R (R Z7064 u10 10) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z705,Z4647,Z705,Z705⟩,⟨Z1760,Z5447,Z1760,Z1760⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6330 u16 16) u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3675,Z7259,Z3675,Z3675⟩⟩,⟨⟨(R Z1046 u53 53),(R Z4832 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1948,(R (R Z5560 u93 93) u114 114),Z1948,Z1948⟩,⟨(R u120 Z2912 120),(R Z6735 u10 10),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3884,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,Z7513,(R u65 Z22 65)⟩,⟨Z1104,Z4866,Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z5597,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R (R Z6785 u16 16) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z263,Z4332,Z7777,Z263⟩,⟨(R Z1363 u28 28),(R Z5138 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2186 u108 108),Z5730,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6922 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4484,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1633,Z5266,Z1633,Z1633⟩,⟨Z2404,Z6047,Z2404,Z2404⟩,⟨Z3530,(R Z7094 u10 10),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),Z4706,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z5483,Z1820,Z1820⟩,⟨Z2655,Z6426,Z2655,Z2655⟩,⟨Z3760,(R Z7353 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4143 u84 84),Z7541,(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5627,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),Z6810,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4374 u93 93),(R Z7839 u108 108),(R u71 Z322 71)⟩,⟨Z1392,(R Z5170 u84 84),Z1392,Z1392⟩,⟨Z2253,(R Z5768 u114 114),Z2253,Z2253⟩,⟨Z3341,Z6953,Z3341,Z3341⟩⟩,⟨⟨Z575,Z4534,Z575,Z575⟩,⟨(R u1 Z1668 1),Z5297,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2446 107),(R Z6134 u10 10),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3579,(R Z7122 u10 10),Z3579,Z3579⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4770 u93 93),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1857,(R Z5513 u93 93),Z1857,Z1857⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6542 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3825,(R (R Z7415 u16 16) u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4187 u84 84),(R Z7601 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5094 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2070 120),(R Z5657 u114 114),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6848,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4402 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),Z5214,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,(R Z5827 u114 114),Z2320,Z2320⟩,⟨Z3422,(R Z7040 u10 10),Z3422,Z3422⟩⟩,⟨⟨Z625,Z4583,Z625,Z625⟩,⟨Z1728,Z5431,Z1728,Z1728⟩,⟨Z2507,(R Z6218 u108 108),Z2507,Z2507⟩,⟨Z3632,(R (R Z7188 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z969,(R Z4815 u93 93),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z5535 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2856 120),Z6686,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3868,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z185,Z4236,(R Z7701 u108 108),Z185⟩,⟨(R Z1229 u84 84),(R Z5115 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z5692,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6878 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1585,(R Z5241 u114 114),Z1585,Z1585⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5954,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3489,(R (R (R Z7071 u10 10) u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),(R Z4652 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u114 114),Z5453,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2613,Z6354,Z2613,Z2613⟩,⟨Z3691,(R (R Z7294 u16 16) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u117 Z1056 117),Z4839,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R (R Z5566 u93 93) u114 114),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6740 u10 10),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3966,(R (R Z7474 u16 16) u80 80),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R Z7518 u108 108),(R u65 Z27 65)⟩,⟨Z1110,Z4878,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5602 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R (R Z6789 u16 16) u80 80) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z285,Z4343,Z7798,Z285⟩,⟨Z1369,(R Z5143 u84 84),Z1369,Z1369⟩,⟨(R u107 Z2228 107),Z5737,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6932 u16 16) u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4494,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1641,(R Z5271 u114 114),Z1641,Z1641⟩,⟨Z2431,Z6074,Z2431,Z2431⟩,⟨Z3546,(R Z7099 u10 10),Z3546,Z3546⟩⟩,⟨⟨Z859,(R Z4751 u84 84),Z859,Z859⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3775,(R (R Z7398 u16 16) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u84 84),(R Z7548 u108 108),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5633,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6821,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4379 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1430,(R Z5176 u84 84),Z1430,Z1430⟩,⟨Z2257,(R Z5774 u114 114),Z2257,Z2257⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4552,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),Z5306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),(R Z6146 u10 10),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,(R Z7138 u10 10),Z3594,Z3594⟩⟩,⟨⟨Z922,Z4776,Z922,Z922⟩,⟨Z1871,(R Z5519 u93 93),Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z6578,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,(R (R (R Z7419 u16 16) u80 80) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4203,Z7613,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,(R Z5100 u84 84),Z1193,Z1193⟩,⟨Z2074,Z5665,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6856,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4414 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,Z5221,Z1554,Z1554⟩,⟨Z2332,(R Z5838 u114 114),Z2332,Z2332⟩,⟨Z3428,(R (R Z7049 u10 10) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4623,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1739,Z5436,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6270,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,(R (R Z7196 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z982,(R (R Z4820 u93 93) u114 114),Z982,Z982⟩,⟨Z1925,(R Z5541 u93 93),Z1925,Z1925⟩,⟨(R u117 Z2863 117),(R (R Z6716 u16 16) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3876,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4252,(R Z7736 u28 28),(R Z191 u84 84)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5121 u84 84) u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z6888 u10 10),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z470,(R Z4446 u114 114),Z470,Z470⟩,⟨Z1597,Z5247,Z1597,Z1597⟩,⟨(R u62 Z2365 62),Z5974,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,(R (R (R Z7075 u10 10) u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),Z4667,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R Z5458 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2634 u52 52),Z6370,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,Z7307,Z3710,Z3710⟩⟩,⟨⟨Z1079,Z4847,Z1079,Z1079⟩,⟨Z1961,(R (R Z5575 u93 93) u114 114),Z1961,Z1961⟩,⟨(R u57 Z2938 57),(R Z6747 u10 10),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3992,(R (R (R Z7479 u16 16) u80 80) u108 108),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4131 u84 84),(R Z7525 u28 28),(R u65 Z31 65)⟩,⟨(R Z1124 u118 118),Z4887,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2007 71),Z5609,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4348 u114 114),(R Z7808 u108 108),(R Z295 u78 78)⟩,⟨Z1374,(R Z5150 u84 84),Z1374,Z1374⟩,⟨(R u107 Z2234 107),Z5745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,(R (R Z6940 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),Z4511,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1654,Z5285,Z1654,Z1654⟩,⟨Z2435,Z6098,Z2435,Z2435⟩,⟨Z3564,(R (R Z7103 u10 10) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z879 26),(R Z4757 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1836,(R Z5497 u114 114),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6506,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3782,(R (R Z7402 u16 16) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4163 u84 84),(R Z7568 u28 28),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5068 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),(R Z5641 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),Z6831,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4384 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1443 u90 90),(R (R Z5182 u84 84) u114 114),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2261,Z5782,Z2261,Z2261⟩,⟨Z3373,Z7009,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4562,Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5420 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6166 u10 10),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3610,(R Z7146 u10 10),Z3610,Z3610⟩⟩,⟨⟨Z938,Z4782,Z938,Z938⟩,⟨(R Z1894 u53 53),(R Z5524 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2843,(R Z6614 u108 108),Z2843,Z2843⟩,⟨Z3858,(R (R (R Z7430 u16 16) u80 80) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z159,Z4212,Z7637,Z159⟩,⟨(R Z1206 u56 56),(R (R Z5104 u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z6862,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4420 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1562,(R Z5227 u93 93),Z1562,Z1562⟩,⟨(R Z2344 u125 125),Z5846,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,(R Z7057 u10 10),Z3441,Z3441⟩⟩,⟨⟨(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30),(R Z4628 u114 114),(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30)⟩,⟨Z1751,Z5442,Z1751,Z1751⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6302 u16 16) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3663,Z7209,Z3663,Z3663⟩⟩,⟨⟨Z1023,Z4826,Z1023,Z1023⟩,⟨Z1934,(R Z5546 u93 93),Z1934,Z1934⟩,⟨Z2869,(R Z6727 u108 108),Z2869,Z2869⟩,⟨Z3880,(R (R Z7458 u16 16) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4320,(R Z7743 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5127 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u58 58),Z5710,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3258 u125 125),(R Z6896 u10 10),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4462,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1602 u93 93),(R Z5252 u114 114),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2380 126),Z5994,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R (R (R Z7081 u10 10) u16 16) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),(R Z4674 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1793 107),Z5465,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2640 116),Z6383,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3733,Z7311,Z3733,Z3733⟩⟩,⟨⟨Z1089,(R Z4853 u114 114),Z1089,Z1089⟩,⟨(R Z1971 u118 118),(R Z5586 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2942 57),(R (R Z6764 u16 16) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4002,Z7492,Z4002,Z4002⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34992 ok34992)
