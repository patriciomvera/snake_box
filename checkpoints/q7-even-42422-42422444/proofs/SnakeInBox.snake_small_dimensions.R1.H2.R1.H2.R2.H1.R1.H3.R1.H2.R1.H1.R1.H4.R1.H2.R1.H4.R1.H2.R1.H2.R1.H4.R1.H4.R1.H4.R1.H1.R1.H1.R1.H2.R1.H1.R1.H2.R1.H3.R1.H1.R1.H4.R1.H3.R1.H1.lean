import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s42289 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 954848888949997596) (lf 11476967587) (lf 11476967587)) (node (lf 126458200178888) (lf 1117010363385987158) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 94560952975371) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 117653784674344) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 1130514567077117972) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 5903651740395191353366) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1116978477548142616) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 900819985864540214) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 1130500274902138922) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652350) (lf 855785095276511268) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10470252690) (lf 117654858416152) (lf 10470252690) (lf 10470252690)) (node (lf 104465954111648) (lf 136347495645242) (lf 104465954111648) (lf 104465954111648)) (node (lf 12765561280206010400794) (lf 7969660047360073564168) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162407) (lf 972891881070067792) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 1116978477548781596) (lf 15369347237) (lf 15369347237)) (node (lf 14564335817) (lf 138001460928574) (lf 14564335817) (lf 14564335817)) (node (lf 57731273269289) (lf 6125039685380314759180) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 253969) (lf 819749693805658123) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 7527091331768779194412) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1130534358420930582) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 999900282413105174) (lf 1859763) (lf 1859763))) (node (node (lf 14295474325) (lf 918828887084204056) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 918834385582129206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384919) (lf 1130525564072607792) (lf 14564384919) (lf 14564384919)) (node (lf 3547567) (lf 792724800862027814) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 918820090991149084) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859779) (lf 963880277460566088) (lf 1859779) (lf 1859779)) (node (lf 121510263619740) (lf 6493992579054663139336) (lf 121510263619740) (lf 121510263619740)) (node (lf 3522861) (lf 972885278631592004) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 126455515504802) (lf 100061598367784) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 1130522262853320712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 855760901994168332) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 6040272907) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 7527172396562072010796) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 1130494776672829472) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 765696606027989018) (lf 16712130791) (lf 16712130791))) (node (node (lf 117658348609682) (lf 109955995090968) (lf 117658348609682) (lf 117658348609682)) (node (lf 9076653869361651826838) (lf 1035927976699183158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 1130534361105285182) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 7969786166841337839658) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 774704904928591900) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 963882477557563468) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376103969) (lf 828759097586614280) (lf 6376103969) (lf 6376103969)) (lf 3211583))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026571307) (lf 1026930672914726952) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 6051252713483388846100) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940553) (lf 136347495645191) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 8486457131592242069548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 1130507971080994852) (lf 14430150867) (lf 14430150867)) (node (lf 136905708208312) (lf 101165808025632) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573015638421438472) (lf 954875276826345496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4094124061) (lf 1035940071326974010) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043081) (lf 138003608305758) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195163) (lf 999900284157935664) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 1026906483658801180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 9150548947436481200212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 882780300735184904) (lf 15504007331) (lf 15504007331)) (lf 3440973)))) (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 9150539909450900865052) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 126450951569498) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208400238713586335782) (lf 7674512144379207122956) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 81000833945388945089052676) (lf 126450682494987) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 125351037190184) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1130491477466808342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 693636812966674454) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 109955994943512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 1035927976698921014) (lf 12416606357) (lf 12416606357)) (node (lf 990910679573217428) (lf 1130514568553513002) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3187075) (lf 855774096133701668) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 7114276888) (lf 18143888236557) (lf 18143888236557)) (node (lf 12349472928) (lf 126450951569466) (lf 12349472928) (lf 12349472928)) (node (lf 6241869909) (lf 828744803935240200) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 118759604682840) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 918828887084204072) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1130485978969063432) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 7969732107153134878732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385055) (lf 1116987273641295883) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 8486322023603420708908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 1130496975293464602) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 8191210135125922136086) (lf 958565) (lf 958565))) (node (node (lf 30238650343447) (lf 1026915279751708696) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 9150503894947532996662) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716439) (lf 138002266783818) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682637) (lf 1035913683047612444) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 109958277054536) (lf 55531042021443) (lf 55531042021443)) (node (lf 778327) (lf 8191093033839028895752) (lf 778327) (lf 778327)) (node (lf 3260721) (lf 972888577166475338) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 1116992771199516712) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263389532354) (lf 1130484879725854732) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693645) (lf 7969903243938975268876) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 136347495383047) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 900814490588217388) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 1130507970812559392) (lf 14027432137) (lf 14027432137)) (node (lf 16577781943) (lf 999900282681540634) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 6040272920) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 9150611981338590085174) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1130534361507938372) (lf 8120901717) (lf 8120901717)) (node (lf 3195157) (lf 101166479114282) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 7527091322972686172188) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 112157300310092) (lf 117111747322053) (lf 117111747322053)) (node (lf 5973352481) (lf 882806691161735176) (lf 5973352481) (lf 5973352481)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90067113590792198824411146) (lf 954875276826345512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 1130525561656688652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 7969714097152671875092) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 1117019159478976523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227708629008) (lf 8486466138791496826924) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (node (lf 892989) (lf 972865487422292000) (lf 892989) (lf 892989))) (node (node (lf 50029725442067) (lf 1035940071326973976) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 116554273030202) (lf 4228341815) (lf 4228341815)) (node (lf 136354006221012) (lf 5682227753418909384712) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326235) (lf 972874283515314224) (lf 3326235) (lf 3326235))) (node (node (lf 2214797329) (lf 7527172387765978988572) (lf 2214797329) (lf 2214797329)) (node (lf 14430052547) (lf 1026937270387376212) (lf 14430052547) (lf 14430052547)) (node (lf 107598678076773038304280644) (lf 936823496263729160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1026906483659063324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1117018059967381604) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8781316788803793485836) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 1116978477548142603) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 1035953265466703912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1130500273559961622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 720658410730946582) (lf 2056439) (lf 2056439))) (node (node (lf 46730922074117) (lf 6040125464) (lf 46730922074117) (lf 46730922074117)) (node (lf 12349489300) (lf 7822320307239519846454) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 138000118644778) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 8191327236412815376420) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1117018059967332376) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 8486421118188385828936) (lf 5570650179) (lf 5570650179)) (node (lf 761933) (lf 828747002958528520) (lf 761933) (lf 761933)) (node (lf 3195179) (lf 7969876249829001691198) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1026915279751708712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 61030211084331) (lf 7969759128750899150860) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302673) (lf 954863182198259723) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 918828887084318764) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 1130511268944838682) (lf 1827023) (lf 1827023)) (node (lf 8121147479) (lf 6051252716781923729434) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 900819985864507416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 954863183674900534) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 16845832296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 774704901707366428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 1035937872572366920) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087631) (lf 7231871349203642138632) (lf 6376087631) (lf 6376087631)) (node (lf 3424567) (lf 1071975465952804952) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 117653516009512) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 738667312554737676) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 972854492306014220) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 1035937872303685643) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 918828888023990316) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1130522264463933472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164312) (lf 972862188887408666) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233367) (lf 136347495383064) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576115739) (lf 963880277192015930) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 138002266128458) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 882798992432857130) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 8486322014807327686684) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 9150611993433217990732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 999900281473581064) (lf 1859683) (lf 1859683)) (lf 3260741))) (node (node (node (lf 109960827576452) (lf 3359103) (lf 109960827576452) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 112157300195368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 1130488178797658132) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960177) (lf 855785094202769428) (lf 16040960177) (lf 16040960177))) (node (node (lf 1812127763) (lf 85765799510040) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 94565114265644) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 1130507971215212582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056413) (lf 7969741127546529169444) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 116554273030168) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 1117009263874179130) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52233044189259) (lf 7453115184498247565320) (lf 52233044189259) (lf 52233044189259)) (node (lf 3490077) (lf 1071961177267748926) (lf 3490077) (lf 3490077))) (node (node (lf 88521290514576) (lf 8486403079600620503068) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503909065) (lf 1026938369496268886) (lf 15503909065) (lf 15503909065)) (node (lf 130307497681061) (lf 999873891047030792) (lf 130307497681061) (lf 130307497681061)) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 1026906484061798428) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 137998776573974) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 6125012663782550487052) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918820095555379332) (lf 3892641803) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577771) (lf 1117019159478976552) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1130517865746268182) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7969741119849947774998) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 136347495235608) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 1130511270421233712) (lf 14564384979) (lf 14564384979)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 774704900767809564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 8412670170690432434248) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 828750301493461000) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 909834883848290372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 100059450884136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 1130507969201946632) (lf 58829040083011) (lf 58829040083011)) (node (lf 58830516477995) (lf 882806691430170636) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 1035927976698888203) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1026915279751823404) (lf 7449485359) (lf 7449485359)) (node (lf 44535523156041) (lf 1130525562596212762) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 720660609754202138) (lf 974903) (lf 974903))) (node (node (lf 100615985488019) (lf 100061598367768) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 8486466144289054965814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1130517868430622782) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 936839988938145830) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 7895981168451274506268) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 8412670172889455689804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967029918) (lf 747672311913824264) (lf 14967029918) (lf 14967029918)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 7114014760) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 1130496974353940492) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 6051225691885624573972) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 1035945568885194763) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1130494776941264932) (lf 5704933395) (lf 5704933395)) (node (lf 136905775325369) (lf 747685506053357600) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945329673) (lf 109957203165208) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455804051482) (lf 1117002666804314170) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426767385) (lf 1130534362313244752) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 8781623050071129653290) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 918820090991296540) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 963886874530332756) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 855758702970912776) (lf 15504023779) (lf 15504023779)) (lf 3244363))) (node (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 11544125602) (lf 1026937269984591912) (lf 11544125602) (lf 11544125602)) (node (lf 112713566560397) (lf 1130496974890811412) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843120) (lf 7674728321559367811092) (lf 15973843120) (lf 15973843120))) (node (node (lf 10403094675) (lf 963856087935844376) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1130522264866586662) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986864191) (lf 765702103586127908) (lf 7986864191) (lf 7986864191))) (node (node (lf 87421711769747) (lf 1117009263874179096) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819308721) (lf 1117010363385823290) (lf 12819308721) (lf 12819308721)) (node (lf 50033349713947) (lf 5682263782215928414216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 999906881764573252) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 15503909071) (lf 8486529212276024311894) (lf 15503909071) (lf 15503909071)) (node (lf 129757741858980) (lf 6051198665889813790732) (lf 129757741858980) (lf 129757741858980)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8412670146501176623132) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178882) (lf 1035953265466703962) (lf 126458200178882) (lf 126458200178882)) (node (lf 61029942616103) (lf 7010429357724455305228) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 24740152582149) (lf 100059182202891) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131661) (lf 1026938369496236072) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 1130525562193559572) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 828747003898052630) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 94560953106456) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 918834384642457654) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 101166479220778) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640521278) (lf 972878685588357156) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10604470418) (lf 1117010363385823256) (lf 10604470418) (lf 10604470418)) (node (lf 12752191664) (lf 1035953265466703930) (lf 12752191664) (lf 12752191664)) (node (lf 12765570287405265141786) (lf 666607518621007880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 999913478834339920) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 819749693805658152) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399305) (lf 138003608412254) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 7010483400919983849484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385041) (lf 94561892663303) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 7822239236948668891180) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1130491477735243802) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 101165136936982) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 954857684640038936) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 8412634131997808754742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967038163) (lf 138000521297968) (lf 14967038163) (lf 14967038163)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 954848888546983964) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 9150548940839411433544) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1071964470836527172) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375714) (lf 1026920777309929512) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 7674728317161321299980) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 125351036928011) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 1130496975696117792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 882806692369694746) (lf 16712130775) (lf 16712130775))) (node (node (lf 117659959222418) (lf 112155286781976) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076653868811560468630) (lf 100062672404534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 1130514570298343492) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 792726999885283370) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 9150548943038434689100) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376071249) (lf 7969786148149640167432) (lf 6376071249) (lf 6376071249)) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58826892337187) (lf 1035937872303685672) (lf 58826892337187) (lf 58826892337187)) (node (lf 100344827939109294114947140) (lf 1130514566540247052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 6125039689778361270292) (lf 7449960495) (lf 7449960495))) (node (node (lf 11879587985) (lf 136347495645195) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 954857686116761644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 1130514568150859812) (lf 14295916739) (lf 14295916739)) (node (lf 16711876792) (lf 1071957877122252832) (lf 16711876792) (lf 16711876792))) (node (node (lf 1269787) (lf 963882476215304216) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 112157300195386) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 1130534363252768862) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244315) (lf 101166881767472) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 1035913683047759900) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1026937269984641108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 7674755336560062316552) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457357)))) (node (node (node (node (lf 286727) (lf 3473755) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 963856088204754972) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1117019159478976602) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911075) (lf 7969660049559096819724) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 136347495104519) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 126450683035688) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1130493676490096662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 828750302432985110) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 112155286634520) (lf 1220629) (lf 1220629)) (node (lf 12013838485) (lf 100062672142390) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 1130517867088445482) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195139) (lf 7969876235535350530084) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 136347495645208) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 1117019159478976570) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 7969669054559328321544) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 122058139566174) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 954857684640038952) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502109321) (lf 1130488177992351752) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 738667311682322444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647199) (lf 100059450884103) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 819749697295401004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695947) (lf 1130500273828397082) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 7969876227838769135638) (lf 958549) (lf 958549))) (node (node (lf 47832447000599) (lf 94565113888792) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 7896161326730020814902) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038103) (lf 138002669437008) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 972878685722574886) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 85769020833820) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1117002666804461640) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 738665112659066888) (lf 778319) (lf 778319)) (node (lf 3309873) (lf 999910174930747466) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 109955995090984) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389532354) (lf 1130485979237498892) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693613) (lf 8191264172823892541452) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 136347495383051) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 9150485875051465343020) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1130511269347491872) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577650871) (lf 8191210137324945391642) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 125351036928024) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 9150620988537844842550) (lf 2039993) (lf 2039993)) (node (lf 5973385241) (lf 1130517869235929162) (lf 5973385241) (lf 5973385241)) (node (lf 3227925) (lf 7969849217236121141290) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1117004865827717196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585318752055656528) (lf 909828288926007304) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3178821))) (node (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 112156226453544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 137998105378828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 720657311219318804) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 85764591550488) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 9150548925446248644652) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1130496976098770982) (lf 1744981) (lf 1744981)) (node (lf 761917) (lf 6494001601647080685604) (lf 761917) (lf 761917))) (node (node (lf 50031738724379) (lf 112157300195352) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1026937269984591930) (lf 4228341807) (lf 4228341807)) (node (lf 1117012018962530504) (lf 5903588682303826657288) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3375389) (lf 972881985465417790) (lf 3375389) (lf 3375389))) (node (node (lf 10625473221738958618640) (lf 7822320292945868685340) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503794371) (lf 9150611997831264501844) (lf 15503794371) (lf 15503794371)) (node (lf 107598678076773038304280612) (lf 8191327221019652587528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1035913683048022044) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1117019159479009382) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 6051207673089068548108) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 94560953106439) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 125351439925288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 138001058545686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 7969732112650693017622) (lf 2023651) (lf 2023651))) (node (node (lf 10182728842672787832836) (lf 125351036780568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101167016476820) (lf 7896107283534492270646) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232775720983) (lf 1130534359763107882) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 972867686445547556) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 126450951569432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644392003) (lf 918844282260521032) (lf 6644392003) (lf 6644392003)) (node (lf 761885) (lf 7969687068957837836296) (lf 761885) (lf 761885)) (node (lf 3244331) (lf 7969930293024530235454) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1035922479140667432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 1130496974085505032) (lf 50033081294923) (lf 50033081294923)) (node (lf 59930564976683) (lf 765688909446594572) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433745) (lf 963870381587218443) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 954857684640153644) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 1130514567479771162) (lf 1958095) (lf 1958095)) (node (lf 8121147447) (lf 6125039693076896153626) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 918834384642424856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 9150539923744552026166) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 138004682702958) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149))) (node (node (lf 990878240020267148) (lf 7379472334386467536924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505150469) (lf 9150620998433449492552) (lf 55530505150469) (lf 55530505150469)) (node (lf 6376087583) (lf 7674593206973476683784) (lf 6376087583) (lf 6376087583)) (node (lf 3522871) (lf 1071978764487688286) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 6040272936) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 1130493675819008012) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 828744804740546580) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 1035940071326973963) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8412634126500250615852) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130525562998865952) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 6125057710773940551712) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48929945346057) (lf 918844280247222296) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 109957203165242) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 1130534361910591562) (lf 8120901705) (lf 8120901705)) (node (lf 3211543) (lf 7969930282029413957674) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 819740901202378780) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 1035940071595622476) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 101164197412872) (lf 6913040483) (lf 6913040483)) (lf 3342661))) (node (node (node (lf 13422895236) (lf 3383707) (lf 13422895236) (lf 13422895236)) (node (lf 95669055742114) (lf 1117004865827602472) (lf 95669055742114) (lf 95669055742114)) (node (lf 114912724082829) (lf 1130491477332590612) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 972878684514615316) (lf 16040730801) (lf 16040730801))) (node (node (lf 3422773267) (lf 900805692213133336) (lf 3422773267) (lf 3422773267)) (node (lf 1450157) (lf 1116987273641672748) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400632852) (lf 1130511269750145062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941725) (lf 8191102056431446442020) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 1026937269984591896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 117653784674362) (lf 12819292335) (lf 12819292335)) (node (lf 52233044189211) (lf 7674476113383164837896) (lf 52233044189211) (lf 52233044189211)) (node (lf 3522845) (lf 909834889216999492) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 14430101699) (lf 1035945568885227606) (lf 14430101699) (lf 14430101699)) (node (lf 125909316706469) (lf 5534689831825006821388) (lf 125909316706469) (lf 125909316706469)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 137999716098084) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 7010456379322219577356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891648401540) (lf 117653515862027) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 136347495776296) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1130522263792844822) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 7969786155846221561878) (lf 2056403) (lf 2056403))) (node (node (lf 14295408787) (lf 819749693805658136) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 900819988146356278) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967054551) (lf 1130514568956166192) (lf 14967054551) (lf 14967054551)) (node (lf 3416479) (lf 765703203097755686) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397525) (lf 819740897712603164) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8486457146985404858440) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 7969714090555602108424) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 7969930296323065118788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 900819985864507432) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1130511267736879112) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475786) (lf 909828289194442764) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695919) (lf 100062672109579) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1035922479140782124) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 137999044902938) (lf 5436465229) (lf 5436465229)) (node (lf 7986798679) (lf 828753601236353050) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 1026920777309929496) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 963870382929657910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1130522266477199422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 972868785957175334) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 774704903854850076) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 8486457149184428113996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14966964382) (lf 828755799051681800) (lf 14966964382) (lf 14966964382)) (lf 3473723))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128457) (lf 136347495383080) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 1130500272888872972) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 6125012668180596998164) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1117010363385823239) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 7896161321232462676012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1130496975964553252) (lf 6107619411) (lf 6107619411)) (node (lf 16712122584) (lf 855785095008075808) (lf 16712122584) (lf 16712122584))) (node (node (lf 48930482233353) (lf 1026930672914726936) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584825526706189451290) (lf 963882476215304250) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048106303450790821912) (lf 1130525566756962392) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3424537) (lf 999892582744703018) (lf 3424537) (lf 3424537))) (node (node (lf 12819095703) (lf 954848888547131420) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 8412679184486756958292) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (lf 3260747))) (node (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 11678343330) (lf 1035944469373550632) (lf 11678343330) (lf 11678343330)) (node (lf 130305886871693) (lf 1130500273425743892) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723101360) (lf 7969876226739257507860) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12013707411) (lf 85767946993688) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1035922479409578028) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 1130525563401519142) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986733119) (lf 828759099465662500) (lf 7986733119) (lf 7986733119))) (node (node (lf 86871888846994) (lf 117653784674328) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819308705) (lf 125351037190202) (lf 12819308705) (lf 12819308705)) (node (lf 12765570287955625001034) (lf 5903624711100845686792) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277089) (lf 107764488405060) (lf 3277089) (lf 3277089))) (node (node (lf 3422904355) (lf 8486421093999130017820) (lf 3422904355) (lf 3422904355)) (node (lf 117661570236610) (lf 9150611998930776129622) (lf 117661570236610) (lf 117661570236610)) (node (lf 125909249589412) (lf 6124985642184786214924) (lf 125909249589412) (lf 125909249589412)) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8486457122796149047324) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 125351439925338) (lf 1646665) (lf 1646665)) (node (lf 13208400242012188368994) (lf 7231790286609372577804) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 42334217805837) (lf 117653515730955) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 1035945568885194792) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 1130534358286712852) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 7010456384819777716246) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 100059182333976) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 100061598400566) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 138001058709546) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014103650366) (lf 101166076461092) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1286173) (lf 125351037190168) (lf 1286173) (lf 1286173)) (node (lf 12752191648) (lf 125351439925306) (lf 12752191648) (lf 12752191648)) (node (lf 1810525) (lf 5682272789415183171592) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 114361558171728) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 94561892663336) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 1130480481410842632) (lf 14564270217) (lf 14564270217)) (node (lf 66527500738601) (lf 7969714092754625363980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647185) (lf 94564040146951) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 819749696221659180) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 1130493676758532122) (lf 1712335) (lf 1712335)) (node (lf 1126035161941164210) (lf 1071957876451164182) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 954848892909928580) (lf 963864884028997656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 8486421108292781178934) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 1130534360165761072) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 85767947091996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1026930672914874440) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 7674584199774221926408) (lf 6376087639) (lf 6376087639)) (node (lf 3211569) (lf 7969930299621600002122) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 126456052433063) (lf 1035927976698888232) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385855918090) (lf 137997836943368) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 7969876222341210996748) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 126450682773515) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 900814489514475564) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 1130500274231050272) (lf 14027448525) (lf 14027448525)) (node (lf 16712130743) (lf 936849887898239002) (lf 16712130743) (lf 16712130743))) (node (node (lf 117659959279767) (lf 116553870163992) (lf 117659959279767) (lf 117659959279767)) (node (lf 1515703) (lf 1116992771199811638) (lf 1515703) (lf 1515703)) (node (lf 66526426882073) (lf 1130522266879852612) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 972878685991010346) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 819740897981153308) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1026932871938129996) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376071201) (lf 792708308187611144) (lf 6376071201) (lf 6376071201)) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 109958276907048) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344237589254090412032012) (lf 1130517865075179532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 828750302298767380) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 1035953265466703883) (lf 14027071633) (lf 14027071633)) (node (lf 1369121227842879504) (lf 9150539918246993887276) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 1130525563267301412) (lf 14295916691) (lf 14295916691)) (node (lf 958525) (lf 7969876233336327274528) (lf 958525) (lf 958525))) (node (node (lf 50029859676187) (lf 112156226453528) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1117004865827602490) (lf 1564735) (lf 1564735)) (node (lf 1117012018962530504) (lf 138004682096744) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277083) (lf 7969876242132420296752) (lf 3277083) (lf 3277083))) (node (node (lf 2214846493) (lf 85769020981276) (lf 2214846493) (lf 2214846493)) (node (lf 8412670172895966150788) (lf 116555346821204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7969903241739952013320) (lf 1876069) (lf 1876069)) (lf 3490125)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 8486466129995403804700) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 136347495776346) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007335) (lf 8191020978444014092300) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 136347495104523) (lf 95118293082253) (lf 95118293082253)) (node (lf 90671650296583557193433100) (lf 7114276904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 1130494776001740822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7010483406417541988374) (lf 679987) (lf 679987))) (node (node (lf 46730922074131) (lf 116553870016536) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416491669) (lf 1116992771199549494) (lf 12416491669) (lf 12416491669)) (node (lf 990909030104334484) (lf 1130522265135022122) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3219847) (lf 7969903257133114802212) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521691) (lf 1035953265466703896) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033730115) (lf 136347495776314) (lf 5033730115) (lf 5033730115)) (node (lf 6241869853) (lf 675614717875765256) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 1071978769453793374) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 963864884028997672) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 1130491476527284232) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757367775272) (lf 828753600296828940) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647215) (lf 100059450884107) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 9150404810258172526636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 138001058578458) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 7969930271034297679894) (lf 991351) (lf 991351))) (node (node (lf 47832447049751) (lf 1116987273641295896) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 8412670160794827784246) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 138003206307928) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293449) (lf 999900283486847014) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 1116978477548240924) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 8486529204579442917448) (lf 55530505183301) (lf 55530505183301)) (node (lf 778271) (lf 6494001586253917896712) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 972891875701358672) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 112155286781992) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826097355) (lf 1130488178260787212) (lf 13826097355) (lf 13826097355)) (node (lf 7315497005) (lf 936825695286984716) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 954873077803057159) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 7822338316140471222316) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 1130514567882424352) (lf 14027432081) (lf 14027432081)) (node (lf 1117028512710705334) (lf 7969876230037792391194) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48929945346069) (lf 126450682773528) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638710399003) (lf 1116992771199942710) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 1130522267282505802) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 8781505956480817807402) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 819740900128636956) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 8486529206778466173004) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585318752055656480) (lf 936849886690279432) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3195205))) (node (node (node (lf 9664798852) (lf 3506557) (lf 9664798852) (lf 9664798852)) (node (lf 90068884532267570048622602) (lf 1026932871938015272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 1130534357749841932) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 828753600833699860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 774704900767711256) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 1026915279752085548) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1130500274633703462) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711431637323710524) (lf 828753601907441700) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 50031738740763) (lf 1117004865827602456) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1035944469373550650) (lf 4228341791) (lf 4228341791)) (node (lf 136354006221000) (lf 828739306377019400) (lf 136354006221000) (lf 136354006221000)) (node (lf 3391773) (lf 999903583229689918) (lf 3391773) (lf 3391773))) (node (node (lf 10805829789) (lf 900805693421453340) (lf 10805829789) (lf 10805829789)) (node (lf 14430101705) (lf 9150621005030519259220) (lf 14430101705) (lf 14430101705)) (node (lf 107598678076771388835266596) (lf 972852293282758664) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 85769021243420) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 137997837049864) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 675616916899020812) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552966797) (lf 94560953106443) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1117018059967332392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1130507970141470742) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 738672809240461334) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 126450682626072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11946721428) (lf 900819987072614454) (lf 11946721428) (lf 11946721428)) (node (lf 12618104422856315822162) (lf 138001058758704) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3285391) (lf 8781623046772594769956) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 1117019159478976536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 7896161336625625464904) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 6051252706886319079432) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 972881980096708670) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 94565113888808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 1130500272620437512) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076801099) (lf 7969786150348663422988) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 100061598367755) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 963864884029112364) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 1130517866014703642) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 7010483408616565243930) (lf 974951) (lf 974951))) (node (node (lf 84023517546408279848181766) (lf 954863182198259736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 963870381855916086) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 1130511271360757822) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7969876236634862157862) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489035404) (lf 7527046286976412385308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021381) (lf 1117002666804592712) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967029966) (lf 7969741112153366380552) (lf 14967029966) (lf 14967029966)) (lf 3359035))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 125351036928040) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 1130494775330652172) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 7969669061156398088212) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940489) (lf 1035944469373550603) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8486421102795223040044) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 137999447556128) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 738678306798600224) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619751945) (lf 954873077803057176) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 1026930672914726970) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 1130525566220091472) (lf 5973286937) (lf 5973286937)) (node (lf 3227927) (lf 8191327239711350259754) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 9150621000632472748108) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 1071957875511640072) (lf 7181475939) (lf 7181475939)) (lf 3162443))) (node (node (node (lf 13422952585) (lf 3408255) (lf 13422952585) (lf 13422952585)) (node (lf 95669055742114) (lf 963886874261880872) (lf 95669055742114) (lf 95669055742114)) (node (lf 121509793849541) (lf 1130493676355878932) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906513073) (lf 7969849205141493235732) (lf 15906513073) (lf 15906513073))) (node (node (lf 5570256915) (lf 918820090991050776) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 8486529189186280128556) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 1130514568285077542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16779149532) (lf 747687705076613156) (lf 16779149532) (lf 16779149532))) (node (node (lf 85232590957989897477251082) (lf 1035944469373550616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 1026938369496236090) (lf 12819292319) (lf 12819292319)) (node (lf 51133398212635) (lf 7969624018563054534664) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178785) (lf 936856486981271620) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 7822338307344378200092) (lf 2617548835) (lf 2617548835)) (node (lf 15503843523) (lf 117654858448982) (lf 15503843523) (lf 15503843523)) (node (lf 130307497435301) (lf 5682263784414951669772) (lf 130307497435301) (lf 130307497435301)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1035913683316555804) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 138000118751274) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755017) (lf 7969687071156861091852) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828892453732493) (lf 6040125451) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130303739125901) (lf 819749694074175532) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 1130525562327777302) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 855785094336987158) (lf 2056371) (lf 2056371))) (node (node (lf 10537312389) (lf 94561892663320) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1130517867491098672) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 85765799608348) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663171) (lf 954873079279550536) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 720650714149552136) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 936856481612562500) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 918834384642424872) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535475754) (lf 936849886958714892) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 113261375897744) (lf 1116992771199516679) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228243499) (lf 94565114003500) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 1130534358689366042) (lf 5436465225) (lf 5436465225)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 100062672109592) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 9150548930943806783542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1130525565012131902) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 999890383721447462) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 8412490002516081475612) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 954875278302806092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122609909481630) (lf 7969759126551875895304) (lf 122609909481630) (lf 122609909481630)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940892388331929636) (lf 918844280247222312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 42336231399437) (lf 101164465954828) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 7010456383720266088468) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805715081) (lf 1117010363385823243) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 954857685043019820) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1130500274499485732) (lf 5839151123) (lf 5839151123)) (node (lf 16712122552) (lf 972878685319921696) (lf 16712122552) (lf 16712122552))) (node (node (lf 10330573015638421454868) (lf 1035937872303685656) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11584834533905444192282) (lf 112156226453562) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311441764553) (lf 138003205652568) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522841) (lf 855785096081817648) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 963856087936090140) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 8486466160781729382484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (lf 3342667))) (node (node (node (lf 352267) (lf 3539327) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 116555346772008) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 138001058529300) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973613744) (lf 7674755343157132083220) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161191059) (lf 1026906483658555416) (lf 14161191059) (lf 14161191059)) (node (lf 1499315) (lf 9150620983040286703660) (lf 1499315) (lf 1499315)) (node (lf 121510330785989) (lf 137999850209318) (lf 121510330785989) (lf 121510330785989)) (node (lf 7449862207) (lf 7969786163542802956324) (lf 7449862207) (lf 7449862207))) (node (node (lf 86871888846994) (lf 1026938369496236056) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819243169) (lf 126450683035706) (lf 12819243169) (lf 12819243169)) (node (lf 12765570287955625000986) (lf 828743704423596040) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178789) (lf 936859785516154954) (lf 3178789) (lf 3178789))) (node (node (lf 6644129827) (lf 918820093004709916) (lf 6644129827) (lf 6644129827)) (node (lf 126457663258818) (lf 1035945569153761366) (lf 126457663258818) (lf 126457663258818)) (node (lf 1062975421309026468) (lf 6272559594774731063308) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 954848890023739420) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1117018059967332442) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798886) (lf 7453151215494289850380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 6039994379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 1117010363385823272) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886822541) (lf 1130488178931875862) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 8191048005539336503318) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 3892641816) (lf 14161240211) (lf 14161240211)) (node (lf 12416606373) (lf 1026920777309962294) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573217476) (lf 1130507971483648042) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162371) (lf 7969849213937586257956) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 126450683035672) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752126112) (lf 1117018059967332410) (lf 12752126112) (lf 12752126112)) (node (lf 761947) (lf 5903633718300100444168) (lf 761947) (lf 761947)) (node (lf 3260711) (lf 999917876880851032) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106663500726404) (lf 3506533) (lf 106663500726404) (lf 106663500726404)) (node (lf 1026915284114751620) (lf 900814488306286632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1130484879457419272) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731139051561) (lf 720652913172807692) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385035) (lf 1035922479140667403) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 8412535047308448284716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 1130494776270176282) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 7969849206241004863510) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 94564040146968) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 138001461477438) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 1026906483658653724) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530505150531) (lf 1035937872303833160) (lf 55530505150531) (lf 55530505150531)) (node (lf 778331) (lf 7969732104954111623176) (lf 778331) (lf 778331)) (node (lf 3244337) (lf 8191327257303536304202) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 100062672109608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 1130534357481406472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 882782499758440460) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957261) (lf 7114014727) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 8486403088396713525292) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 138001058627616) (lf 14027448521) (lf 14027448521)) (node (lf 16577781975) (lf 972878684917268506) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851410) (lf 117653516009496) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622839) (lf 1026920777712959542) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 1130525565414785092) (lf 5973385289) (lf 5973385289)) (node (lf 3326223) (lf 999900283755282474) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 7379517370382741323804) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1035940071327088716) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376005665) (lf 855785093397463048) (lf 6376005665) (lf 6376005665)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1117002666804314152) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947084) (lf 1130522263121756172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 7010483405318030360596) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027202705) (lf 126450951569419) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842846736) (lf 963864884297777196) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134467) (lf 137999715991588) (lf 14430134467) (lf 14430134467)) (node (lf 893021) (lf 882793494874718240) (lf 893021) (lf 893021))) (node (node (lf 32437539397651) (lf 1026932871938015256) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576148527) (lf 963886874261880890) (lf 34638576148527) (lf 34638576148527)) (node (lf 119311374647496) (lf 5460866824533992112136) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293467) (lf 7969930285327948841008) (lf 3293467) (lf 3293467))) (node (node (lf 2214830105) (lf 1116978477548388380) (lf 2214830105) (lf 2214830105)) (node (lf 8412670172896167501956) (lf 1117009263874228308) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 7969930263337716285448) (lf 57731139018789) (lf 57731139018789)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 9150621013826612281444) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 666609717644263436) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 1035913683047514123) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 136347495645224) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1130496975025029142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 7969714098252183502870) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46731190542357) (lf 117653515862040) (lf 46731190542357) (lf 46731190542357)) (node (lf 12349489316) (lf 7527172402059630149686) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573102740) (lf 1130525563669954602) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227907) (lf 936838889426518052) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 125351439925272) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 918844281186779208) (lf 6644342851) (lf 6644342851)) (node (lf 761941) (lf 5903651732698609958920) (lf 761941) (lf 761941)) (node (lf 3162411) (lf 130854232637544) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 94564040146984) (lf 56628540153895) (lf 56628540153895)) (node (lf 972891882211803272) (lf 1130493675550572552) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030211084363) (lf 828755799320117260) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81605370723245044590002182) (lf 918834384642424843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 900814488306401324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 1130507970409906202) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 972859989864153110) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 100059450884120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 8486457137089800208438) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 138003608961118) (lf 16577650839) (lf 16577650839)) (node (lf 3326217) (lf 101166210678822) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 6715389547731715719196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087639) (lf 828753600028393480) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 999917871512141912) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 116553870164008) (lf 26940786663433) (lf 26940786663433)) (node (lf 13826089154) (lf 1130491476795719692) (lf 13826089154) (lf 13826089154)) (node (lf 1941733) (lf 8191327223218675843084) (lf 1941733) (lf 1941733))) (node (node (lf 3288604689) (lf 109957203165195) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 7896125292435443646508) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 1130517866417356832) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 882790196339834906) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 7114014744) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064422427) (lf 954873077803057210) (lf 33539064422427) (lf 33539064422427)) (node (lf 48933972287513) (lf 1130525565817438282) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326229) (lf 7969876238833885413418) (lf 3326229) (lf 3326229))) (node (node (lf 10805829783) (lf 8412535038512355262492) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 1026932872340865100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585317652275527712) (lf 972878683709308936) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3227973))) (node (node (node (lf 109960827576452) (lf 3539325) (lf 109960827576452) (lf 109960827576452)) (node (lf 90068884532266470469812234) (lf 1035940071326973992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510062301387) (lf 1130485979774369812) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040960209) (lf 7969741118750436147220) (lf 16040960209) (lf 16040960209))) (node (node (lf 1812111379) (lf 819740897712504856) (lf 1812111379) (lf 1812111379)) (node (lf 1450159) (lf 1035922479141044268) (lf 1450159) (lf 1450159)) (node (lf 48933972254741) (lf 138001058676774) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 7674593222366639472676) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 963886874261880856) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309023) (lf 116555346772026) (lf 4228309023) (lf 4228309023)) (node (lf 136354006204616) (lf 7231754255613330292744) (lf 136354006204616) (lf 136354006204616)) (node (lf 3440925) (lf 104465953521726) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 8412616103305648078876) (lf 10805813393) (lf 10805813393)) (node (lf 15503843529) (lf 1117009263874359380) (lf 15503843529) (lf 15503843529)) (node (lf 107598678076773038304034852) (lf 8781623031379431981064) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 1116978477548650524) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874249) (lf 137998105485324) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 6051225687487578062860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523460) (lf 100059182333963) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390292621) (lf 126450951569448) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1130514567211335702) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 7113867288) (lf 10537312403) (lf 10537312403)) (node (lf 12349374612) (lf 8412616117599299239990) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038939215151126) (lf 1130507971886301232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 999889284209819684) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 136347495776280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 954873078205808712) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 6125039683181291503624) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 7969903274725300846660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 1116987273641295912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 138001058430984) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 792710507210866700) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 1026920777309929483) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 94564040261676) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1130522264061280282) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 7969714100451206758426) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279781031942) (lf 963870381587218456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 8412679167994082541622) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1130514569895690302) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 7969930279830390702118) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 954875277229064268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609909481630) (lf 8191102041038283653128) (lf 122609909481630) (lf 122609909481630)) (lf 3391803))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 126450682773544) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 765688910319009804) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 675621314945531924) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 1117009263874179083) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 918828889097732140) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1130534359092019232) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 828753601639006240) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48930482233365) (lf 963880277192015896) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834534455804051498) (lf 109958276907066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901657) (lf 138002668781648) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 972870984980430890) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 900805692213379100) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 1117004865827848268) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 7969849198544423469064) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 109960827576452) (lf 3441023) (lf 109960827576452) (lf 109960827576452)) (node (lf 11678351531) (lf 116554273030184) (lf 11678351531) (lf 11678351531)) (node (lf 130305886871749) (lf 1130494775867523092) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973843152) (lf 7453367392674450538516) (lf 15973843152) (lf 15973843152))) (node (node (lf 10134659219) (lf 954848888546885656) (lf 10134659219) (lf 10134659219)) (node (lf 1450129) (lf 1026915280154820652) (lf 1450129) (lf 1450129)) (node (lf 102762974726248130400518164) (lf 1130517866820010022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986864223) (lf 7969759141945038684196) (lf 7986864223) (lf 7986864223))) (node (node (lf 85232590957989897410068490) (lf 116555346771992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 1035945568885194810) (lf 105015575691422) (lf 105015575691422)) (node (lf 52232909840411) (lf 630578721601978376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 972885284000301124) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 918820091930968092) (lf 2885984291) (lf 2885984291)) (node (lf 15503909059) (lf 1117010363385856086) (lf 15503909059) (lf 15503909059)) (node (lf 129757741859012) (lf 5903624713299868942348) (lf 129757741859012) (lf 129757741859012)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 9150620974244193681436) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 138000521404464) (lf 13490495625) (lf 13490495625)) (node (lf 66527500754985) (lf 6051252709085342334988) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828892453707908) (lf 126450682626059) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 7379517379178834346028) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 137998776467478) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 972878684648833046) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 900814488306286616) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 7822338321638029361206) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577667287) (lf 1130522265537675312) (lf 16577667287) (lf 16577667287)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 900805692213231644) (lf 121506840682651) (lf 121506840682651)) (node (lf 1728707) (lf 9150539933640156676168) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 8191327254005001420868) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 100067236438178) (lf 954863182198259752) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829979607107) (lf 1130517864806744072) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355929156955920744490) (lf 101164465848332) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187857) (lf 1116992771199516683) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1116987273641410604) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 1130493677161185312) (lf 5436448841) (lf 5436448841)) (node (lf 7986667575) (lf 8191120065332397817882) (lf 7986667575) (lf 7986667575))) (node (node (lf 100066162565266) (lf 1116992771199516696) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076626847213796245654) (lf 1026920777310224438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 138001460822078) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 828759099868315690) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 9150539935839179931724) (lf 117111478853827) (lf 117111478853827)) (node (lf 122609909481630) (lf 765686710423339016) (lf 122609909481630) (lf 122609909481630)) (lf 3522875))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 138001058463756) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076833871) (lf 7969687075554907602964) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456905) (lf 126450683035659) (lf 11879456905) (lf 11879456905)) (node (lf 26941055115281) (lf 8412670155297269645356) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107586579) (lf 138001058660388) (lf 6107586579) (lf 6107586579)) (node (lf 136905708208312) (lf 999900283084193824) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573015638421454856) (lf 1117002666804314136) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4094124077) (lf 1026932871938015290) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043093) (lf 1130534362850115672) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162395) (lf 972878686393663536) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 85767947239452) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 963886875604074580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 7969876220142187741192) (lf 15504007363) (lf 15504007363)) (lf 3375437))) (node (node (node (lf 614411) (lf 94560952975367) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1117009263874179112) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1130507970007253012) (lf 130306155323589) (lf 130306155323589)) (node (lf 15839396016) (lf 972858890352525332) (lf 15839396016) (lf 15839396016))) (node (node (lf 10403111059) (lf 85769020735512) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1116987273641803820) (lf 1466531) (lf 1466531)) (node (lf 121510599237829) (lf 1130534359494672422) (lf 121510599237829) (lf 121510599237829)) (node (lf 210014640652382) (lf 792723701350400036) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10604478619) (lf 1035945568885194776) (lf 10604478619) (lf 10604478619)) (node (lf 12416589985) (lf 7114276922) (lf 12416589985) (lf 12416589985)) (node (lf 12765570287955624935450) (lf 7010429355525432049672) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195173) (lf 111063023288394) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129730) (lf 9150621006130030886998) (lf 126458200129730) (lf 126458200129730)) (node (lf 129757741613220) (lf 6493920523659648335884) (lf 129757741613220) (lf 129757741613220)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p42289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2465090ff00aa070462380cb2169059e699816706f6335a0b3d0f5112a0a7c69290ff188e032c14d8d1319fe07e402b90f920f606140bf8cbd008e023c04c82b300fa09f485782e121461e8c6ac8709090211cc383878f1a92354c1348031071a059c00c50cda19a1e0285ad0a32152356484c90b4a1f343d444a829f1a4a011c047907d19fe436e12790f8a0fb0b540ff907d047d435e0e0812ea1ab06740bf507ba16241ec87f8c46a0f743d444a829b1a26435c16a8cff053e349415990db21ea225414f8d25049e0a6c68981f905660c6486a907aa1ff43d4023808f00d943f6170901f046143ee42f8780a1af078c87a8895053e349414d8d13008e023c1c490d721f301b462350f790c21d8287ac895219243ce37790f185560abc16890ec811f225437780b305e2023c15590ef855e43b6100827a811f22541788d25212602d413e808f01b6035c06a844d1ab2335c1c48c471aa642bc195805300fe33fc15a824f214543ae05787db8ec21c56430873e801b05cc3b087650e1a1c5439f87db015e00342204895912a34ca874c76510821f6a86fc0f100aa437a873c0bd092a43960f580af214a1dd2871c7090e4a018a86bc053019e42bc159807d21ae077c0ed81d71ac6328465e9099029e438607880af21bf1cfc3a0870d0e221d843aa81730b4a04c286bc2b306ee0cb41958ca119fe053c86b50dd83ae060a86dd0d702aa053c6428ca121b303dc09f50d7849e033c85781eb0ef61c543d482e6a1ab015c11887810e121c9406590af21aa053c0018062a1ab015c0a7824f025e08c4869c75710821e1a868c12f00c6433e3a890cd90be1c9244ac345112a42dc68986f121260dec1bc8cd71a4a42bc067827f050633a4636830d008e025c642806d030a06bc62381d70306055401680eb218707ac0898777213f21843a44895a13e34cc1a28377112a02cc866509fa186427a866c2d5059633fc692824f0492311c67490b3808201b284fc8a5216642dc68980b103be076c0eb81d11ac6328465e80f1213e425a865c873109143261bc8d32a18f11cc22650c58e321e2244aca2f112a430e0ef81d71ac632f4860c577212d42fe01e806ca17b21d441bc867106d225644a8d32a14303440f54895946a289485b8d1304ce224c44a90b306f60de466b8d25019e42a424a90a0a1770cb409f50b98f1202bc38c8744a16f0b4413b50b59fd2358a859d0af2163335c1bd8d32885710ac03950af836e06e40dd8cbd21563282856c1f9046141ee83d8ca0a15703fc0c150a985c2429e05787a3214b217c39e50a381a60b843d187090e7a02bc24b9096a143033c17087a30e121cf405790990b76358a84fccbd19ae427484c807b0de215dc5788ab704ce26ec0b981b1035e1d843b2804501361c3438a84510e7e1f6c22080af071a03446a484811ab142760c2818703123214636909b808a025a84cc49d212f409c6a95095a11a33a2849c0b1212302cc1bb508f85aa42360ff823ea1170d2c36e508985aa421e0ff8240a10b037c1c4507f872a41fa841c0431fc93f063568fc0a1033ef4369507f8d361a441fe83ff096214c283ec32b1a6541ee1968d32a0f30f243d9c59b0a0d1c8639087b2a0ef082410586a4a0eb158c36d507389e61fdc36a871f8e3e216a838c59303ce1732391c8510e4621c4837c6ad0e05411682287b4a0db1b14835c3490db941a60f18388a0cf0bf418850658d8a0d2436f50638d121c0a830c203004d417e2e686ab09aa205c3fa84f2a0bb1ae4381505b89c2167482cc1210a11415e43987aca0ab02ec2de50538b9641463f988671029413e35386d4a09b04ac191504b8b3e213632886f4900b213434747f590ae1fd23b5c80510e61daa824c04b044d1ef6406881b0f79411e4398804a08b21cc428471d8e3a1ec419147f990e61fe2821c2f705de02f2820c6bf0a8240fe0958516a07b1a647eb427385a209ca81dc2cf04e940e62cd865507aa122281bc5cb206b215442b8816a06717dc3798506a063006c01183dea05f39141458f64a05b14ac2918108a057037c0365029873a1122813c4ab204b0e74227502394d22efc3128bb8a0430b8c80fc78110be1e8a804c0b1016a16ea370d0090dc1407625881dd203714ac2db5019816a02e40f8501787fa1b1c1fd501581ba01ba809c8410ead4046376882310ae21a2101c203040a1a92807c4ab07f54036621900b895a113a804c6c30b69401e072842d00dd401625a80bca0071a4c34f8530a003074c2db4fff8d821b827fec0dd1ff7073c0f84ff981ba01b27fbc0dd085601ba7fac0f702493fce06f8070889312ac2244ff1987a15dc6214fef83a607c27f6c5310d8e3faa7f1c3971fc53fae252841b0b730e541fe45b58b7202e42da4fe983a6129c2dd4fe7894a108c1fe4fe581c210a40374fe388da128c2244fe1894a108c1fd4fdf89ce13a4351830f1fbb089410e80269fb71acc2ab86d49fb31a6c7ebc59f0de93f562c5843b0c8a3f4e2bd86ed100a3f4643988629f9f0b4c13b4fcd8d4e1b4c2f58fcb90a6208643388209f930a3c7e3c6ed0f3e211c4354fc58b1610ec2c04fb78c223eda7e1c5870af93f063698fbf8e023ef6428817d90e621c2083c10702f93eee35386b30da93ee627184e5004d3ede10382cf048d3ed62c385a509b615ea368c6a70da1) (q (ReplayFast.packedGroup 6 0x10401f90dd21e6313c0d88cbf18e6328c0c7828b049226628c5c77922ff213c3945167a04e30f2898c057049e459a388c167001a1c440ed832d06f60ddc05d82d119d604fc8558ca719821bc401180f7089e31dc0d78cf5030e18dc50a85770b7633ea388c00d226245ec3778c8d0e2206ec0e4917f198144c603d807d194e33ac0eb9130a2f702fc8bd4711801a323402a816723060ae405787410e221d548c5837b1981462e8c5814f029205446188c7719f200fc2128072a31745d402a81310a2216d42d48cfaa31318dc67a518781aa01b28c2c14f03d5460e24f9181a04e33d28bfd11919f545f602a80af224204da8bdc0cb018a30c485f8c54a2eb03ac0789174a2f3034c057517790e61ed2887c0cb018a443c8638c24a2eb4374653517381720dda8b8c0cf019630b28b7c1bb0382328a883c791220e0b8a8b6c6ef0cf145ae2898bf498a709fc6295169807e40528b3c02d00c5459634e869103a20dec19f8376a2c721843995161863242b27e8c68f0dda3f44424515f90e21c0a8aec6a720de21c63768fd110e1456e8a58d54a2b317ac865c68f2196207a8abc0db22ab011c04b515180fe454402b81db2296343c0e291552151454605f80d3019603146858c3322a231628aac1db2296343c2bb81c500fe015c855827d0e1a02bc05f80d3019603146858c3318b2450c21191408e1b09f403f80570e7e1d0438687110ec21f5c3c2823704660c640098017212605cc220818508a2021404e8c58a2a721843c85151807a453e211806ea23f447c3c2514d80ae44ca8a5c4b12035452667a8c3d2266032c8105147837206240578089228b1cf442f8730a28700f404b514180de44fe378913d807a00fc0d950c78946431a89dc741015d44e60ed90ab06ee0c6417387a30e121cf43c080af046e05b4653513783e609ea89accd306f634ba899c1f9046544c60c182d1225f008413d512d85a209ea895d0d51989345624f871ba04e346a005c07d05060314005400d801a43cc85b81670e3634140b3800d0e3634541c4510da04e32ca68acd1502ce003438d82d503a20ddc19b910d18bd44a60318003025d4436649910d038201540628283057e01f489480bd092a4472894c6ef01ca19ea886c69d195a05fc0cd8310a20f21843d24d1582ce003438d8d14a20b00fc03650c9894602f238dd0f3216e0b54378832b06f6424c1bb823f017206dc0ef81d7003a00940f981ff0362113c38d90c9198a32ac62d8cdd1a02348468d81890aee0a244dd50c980aa43fc864910504fe0a0c62950c980aa338c88390c8a1ff1bc40d88c5919b632a46618d091a1e0a2c0c4857713751c6e0ed90b721fe323a006c2d5001a07fc38d910d224f07441c45125a24202ba88dd11b015d448e4278754a2431d5488fc84f0e81446e3a19013025d443616a90f5001a07fc02390b102ce0ddc05e8389066e4354886827d2222090488d8d15092a12941f780711926015415c910f223b02bc3a282e50e331c643d5511b9926070465651199fd219ea88bd1151972072464351158382071464e400b85720b8485487a3001601543848c8f0f1e409c13591138c6e325a888c07b00fa32a2887c0d3019630fa886c69d22060c42885cca90382323a881c1a5213543e642f8750801b003416a869d21f208fa870c05521c1440602a802f0192053c874c063214b02bc8528724912b0b5438dc32b047d003637782d521620aa40b3801d0042009486e871b220602c405c81b703be074404d8097089e11440c2800d03b62252006c02121ba07cc00e86ef05aa42c4154807d057e440402a800d220e32ac6908d1b01e212842bb8637088a43a40b9510990821d92883c25504fe44140368c3ca20b0afc03e849f0c6e2bc413587910e1a1cfc05780cf194615dc669400d99ba329465f8ce519c603c4067800ca2070b541bb832b21ea01b466f8d1504aa30da880c6ef05aa42c415490ff06ee0cac19b8c92a1ff008486e80250172077c0ed844f1922322c6438c97193a09fc31b857715e1225644a8c8e8e37059c34e871b21f30cac18750f581ae0e22452ca350cba28ca38dc02121ba009400e86ef05aa42c4154822906ca424c1bb809b012e02e40db81df03b607442288185089e1c6c6488c8f191232746458c87192e0ae403e80cf094215dc13f88a521511c6e37782a900aa225486486370e36291a864c2bf00fa346c6718ccd1a9e09fc06784a121511c6e31b8a3514b22a341af82fb0d720c843d7871b0f6e0d642bb8ce504fe348244accc31a0232a46878d09019e0ae403d80f1001b12842bb800c82cf1bbc44a8167011e0b5486482a92163081c13d50af88360f82851c1f700fa12042398d491aa600ec1c68018811f059c67490f5011e33fc851824b2161428e0b38ce919fe07d402b889504fa1bbc85180a1015206dc8578cd706fa349415482d106ee436e18c90fca147428c8648d24a16342fc62350a382ce33fc44a827d0dde0b7415482d104f6008486e8cbd00f6428c83e80cf2161428e168808f092a426405e81df1ac541f615a907b80ae42a20b3d0f5011e225413e829b053e011c6898d2500fa0acc0b381b703be076c0e88d631942335c84c8055019e41f467f90db2151059e87a8895053e349414d8d13056601f413e907b030a05fc65e90f902ce0b541bb832b066e) (ReplayFast.packedGroup 6 0x46c41bc8ca51956095c65d51fb8d3a0c543d68caf19c203e40c08183023a02c40368c3904b234fa8fcc87523ef219c40351afa35e052c0208c38a3eb0de48f9c1d723c20dda8f7c155185146ae6578c7106f6328c0a48155190e30ac02091aaa3cf042c8f38caf06f6424c8f78ca3029e441461551e781f246c40c0818323be066c08e80b1199201b40a78c38a3cb1a748f38d26a35f05240a58cc91ff230e2831c5a716851eb63d691af20c632bc1bd8caca0c746bc8f287ad03c62a340e6818302fe006c07c81ef122e01b42d3858720c617340a9814d184d418e2d388151032219c40d880710f6418c7e151afa3ca049c52c869d0d220d941b48a47235e0cf242ac85710a947968f291eca3e31d1405751e58f5a29648d7837b23bd478616c916ca3bf32bc8e08c94a35f0da48ef48a586fa43ca3d6ca590f5a0d941b48a47068a0e123d6c6f123ca1eb465191c12362075c86e817f191231cc00d81b5122e461c0a58c2c8f5b245c8f091e50de247b48f7810b02aa055c3d6832d190e30a40eb90dd02fe006c8d747ada3da296452382fb0d720c8c3d687af10e6219c42887b706b21b9436a88a4a3df47bc0ed91c1065a04fc07b8c70a3df321c8d88c6ea3db324c8f5d1c1195947a63ff881b10f51fce43387f2a3c347948f0869d23cf0c448d88caca3c30de48f491e123ce22928f4ca5906be0d8451a89ab21e60234048806d122e053c0a48c2b2362309a8f3c6ad0d4e1ed443988510daa054448b51e5995e33248e08c95070e245c0a78149187231fc8f1c0df2209478652c91b323bf0d1452351dd84f6341a8edccbd0dde1bf488c8cb8a3a7474c55e51d98dfa32e28ebc057215a08c489b8ca8a3ab0de465651d386d22aaa3d2c2710f2221843d282e6a3a31adc2d48702a39f34dc24f8d40a39b075c1bb51cb84f209dc01080b703054726208803100cd471e0e690d4a38b185c7e651c3a2060e228e0c1d5215546fe015802d18c231fc8dec0f9034206028d9c2fb06d20d62881c0d7220531d60a7814b18e6435462448a586962a6a3a4c74910c21c9a449c2dd0d321a444498167001a31d430a88a4a27346c41885127995218dc6594c7585ba224c0068c7519de0944698508581ba4212449cc7505ba46f44498cef0492093c66f8c37008246ca7f8cff11855224e85b91270d221a7416c837718ea46f419f90ab2222452416e8389144a28bc44991bf0cda02f430080bf03de44e44cc85bb0b6205ac65c51bf892a12bc25484b50b6642a40698d551a9615dc65a45b382da16cc65c51bd85b2449c1bb8c75216e0cdc308866d0482125425484b500424374888911706ee0cdc64980551a0a34ac15980d3223946e63778fe90cfd449e63a82dd224d46d625480bca2930acc15a8ceaa28712d42dd4c7585ba31d43889143236a46e48a4832b22f630c412a830d19b145ee01f91b2a29331d416e8711228646d48dc82d906f646dc8b790b722220ddc0ef9149191a33ac8bd8cfb00aa0acc88e9181893a46028a4c2dd047e00740ff91b32292311412a8ce6a3730b648db837b23720cac8ddc611048946e637881af191a33046538c770292061c47651b783b60cb41bb51b585ba1c4416c81d72351463612a8cd8a2870b7463a871105b20dec481918d2286075c86e83772156006c19591b3191a33040a78c30a28728bc512837b0de206bc4cc816b20fa46d406a9142a31b31d416e8711120628bc51282d906f61bc48d8918d007e01148da81b102d626628c6ca2f144a31d416e871105b2240c8d891b3236a05ac8c68998a36b0dec6538c2b19460cac0a7837703b6321a8d8c0f921b9463616e8c750e22042c4818a2f0cb60d94348812114561aac2c484d7231a13cc3fb881b10f6169c382518d8a66154436d8a36a293095c12d830d185d43fe058909aa0fb41f487f8c49030e313287fc191031231c283ecc731946063c6274c75a1fe46c48c7837b216e0b74378869b2366006c01e803f0082010c8c690dd217606c428680cf229231d4888824920f931d663a8149191541f685b907d133228ac0878c78a293240c1249148a3671bbc03680e10cfd452648e8927008244fc652816b11d943fe8d8918f06f642dc378917121fe006c86e91112176452483e824f232230b46148047009606c46128c270322052447650ffa1fe46cc85dc1db217546ce85b90ff21ba44448c7837b22e246c48a4907d049e46446168c29185646cc0a4830d184d46ce3788927123a05ac476830d035d45266198cc3191e093c0a78902a0fb0b6415a805720fa12543368601204244ca87fd18f05b20dec8b891b1056a08a402b90b70d3a1a6c01191b3016202e40ed81df0cda113c30091b503ae025c8888109061a464487f8a2f146a42a421e9148a36b1a7434d8179022e04228d9d18f05b246a28d8d18f05b206dc8d451afa30e06d28d6cccd0376325a8d5c32d212601b28d4c34506ed45be8b78c87037232228d3c1b7198606e40dd8ca92156323a8d2d0272291199602b87430f0e02bc3328238a31f0b748b6478f90be1e3a629d18f18a631628d1d0271a11468602b82b90e1302bc39e8709233f1e8c173519d85a209dc13e907ca33700ac0445199909e1e128cbcc8f18f230cc8cac14b025d464e06580c518494646124824f185d463e145828319b54636378801b007a))) (q (ReplayFast.packedGroup 6 0x325a929c1cd03ae02dc029831d237e3324064814f00c61c94393885f10c21cf43999253014e0ad415d8d171a0e472c91b827b04fa3184010808724ab06140c0525383ae073466480c903b234f40db8053204e34dc03f849d015d494624e924fa04e34da926cd17063a3242925c185039a47040db81eb191149260db81eb197d197e15d81f900fa1d0c3c380af0472180432f866d2132358a923c2cb2399491607881c100fa0d4c18e81712432448c3b14715803202bc38a870aa48703dc18847978e8a09a44088796a1db33748768d00a4830b34336523da47a32f2911c201244548fe0ee851d028148f61a98d12a477113c68d47cf909e1f3a91cc0f7217548de14b8276a46b4514057523390c248c639f80ae8fb70d4c05787db02e148be1668676a45b1d2408951c78192030466091c718a948ae07780ed194e47046465229836e05fc8b752279a020d4c68b5225830a06248588c5ea4470a5413c4b4382962d0a910c18503d533468c581ea912b07fc44a4c9b99a2326a90ec0530182487263ec14b18f9487e06480c1198a32fc8588c4ea43b021c032921ba2fe1cd290cc0f1025d485e1a98268a42b161c26d85a50af91e3607181cd030600848e0869d0d220df490a834284bb420412e878d10b1485616480bd24260902840c6a72101484e33486ef094a19da908c6ef241f0abc15682c704f548363a280af241712748fed027199947862408d548f5b0dac1a287ac8f6f219c3db517b80a603240dd81eb025e448c3bc513990821e5263ac17f0de2060c07c81b50102470463a47ad8f5a47041b5869d0d2244e419e4c7598ea31bc5a1c15519111eb61b587ad23fa32ac8f08b431856093c6568ca706560e1a5a1d1fd168645ec63851e1968631c48f08c2b241300fc7fc51fd968631c48f191e1185547ce1a2833ca3df1fbc3e3873aa3c3478465d51e78f2e204439c51e1968631c43d6825923e632b2858c0d9053e4552831c37d19552d0e08586d506d51ed610382cf04f51b5634e834506210dae3da86d506d21ed41b2836b03c60e1c5a190b10de206bc4e9907d01b231c436a91e723fa05546154b438f6a0d941b581e3070e42c436a86f11686418c0ec817f036a020406c91e123ce47f463a8c26a3c31ed436a90b106d647845a150638f6a1b54858836b16860da48318c83029224f28f0c14923cd2d0e1b48b43238247848e091eea40f1e5c00c920590221c5a901c6fd194147be637836503c60e1c378817f030606d400d80d923ce01b48f75201859208fa8d5c6d311771bb4429886710c91e36423878c86d70dac36a83690f690dae8d5836b168642c43d688bb18e207340c1802118fa0dfc2d38c7b1906093c2dd8c77017608fa45dc7b50daa479c1b587ad029647b41bf88bb1956096c65d48bb968647040e68183192200841278c8d047e169c05d85bb19390dae90087b50daa0db41b58b43117630ac8e081cd0306435461480eb184a169c61b8c4306fe16ec2da8c35092a1444062917ca40342c406e91fd8d3a01b48fdc041062946ae85887b506ca1bc41c38ca318e6470464491ab185a037c03691f5803600f48e9c1b5030146ae0a5893ca1631ed436a87ad235647048de80f90302060c0cd80b7017207648f391e523ea42c40a78cd306d2418a858c365070e1bbc61291fb063a30c48dd90b1185e30cc156828923a547ee8318c42a3eb3274614806123ea47ec1b486fd163632841f8866ca3f70da459d51f586d216bc5a14cd199a232240ad8c2899a3054c0a88c2c9937326c668814f188146ae36a87b506ca1eb48d58c8723ce47d4615803f00da037c06e8386a3eb053c6568ca306fe32ac12a91f3861a32928f3c369127947960589104a3571ed41b280f7027e073c0ee8387194632e437e8cbd0ce6171c65a46d596fe46ac36a8c8723ca03dc09f81dd23f947968d586d5190e1bc434d91e5197216d428e8509196e2dbc2a5894ea3cb169c5bf46d5a38246ac5bf86d501f2060c8f0c1d90b4e327236ad1ab23821bc434d86d50a122dfc2d38c9d100f146c2da46d5a3822dbc8d591ed16fe162426b8c1916161ae41a5894f171a154436a885310ce201c8edc5a70af946ae3da8b0b063a1ae45bf8365129e46ac1c2838706962e348ed810b20e62dbc090811b13ca06040f38ca2a0e71a9c26b85510b1241ca38fc71f0fed476e34e8315237633040a48c76a3770b2484651ab9616253c5bf869d03c646ac0e6818301f20c441a585a70b0e2e3435385571fb646be81a85cca3571ed4585831d195a329c1bf91db05ae46ea3dad1e50f6a46ac8f3894ea3571ed434e83152356477c63f91af129d46ae34e83150f6a253c8fa91aa8f6b1ed48fd91e506f247cc8f051ff8d3a0c528f0c37923c22d0c1bb81df23fb169c65c51fb9a4e477c3da91fb061a31fc8d7893ca1031ab436947b58f6a479243ec69d22711ed68fe86b90f5a0c341a591ff23be30846578c7f235e265c4c487b5070e345c0e6818300363fe461c85a704b6420483747b5a3be31fc8d782fb06fe332490083590f6a1efc43987c910a221f47dd85c520dd4806378835f06c224ac47f829f036947fe8fe86b906f60de48fa91fe8e231c4467651ff861a0bec3d686f1235606bc65588ff06c241f41ac8047230e1ee46158857049e1ec419051fd8f5a1a74187831523f6) (q (ReplayFast.packedGroup 6 0x499428d8d3aa33710e465780f100f6078c09381e1029e03240db80b90162014c90181310ea2217c398927509a21144240919b18c149d60588187031231fc630804524e3120404c522ba4561de2932c4050172102c69a9253872a0fea924c7632457213c3aa920d8262480e28885b498e700ac63951c7829e032412782b521a14496300866c98e706240434b439a26488c6744777836e02e405b90ed03f20aec05782391a2a18043368d24887306dc05c80b703b2073421c92030eee2d0c67d8cc124fe33ac8e5827b04fa00840128181089e061467a807f029e49f48e381eb22f61dec915884118ee1cdc8de808718a92d0e0e680b9016e1ed49298c7324f22d0a639c07d00f201fc6618c591a12431c8924b43a4a61ed40e681d7036e014c5a18d07198603249068c73015d48363da8cc3058a0adc6898d010ce644962e38d0a98e7480c0e687b51986053c93292529687480c0e681d7238206dc0299249224a2d0c0a78cc7199249d463982bd005603e405781810e7a061442f8731010e0a241868cbea24b49243bb920303ae06dc029920d000646fc09782bd2249483692487772406075c0db80b700a648340c0802101d604bc3ab88410e8602bc15e82bf048218446a05249839a01640649171018249c4662520d839a0164924920d03ae49249449253036e014c93280aea5130af41598d16a493494c0e681d7036e014c924927124ca02bc15e82bf19923504943c6730b8e34e2932c777240606dc0298741109e1d549325275989e46f4639527182c61eb40e680c9019a333c62790c724ea3332924c18502c61eb40e681d7036e014c3788081018206d49388261051202bc39e885f0eea4924940c30d070949c606087772406075c0db80b900a6021c90e87350e66101442788610eaa1cfc09a80af0a220af415f8d410c221002929c7b50eee480c0e681d903ae06dc0298d3d19a6343c064807d057a49c4057873d0e82217c42787750eaa494a938c1d925051dde9018439039a07640eb81b706321ddc67d8d3d19a61ed4687807d057a49c4672928122024a0e9419285a04e353a941c0b9016e127c92a8d62a5031ddc0ec8319087233ec9388ce504b23582872c6371a9d1dde9018439039a075c0db80b9016e014c87291c719e233040a7918124fa49fc67591cb04f609f40108025040206042278cd9030a33d403f877710c21ccc0438c55246e33b415b825521511dde3bb81eaa4ff10e493e918124060734660814f03ae33c48e381630f5a06dc029807d057a02bc39e885f0e4a409c67a863719fe33f4031806504b6105c676867319ed49f6015802d18aa46f463b527b80a600c42088064a1cb02e405b90e524f3128492a9098a4ef0b1468952758c6e19cc66b5267a04e338a872d2670f6a0c6490181cd03ae06dc05c80b700a608fc01080250302113c0c28ccd1a6e3424064814f00fa0af487252678f6a0c6490181630f5a07340eb81b700fe499c31b8d0719860b14938927399b6440412c8d10a4e302dc84652678632499c93892730c22425618c80b7212949ce05c80b7048e19b40ff8ce8a4e301fc3da9203039a075c0db80b9016e49546a08cd71a260af48805267816e08fc12281ff0c2233a412c8d64a40747040ec8c9d03ae325421c8c8d2406496e05c80b724ab1844336465f8b8e326221cc1cd03b2075c8e081b7017202dc02984390cbe322464a8c9d01920b0492b925524b602bc3a0884f0f0a44dc1258c8b2446323c0fc82390c0219b49015137816e42b41189137191d49560eb81cd070d197e0e6805924aa197c906c0c922e2331232fd2550872058c3d681cd03b206dc05c80b700a64834127824b198a43b432f88410eae1dec929520d887207340ec91c1036e014c93382c121a22d0c0a78c7319a646f4627807924da1e24408920ca4db02dc856823124d344dc66150d180a644a440887890462004c00290d0a4ab10e40e681d9036e02dc029925524ce0b04936926919a6053c89488110f1242b4118926fa26e343a894c0530e5a1d64894526da4aa499c1608439039a06dc05b80530192030462791bd246e31cc661814b01da42b4869812ea4d7128484c52698b4e49a288fd11f046d49a692a84392382075c34e869104520d0c52052678872075c0e681d9036e014c8df8cc91a7a03240a780630e4a217c3a892658b5204d292ac1cd0496094c92e925519ce498e9118d10a4c31bf4689525f9986488c65f525d8192335292ac43902c61eb40e681d9036e02e405b80530cbe21043ab877b19aa494e0db8053029e04bc0f580eb24a910e60eb8439063a494c925c2531a7d10e60e681d7070e47040ec8c9d24ae075c64a82c1039a322406481630f5a06dc05c80b700a6496c057873d10be1cc49258c4b005610e45a18c6f01f206040c28089010e114413e844d2396325c64784590c6e488664c8673194110e68e0924b189600ac0ec8c9d24ae075c64a82c1039a322406481b700a602dc92d80af0e7e2184385873d10be1dd4392873102c61eb4031822b087248840c04439a382073464480b9004603ac07c844f003231bc64b843903220222925d1c103b2327492b81d7192a0b040e68c89019206dc02980b724b602bc39e885f0eea1c948de8c6f005a0554031824b1916492c858525b80fa01e46479259a46e312a92bc49d204e) (ReplayFast.packedGroup 6 0x9da892c0b9016e19b43008cf3a03e08da3e2c2c1087202dc66d91d70f121e04408885f0e8a1cb43d186fd197a1f1465580cb05cd1f1621c81b700a619cc65a8cbb019a126420b80af0002019a332c43904a632ec129824b049e0c7416081b7017202dc029807b19e6331492e925f03f20d4c1b887c30f8a213c42087850cca08e48928cd699e7092c127831d03a6475405b871706a643b41bf8cdf9a0a488c66f47178b4e2c12005c77719e6492c21c8cf3195e08b46648777024e1a743488343016e49b48f087170016349a8aac2c300a6032c384400b887232bc03d91dd036e02c405b805303da0dfc92680cb056a49a46a084a1215209f413b8d07001609fc630915519c149a615a80b9016e19b43008233203f407c1734cf3816e049c116926d23c21ddc8b28cf324d20ad415d8cc519860bcc85b52698872328c03d81b7017202dc0298cc706f23314065927119ae19b430082e70f4e213c3c28233226649a2945c27b198549c666284a1234149b60e981df199149961fe840500cd48ee090850c9097219c425868e8e2f477407881b700a61c5c11887678f1220443ac85a9026d1c5e05c80b70de21bbc15a82bb0586345c6838d4104f648dc0128c610ce6113c69c848f1a6e116451e405b80a603c48138ccd0aee127403d8127036e02e402c926d0f1220443a287170eb21d9c0579219026e05cc8b880cd00b6326c2888185199e487c21081f507f60e2c00c51e19a7a459466951d584a63582696c31d058234b28bac27d04d134b60e980f1036e014c2da8511026e1d5c420878724da33ce1298cd499b732e40e98ca28eef08b466081d319f6460405b812722ca33c421c8ca700f606dc029877719d609dc13e82f319da032c15b911c8eef02dc093822d1982459467882bd03a633ec8c081ed0eee33b43d5c37f19dd1dde21c8ca700f606dc05880530196447413e828304fe31548aa8cd8897b1bf4678422d99b608b425e837919dd12f666d81df045a33ec8ba814f019206dc02986ef19da33f433f825b097a01ac031927b080a1064014802b005a33cc67c8c5518ee12041ca850307bd12f6392885f0ea21eaa116c1df029e032421c81b70172014c3bb8d2d23aa12f43bc877b109e210438787290eaa1e143a187a923c2018c127822d045632ac690807b01e202bc00c849d071648ea8f0c14f019206dc0298001000604c48f0824f045a3484057849d0e354786288814f019202e405b805300d610148f090ed057644cc3008400a3c3032491244bd9a5a077c0a780c9036e014c0f58185097a1d4442f87250f46437c0318029005600c49128d210b8e4782912c2b505cd47860588c5b1a3249c468e50df849e31c61298d22897b06dc0a78d2d03be10e402984bd049e32ac69080f10f5716a409844bd836e03240a781eb030a47540f18d2d0712077c21c80b100a631c403d80f10312437c09887a70f5616a442788111a4231a467287290e8a0ad4023809900c601ac0578031097a47846a34c71994a32e42d4813101da0c3463851d59a5a053c0648439036e02dc029824b241a1c94394885f109e1d443bc87a703d6437c65582b505c209f413f82771951437e0c281df036e03c40c38189026216a46908c6919060ad4170827d21fd34b60ef814f019210e40db80b900a60de46568d2f00f603c486f8cdf005e07d4906872510be1c1c3a8801902620e2c28885130b8e34b4695842107f5437e21c8cad00f6053c06481b700a6488c9128d0521be0aec057849d204e34a23bbc439036e471c3bb8c5fa3aa32aa3bbc1b7238e053c064805300f603c490c917b0ea21d5c0c2818910be210439287430f0e48343bb837918bd4836029824b005e018a62fcc5f2162337a66dc14f019210e40db8053241a49948e38cdb195e345c078921922f61d440c2818910be466c630872500ca42c40178ce099b706dc9069265029e03240f180b700a60b04868824b04a649fc13b928b01e248648bd8755030a062442787c3070e0dc41a98c592162336a945c439197549fe0f1927585e60e1a932d20d03c6049c21c81e1029e03240db80b700a6329c67880f1243249948bd875518aa06140c3884f18ee1f0c87f927f19d60af4924c35306e148360f18127087207840a780c9016e014c9068ca719e2499462a9275030a061c63b90ff24fe492463b8cef0dde0c34154527f84fa014c91b829b19da336415b8255005e0b840319279a2fe1e9a93ad26518aa10e4653814f019206dc05b805303d648ac3bd836706a6210467587a904f609dc91b820104fa33b466c825505c1499621c8ca700f6053c06481b7016e014c0c481eb24561dec1a9884119d61cdc13b827d0056021a924c1b7016e48dc67583532456061c63b82f321fd48ae078807b249205c2906c1e3024e10e40f0814f019206dc029831d195e03c49068185245607aa906c439063a32bc03d80c9024e06dc05880532336499469c920d005200ac017803118c2338469a8097013242c413e8479249a34dc12782b5092e42a2906c439195e03c40f1812703c2053c06481b700a64832932d19b087232bc07881e3024e07840a780c9036e014c932920d80ca1c9442f8751241949960588029005600c463092711a69477605b81f303f247728cdc1e3024e10e40f0840524ca34e48cd8d35081e201c69d5265882a)))) (q (q (ReplayFast.packedGroup 6 0x8fa8eec14f245547561bc8d2ea2f745fc3f5515586c63f4289bc2bd06a6005400b8177087e09c2892c6fd1a4142d624f90b4a1db09fc17050b5a24a128485a50b98dfa343a85ac1d3250934b60a7917a993f053c90c477d9a7a077464a47398e7a02ba32fd0c71a6d08b6377805b0cf1063694482b71a0d016e92d800b887206dc029805b045a073c39c800b194e330467d918100f60324057873d10be1e8c0c68ced05ce096c67e418d845a073c0058cc100b633ec32f818c80171ce405c80b7031a19b4300822d039e016c21c8053001632e4669807b019234b464f90b51a4249a40f981f90ef942d63398d552133409c24b8d4e9a5b002c02d91d4993f06dc0578741109e1e1405b8665226649ba3bec27b1a1d002e39c80b9016e06343368601045a073c21c81b700a61df40058ca301921f14639827b004a07cc227866500fe32ca639d111195207e433247c5893a4432005c77d0e7202e405b818d0cda180411681cf036e014c03d800b0f8a306490586649833032c0668cc50ce6333a3e2c0b703e607e4945400b80f61df40058739017202dc0c6866d0c0206dc02980c9204e1f140f9801303f209ec8d1849d0aee02bc39f874110c2213c3b0878502ee0da411b47c58cca08cc24c849d0f02352c42f86730f460b9c68d477d831a08b40e7824f04a6335469186730b8e355a005c739017202dc0c6866d0c0208b40e781db00b6002c0db805323be33248ee8d3d00f60324928924b0cc91ce60c6822d039e076c02d873905820ad46648d3d250e345a39cc18d045a073c0ed805b198233c467d82b719da197e33985c719ed063611681db031a0c7e18f82c3058a33c218fccff058235020c6c65f045a073c0ed805b087206dc05b8053031a33fc65e8cd71a82358c84c807b015e1cf442f877d063e344c13d827703e6080413e8ce9049600bc10b431f887232f403d81b700a64264057873f10c21e443b080b106a607e4134827d213a43040ba418d8cbe08b40ed805b0872063467d8d3d19720c7c68783530e721dde24f92848e730c7c68781f9087232e403d81b700a602bc39f88610f2209c425ec63725090c7e21c8cb900f606dc05c80b700a609ec01281f30402113c6728d4f049600bc24f8738831b197c11681db063e06343bb84bd016e1f14127824b21d91f1625081b700a601ec057873d10be1e8c0ed86fd016e341c68b827704fa0b8a3bbc22d03b610e437e8cae831b0c7c2508439036e01f40c68ca71956093c8aa431f8942197c21c831f0f5a329c3bb9027224d1dde21c81b7017202dc029827b246e488c01281f3189a329403c802b04961ce605786650e7a180442f872524c90c7e11681cf03b60c7c37e8cc8863f128432f81b700a601ec057818d0e7a217c398822d03b61bf403d80b71a0e09dc91b827d18e631820c6c4a10cbe06dc029807b015e1cfc43087d70f221d8411681cf03b6409c03d84a1036e0dc437e8cf123ba308469b85770c6e2dfc1358445088e0d3c1aa86f703190c6e18f831b1fa10dc61b88cc88e2f18dc5bf465f845a073c0ed805b087202dc06480cb018203346518cc919a6335c6628c4f199e48dc8638cc306e333341a986370aee2dfa116c05b001610e40db80b700a6321c6468c9d00f60dc492b822d191e09ec1008c8b0496197c65082c30e2e199406580c124b2324238bc603193d197e0058439190e016c64e80b9016e08b4647827b191a0804645824b24ae0dc403d81b700a619b430087170cca0b0415a8c9519224594339865f1911199685c8232845b002c02d8c9d24ae32341b88439190e01ec0db80b9016e014c15d8665194219b4300822d04661e244088745015e1c5e06580cd192219cc64c46658016323415d805b193a495c1b88439190e01ec60c81b7016e014c8138c970aee18dc5bf86f70dfa0d3c1aa8c9522ca322406480af0e7e21843b087910fae09ac2228447031b193400a839107263f440c6817280b7002c0ee8c8d00b608b61298c9e80b7002c0ee8c8d06e210e4643807b03be325416081d3191203240db80b9016e014c02d82330c0219943368c911942409c64b849f015e1cf439f885f10c21cc43c8822d191e0d4c31b82708ccb0b741c34371816e07cc0fc827b191d016e029800b03ba077c64a8439190e32340e98c890192016c160878110be1e8c1b882e724990dc60ee800b03a632240648439190e01ec64681df192a0b040db80530f1220443a280af0f0a213c3c98739045a323c0fc835304e2198465086731932409c24b8c96845b10e40ee8c8700f6074c64480c9016e09dc91b827d18e6312a02dc07b058206dc05c80b7226e1e243c087851022217c42787450f461f0c057837106a6323c13d8277004a09f422782e1192e324424f84972441002e34e8691024e08b43bb800b06ca0c741a186650f8a016c6968127216a03c418e82c1017202dc029871706a61d9c11b82310c0207cc336827b24c11d9e0db8766a24b127c8fe50b586ca10e40f08d2f06fe348202dc22d0eee002c18e81270d3a1a441b283430cca1f1416080530196449402d8d2d216a358a696c31d0cca34b43e250b580f60b0485a8d0f06a628e285ac1b7017202dc13d8277004a09f422790a9093e353a02dc05305820c7433280cb224a1f1403d8439036e02dc02d87170dfa42d491e91d784fa) (q (ReplayFast.packedGroup 6 0x15dc32f437198de312c8638c988147016c06580c9198a028c1bc8cc68147016c06480c1189e033466790c7199a002c3da8cc3097a335c31b8cc901460d4c1c68b7f199610dc2408b628147016c06480c1189e033466790c7199a002c3da8cc3097a335c31b80cb198a028c21c91110de21a743488cc906e20d4c66981dd191203c460c921f197e49740d74c1980a600bc0fb920704e112f602d80c91831016e00580b9016e016c81392552479016e21c800b0f6a44440db80b9016e014c25e805b039e07440e99113250602bc39f88610ec21e443eb9255212a05cc8519270a12b409c905822d24ca03c40bb836106a60d546108d3d1a6e18dc2238445002e0e441c985990dee495c135422d99423504078835302ed016e25e843900161ed488881b7017202dc029822d03be0774889805b212a409c84e90a30ec2218439f80af2442473c1a98b7f23ba198466b50a382e605d407883531929427605b80b90016077c88984390f6a44440db8053240643fc057509580b608b40ee81df097a10e400587b5222206dc029818521c242748139221239e03c41a98b7f02ee19843b18cd7212e213c0c4814f092e10d4387875518da48646ac8b5d2146425284ec18521c2016c05b80b9001608b40ef911303ba12f421c87b5222206dc0588053015e1cf439f885f10c21c943b087910fae4274813926501e205dc1a98cc91a6e466c0a78447000e0192932cc95192e44dc22350e180b602dc05c800b045a077c88981dd0f6a480c870422d80161ed4932805b016e02e48898167057e08b41bc8d04a4cb016c005822d250612f421c87b5222206dc02980af24ca0de40ed81670872002c3da9111036e014c057873f10c21f5c25e926d204e49bc00a80f1088e325a937d26d198e409c21c800b0f6a44440db8053015e1d0442787550e7e21843eb873d10be1c9425e8c9324b6053c288926f088e34a2937c0b900a60e2c00383fb080a0192936c00b0f6a3412932c73f10c21f5c3c88761222206dc932817502e6005490583531a82409c2238d36a4cb06dc0588185241642749328cc9204e061c0c48d3718fe318431b8045088a114404c526586a62dfc92cd02721cb1bf4872509d99ae350484e835304fa05dc0098268a417498468347478e8e02ba25ec43900161ed488881b7017202dc02984bd039e07440e9928d22264a2c9418353015e1cfc43087610f221f5c02d90270efa31bc90580f102e1482e85a90c18dfa353a85ac58d06a618dc2bb8579226e09b4138844318461be41b1925898df32742bb8c968efb43046b144bd801606dc05c80b7097a077c0ee8c6f22261df4905902724aa473c1a9922123ba42d2910cca1093e325a8eec05323b9482e3da92552405444e88982bd057e49546a051138f6a341c92a91fc8efb31bc25e81dd0872002c3da9111036e02e405b8053015e1cfc43087610f22409c92a90ff0efa05c400980f104e2444c650477d897a31bc87f8741109e1d540ef85a3036e05bc1a9877d199143fe39e885f0eea002c3da920b198531be25e81dd18de016c87f90b5a16a335a87fc00b0f6a480c056816902d606141168439222206dc05c80b100a6061c0c49221093e409c64b8c8118c6053c85890ff19c609f401781f704d21e4c427870f0e521d5400c806524b60e2c202851107f548860c480ad02d205ac84b909d18da125c21e843304fa0a7c6ac8b6304da33a48518793109e1c3a901d1a3093e344a637c4bd03be002c3da805b18de322e8fe926e98df12f40ef81dd00b605ac0c2843900161ed488881b70162014c057873f0e82218442787610f221f5c3aa90e1204e31bc66b926d199a44dc31b844304da1144042827d013a313a637c16902d606140ee822d0872002c3da9111036e061c0c4920318de312c8588c8aa1c310e400587b5222206dc02980af0e7a217c3ba822d1a0e330c6478d13244242c493944bd8872002c3da9111036e014c9459283097a078402d8167057e02bc39e885f0eea49948708c9d230a334a870d26500161ed49458439097a078402d8167057e4a0c88881b70aee409c6668c97029e4382932c43900161ed48889283036e014c94584bd03c2016c0b382bf015e1cfc4308791030a05ac949816b030a10e400587b5222208b494181b700a64a2c25e81e100b6059c15f80af0e7e21843c88577204e33340c381891902318c85890ff04fa499225ec00b25061ed49458439222206dc02981db251a0d4c15e80af25221cfc43087610f22016c0b8801304e24a3c25e8d62a50702e405b925524d64a0a948c18500161ed494581db251a0af41a98439222206dc02980af0e7e21843c8805b2522358c949ccd3204e061c0c48d4f190631a431b90ff04fa09b2948d28d251f15dc37e9096a51b34f481385771a6d4a2e8d185771a1d49de31b8d36a4e303c4647526f9a0e0afc6a0477d8efa480e901925aa4cf02e405886f10dde025c04e801f0092113c24452658872002c3da911104d209b40fb8ce90c6e499a930d0b91a2549768dd830d067945d6281856e9917323c6258c8b21fe07dc8ba525b80a6053c098525983fa07ec92bc64d1fa148f600587b5087248ae3d691271979111e31b8446a417002c3da81b72415488600587b5198610e465481b718b2062437e8d0f241707748c28c8ea3fb0af493b51e18632) (ReplayFast.packedGroup 6 0x34a616b92549837002c24a85ba982f456c64c426d80a6180486f866482d3070c03d816883fb014c33686730c0234a46ab41fb86a60af40e1807b0af215d489b8637088609c413684510c9a004c0fb81fd03f609f437c8171030a0d8c0428fd1182e306c903c047013d477643a86fea36f129c25a8d58a343002c2dd4cf98016014c8a584b1191a16fc07885110a3604c40a98cf8a337014c9268d1f1922054c09a516b896216ea89ac51122f92d0e3a0884f0f0a344c3da8cff06ca0c7c005805316860b1c12581f504f608c40108319063a04fc65050b58016450a672c31d21a11c2e15b82c119d910de37782d302da19fa0b4c0f1063a45f2046d027011a169c6b1800b1a9e05a405f80c9019603040668cd31a4231a46aa837d1a7a0b84687863706a610dc16485b3894a02f221bcd6319f610dc3018d60886f1a64348861517110b86163923682d302342d38d631a9e127c0b48d3d05c2343c31b843719f647540064437811a169c6b1807b02c64754690824f234216cc52c42e180f6002c02987b505a242dc67d827b06ee09f416181f304020c64672824b04621e243c0881110be1d143d180af05c206e4690837d19a505a604685a71ac6127c03d805303860b14057873f10c21d843c887d702d21ed4687863706a642d4138801302e105a604685a71ac6127c03d81c300a60b14057873f10c21e4467d81691a1e18dc1a981f904e105a62d38cfb011a358c24f807b0386014c16280af02d2348412782c50e1105a639f88610e161cf442f87310b4e01ec02982c7246e09dc13d8c6904fa07cc01587a5010e10dc0b480188e231c4467750a38946428a88ac39701b2124a87fc4a31a8f039c05e4d4182ce3502611c5e5044d1e96015808a82df0324065816f19991e4e12791a0850b1bf46a9408da04e0232051c4af214502362d380a300f6353c046828505620b3416b82d905a6348467d8d3d1a1e032c0fc824f03861e4c21e87a48f27014c05786650e7a180442f8feb0e4a351c8e48d60850b023425485a71a9e028c03d800b0ce634840b68d611a1e0a140dc8cd30637039405e42858566096c065866d0c02014c92a8cfb03f244cc3328785087a213c3c98270811b169c6a785750af2308c051807b00a635540668497011a0ac416682d705b20b4c6908cfb1a7a343c12781f9038602bc39f874110c2213c3c88785215209c48568285050218e418d408d8b4e353c6aa8497019a002c02984b3011a343c87f80a9038644540dc8d3d19a60ddc1be8319066e348467d8cf3849e33ca87fc66d0c02169c6a78497019a01ec029925519f6358415d81f91a53094c332408d8b4e355406680a300f6002c02986ef0f6a09dc13d8cfb04fa080405e8ce505ea092c69082af056a42a40468165133933ce80f90ac80bf014c3da827b19f60804160805f19c932fe06580c118b5016e02d80ae8fcf217c3f384c29833171c66644bd8dde19fa0b7c37d1a3505b6377827704f602f41008c18814705b40b5816f19e6028c25e82d9197e34f225ecc9d001632fc69e8377063234b489a40a382d605b403d8053014634a425b90ff05620b3416c82d3097a341c9288d17018200ac1419235010d43fe69484a9001643fc851d0a3089943fe69484a9014615dc679816f02d6002c6378d3706ee0c646968ccd24aa4592694c0a31a520b649464d298dde34a4257844d0de2113c1cb90ff092534be13f88929a53028c2bb8cf302de05ac0058c6f1a6e0b641bb83191a5a33341bd8d2899e705b46798cbf1a7a0b648db8d2e997f01ec00586ef06a6343c3da82d304ee10e413d8cfb1a9e07cc10082c119ca092c8b58cbf1aa945ae02980cd092e199487ac601212b12cc3364cf38016014c2bb80a3251a0b641bb8319066e4254254866d204e3544339860119ea094c68d80cb056a33ca84ac0a3251a0b6400591b70aee1bc43779095095e113422780bd072e0bdc87a8492a1ff002c05e90e181b219fa84acd3705b24252851c4cd0179427606c90f4a12b46dc69440a38aee05b403d800b0dde0d4c94587b505a609dc13d81f3040210e40518cbf894a02f43398c1981b60aba21cc2d304f600941b8c4af089d028e0298d4b19ea338c25980cd09320b04125866d0c02199202fc0af049600bc02dc74122fe019a005c43900b6032c06080cd001632ac6268cb5218e19cc91e400b801602e405b80a303a2074c813837124aa306402f8d3d1a9e358c1a9871680bf30641b890270146074465f8b7f00be1bf493b405f86e232fc02f8ccb8b522dca02fc1b70872002c3da911106e2028c0e781d1183202dc05c805b019a49541168763109e1d5465080f11ab2074c02986910d36144429881310842017c5a94cbf983202dc05c800b24aa0dc481380a303a607440e786910d360d4c64a8d411a6e18dc65f853122d634ea65fc0a303a202dc05c800b00b6033492a8c1906a6350406090271a6e18dc6308d3906e202c42108ba909a2120469a84111a7d306605b80b90016495405181d303a21ed490543718172409c05181d303a2002c05b928d24aa1df486080a303a602dc05c800b00b6030406692550efa1ed494581d1251a0d4c0e783710aee18dc60c8d5b02a6253a60cc05b019a074c6aa80c118d202e4058842116ae13442408d470822358232fd0c11aa512f669e8d3918c2))) (q (ReplayFast.packedGroup 6 0xc7c91b808e86ab452415d8cec80bf002c02f82c906aa1254635925524d6351c1c9c5bb1aa90d5602f82c900160d541c981c322de0df492e8cde87270d5402f82c90f6a01ec005805307260df41bb8319066e327c92a81671a920afc0578741109e1d546a38c209a93002c6a38d0a993f01ec0298cc719ce0afc0578741109e1d542528c2180a6333c64f8c9887270d5402f82c90f6a02340058d2b24aa35241c98c209a93351c69c4d2b896212cc67386391a1b1bf437b4ce7896612946ac4cc7894a342a649c0af045a1cfa1c9c6fd017a039c6ac435580be0b240058ce706aa070c0e0916f06fa337c80d8c9486ab0d5402f800b05920ddc19b831906f20df41b28ce70f6a0e4c6948d4086ab339c02f800b06aa34a4610916b1a7930863da808d001616ec37b47178a22014c295851b191e3434078815302611bde6878d63204e0d4c38b8d4e86ab01ec0298ce700be0b2488980af0e7e21843eb87b5011a324c37b8c211a0e350481383551a6d324e6738d2900bd1bde673805f0592002c22a80e3017911562d186fd25050e4e03d80531a0a0afc0578741109e1d546499219029e331a1c8c5c719850d5631b929316fe11141c8839306aa0d3c37b845508ae3f42673c4b3096e48f266fc1c3038a34f2635c4950b7631aa02fc05f19ce337c165800b06f2351c6954d3b8d4e3f02673ccdf00be0de42528d2a99bf017c005916b1686171c8ea4b4386f20df46634777a23e02ba0fec2bb2159017e02f81fd1a721ddc3399027239d1dde02f81fd1a7201ec00580530eee34f493684a7037219cc2df831f0a2202bc3a0914b109e32543aa92708eef017c0fe8d3901ce3084678808d00f6002c02981c50eee19cc18f8d41015e1cfc43087610f221f5c8138d37017a0b1c68381f90c6e111c5bf826b088a00541c8839306aa0d3c37b864d02e616647e8477780be07f431cc4a51a7107f602f800b03fa12542dd863924d61ddc6b14639a04e19cc6aa849d1a9507f666f81fc8c670bcc13b41fd8386017c03d863303fa4a3c0e1807b00be18cc0fe831f011a409c31c8b4306a643945bf4b4380161bee37e8d551a1e039c66a4639838601ec02980af0e7e21843eb87910ec202346ac8b43212e039c1a981f9226e11040ba826908a202140c2827d013a31b20fec00b059a19cc94b8cf71a160b040fc81fc8c67017c25984a51aaa1bf46ac40f583f244dc5bf817502ee09a4079c4410c6618e437d859901ea03cc8aa4cdf801645aa116c8610fad017e02f800b045a16ea66ac2c7017908b6258805f811a01ec029805f18d608b469e8cf1038a409c69b8cd5063e3504057873d0e7e1d0442f8861109e1c943eb875525260e2c00a80171a92101420a83fb07fa34ec28886010a42199464a80610261335600582cd0cda4a5c3008d3f1a0e105c15d8cd498d7126484c422d80be31ac18f928f204e01ec0e18053015e1cfc43087d7011a337c20a8d5b19ce4a440e1807b011a1cfc430876106a605dc075800b045a357c6b0c5210281356e202807b0386014c0578741109e1e1439f88610ec202341c58015002e0ff4939817699bf409c39f88610fae023403d8cdf1ab64a449418d3386fe34ca6add02719cf1cfc43087d7011a01ec6ad8b4298d7023400582cd0cda409c300929719ce31ac67d8cfd19d6105c1a98b5307e2332a635c1c3011a01ec0058053058202bc39f88610fae335420b8d510882116463580d90179335694a82531ac234c42e3837f19a94a5602980af0e7a217c3928067000a1992673c1c300f6014c00a8ce719f633ac94a82bd015d4a5e13b82f585ea02f294ac08d00f6002c39f88610ec2171c0b98cc1030a498e07181f099cf005c0e1807b00a60b0405786650e7e094c12588611aa2339c3b08791226e498a02fc08d00f6014c05d849500be34f461081c5204e12cc69b831f1a8202bc39e873f10be218439887610f221f5c9498007002a005c1c8839302ee05cc1b092951a0e0d5431b826b088a1bdc32684551fa14a56170827718c209f422c808aa527111c2208d0708b20b846304d4980a6001c925806680bf1254046807b00a6070c259831f015e1cfc43087d7204e352402f8d5b2523111c8604d5b8dfa353c687844105c21164634405f80a60234259849500f6070c18f80af1a92002c39f88610ec24a3c02f8415080a1d0442787850716005400b817706a6356c28883ff24e718041b482389ab7125405d81690dfa32746878d5b04f614849394d498e7e21843c88761038601ec84b8b43226e3522947ccfb0dfa33fa02fd0270e7e21843eb8cdf00be352639f88610fae1d840e18495016a023403d9097168611041a9845108a611640ba8d4918da061492fc0490131017e0e184950176023403d86fd00be353c2238d0e99bf1cfc43087610e7a217c39281c3011a01ec0298007002a0194033817702e6092c1a98cdf06fe079c92f52839ac6171c66b527798c20b84683527380420502938c0f124b5495e057912102610236046800b24ae16ea937c6ef0cf549b669c8fe9199145be0b181b922de332419b8376a4bb3fa41be8d38a4af023425a84a7247b1bbc33b523785720b0c6765221863a18dc585521f859202f28adccc51fd23472627d0df1fd2330c1708c4ea1bf31941708d0a9aaf344c1708c6c83f71d843c887d703f5) (q (ReplayFast.packedGroup 6 0xbc22c914501151f9e0e38ca1192e1bee31b8c8e888f0c748ca444599ae435463644378966002c8214393858233aa0b6c17f030603e40b680bc8637005c00580c9018203346678c6521aa32d20b6c0d901c606d2046c017001632bc0468d068147005c0058cb31a120236897818280bf071c0e58c9d238232e202ec0af0fce1cf200bc00b011a005c05f80cb019a017402f8cbf1a3a431c0b7808f02ce00346388cec811f0b648da405f80ba005c0648b4280bb005c06680cb0192023c18d816d0016023400b80cb0182033404780a307260b2487f805f1a8234dc31b8a8d011a005c0b6808f00be3504066800b07260b2406580c1014643fc69b863700ba26221c9c16d0016023400b80cb0182033404780a300be31846a08cf1218e34dc31b924b1519017e046805f02db005c06580cd011e03240b6831ba2b635220b6c017018249dc00b80c101920334627808f1aae002c37d800b011a005c06580c1019a023c25280a39a3a34e46ac90df06a61bf45bf8d550c6e352c2568392811f028c2548673002e032c005808d019a023c02f8d168147005c06680c10196023468e8d3921be017e1a98a53002e023402e8948802f0234005805f002e1254056816d0146059c0068437088e460c6919203049e31aa051c16d002e12546a3805f00160b641bb8319088a327c051831b015a12548d0870d0c72460467d470d9a361274690444585b21254005808f01ea11140518d09093a4684687416d802e017c046816d0e1a49ac2238c1b06a62dfc33087109837005c386926b183634f2386c017092a34a464f8cf302da005c05580ad092a351c005805300b21c349288cf11a7a093c2df926d1fd214ac28d8511192a326c078925b0ea21d5c42f88410e4a1e1c0319133006218046ad470d993e017c3868d15011a05b41a98cf319f6093c5294d15802e33cc8c0824f02da0d4c0468a5299f30a0c55b4cf380be351c68e80170e3612743868d2082db005c02f816d24d6111c388849f18364a12388cd630e1b3fa41c34447802e49ac6a38c1b1aa910de68a8d2482db005c02f800b01ea468c24e90b51a1d03d624a8436811f347468082d302d9005e02f808d01ea005c2238167001a023c386871118d7014c02c8a53151a1974132863723491c3602f8017088e0034047816701ea351c046807b02c6002c029844518d6348c675824f151a19748d19151221602bc38690a898d7005c6a380f5094a111668582d10889111e00b805f00160b641bb84bd0952111c18dc32b06360e22223c05f01ea111c1598c6b097a12a403d8053234233f467d825b038a1c22635c0f5088e0acc00580170e2f0b641bb83190c73014c6794447802e0b6407a8d47088a12a492a80f50016017c6a3801705b211142548d231a22096c3368601014634241bb831900f6058c0298ceb234245243bb9151222d111600583770632014c68587b5216e09ec67b827d03e6093c15a90fc802f03d46a3805f011a01ec00580531abe18e43da818d015e1cfc43087610f221f5c635871719f234e46a090271a6e18dc2238445002a005c228817304d6061413e828318c2343606d809c99f306346af807b06a605dc0ba926f002603bc078818504d209f4141827f204e33e493286fd22961bda67ccc8518da33a402591568e2f31ac6a38d5f00f6014c07a805f0c721ed40c680af0e82213c3aa808d0016344c6838d2b0e2e16fc68647179a26023438b8d0c98d718e402f84bd095234a231ccd471abe03d4046807b00a631ac18f80af0e7a1cfc3a0885f10c2213c3d187d70f0a18e467c8d3919e23504813824f1a6e44cc2238601071a356e7f58d3499f3023418f835316fe409c610918919fd18e66a38d5f00f6014c635831f015e1cfc43087d70e7a217c39280f500be02340058cf91a7218e46788d07204e05b41278d370166356c7f58d3500620e340338441080a11442684d5b8c02455267ccd471abe01ec0298c6b063e02bc3a0884f0eaa356c67f8cf921c9455e06d8096a2ab1994892c1f304f209f48544d5b9a8e31ac6af807b00a60c7c057873d10be1e8c61080f499b30da45be4c6b9a8e357c07a805f00f6014c6359289015e1cf442f87251ab63364678824f03f209b47f58d35239234fa66cc07b00a602bc39f88610f221d8407a808d06a605dc0ba8013030a09a413e828304fe336460fc053183e02ba6adcd471abe01ec029805f18d64a24057873d10be1e8c07a8c2119ed31ae259805f001631ac21b8d0698d7351c6af84b301ea017c03d8053056e02bc39e885f0f46356c6354d5f838606e49368cde99b331548ab8cd8983f1cf442f87a3184103d66a3805f011a002c68e80f5183e34940068ced0e3631c62528d231a0218dc6388a8c9a470b440b64c1f81ea351c02f8d1d00f6002c02984a905b2348c0b683770cda340418c860124aa33b48d08253057634840e2877681eb017c07a8d471a3a352425391a081eb017c6a38d1d095234a46a3805f1a3a12a468b81c3183e023403d800b00a61c2c67680af0e7e1d04430884f0ec21e443eb87550e3610dc6af8d01244e03d4690511f86a60c745824711849e1c42889c2771a0d439637e8cfaa133014c12790a89abf002c2df852b0a22146c8cd4d5b801610da6a4cd17224a34926a3c4b7193f017c25e4c6b99d6308612782e6811f) (ReplayFast.packedGroup 6 0x9b41aa91c1088a491c1bc833e86ab032c064808d002e418c651426d811a002c34e869104da0ac41bb8319088e47040bf818322ca0cfc0c2802101d60de413d835518d5111e0468017194e0ad462f426d888e023400b87ad04da19840b3426d888e1254136800b02fe02348d8818d05b232fa223c26d011a111c168871100fa01fc6844711802e1eb40c6808d04da111c16882d91686059c02980af0e7a217c39284370c6e1e4c67a44478016060c075802102fe06148e0808d00a60ddc8b2827b063231d4635807d015e1cf43a0885f109e1dd43aa81eb025e3222136c18d002e32ac6598ca704da125424e91a1197109b61278017196601fc046800b00a602bc8ce8741183632a442782d90f0a45841bb418d811a005c005869d0d220b2c1bb837923d60cfa046c26d249e005c13691df195e002c0c180f918fe052c0758021011a11143d6807f088e33c43da8d07031a18dc6a082d70e221c6c0e481bb1a7a46e4664471b80a61c340574711892a34a2386c0530e82213c3aa91e1025d111e03f801704da477c657800b030603e463f814b02fe06140468445237e345c898872710c21ccc22381c9037634f4664926d21aa318422c8088888f02341368d17002e477c657800b030603e463f814b088a44c4392885f0ea21cf415a807f01d6014c0578131092a127428885bf1a7909b681380170f5a09b422387b5183647043f3826d088e1ed460d800b030603e407580230042023422291c1002e1eb48fe80530e1a425c64b8c811a1200b40a5807d0e221984057471180a61cf43a0885f109e1c943aa8065026204bc202851106321c6a386c26d088e1ed460d800b030603e407580230042023422291c1002e1eb45a191fd00a601fc388870d015d1c4600b87ad0f6a1bec02980590e7a1d0442f884f0e4a1d54388863718f2465c016814b0632019409884050a221c6e11f80bb07f51c4639e885f0e4a014c642802d0296018c12d8d64888f09b404680170dde0c7c60f91c1088e071c0de805f22323222223c08d04da0c7c60f800b030603e422291c1088e326c38d444784da0c7c0468c1f189e111c386c49d093e125c3888d58888f472c13e807f0016060c07c80eb02fe061422291c100a602bc39e874110be213c39887250eaa111c386927d191a31dc043814b18aa018c14d918c8e1b01fc386444780a6324463d844719d9313e005818301f203ac8e08c9f189d307e00b800b197a306c6558cb3194e01fc24f8c1f18cb071c02f914b190d307e12780cb002e014c0578741109e1e1460f8c87063a44941184c1f802e002c8a591d88df71bec6504b439a36340431b8d248e1b09f484c426d896634a42598b430966002c2dd808d0966307c8e0800b02fe11140c180f9199e0b4c385805304da33b4675927d191a31dc67d807d029646040578cfd0e7a096c871426d811a12cc60f91c1001605fc222818301f2333c16980eb00461c2c386824f198e320c1368c9718ca3202641c6910dde1a6c1fe84030a62108433f426d83f201f4029860104da44cc24e8789193a320c408831d029644a2386c08d1a364934648870d00fe45f465b85110805333e0058cbf8dde02f433f86f1197d331e63c8c65191d32de680870d03f209b260fc70b002e002c6558cb3194e032c1278c1f0b7e14ac28d8c87196e071c18e815321a1307e00b807f1956032c02f8cb90f8a307a65fc0e501b606d264dccf5192e32041278c65863a052c8684b43802e002c2dd805e888b002c06480cb225632fa21bc00b030603e48e08d0118f2323c21b8cea831b4a240c68d00886f052c898408d802e1eb421b84451a82023431b924e811b111404682c71a0d111621b800b0de21bbc5a184450f6a0b240b68c65183612dc226844f222a487a222d027086e0c7c5a180170f5a002c0298c9b2382060c0b680eb01f20b1c22285bf0a22313c663863719ea325c64081f9063a052c099875710821e1c11c86031aa1331e8e08d09191e071c64f4c4f80a632846898cff038e0c74627875710821e1c85682531ac91116163801700be11146388c9f8016060c07c80eb2382005c3d6805300fe127c31b8ceb18f2323c0a5831d025e1d5c4208743015e03240608cc321aa3162222c01700be002c0c180f901d647040298d131ac6313c03e926b0eae21043a18445015d326e00b800b197a45ac8ec444581920304222416d8de205b260dc01724552d0e00b87ad1686306c3da8ce7198e18dc81384a51a9531ae6478d2d1985319600b87ad001632d465e90ff224d306e00b8b4318ca017c05d843700160c7c63591c10306008407580f904f6409c60d84a5063531ae2528cb498cb02ec00b87ad0016129c8db84ad196a352c0c18637004209ec6854b43886e005c00584b100be31943da91fd168647040c180f90f6a47f400b805f019a12543d6805324c201f4057873d10be1c9492c8c6a98e31bf49424c6b819a014c6508c851aca00b40a5841700c9319600b84b100be10dc18f80cd0176002c5a191c10306008407580f904f6409c60dc495002e1eb40298c1b00fa02bc3a0884f0eaa313c31b8cf5192e111c6404c4f80a63284642844719fd306e24a80bb00a601640518ceb191e01fc18e80af2242465a5a1c0cd092a02ec00b87ad00a632f481391271966488c170827700fe3294626827d015e))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c041867300f606dc058800b0de21bbc051857503a61d443aa83530e7a32346188cf719820154078803d092e0344057873f10c21d840b8818506aa026239ec1d30162002c39e831d217e30a239ec1f900ae02dc05c866d0c0219cc0db86f10dde1cf45858b050472122421e8789009220443a280af0722107c7f947558162002c85f8c328ea31bc4377848f03621d541a9873d0eae0c7467b8cc10ea231523abcc8919321d4462547559a16330c6758c59191e11640c4831d139115d634e869102da0d0c339808303c215d433981ed05e6499a2bac6f10dde15d4247875506a61cf418e87aa8eab342c6758c592516116418e8b2082db020c05b86730162073c0ee875524460b8413d801d00da01ec0058c31184a310c61f8c2d072230bc02b82c1093a11640b647558106077433981cf0eaa1d3405890be8eab077433986f1039e02e405b866d01621bbc24781b1001a0d4c3a687550aee332c1f880748eab31a46698d550ea3062422c89d88e9b002c6218c3f0b8e30b239ecb0b160a10ec58147178c66342232fc1dd218115e60058c3306a615e20b6c035228d020e041800b0e2e30aa041c08300161c5c61c408380f6197c04182c704ee09f4170922303861c6c38b800b02da30f238dc0e70b651c5e04182c70e1b1c3413d416d8016311c24f8c3100ae05b2389c0e70e23129c05e470d81be10da37dc00b188e1be637e8c428cbf020c25982c7252d15d637786f1091e31bc64c8c4b08b22d741b48b20886f0074036416d801630c461f8c2f184a0b0401a8459018e03ce91a808a8107020c0798c65195d03ce0e181c119be452c64a4083a222002c079816d245615d40418c391a6e350406f86371a4e0dfc21b85bb011b002c61c928d011a108c038803f007a44fc83e8a14886f12c421b40838d3a1a441a180a306a6020c67a8c971aa6015c0fc80f1063a2c2c37e865d1a9e08e425885bf0f12144421fc8110eb204da041c3530d3a1a441a180a30af2037c041865f087e2dfc37d8637063a33fa21fc3530af2037c04185bb087d197e25884370c6b10fc37b86fd1a6510fe2bb8c6f063a33ea041c35311562c14585843d0aee1bec31b843f01e233fc6b184b103f216fc2888169026e1d5c3aa8841109e1c4c3ca8763003209a40b88029010609f40c2809718d915e60058c3118524884623457582da341c689916b21710e4e01e807086ab12241a8c41f00e1099e1a8834d0af215d437c86350c5e3f420b6c00b059a099c0b68c2a84cf03cc13384b322d60b34222831b8d3a1a441a1800b186230a461c8ff1223d05b606f816e81e70c6c0b6922b072603cc18d816d2456452c1c980df0146197c69b8cc9251a350431b808d084645041aa8a150312318232fd14b2456444432f8c7106a6452c093849f0c6e231c5bf857703f6334c430873f015e030c0688c69182e108c1aa465f86a6452c06f8cd70efa111c211914106aa277c22ac18918d9111e2238d6281e71a7434880f2888f11546ac4437894a111c24a80a3086e34f467d8d6319a6355437b805701a248cc0fd44378aee34ac22a8436888f197c69b4393801630e461e8c4706a618dc5bf914b1fe105b6166816d01c605ba079c37f067603cc09f4175a27e3fe2079c01b1ff1005e3eb87910ec215dc0058c31187230540fc8353226e09c400b817701e605d20b6c673072632d4651914b02d90e4e166831b001612cc8a583931886111606f80bc872719cc1c985771832352a1c9c67307260d4c69c84378b8e33221c9c673059a002c66580bd0a42037c62085c3187d0e460058c2d01a230fa18dc26706350d5601e8ff28637452c9054077808601da133c00b1866037c0c6c2cd02df12cc05e4167807a461a051c0a3057a0aec67840a38726341a046cd391992171c69e401784d2004c0fc817719ea15dc67d400d9a160e44687400b811a003400582d506ee0cac43e808d088e0036813808d0016028c0c18021225a028c00591c1031a023400b87ad02de059c5a1826721aa43cc449800d0c6e0a0c631400d8016060c075817f030a02348d891c1031a00340508c79086e323c016814b245909b6420874c84cf003400b87ad234e18dc8d6416f811a002c8e082d906ee459418c90b50016060c075817f030a4704006816f1a5a0724669416f991206fc64e40a3831a003405080a9011a005c0058053194e32ac12780a3216e0b4413d827d06ee07cc86d40a3802e003405080a9011a002c60d871719510036813808d002e1eb4005826d0f6a0b541bb8319066e003418d816f06aa05fc0c18445030a03ac1be867318d618dc0b3400d811a09b400582d506ee0cdc19587b501461c340bf8267001a0e240f7808f0979099e386800b030603ac0bf8185011a0ddc18c80170f5a0df463a8c6b04ce0984179891c8e1b02340058017183632a41598cab06fa19cc8218cb5194612d40b6c5c71971028e046826d00160b541bb832b00a61c440bf8183236203ac0b6838903de02f424a870d015e01f403f80a28e1b023400582d506ee0cac18c80530e82213c3aa870d18fa04ba386c08d00160b541bb832b002e47b20b6c00b030603ac010817f030a023416a8377066e0c643da805306fa05b463a8c6b016a125403e90e7015e1c346444711811a09b4223c00b05aa0ddc1958017195909b6046869d0d22) (q (ReplayFast.packedGroup 6 0xb7a21bc2df0727074c8a142df99e234f42bb8d17001630e41338ce1049205d468b8ce10dde341c154827f145d01be00b800d1a6e45b468b8cc9019e33c415a8057001630e403784b5097a038421182df063633840fa85bb016e19b430082330f02217c3d182e304fa09fc889435585a619b218dc04100e10b7e0058c39049201c40208ce080df33240dc807b1a7a127468b80cf00ae0ad469f82510e11005e006801701e601bc377911882eb0374133831b00d901be0798017001a1c2c0e1807b001601bc61e8cf51a36353c133805724d6338c124831f02ce318a037c00d01e6005c037817505be1bbc04180b304d2099c157843704f10c7e14580c5215109a600586f882eb09a438581c300f6002c6238d6304ce49ac0ba816718d905d667480c5051605d2134c00b186a037413382690637007401e921104f101be00b80f300de0b7e1c986fa80df0034079806f002e10f4905406f801630d4680806f0ae905d667f8ce900ae092485440838dde43bc13b401782ea1bbc006801705a609dc13d8201055e020c06b81f3004a007438586910d3602e40e781d30cda180416f831b0cfe401c2988fe08637074c0e7800b1862310c8c88c2900ae08cc078831d0ecd05d6377800d002e0b4c13b827b04020abc04180d702dd020e00686ef002e0b4c13d820103e600740ba80b105be020c0058c3122e24644170c05724d10b7e00e826980161bbc0418c3482eb1bbc169827704f60804157801d04fa1c2c0e1807b001603d40ba84b5017a03541348c3482eb1c2c0e1807b02ea461c134c00b186245c48c8907a82eb002c61a8cc51a42035405e84a90b8e347200bc1c3001a1a743488017016e02e4336860102ea33d46848269039e074c1a18c9706aa353a134cd0903f2015c68d8ccd019e49a41288d5082eb005c05c80b70cda02c400686ef01e6073c0e9826905be05d418d42df83a6073c300870b1a0233ac6878c8f00ae03c418e8d110ece094411b4269801a09a421e831b00de0c7a134c6ef05561a743488343001630cc6808ceb1a1e323c2bb831d05c22a920bac03d0107453c33f4017801a1c2c0e1807b0016005c61e8cf51a12015c0fc8353070e0e4c6848d1b001630f437886ef0556318c14180c5156e09a43c888610e7e02bc2d88d4f1fd2352c2478ab109721184557841f1a85005e006808301e63fa40ba806f087a0e4c7f4800d0e16070c03d800b18620c6c7f88c4300ae07e424e801710c21cfc3e080af06a6070c03d9249063204fc07581770eca21043ca826905be294a21ec353001a1c2c0e1807b0dde0aac31a84470506031455b88a3157a15dc21e8cfb015e07e43cb463580163fc467c8c2480df0d4c0728fe900161bbc34d8c351a4215dc13382a919ba2adc1448c5b007a026c881806f1fca401c83c8c7b1a32347c2778b6882eb002c61980e502ea07c2319c743015d020e006808301e6450c2ba4579892e45e22bac31f072700f47fc431f8de21bbc155848f063e0d4c22383931a3a35541418577156d111e37782ab18b631a42bb82e1156d0e4e22c8ab116ba0a0c2bb8d20863f1bbc1558d0118b2343c685857708b22b44170cc5304cf01047fc40f3801a0e1a041c70b038601ec0058c31187e30cc61a805701a6125c1a981f9015e1cfc43087610f2209a413e828304fe309461780470106440c06b8c27012e03bc0c281708107450c3a6400d810602dc0db800d195e32cc653807f00ae0b04133922b197a488c170827704f6127c6528c4d04fa007401a831f01e6030c37e8cda863f002c615845d08b232c47f28cb484cf329c1608057196601fc0db80b9016e19cc3368cbb196a180424b831f24460b8413d8ca5189a07cc1268266863f32cc3398cb5092e02dc05c866d0c0232ec653800b185606dc18f80c70146313218fc2c100ae002c6158c73049a05b46524267818e1992006c083001a002c61c80b10d3a01b48f291fa82db010481540a3807a40aa006c083016e1a7434880a3001a33d40b68343192e0c7438b8d530d321a441a98b0b0cba1854584416d814600346a9865f01050036051831f010602dc378869d0d321a44006834302da074c133922305c209ec0d880250726111c03d800b186230a46238c2d185e309402b831d093e00d40c480c313a6451c21d89cc8727028c91e4267810605b40e9869d0d2200341a180a3016215e491e84230726099a22ac0572489099e34e8691068615e437881b104ce0d4c22a863713ca479483e445599fe335c6368ca1063a06244e242679a2630746758c59191e330c18e8189139a271413389d282db1a74348800d0686028c04180b70d3207840b6827b004a48f437d84478c2a3f9a0b6d26106a618d40b6400d8146020c05880b7039e077400686fb08464504223801d007a09ec21f4447816201c221fd26106a610fc37b86fd13be115466b443f8aee1df46698c690c6e06244f2416d96162c1431b877c801b020c0ee81cf01460c7c0db80b70df61c3403d800d06a605b46b186f719a6355424f863703f60344430873f118e02ba0b6c6fd088d028e04181b7017202dc339866d0c02028c67a8057058205b464b831d0e2e07e411c8785109e1f0c9244355863a03c4160805706a607e458282390b5e10fc3c4416d9a96073c0ee8ccd0b8e353a051c083016e18cc34e869102da) (ReplayFast.packedGroup 6 0x448c29b8064982f11840444c15894a0fea5a1c4a509a10a9615286f49643036c0d5848301312c0e8bb879293a70e541ef48c786320dda455c02507c1228e101822690fb0ad43019021046521ce277811490df0e54201486d8a221804201486ba2fe019a2dcc4b30b7121a6252840290cf121404d416f85b205ba432c4c90cfd218e211831a90c30acc883826a90bf40442f648578796213e32a8849a07a17da423c0db0902026a422c1b9030e055401687168a6f045429b8130908703940f8484187360e64352483f838a1ce241dc063219e1e3241ac49b09850d060c7834090671e5c40685ca906310dc0a0482f81ca1342416c14f0f1910de365833a868303bc21b433986721a5c1a0466580ae19923bbc0570eed18e615a8638905706ec8804437857a10da412c07d242d05a61608168904701e490e4269837609a240dc1bb24b520660dd91c68f4b01e43d2406780a6019a031c05300c501a6029806880cb014c032406b80a601aa2f6c6a90bd908c602b8230811701e4045426f80fa09ba135c07d04d505ce03d817282ef01ec0bb408780f2021a221c07f088508d602b82348473015c11c423380ae08ca11bc057046d04de02a813682630154098413380aa04ca09ac055026904be02a812e888301fc220408980f2022227bc6ab09ed13d635584f489e71aac279427180fa09c2369c6a70da51b5e35386d689e31aac27845ef8d5217ba2f4c6a90bd117ae35485ea900b215c402481190ae20b23fec8570ff91ec642b87b08eb7215c3ad47d590ae208a3cac8670f291e76433879c8edb219c3b64019909e00623a5c84f0e951ce642f87388e0f217c38347c990be1f523dfc7c90f7d1e863e487a08ee71f243b9475d8f921d72406c81b1031200e40d880c8fff206c3ff47f790361fda3f2c81b0fc91dc640d87708fdf211c41d47e7908e20ba3f1c8470fc51f7642388248d1f21cc34747d790e620d23e9c87310551f1e3e388448f9b1f1c41947c58f8e1fba3e1c7c70fa51f0640888428f5b204441847ab9082200a3bdc8410ef51e7e43087cc8eff21843bf46ed90de1bb23cbc86d0dd91e5643286ec8f27218c376479190d61bb2387c8690dd91a3e424868e80331c3c00c47078e0e006238bc0c900a61c5a0fec05703f91e36078805521ad05c60dc81708f13002c8b347858d821b6a3c0c39d201d1df60208ff28ef3010c7fb47678016310a3b2c00b18811d8e0058c3c8ec3002c61d475f801630d23abc00b18651d560058c308ea3002c617474d801630b23a2c00b18511d0e0058c268e83002c612473f801630aa39ec00b18711cce0058c448e531de40f5470b83721c2a38bccd100c51c360e790d882e301ec077818702e11c2e0658155030e33448984709908e1e7a37dc729109e1e9c17346f9856e0b9a37bc0cb2261197e37a8655044d18d60e7813e8b63196415445798ac215d636186da886f01f40e18353086e05c225cc24905c5111e13e9102887f070c02b831d243110f613f8216886f09c489c876487270b0402b81c3249242b43c2884f0f850e462d48ae686d71f1c3ee431f81460de400642df89921222142c85f0ebd02be03c80c5051600d4043405f803248143c4400d80be00340058285039a060c00d8ff9187a30e403f81cd02fe066c0c290d52382002c61a8c292326309461382b700aa071c01982df010e1ccc430873f0af202bc61f849d1fd2310a16fc00b04fa0a0c8e58c32850b017c1c3426981da0524097405f80be003413481cd030600843c6920084d30e1402f800d02c60d141b59201003a00840c180b100da017c3da800b187a30cc00b8637188d017e006805f039a05fc0cd869d06fe0c42051c00b186d017e006805f0016028c61c41fb807e1bc48fa405f801a470434e86910686017c051c0df0de201b485f801b007e474a037c05500ae323202fc16306d647040058c31187a30b461482c1037a0c7402f8c470c6e30cc163827b0042060c0ec86f880bf01fc02b800b059a19cc61f8391092e02bc3a0884f0f0a017c11c81f303f209ec619405f859a43d2006c00d0f6a017c00b922a80bf017c006806f0146345c0058c3901ba1ed46838d370de21bbc133806d19c20aa401f803d227e010c13f8c7f18c207ec69a40a38016028c61c405f80de017c06e869d04ce01b4079c03f0629017e079806f00be002c3778c47223209a20fdc491031e11744da40f3801a01bc07980a386fe038c164869d0d22028c00e920104820cf49098175839e02f2079c00b06fe30da051c0e300d901be0378386811b07fc113406f801601bc04680a318710236037800b011a028c61e408d801a1ed4888806f00be0234051c0a3094e037c37886ef084601c401e804309221342051c05f247902360e187b519160b2400586990dde311c619849f0c6e0d4c5bf88c703f6218439f883f015e0e443338c450c0209047f581ff187617dc61785e7170901be00687b5001601bc61c8d371a0e037c0518d410c6e0232051cd3d250e3322037c06f1a9e0a146a78ccd0ce6171c6a5406f801a017c37d87b50de2028c0d8843e80bf003400bc4b31a51003600b80f3001a0e4c915800b02ea30aa006c0f3002e32cc03f800d195e329c3858caf00be32ac02b8cb90f8a002c6158267194a092418f81671899005e00686ef002e34dc03784372232))) (q (ReplayFast.packedGroup 6 0x334c8fb88150b9a20243fe889f11d2135c665846511b2121e361908a88cb14cc35b8517029222221f3c39d07f90a7614e810b11a201ec03f807907ce161464e88d50b361674469888f11be12fc669880b101e1f8c3b984670dd2065a1f3c3e708ca229c3cd88d50a0e1a6c23d4465918a0f9c3cd88d50a0e119434d86f50c9e239223dc6530de91196283858310161c2424343e787ce1e6c46a829d0a0a11ec453865908c91f7e3ea88388f370a7408588d10b1e151c668447b853a0f9c23d88d50fbe23143cd47df8c8e239a3cdc8d1074a0a7408586ab0b1e151c2a7cd1709ed11ee1ea847b11ca192c243879b0fae33ca243c64b00f201f465543e7853a234c1f384870b3233822a1c64f0cfd121e46983e71a2a0e9403f807908d21f7c3eb8487078e32ba243c29d07ce141402683e10c9e119223dc36319c1119644f88e90dea1a4436d43e791a60a741d2810b11a201fc03c88d50b2a341c3f087f50a9e13da14ec8d10a86119414e847b0c9e19641eec3dd003e0f9a23dc29d11a2150c46a8547193a01e423d8d2118cd11ee468854311aa151c64e8d2a853b23442a188d50a8e327403f829d075e23943278d2911a2150c46a8c9d0a8e119414e83af11ca193c24383ab11a601e4633847308f5121e2048d5d0de911ee03e8f53053617fa14ec8d10a8623542328547193a01e403e8d451c8a3d3c14e86f488cb23442a188d50a8e163c64e807f00f2229c68e88e5075e192c2438d451f2e391437a807f00f211ec46988e7097e11946748c9e890f3474468854311aa151c03f80791952349c02783e708ee121c7244ca99a3a2394468854311aa229c2a38ca900fe01e47148f0d009211e41f34d1d91a2150c46a8547193a193c68e8d2d1a46349c2fb4d2d8d321bd2693c8d10a8623542a38c9d00f2013c6938d2b08f2319e63386f49a5701fc694cd4d0de9349e468854311aa151c03f807911a60f7c25f83971c923e94692c0db0135348e03f80791c523c342ff8d21809211e41cb83de9a3b227c47482130db61a4c2fc4d1b8d4217f268bc7f70f2d153e2a78888993b01ec03f8d171939346608788889a2f237c40487f50a8e1614379889f11d2135c27883a5075e23942fb86930db5150e03d807f00f2237c2a185850b36234c25f8cd310161f8c2338d158c8a239a2a1c8df00fe01e4287850909c2160c46c91f70b5e20542a185b50b0e172c7d38e4f097e11e446945438a862222689c5a71977161c2e6489f9a26214c8408cbb113e2392689ccbb11ca20dc4738643193d343e3f988210bd21a2c278458380f601fc26984e111be23642d785829a17193c37a4d0984420c52462c35f1189335e03d807919ce065265dccbb10a647dc66b4c9d993a237a66bc07b00fe340466b4d07897e1192680c58711bd336e1ea850c997732ec46886ad0aa6413a65dc6ad1976336c356904f0a9214fc46a88d919ff0f3c67ec4e10a1533ee1e7850e99f31e443f7863e99eb1384284489f8c4a227a66dccdb19ea163c46a4cf5824233d44474cf787aa17f267ac59319b533ce64f88e699e3223c676c361118933ae3b8879699d31f5c3ef4ce783ce222266dccdb0aae2222671c3cf20653386090888e99b7336c46f4cdd8bba009a66dc6ad00f601fc2d38ca70afd335e46f8cd38b4e15fa668cccb11bd333e8388888999b216c8274ccb80f601fc64e84d7101233263fa84f2998f18fc4734cc58d5a413a661c3b90f3e1fa2660c3d52475047e08f850c997f17742ed8026997b1f5c3c942f5896e172a176c2ed05e932762c48c9c997714cc8274cb9842632de0908314994319046504cb58b0a1bd2659c2f30cfd22ee45d86d09963080413a4caf91ce239464fc07f00fa327a655c2911953085444f4ca799462022652c1e30709328e42a904e994301fc03e864f11ca239c64fc5d50c7d0d7617d836906b9327626b8580993701fc24f87389933035c05e4c97872a10741fd4c95992e070464a4c97992e3a140e48eca992f071c0e181cb1d0d32560e281c31d5132460e980e50e2109a60198055018632341348c8fa1f21cc2646c191010d322e01880cb04b610440334c89818a117401b808a990f00f404c44918cb21242642c10502f5320e0ea813e9903071c18e812e98ff03e40e6819b02f531f611382ff062130661ca852b183131ee063803708c2022a430c27f03ee218263cc6710de931de216807498eb144c09b43298a4210840a18329182931ce2908142866703dc1994c718c0210142004c6f804603ec07e840318db182c30786a498d7178c3524c698b3a1bd2199c52b02810ca6194833318cb0e841cf86a4987f440c02282a3187d1f6e03e82bd0fb5318e8668232887f0c7421f90d30461318624181a90131317e0d486f498b712941fe4c59884601d262ac4210801219e151886698a7135c2bd4c4f85fa0c3a626c42500e1312e2588402988f076c05e4c458056102c2308c4380ca310690d8088987f2c8437a4c3d803601b261dc6750de930e615f913a986f166c37a4c358596077c3894c2983be30a2619c12501f60c3a618c55d09c241e2047c1db011d30be0a0802307f530b601581890e2d30ae15a86030ccd30a616c9004984f12c42958400984b1d2c39a4c1fa1a608da60ec0f71ac1306e15a86fa983312c41fd45bf83be16fa29bd17f0e96) (q (ReplayFast.packedGroup 6 0x1a3c428514b8baa190c2f551478bb217e26e2cdc51b7145162e985e8a2870b046724c37986e15ba8a0c59b19e944fe01590e8984b06446125139a1f204ba66dc4e10b36336a6bdc6ad0dfd35e632c8095092535ae2ce923a9a5b07046964d699ad235ec6b381891af135a66b48d6b031e363a6b4c191030e35a2612c089184a045289bc64f0bed44ce018806522630ee4895c79f0e4d3f963258fe4a253161c8af512789aa13c2892c2490496370a890d27905c5447e3cf83b6a233373c0a88d88a22f05246c44e659cca053c0aa8e529ccb39940a58e8aa22b08e48698136a227053c76f51118ca213426e2c2491b89204e40990409ddf11f437a4da59dde094c6d24efb849e092c77d510b849637a2409c7f91025441e00e823ea2030ad433242118d3e1a8c10850fd83ea0b0c119486b90d61faa85cc03d217110ae021842aa1eb007c01290ef9f72142a3ecc7cf0fb1439e25983fca1cb02d4059866ca1c70e5c22550df8572031489d50dba0ee08fa86bc57702ed43560e080f1026d431e15d8238a183040c2938146a17f071c09b50b981aa01c23ccc26b0f321f1c333480b8fde202a477c91b010a23ba85ac853104217a2856c4e121331b2c352507b8c9241ea434c869085d425e01f8072a0fb17542f4507b875a188c2f4507983a223a2276c68b09da17b282cc36320b1418e37981b1035e011404d505f8bb217da231c4630fcb1f9441350598c9a02143c887e308d54136180811b062940f62c385a70af540ae32c8095055540861e083d3004d403e024809ea00f19743034c6398c6019a802c6a70aa6164c7374ff78fe21fe428b4ff38b1e1aac7bb4ff18bf21a841874fe5842a17ba7e8c6c30db93f060b58ebc9abb19146ae4fa78ba61aa47e84c2d837230b27d2c6c10db93e5e0958ea09f031a8c1884c9d993a17327bbc2fb06d234da7a9c59f091d3d3e3ca8f0990a61b5a765c6ed0f7e46ca754c6f305553a1e73081891bf139d635383691f81390672082891e1139be651870e9ccf17542f54e5d86ee0e1a727c70f1c9321546624e1b887615ea6bfc54b1acb135c2794d639ac6054c18e8e6e9ac735fc0a98e749ac31afc8264d5f89aa14ec2794d5d8baa09946adc43b0c7d356601580628f771fbc3dd4d5784ca32f665e863c9a6f0d7c69b4d4b8d420c526a4cd491a95354e3598d529a933524733818f1c4535563db87ae8e3b1c7443b4d4b9a963ad26a9c323209e2176390885c9aa300ac032921b0f49353e36186de9a9b201443b4cc999921c3a68bcd1709e122ee35388ba9a9739740c88e1a9a93061c0c48e029a8f063c7124d45859e081c1204d43882209642f38a609a83433c09744fd9a7e07fc90086c9044e193c2ec85f706fa0bf437a86a506220cf427e81a71fe934fe16490869a7b012404d4d3994f229a41d68a5e9a6f191c132879322ee0d5a106c20d041e1a9269ad1f7102a1732699c07d056647c2696c0f111bd34ae03f849d0e7134a612d8f2e9a4f0b040e5913a842f092c0fa82169a47036414b809a9a3b075c0bd4d198d6a1c0268ac0e31a0f074405e4d0181c6074c05e4cfb9eee102c7c04cf389661002611c27d184533c614a8cb099db3f2c3694ce789c24162670c5d50bd9335e22c84531c09334670581531be5333e8fc857c998f039406b8e08995f18dc4304cab8aee1102654c41508163aaa652c611048d328688487370111327e8bd84c2993b20343cb4c67819a125c46f4873807221ca474c2d10179239e16a823e8e93103c277874900c9239607680f11be91d263a4811491bf015492b48d9809e009a46ac6c90d49234e15981f704fe09aa468c0bb016a090400e8070918b075407f814687cf12ac1f342a38546036404d48b9870a069c37a489f86d23eec7de8702911f167c04a81b491130b2c1bb481d82fa1bfa341c6eb0b521a0c40e883d86ca329240ec6eb0a6a417a3f0c5d30bd51f4e26a853509e51e6e3e9881e8d07135434146e58dd21b942e991588edf17343b6c80d10f51a0e29a91d109e611a63fa8876869303e40bd41978692223c6768196853b0bcc1c44197832e0a7441e41978fc2065c14ecd010ee21a0a0cbcd0108d2235435581970fc21e5a0cbc46911aa1ba40cb876d0ee6207414e8349111e227c474857911b216a429a8cce8edb3404341c34919ae223a0cbc6e91a020d24447807b00f21a0c68c81968d070d244478ce70ee620743b787f50eb614cc6808349111e227c47485cd0b9e16a446c85611112234408784f708160582234cd010692223c44f88e900f601e434186e908d214cc2af88d9111216a40f39071032a1db440a44698d0611a42cd8d1511a511a63cd846911c91a0e68087e10f2e01fc03e8683198d1f861a48cf088cb1a4437a43498692237c03d807f0b0e334c404880b0fea1fbc23288d509ae32843f088e5113e23a414e85790db6236434985350bee229e1d284f08fc311a403f807b11be161c669880b0fde33ca232c07f00f6237c2c38cd310161f8c1a4859d024211923cdc29d0c9e0f3c28385838d3e17da234c64311cd119614e807f00f2143c67d83a507922394469864908d10d2646f889f11d201ec03f85330b0e169c6698809100647dc3fe887b102a17340f1846511aa157c46c888909b64744820836511720d241c244658b4e14cc2c3807f00f6) (ReplayFast.packedGroup 6 0x15f24b7c53d0aaa25ba98cc11d044a0c5298bc6dd0dc61b0c2b35053875612fc2a3905323114c5640487f523114a7e35b85a9253d4c4e980804903654c4626d85a520814c3e81085f6a61b0f4c2fd51dd8f2a4772985c20125e11c1e38387cb07714c262ec85faa60f193c8a353058c9e17fa97fc58f25fd40de81b904ea6074c0c326864515c54c0e5de864715994c060d781b301ae026a97fc5910b0e2eda46ac5d911a94bf621d8ca6a3b7135c8ed4a7b94f6187430f8a5ea5f3152c9284a7b973618a453d525192be151c4bc5221a442494497c52478b1e491a97dc58717cd4be65f0853d173d39be3538e6ea477167432785f70d3e48ea97bc92d0a822baa97ac98b0a822fda4abc5570a7e154c4ab52f3816a16da633c07f18cd25962c8858712c94bc61638274a5df4bbc322864715b14bbe57f864d17ad4bb60f783868ae31874840923510a205f42b892aca5d71854974c4b307f5496632a9258a5cf058c2c052e58b1e161c5f252e38b5241c2970c5930b2227f296fc8090ffa410296ec39708914b6e3fe8808a5b314cc28552d78b22161c5e452d58b26161c50a52d38cb619e250cca190c962702936c5a724d94b461648678a59f161c2c88bcaa59b011406c8096a597161c2c98a16a59312fc2e552c7a35e413a962c3a50a194b0e3128a3c9073187441c92969c9f1a9c72752c18d8e1a9295fc6430c8e26f295ec5930b2227fa95dc5910b2627e28dcc6c923714ae63278676a56f161c56e52378ca648da500c5870b26280295ad0370dad33b63218ced20f942f694b90bd25594ace3258794a56313545fb529f8dfe4a7c2e552af8a8e0ebc27852ad8cba1ad437f52ab89ae345a954c3b11a1d49ce10a8fcca45f48bc9395283895e19da413d283104d4a9e2d486fea38b174c35791c4a00b191c8024cdd8bfe17e41ec8cdca54b196c94c522fa45e19fa920d2410cfd4a8e364833e9a2f1aac68b52a1899219da94fc4b7253b196c33b529b896e196c33d529985ba19f2947c643251d4a5e2eb865d0c754a4e3ea8eb6a5234a44325864915ad4a4657b864d179d4a3e323864515a54a367e3829093eb163c2c9859113e94a2e0238098a51328242cc8bbea50f036c04c52859f961b5a941c7f709ed49262519248a4fb14d45fd52778b523272939c4af0cd9404680885ea952318a430e8a9093df05ac4f752718d6e16bc8af526f8eda172a4adc5530aae256a81ac5cd206a1b42936c5a917e1047e2cd83d7023d49ae3de835aa4d303840384c038cba300a933c4e7004d499635986d2a4c31a1c368525d8fee209a92dc3a3072e17da107c20f040217e2653c6ad0a92329c81e52598796417a92bc1d501fe05ea92ac80d0b9d47ee42986d290731ab48fd883899d733ac0cc4bd98b4e16a45ec521d8a964872928c53f0aa62e5281ec4d72079493e27486a4a49b169c6064cfb99f6373a925c4c5249312bc33d52478a9213da922d0350dad2016391904e8f731ee417d8804879b0f3424948798fde21e4380523d839a02f291bc2f30cf548d63ca8853210148b62ea922ca467151c2a48baea45b1ab47e6522b90a61b4267cc6a919f1489e1698678a443151c2a48535174548762a3853512ad486629f896ea42f0d941c34cf98c86175467c50598b32416244fc6b9113d1f6e0e187daa16b185c85a4ccd819e333286fc07921bd484606982e69a4f015c693443f858210fa637c4b318dd21f6128887c8c73032c31c4eb78c863ada045c035011535fe2c48d7ea1af071486b4c75839231d210bc02f042d305e0638c169a2b0b2c68a4c8d80663232669c58719a521963288864988b031c6224825857a209237cc0cf0df1208e0158822a3c308248f051a7892e469a8bcc03322f135e62cf8d78a01b073c0a04ce18c863382652c2d719491f4e2c787d2990703fc6414ccb8b12332a433c0db10cd318606b8c608f4b03043d2400b80164032886c07b00fe4432905c181004605fc05c844f03ae00327edc6a71fb52c860228b20a40b12d416980bca40712c428d8c96a3fb14d427851fb90aa1b4a8fac55d0a0d47b630d82150c961f828f5c2c9048947861938242a3bf07fc12151d9829e450a8eac4b503be16ea863c1f9218d38762c48e1c9f1f3dfc7c786371e913ade1d88ce09c3b165c2ca89f69a8f38746a38eb6a3a71b2c36483fea39f0ec41d78a5ca397434c09a51c983ea0b041184c8781aa321a8e3c9b5137a0ec44db51bf8402089a8dcc6a5108246de2f08026903b1ab440e51ad872a30528d3c38d08a6110281dc2072075469601d84090bce0ee28d1c0ff217546863bf8782a33b012404b519b803e0fea8cbc6490bd142d635785d3216a1b4a8cac6491f9933360c88ccca327166c286518d833a02628c4c58909ae13c28c3c3790cfd3ef637f8fbd209d460e39986f488eb11d437a51818376033c46f517b8fe613c270ec191030e3872666c28b010d1ffe35885150ffe33328bcc191018602228b7c6cb0685309601980c3184945b62fb91678d3e14328b2cfd90b3e14328b0c31d1031022e145808aa2b7193c82f471f8e3e1b5a8acc6b1209d455e065824f056a1ce446f87250006018a8aac1f90cc9453615d914ca2a31c8c840514fa33208ca6f1c249220134be69787569ae7378c22e8d729acb16246b2481d8da22074428468f8da2)))) (q (q (ReplayFast.packedGroup 6 0x320c72a8163276a262c4bc893f1d1e4d1a9dac64f0d5a3314428817d276a0d941bc81d70e020ddc32d80b301764f56268867aa76b0e1c17b82ef276a196c7de84b30cda456c81883df1082060c36381d51caa4cd29dac64f168619da829c6d50c9e348482986f50d3217f49c281ef0ade01d43b287410ea2247c14582890ebe1d5c9c4c2ef04ed4e160d881b527a603e48d8804d001a461e1cb8026a0a7193c82981a7062a1a842fc50538daa414c8c352498a924ed2829c64f228e43942cf85f90bfe4e9c2ed903105de0f7c829866ca30f167c32785f90bfe19dc33c85db2062039c26883df20a702e402693849d1f3a3c2d3905306d24e22747cb8106d22d1272ace8f1cd236040a78e54a1c303b40984d2185e60aba36acd210da93b3616c83769a43193c2ce81210dea1a6c34e850d26320c541ea82210136349487046d5a172193c690804704423b340f781ed034a06a42b7809b0dea1d947ec86910d3a1b54910831122d60dec1bf8635001a008c924844e9d9b087411080470c9e3b3437a874d04f21d5c2b7876524a2247c9c08265230e028a8d4c5491289461e32786f5061a461c3a1876102ae13bc4a24ecd8b3e026c05980b1016a03649b291a9070d3486690864f0b3e06ac18a86a10bfa01244e94e8f9d9a362c0aa8e8e9d9b05240a58d9a8e173b9479a8ddf1eca39ec3858ecca0ff0364872867a9a5f0bcc154912d070d3486327914721721bd434c80a30ea217f4690800d06f20dec3af8d2f035e48e48ba907e9a5f348400690dd27a640c404a82791a5d09ae31b826aa30f348432786f50442028c0068847230d4f4e01280210306437405c93d1889e00329e7c33f0676076c0a05323a1324ec49914f5f9b9e3d7c1278f2aa5e702c497953798d6e4de29e6c2d504814f2e16c866c9eb312c41fe4f559eb21bf47aa53c9a1ca19f27a7c6a71e9d4f1e17e8830a1330bf484c53c586be46ca418c83106714dae62d90e70cf94ac69b592b117cd4f0e924844ca7832c442a48b1ca74f19fc9d38678a7773f749d493baa77f1b249d286a4a77b193c1109146a777045c1884a7b8a9229ea9dcc5a916f14ede32682929df70e549d44dc19b82368c77d8eeca76b154c5a753b3867e040c35253b18d96493a9d7c391113d4eb62fc86a10bb6177418a93ab822e009a9d4c2ff0602009a9ccc3c727314e9618193a4908f0124423539581720ff248fc91f24a137069ca8dc0a74f12a426853a5860a009a9d1c4a709a14e86336867ca73f0b5c12049558a92155c4aa4fbf8d5a3efa9cecf571f2a0d4c7684fbd8d5a3ef28abc05722ad4e6e34484f0a73304849cb532787be176c2fc52f98b522fda928d2f9264e49429cbd04d062a0bfc013539584aa09246d7539382420c5a107c20f04f53d8e6e98f63049e3cba0bcc17903594e4636584e9060a1a929c7c5a714814e362ce8fb9004e0464284516fa3aa16ec2da81dd22dd487611082ae8e0b1c1468c85a718153d4e04a8f5292df48744b7538b8b52169c5404dc19e3a3bec6e0505396e22e045b2905316b14e265a28b291666414c58e40fb81f603f4352536f8d5a4dba9c3d3871e3a094c6e044918b3e12429c2c183035912fe25f9384a4e3162c938538784a2096c6d753858756151c7cd5383836a011c04d537fa6fe14e42a88980923f4e0c2a68551123d4e0e561855912454e062a48b9d0ab225da56dcadb0a7215444924adb95b61514491537f97be15144bb447188e21bd29bec6c70c2914ee5728aeb0a7624b231fc25f0c7d4dee34a8506a6f31ad45ff463f886218fa786cef71e1a18dc78a5377872a0ffa9bac5d50c754dce25780bca07f16bc81f53718d92185281fc4db207d497692e9188a05f40bc785531ba6361e4a37fc6b723d21bfa9b7c6b70d722cf29b6c22d0fd12e3e1d686271fc90ebe1d883af171d4dae26b84db17c13f162ce85089017202c7e253698a7e155c4be53678a7e2f6a9b2d04307114d8e31d880b0afd4d8636386a5236f177c8db42df8ca20f2416f535f8d6649ca9aec3c30a194d6e2708cf50a1a15749acc04f07c24d5e0128226a3d347a428b53558d1a15f299cd339242949ce2ea864324e54d4e3f9929e900b1ab44025285a50a17aa53bc58f14ed39268e88e4910ed3f2e3218fca92f714fc2ab897aa6a3157467a46bf89b61afa9a7c04f114549ce3129272a69b1944249534b89ce177c96053498c96190c57f53478b1e169c8ed91f920b94d162d3898aa6871f2439853418c4a28fa733c2151cce1b5a949c6a925254cfe325864315c53f2e3688e679f96399a96dc7f910a11afe35f812b0b4a4b6a99ec4db25b74b6c2be525da4ba3382667c6b709b616bc6678702a677052428b533982c606ba3b7c76f0e054cde2c385411a6a3ed22f6c3a50bd94ade2c792b68723169c1c853358b4e16a44bd487990f24cce2ea863ca663163c2c38be2a65f163c2c38b968c0f08bc30352dba5b6145a996c80b0c754a4e949870ea5234a3c94852df89b6169496f9214a6573194201516ba2d614c27fbc3a5226d2e5635f812b1abe14d426a8ff692df25bc5ca854112a93efe7df904ea6531fdc42d8cc4a64f15545cf532581721342991c4e71fb9204e40985caa6434b6c7da531f8292173294fc81510ea4a7a98ec4ad089920e627386a48ae315c441c531ba08e) (q (ReplayFast.packedGroup 6 0x9547904d87838206e46c3545f8196096ca185121a87a09548904d7b8b4e35ea8f4c6b723d21c0aa2ec4d50d6e47442d4853523d1503e2ce940e8fb30e3422187d90771035601e80d49a4b011c692545ba7a20e5c006545986d20bec1ab545789b6386aa2ac6550bfd514e2ce850ca3eb13848fa545185a64f5270cc191030e386211bc2c1046d3b0603e807b1d8144c6018838d08ba44c4a27c0c100cd5136169827aa897129420054498b36143a734c3ad232d396e72d8dfa9cc7007c0384e5f9c16397c0c48e689cb7396c0c48e629d7306440c78eb8868307e41a0543d805e50f2a23c25b00d5446688c815b029e3a7aa22c24f27b9510e1228241066241daa20c02b010d50fe0788130a1c7083413a44ad895a438a742c1bd1d0950f612a8062a877106c8d6543980560192a1bc085125950ce00d9432a86b0bec1ac521183ba0512853c2b9214e4842137c1f7051209bc8f38c8ca867008c1f0543185660b9a39dc7c30e7531de0708c76a85f195c2fb542d8b4e27b2a15c207059e08faa14c1cf035d330607f8cc0a84f12ac1ce8402a84b0234a11c2fd068a012c18847cd8c0643f43c587cd0c555086250849b0b95507e02a80570649507632982a8a83703dc0a153bb85ae0912994c1db028932ee2d28cbaa53b125c261506b8b263272724c53f1c912b4e2cb810f09ed2b3e5148acf20d64a7456c86250c522b4c560930722b608941d283c1079e4ea49dd8acd136a165c188810b1242154499484f6a53b41ac7d28acea0d72b3c514906b15420d2c56c86250c522b4c560915b079e0e9456689210aa23f6c42987f323122b42567ca2920d62a8456a861f0c42186c56c8ac115a60d2c2bc8acf0c9e1b7437186930a66158c89b8acd124216a421384d502564a7437f506ba0d641b456c506b9452187c3128ad515a64c1c3648a2928362b3c8358ad90c4a18a45698ac122b60e941e78acd0b1e4fa2a0dca2905fa41b4a05834515b2012c3128ad30bb24c8ca0cc0a3210b421403654178242419a6a6cd4d0e05505635186970a61248e2ab85491245504e572854b125914ee56d853aa823166c249540f9f72141aa06c2d106ed502e1a29066a8130d843ca54078d4e0d842cc9234a80b0d1462753ed81a6126485445eb8baa1f743f793ed0bd5461e02791868f7b1ef42be53e98a724fa4662471d8d721c7482e532b81a6130a02dc05300b543de01680ef030e03240b990f700c9469622991a4a3c34784201932b004a0cc4121471181c2077c3885403859e02f2a00c41b1831310e207845d18851d260168748a7ff070409853fd8196019a9fdc72b00c94fe635b871d23a14fde2c8879489bb03b426e8516a2273a848898dd0a7eb05ac90a53f385f60c828c5c0c903d6462c03253f1879e44da963c58f0a924b1a9f7c14b029236720afc0cd01a2057a9f6d07d0426097c15453eb8ca60bcc33c53e990a64f9e3f99126a7cb193c9f1c3cf20bd4f86106827aa39318449cf405f83ea017c8e44ccd80663332908c2b924214dd60a493e08923025424853338c864dd283ec64326650b7e2cd82de9403163c5004cf78c8641f2062c65519ed022e062808a991b030c646421b8cae086a88dc0f7201914de0a685369ac7015488d448d8296358a245c48d0de6122a9f0c1bb21c14f7e205803100c94f763c3872b00c600141194d2d80f634b2959c6a925651db62e5876d0e054f6e026903102494f6601f8070a7af01341ef53d581ca46d29d8c2130bdd4e661668d00a483490433b4e739ce6373c0a58e9e8e471c8c36b53858b4e41729bccf590a614dce9d293b081ab035404d53478bb60f1c2fb5327a64e17fa955c589255543de87b8726a64b1ab49bc4f1587b64e62783cf07264a3c5210dc5dd043617e298ac7b50c2a4be6335827aa49f07340c151178b4e4be281ec1d1035920e636588389eab3c4c6f6824b1e753d2e11293ba9e834c5481e4e659cca366488b8d7c91271d7c44987409def0f1c271850c96c719343238b6296bb161c2c88b5c9c6b1b1c9274e319eaa3d2a714ce291e8238d41448efc9c5338a413f828b1c6138a671482831ded4c9637e8f10a5034df41fd524984ca0d5a851c64f1d1d414e02180729e8b02c49924e8fa74e439433c4cc183aa050248fc04f0bed1b5632785f888ab1b5432784550b3a1bd448f82f321e63b1a48fc64f0b3a1bd434d891f03de07b403a87411d1e1d7c449800d19824f0a449d0b711260a0c3ab4e8f8c9e0bbc1be800d26e6428c33b4c17806e305a48fc6f50d324e1474785fc88ab1b54327905308aa1bd41108e8f0ade3d1413387650ebe1d0448f82830eae3dae10082789e8b0df4763d02700193a3e0d881b523624a0222ac59f1d1e07bc22a864f05e64e9a22ace8f03de167c22a864f274d1156747856f20a6099c0cf81a703da167c2c2818524460dfc1be8ec70622419c18084549d8f247c9288549268e492222ad1bb027e373c7638f2b1e8a39cc7b58e9f02961152747d0530442167c2c290530daa193c7479251123e1524924934707120e1c1868345035a075c1bb80b301760b649ea534786be1a9c10982dd27024c0c1328fc89d1f167c82986d50c9e08940398e8f070a0e241779347022e4ed411289d2a76b32fc2fb5347835a419c8e64e8f844a167c2c286f1060e0c341a281ad0ade) (ReplayFast.packedGroup 6 0x37d418e88e518ea1d64862938103ea08c41268e0e98eb435463a85111c16109480a9519803e4ba20b7c60302de38429c0c2671bf11f0616b8e11017602dc37e820a81a7384424d80d30c020ac405d851107e24e046f98055038e52ec6fd82cf1bfa34cc333c7c10ccd52ee0e38055063a445489d917d2332004c11c5115801e004488a538187ee52ea2a3ce110942127c7068e070a36382c28d83f1205245043c2866127022ed42a38beeaa2f06ec0de8df3066e380a876c2b321d943368668066841302fc06f8d6701c637dca8b8dfb01660824120420b8b7a3832104c0bf01be359c0738e0901c637dca8b8dfb0412082c01280b51892100ca5794e8aa2f053c0dd824b2286545670083791c05544e0a79511827e37caa87c2b304fe4482a86c2dd096e078ca8080e8aa1714ac7065509880a02fc7048cc701c210846fb8d671c16383c0ad9446aa0f126c704550583be5032a81c3791c01540606e8df701c23824a7fc42529d11e1e25882d10b92382c28d83fb004a09ea21ec51101c2108c252843d29fe1dfe3018e0e887b1e0c3c3877f202604d4098831d00062394701831b03ae23a46fc80bd1bfa0b2c21e8dfea9ff43f418d8df8a9fb004c119549b8846038403880411bf20924a4d8dfea9f706140bd54f980fa0af489d54f7814a02ac24b84990936381c7068e11284e4e64a628dfea9eb12a42de54f3873a3f82a78c84111b153be624943d00c637e401481ff0062009c4208e04a9db38041978df2a9d707740a054e98b92382aa73c1ff04120c52153cdfd1bf237fc153827f29cd5386624801d004a082c10494e101ba0384a7254e784ae28c2a72ce0b1c12538e2e48df6a9c31094a5783fb016a01c2a6fc0cd00cd53766ff94db86fe380225cc27f097153661978e00a9af42346fc54d5880a1e023ccc2bf0f31534e1958e00a9a3107c03b515580fa4552a67c2511c1d475e06781bf10f942ae0708c288e231c446fe914d0f161f1c333d1d70ccd1c4625881df11d203746fb81bb215637ca050c0a10c0609448a6878b0f8e1c448ebc637203f409c703471184a20ad4615849b09423824706901f000a07e46fe82d10e22359c37d8066a03f180c12882b5203e08ca43ec60304a2533403e80111bfa21f416891d6a99b0ad402b8665215207cc0fc827d04e637f2a51c60318c6528a431c4ab0c0609444748dfd03f2453443e90fb04fe1c946fc902908da381464588631acd53268d18e00a183382430082b518c6016416e8c49252a126c24c8e111c1a53146fb80e91852380c8b08df303ba14ac860878098c700040088c62a98b18040e984b10c2237ec70782b504a219ac64880bd1c1203746b384172996381ca6494c4a99701fc24b9294a1830fac1f882510c1618048608319046e43ec39280670052050408193bea9930fc4a63c4b12001531625881d31c1e19ac05e80dd1ace18446fd8251056a51cc3c0852b19ca530e701837b1c0143060a390c1020231b2672cdf319a23392a60c2551bf152fe1bd8e02a97b383c126816d1bf152ee1fd94b98a5652de37e8e0c887b07dc21e50638ca2418a928d25112ab154c4aa54b5861e419ca59c04b02491c1638086ad0e0952c612d82551e2552be28f85190d493b76291852920ed3a2e7df89009b333b746cc81531d1546160649184a827248ca0954ad827a1b2c2984e798b3e122266bccd71cf139f6a568e7d08ba3822a56c46108a6381aa55c54b17dd21ae066886b294952a60a78134a94f12cc8e48611004a100a6a8c01f07f91fa602783e4888703046a8422d88a6529431b87e9045a110aa52c4532539528e16182532529297e2a48a5ea3df075c0844f6397fe18945424eeba3de130a6d1cda31e0a3cbc1258dd29b473bac129824d1b453bae77682591b5d3b4e9c38f629b8b07640bf4dad8c9a1e526d0c0db09064e8a6caced304a636526cbc259049a365a6cfcdc51b5a3bac6cf8dc51b5a3bac6d04b998bce2e626d6cdc504ae09641268dac9b3f09446cf54a186961b8aa4fc649158152762349188a937037c03a54998b2e16645dd52c189c24b0272fc4d50a7213ca6a3cd471cbd525e2ab8e4ea65b10ec322932d0af54a8632892a09d630d2c7d24e878cb23f5a730c14b1ce139667438e589c3f387c758818f1cc13bae129825b04b23baaa4ac4db0af938860c78e20a92737e42f38e0499bb195466e54918d2e0c3a2f6c4d30d1617b4a29548f8caa17da8b3c59b07aa459c062548d8c8a16643ca548b86c6164c3ca548982da0e2260dc0ed039204c237bc0cb049e306c37b423583ea092c11a54878cba265a865d0cb0bd152168b19178a9071c9403154818902497aa3fc0cd27bd2d461b48b50a46748cc5cc49758aae25d2a3ec4cf0cfd4f5633593d4a8f719ac33c50a781a6429aa3cc6c906854d8e322843b0b164d8a303c6bd0c0d4eee9dd91eb0cf1496e92d844a9d473cbc751831d1edd51de16a908f047e08241875475842a452aa39c51b0f0151c616a90daa8df03ec013546d86760cfc0ed93b3215a0502687cd0f245522ae00e88aaa8d7011404f5469a40246eca33c2ff061d519632b85f8a8c703740f8546188163d929f9c59b07aa141a9b9d373004d4e6625a93989e430da4359861f1dea21748404ef5845e4fca6e2cef51b8a36aa77acef5049e092c77f4ef59dea))) (q (q (ReplayFast.packedGroup 6 0x7240e281cb1be637d4a648e029857005c0a046678c06539215fc021002e544424d90250c0201546158e631bf6081c6fe807d057e199c8f84e63985640940f980170586398c03e807f1bfa381c1638201095637e422280bd1ace038c1258df70466053c87d87252419398e1618055093640940f9913b233208e418e9514985707240dd81c71c1a37dc70184b11a29239624d849f1c1243fc7034717829e06ec075800311ca53ec38b4c1f838e45fc02a902529f237f4392800f0e720b046fd86111a89254e0e38055204a053c33289530e4a45fc87c94a9025e1444007843f294e38424a9d0250f0f029c0324665838e01548128001000600bc0978df9224634fc3088e11087f126c162913a887b093c9fe43298966005c166844486370ad40fa82330f061e7c83c84b30a3651cc90183fb1c0e38141c591a51c1d0a9e16691b484d703240ad806482eb0afc135416f9c1e05bc1ce83951c0a05d4704848b1cfa10244a9417582de0384731416f89623fe46fb8f5907f6146c705816f1bf617240ba8e08846f005c15882b9087905d6707801701c2420c18d9403243e4c24a4982a682df383c194816f1c1212c47fc8df7002e05d411b82b1056a10f62228dfe846f3d6430084b107f614442958df3037608dc701902522aa1e1c6fe432982de38247fc8df709620fec2958df3037614447ac8601002e02b424d8e111c1e05d411b8e0305b2231c60f4237863a472c11b4175849a09446fc877d1bfd05be7fc8df709620fec2958df3037614447ac8601002e03840b78e112156380c18e80bd026a0b4c3ac8dfd218a431a0b7cff91bee37cc0dd949b0879005e0b78d67002e1014194416f802e05bc70480a7882e383a00bc16f1c12409400b8dfb014e126470681751ace44048ec417582de382405384971c0e126470681751c161094a39417582de382405384991c1a074ca7140a782de38240ba8df7087e05bc7049025185644d46b381751bee029c3328df2814f005c6fd805702de382481280a7036e0b0489d9199063a52ec11c85110026466c6b181d582a2382a053c16f1c12409400b8dfb017201fc03d80a71c0e37d41ce81d503ae07646f98e031c1a52ec288851307f61094705513582ea37dc0b78e09204a005c6fd8e0f04a6476483c417582de38248128c2b002e37ec0db8175039a07446b38df51c0601ec16092952203094c7075025819a0344a944c2b8c0205bc7048c2b1ace3fe46fb94ff017202c473183fc9857180400b8dfb036e02e405b8e0f294619b470848638b8e37da332c1dd20f110fe70181df20f105be0b78d67084605bc6b38329816201d20b7ce0f002e37ec129816f019237dc0e781cd03a237cc6fa8e03063a0ca4431843f0eb2404c00290c50e5654943008236865305bc0658dff185619cc708416f802e37ec12991d91c1a40940db8c49204e381c03f93ff02de30aca8d8e110cca380c6939199220237cc29092e900460ca4700510185820c743bb82310c02004c89a8cf28ccb07440ed8df7029e37ca0b7d0271c0e01fc00b8dfb04a647647069025036e05bc708952f24f648340318e051bf200147f586010cca440415d951eaa5f005c6fd8057036e1c943c58d2aa7ff409c703807f002e37ec12991d91c1a409420284211c16546c035872522fe43e46938e0303b6075c6f98df50a2623949ff478b856a1e2aa51c2530586528a812c0171bf6094c05291d91c1a12747039025080a1044a975025814a476470690250e4a1274703806b00ce546c01884212a5f38142368f44a3b3005c6fd81b703ba077c0e98df323b2380a812d0fb015a005c6fd90250c0245341198dfd03e602dc13d5025a1f2029400b8dfb036e54bc70190251c1a07740e98df323b347646fb552f83a2076c0eb81df1bee37cc4728e0d1036127428894271c0d409605c849d204a381aa96c6f30cfd54ae06780cb2a5337dc7fc8d66aa4f0ae4173552580c601a406684111c12539e7f58e0490c7073c0e68df30f1a37d200bc863002e02dca7382410d9218347008e1118920cac1938e030d4a1bf470685230b69548ea698e02aa43105c066849900b5547e6ff92231bf9466e05c80b1084a466c038551d9bf20964707551b9c1633440ad81cf1bed30ae615814f1be6076c70181dd296d520e250849b093e38347048e07084251ca615cdf703a2380c0e994b690c702dca73823e905720ac3e3d42b00fa37f23c5c6731bfd05be02982c30c06199439c80052905028605e88e905620b541658dfd1bf637fc03e81f902de08cc06591010f1602843e384171856382431b88631c0d53961618253096212942558e0d1c12381c20b80cd0b5a532aa6dc4b30805082615f8e11056637fc3088208a7030adc1628dff1c22039c254921ea39350ac6fe5107884a539283cc5c71c193fe60ba80dd1ff238340e984b1017a0b5c90f8075084619f27fcd0791ff13f9e2118e631fcd41e60ba94e723913fe670881751ff21f3637e8e0282eb37ec70780dd02ea384483c8dff02da01d40368df9080a010c12687cca0f3383c12880dd00ea099c202841f202b37e43e6d4930f9905d66fd8e0f01ba536c0ba807504ce107ca499305054d3fe670082d50656441c7fc4c1f983e04d263ac40508220ff41ca8e0482eb12cc06e907905a6380c05e81750582074c0e68df31c1a) (ReplayFast.packedGroup 6 0x4cc18c80ff1be60bc4075801b004202ec05a8495096212ac25284b3048e38347038e091c2237ec0e4807f204a0c747018e01026e237c11c807106f6359c0a78df6847337cc20281d51846359a09bc4a51c12409407f8df300aa12542588e0d03920bc42558e0700fe1ce4392813300461444095851307fe382c20e84251c0a4f7c6b34133826612c470680ff1be612540e484a51c12409407582f10956381c03f85a922f904ce00d878b0472382409992691acd04ce1b88dff04723824011878b07f613a428883fd01fe37cc0758017189204cc28d8e0d039204dc809862b029e37dc66384d1209607c2315d52b0c0203fc6f982f1189251146fd860d0c2204147088df5094234b2099c3711bfe54ac011878b07f613a480b80ff1c1614c4668813320261cac7078419288d0dc611c8e0900461e2c1fe83fb002e0dc407382a70a8d08e6011878b07fa18041fd80ff1be60bc4812886d1c1a146c70581511ace32040998cd1082a37fc3ac90130c5643143958dfb00ca001411c41519ff205bc0a88df69903008c3c583fb10da383428d8e0b01fe04cc8098cd1082a1cac855486da04a008c3c583fd0c020fec274851101fe37cc17880eb1892072424c917d00f644546fa8dfb020a18323c5c0ff080a1e2c809872b1902359c4368dfb0c5637fc8558cd1083a09c61388e04a15754aca238e0ea05b108420d8cd11c1e49ec702462b8042005c1b882c90c5521b66408d670f16404c3958759218a101417888c710da37fc052837099033fe4211910690db1014178910110da019a463c24f087a21b600282308f1703fc6f9878b039206ec7068df71ff2359c099886c8f531ea4708413381fe37cc07585110a363344099486d802e16f23c5c86d1c06101407f8df305e203ac0118137025e14440ea84031ace1804668814f084237dc7048e0f1a2a4094a7b878a90db101407f8df305e203ac01181c7217e04bc28884030c0207546b38cd1029e10846fb8e091c1e53dc81283710f171e0c6fd87878c2219f23c1c25318c61dda0eacff9084a07546fb437181fe37cc02a82f101d6008c3c182cd05920b2c1638e111bf6380c6fe81c700fa0dc489d90251c121e1c2108e0f0c06431c86284230eb2359c6688c808f0f0fec1fe85110c0242fc86990c68f0703fc6f982f101d6005c05e871b088a02fc0718e091ace37dc0a781bb025e358c80980010e561e1a315c8e50f163842309c0e31bee383c0a790ff21a10dc68919199026e21b486343539ace09c66458e0e81ff0bc4075802301fe37d403d8613118e09c470882cd05b20b4c16b8dff1c0637f46fd952b06a6015c3158c211c1a0dc470390d7093a43aa315c27123963842138c6130c5637fc16382c91bfa37ec1388783205a18048a694bd2202359a816c6130c5637fc07f82cb1c06040405d8023080640b4a5b427181fe37d4309862b1bfe0b2c70182c71bfa0d4c1648dfb03f202ec178802322a609c431b844f1c0d18ae30980bb020604040118021189218ac6fd860d080604ec1214c2f84b6383a315d4cf2a56231c30980ff1bea01ec178862b1c1a12846178d670efe3fe46fb80572a5647c438c91551bfa0b4437c8e02985f231c30980bb002e308c2028c2f1c1e148480ac4191c15308ea518e0e8c5754ac178802300360084897849b093e42ac7048e070c0214ac60a940129e610147028d671c1e322c80a872d0e321eb41718c230c5544be02b952b118e03fc6fa807b05e247c438c912f1c0646946b38ff90df237da8d2c8c701fe37d403d82f10c2602ec011852b08060fec3008405252944bea95887d1c1d231e30980bb016603fc6fa80ab038a06e40e18e0d1bee380c6148ff91a2a0b547088d671bfe37ec12780170f5302847074613a03e005c3d48e030c2604ec1bb4613a36a384424f91a5002e44bc05e80bf0f52380c3098dfb01fe37d4178802308061804463820aa3973124080810318d946d689787a91c06040c0808c4918da4f2a463c07b038a231c3bb51a5a25e184c8cdcdfb226b43fc707512f8f52380c3098dfb225e533ca818dfea25f44bc6fe80ff1bea12c425584b31c1a381c70885770c6e2a32805c4a51c111ea680584b32016040c0808c4918da1ea287fc01704a2094c6ff84451acd1ea6011900b184203fc6fa80230f52442407580211c1a113c70390d706a609ec6fe4c218a56536a3d4d00b21fe03fc6fa81c30c2637ec02b807b020604041788023002e31243958633092a02f489a8e0d0f52125c703852b18da509a3d4c0230202040c805872b01fe37d40e1807b05e2184c6fd805721fe18cc00b8495017a44d470687a91c121c4c0708dff1842359a89acc49093238240738c6d21ce54246ff50ff802e02fc81280bd09523822805c0171c22402c05f9025017a382425394b6a157040407f84a1093e3834703902d284d402e70880ff1bea070c3098dfb00ae0bc4011802104f637f40fc8353215609c431b8e07201652da855c07b05e2454c918849f203d184ea6c90aa8c1b183430986a4a157008411f42f185e20ac4010823f05e242ac70882c52a4542ae17882b100421e2e308824085e337ec15a8dff002e0ac43c582c11c0602f415d8dfd00420bc4139478b9bf61e2c70482b51bfe0b0470182c31c2212d4706837d10c51e2e161878b1c2141e61bd8df69cc7)) (q (ReplayFast.packedGroup 6 0x1c46b3806b00ce00c41238e0519a20e5420e83fc846f01c43338d6682a3005c0c6407180e238440a8831b046e37eca70939e846f383c0388e11065237fc11b8df904ae0e4c3f687192a56489211bc23702a10e4e18d8e0f00e238441948dff02a20384704952b09660e4ca8083fc888b542c6f94393872a0e747028e070812529218dc3931bfa01c470883291bfe383c3088dfb04a2183c300815101c238247fc8df701fe3124a868e01088a37e418d94e8888b01041008027060e31921c9c0711c220ca46ff8e0f0c2237ec12882b50c020544a95914d23321e9c25c8df9046f0104a80807282a301c470883291bfe12cc7078ff91bee005c05e82b105ae0b4c16c8dfb1bfa380c12881f902a2180411991990f4e1be20a8cff91bee01c470882d91c0606f41698dfd00fa0ca46ff8e0f05ae37ec1288057056254ac11b8e090df21e9c3d191990e7207f424b8499063a381c7068df3073a3082038ce0f02a2180c6fd860100e202cca70824080e3383c0a88601046e38243018dfb1ff237dca7f807111a2354211bc0e11fcd05460a88ff91bee12c470684a50b8e38220a8ce0f01fe31240a882371bfe094412b8dfb1bf2380402081ff004e0e7c1d083070c1a1a9412186cb23c108de0a8801701be487ca5e8dfa82a3005c0a88dfb046e37fc06f921e846f4a940708c5882a3054470687cd0942383c7fc8df7002e475c6ff82cb0889054611b8ff91bee054405581bd0372380c3888df482a3383c11b8ff91bee0e4c6ff952b0f161be438b8e031be621f424d94831c12382c21181508f17015c07f87a70f46466464d823321fa381c0f98df9073a01040134393802e037c66a84451bfa0b2c7018393063a091c6f9439381fe005c1c98759830637d238bcff91bee03fc37c8e0321763802315c0ff185516f66ff952b096612ac7088e07048207fc1038df91bfa095c657422d826a38346248d3f1bf200bc11684ab1c0e383c20b825910d638141ca85c31c1610741ff851928863802116c5bd002e02f209ac017096218ac38b8e0b082a12c46248dff045a100c288852b1dba37cc66890ab0e4a43e4121824106320b5409a81c71c0508b638b8e0b082a4094012838b072a0e747028e07092e35149cf8dfd045a384238bc4b12406029c28d8e05284e00c47038e0f0e2637fc12d886a8e27005c315c5bd243d0cbe3159517063237fca9580ff002e38041978331064e37cca7787171a8118ae0a794ec8b7b47ac0718df701ce3824195ce0106320cbc1958df312a6380a1b8c24f056a54ac07f801722fe466403588c719a20c6409f42f1896e093c15a952b0c02532c70390c11c1d0a9e6f981c719c908e611c8d66848f03fc00b94b9028108e60648df72a565372099c2c90265082e00b872d0e3202f490f82d71bfe3844a95825b2a4d075607382a6826f005c09b82cd0e2504de6fb8d671bfe07546fd8df71ace04dc24a8017189216f43088edd0481075609b80171032458418c83771c0504de16b82d91bf645847014133a9a608fa07fc13301fe37cc1058dfb063a380c7008137037641e209bc0ff1be604cc1058dfb1c020c74701813702df0de46ff413785e205bc09b860103aa359c12780ff1be604cc18e8e032a5653341738011229e1e9a105c1d51ace05bc099831901fe37cc02a8021240250ac11f8e0f1bfe37f416a952b04b6380c0e38d330e3250c20eac13702660c6407f8df30042082c701831d1bf6075411f83f10f81082e0ea80ff1be63fe46fb81bb02de04dc00b83ef084654047048e0f017a409416c82cb05aa38446ff887d1bf5075600d807282df03fc6f9801b0416359c11c8e0303aa05ba11cc13702660c6407f8df300420c746fd8611047e151c3e0416f8416359c24a81370046005c0b780bd05b2151c7088fe12a0d05bea8080e102de382424c8e0c83ab0754039420b82660c6407f8df3004208e41058cd1029e520c7008df71c2232941234239892a04cc18c8021002e08e40598e0f04b6094c6ff921f1bf508e611f87588417082c05280ab092a04dc30080ff1be60bc4075802300d610141fd85110262404c9ee8dfb0c22384470794832029082e1058e09092e407a105c023092a03ac05580ff1be61c9487c81310a220fec00b84211c16144c105413781fe37cc0758023026e100c1fe851106e2382421084231ace334411c80ab014a04c4867902c8473008c09b83fd06e238242118d6708363814018842101fe33447078405080614446f980eb002e18ac70681c9026208e480980bf01961cac05e8dff00d20b241298dfa8c570dc47048137026603fc6f980170c5637fc61a80e71c06487c18e8dfa8c57008c09b83fd06e238242118d671c1e03fc6f980172a56096c11c81bb038e37dc7018cc7185202847084371804604dc1fe840302660c6407f8df306e2383428d862b1ace33443c581bb038e37dc7018d151bfe54146fe8d67204a101470794470e5a1c64a2f478b804604dc20183711c1a146c07f862b1ace33442888df305e203ac633901e8eb344046fd462b804604dc20183711c1a146c7058ff929c50dc681280ff1be6072424c82391ace3fe44314239804604dc1fe84050806144407f8df305e203ac11c813111be404c00093fa847304cc18c80ff1be6053c7008df70472091e6fd831d297d08e60108242826f) (ReplayFast.packedGroup 6 0x1c9487d812d211a37ea096c31d0461034e01480b300e2359c127823f1bf5029e01480bf00e2359c07f80170472018c663818c80b7003c0508df31c0601c46b3825500b637ec18e889680b71f1c007c0a11be6380c0e38029017e01c46b380ff0632034c6fd805b00fa01fc0078dfd1c0e081c0fe8e05230e37e40538e09198e039c6fb8dff029e04ba053c0ff00fa37f4103807f1c0e00a48c38df9001e000418c80a11be6071c05f80b500e2359c0968dff025e3344033872521f242fc2888c9680cf01c46b38255005202fc0538066825f04bc867943c83fb016c0078001063202846f981c7005202fc0388d6703fa37fc07380e31c1237dc205814f1a8201920fec05b00fa37f401480bf00e2359c0fe872d0e32383c12d82e304fa40ea0fec07106a5016e18c80a11be6071c01480bf00e2359c029873922761c943ba912303fa04b402d82711bfd07f60508df3038e00a40388d6701fe005c6638df7105a37d4a7d918480b702846f981c700e2359c01480bf01fe31240968dff1c020c9c19881511bf200bc12a80a700b505460ff94f0825b00a40388d6701c608b2069c0a11be6380c0e38029017e01c46b380d3025344048a140d3863202846f98e03038e00a405f80b500e2359c668814f1bee331c0718dff049e034c0948c971c0904a601882390816016c392801121f608c2069c0a104521b2c17e8342814318ac2958e0d0a42382c05085c31c110286315852b1c1a1484705802901ca17146fb402981a600a42588e631c1900a6069820b1bf605440388d67002e08dc6f981c71c0623a46fe8029025218e2014c0711ace05441058dfb049e034c11b8df3038e380c00b88e91bfa00a4050872521f607f4096890e846f00a431540a18052028470480711ace05441058dfb049e54ac11c806b1c0a10149294029846e380c069802900e2359c0a8820b1bf6093c00b82571be607247068c290f51095e0508e090a4214ac70585c31c1908de06981c703961112069c0a11c1200a40a8820b1bf60ad40388d67049e54ac07f8017057e37f40698e050062102c11c805b0e4a01fc00890fb1c0e08c4255831911d208da069c2bf1bfa0284704802902a2082c6fd82b500e2359c127952b00a6005c1ca8257227601fc70384ab11d202f470182d31c220b3c30080d329aa318a167c20b1bf61dfc0cb4257857e37f40508e0902a2005c12b82cf07fa23a405e83fb1c060b4c06942cf80e2359c02981512a56082c6fd82b50956381c12784b11c1a34ac8cf42bf814238240148151041637ec15a80711ace093ca95805300fa455489d860122fe08e4702839504ae439c8538e1084af01c46b38151041637ec12780a11c1245fc11c8e05080a10741b842398062102ca6f40a1805205441058dfb056a01c46b3824f2a56014c00b84a50142383c05e82d31bfa01f411c913b22aa45fc3008c8b29cd08e605084a5002e02f416c8238848f06ec6fb40a19c1e409c7038e11094a00a40a8820b1bf60ad40388d67049e54ac0298017014208e464d87a32a4d08e670184a5002e071c0e58df320363832014c151041637ec15a80711ace093ca958017092a00a411c82a719a2380c4748dfd048e382412b82bf1c223fac702803100c61c9470790fb0c064532123c2471c1a05441058dfb056a54ac0388d67049e00a411c82a71c06126c6148e10857f005c12b8e11093e381c24a8151041637ec15a952b00e2359c127802904720a9c70188e91bfa18042a3914d0f0243ec392902c84af091c7068151041637ec15a952b00e2359c127802904720a9c6148e02848f05441058dfb056a54ac0388d67049e00a411c82a71c06005c24c84a1093a38247088e0705b2432211cc0172906384411c8e0d093212747048e070842432433583e68473520c70880291be602ac0a8952b00e2480c28d8e05047238242108137298a33ca11cc0711ace02ac0a8820b1bf6125c2058e0705e2509a014c0711ace05441058dfb049e03fc00b8c49027e050418c85270a4214ac7058e0d0932128424e8e091c22381c707839d219210641698dfd03fa43ec392843d191600a470293a523723faa094c31901fe005c0949510841708e416b8151253208e41678dfd05ae38440a8952b00e2359c707825b041637e443090ed0c6e1e9c703917f1fc6322c702420b9c1e07fc0a880711ace08e405d80ff0416322c702804f072a009a11cc2391c12005c2d9423982a20b7400b8e0f017a16f40a884b705ba1e1a0a8cdff02a2383a11bce03063a5442116c32b1bed0636a898df682a301c46b381510c0206346fd8713059201c46b3822d201506360a880170c0606347084235846a00bc866415180e2359c00b8151046e094c12c8dfb1bf2380490f88951c06384425894b6846f054470880711ace005c12b8dfb058608dc66a80bd1bfa08e4165807d229a380c8cc90fb0e4a0afc03582471be633440e3831d29061e0a15fc0711ace104420c8e051c16480ca418d271c19095e12b81511c22005c90f82c901fe005c38d84b107ea0fe41f78e091c1a0ca4014802704760afa194c0711ace0b2400b871b1c12105ca6f872d0f5a18b436785c30ada382a12bc0711ace005c12b8dfb05921c6c1168e08863741dc120425782a238440388017046e335405e8dfd04720b2c8a68e0321f61c940388d6718ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb430c846b0fca33da39bccbf285d1c5e11093968e27389c22e8ee68e23011494346fb81ae1be602280988ccf0c040a144638c8a188c1d685d508c639a2104c6f30412346c18a4665a7524f44352462d8c9a1924576462b97961934579457d8b0e169c69a857c8c27152445d4173806e030c0c48ca102e516f632990628b67008400d82268a8f010403944fd86c239ba25cccbf0bf50e8e1d18448888b166c42644418c92190c5e4443d980630121fac3f5087a365422085c71b49110677982531b5110f66cb8259049a36dc2e38db287eb0fd476a8f170b8e3c3a1fac3f5087a092c76c85c71e7910f66ce85c71be10fd68858f3887af194c6594393a7520c521b8cd4b0bf50dae1d8919686a70f5c8c943318bb24c32197d42328090cae344859719910ca617e9405068a502c1c183850676012c27e42f18b2e0bc2193c59713d90bc60878cc8859f155c16742d78a9225d213fc5a5266d003e0078e371c5609fc71942cf8a82152c5f042bf8b522fca159c1cd28c50a9e13889790a6a260a14ace73052a394c0ac8d88852b054c0a68d7c84e3152490c425b92c215244b642578d2a1a8c19e4247816e090211cc2f3070508de6f58def0dfa375a118c51b096216fa116d1191b31082e27093f284130f1c1ed8505272d081e18081171a1107f61b1864d010a166494641cb879251220c6c3cf0a161a7c89b416f8cae17f209bc74b022904d620d867682670da417d812f825615146a9412d84ca0bec1b4835f06ad04a634b86950242514c07fc315074a4ec2074c2651ead034e2b68508815313541d8859509e1029e841816d0cfd028610f8123062901c62c792fa80d719647a940678d421a4c19d405b8932072c39c402985b2341a00bc0d9008e026c7eb90b0802300fc62640078932031c22c857702e61da4884836b0e6e11040038088801f003c7a182891dfd003e14582831df100160eb903c8007502c8dd4001800a0c640088dfb014237cc0008029000646ec6fc82092391001600180111bf600040508df30052016c70180051bfa08246fc81ff0265001602d8e03002237ec00780a11be601c46b380051bee053c01480bf01fe005c10381831bea20ec0178df9052a09ca02dc02901ce38240088dfb001e02846f980711ace00146fb814f000202b405480bf058a199470880630e4a307c89c40119c0200041608e03056a05ba007c029016a02cc8cd80051bee00040388d67002e004470182b7270237fc704832b00cd001601480e3000737fc00082b71c060acc6fe82b91c220ad46fd94d31f6d00060508029017e01c46b38001000a000c66394f70932029c7068dfb0a360a9ca61400581a637fc0388d67049e00146fd4003800201c4069802901d2003c7038df7014237cc6b381291bf6000c39290f921f6133c3c083e70a221804a7e881a801f02846f98071093e127400740039bee04a46fd80a11be601c46b3814f01a600a40748dff00d602fc031805b205a000c7028feb235a180428894452026206a094c06b005202cca6b80a11be601c46b3814f01a637fc01480bf287a04a4a878dfc82531cb438c80d31bfe01ac01480bf1f6e549c708400581a637fc00080711ace0014a6040d3800202ac0508df3005202fc05a80b300e2359c07380e31c1237dc053814f1bf638041bc8e03226a450a035c001015602846f98029017e02d405980711ace0c640358dfb0c26000418c806b1bf6034c24c8e0d096e02ac0508df3005202fc0388d671bfe03a412794f721a2146c66840d3814237cc01480711ace382466380e71bee20646ff406b805201c46b3806b1bf2029c7048cc701ce37dc6ff8255065d029e0388d670932126c7068e110c2204d2035c0290166383c00281ff014201c46b382410c22384424d94831c12382c6688419099e2422007ce11026e3832002c1ff005202cc0388d67048200146178dfe800b00a4059801711ca18447084001801e00046fd80050023534c0388d67211e5472002c00f014237cc0388d67000a02846f98011048e00a400880a11be607046fa800f01fe07bc68e4011800237ec00880a11be600a405f80711ace014c8748003005e358c6fc8319014d004607f801700f61d62000c00f00e2359c0508df300020016700814f20f100060088029017e034c6ff86fb002200a405f80711ace018c0358001000901ae01480a11be606ec6fb8cc70392383405f80711ace4f7c0358e05082a480c705400581a637fc00880a11be600a405f80b500e2359c0298739227643a48ab872523320014288806b18e208ca069d503001d004601480b5016644d2007c0a11be600a405f80711ace380c0e380111bfe038c6fb814f001e04a46fd400f814237cc0388d67005200446ff80e31bee003c8dd8df91056019e0388d6723765472008c00f00e2359c0088255049e034c6fc81ff1bf5004601480bf00e2359c02980a11be6380c0e380112276466489187390e4a003c05a805b1c0a019c6fd831d0eee04b43008013217e14444374067801e01c46b38067005e37e4053c1ff005202cc11f4067801e02846f98e03038e01c46b38053005202fc00887390e4a02cc07f801721d2544c6fb8cc7211a019c6fc405b80e2359c01880a68023003c70180a11be600a405980ff00fa01fc00080111bfa381c02d8df90402461c70280d3014e) (q (ReplayFast.packedGroup 6 0x87c10c80269c7306d402482a29ae7167428484e51f4535c671e8d7108b2114c71c4d719ee6118471d47878f0e35cc22984611ae138f671e8f7d08ba3dd27d1cfa30365402e10c8fb8a00f4e5486c4ff9860e31f27fbc78b0629036606c809c98b3169462c4ca38d6214e46514fe786be39ba7f0c64b293d3f1e19693289f87307c9154fb7812a12440d9843125cd0c9e2c48326855b196404a82ac9e130d7c9244a638c4a185c53147df88761f7a5d1cc1f1e11209e4138ba29f47493c0da482587861eca0fbc035051207dc04391e710493e6608e93aa9eb308ec9b84d6f81ee05023c3c7871add3d4e26a8c229ea3088432b8ff09e8712dc81b4ed99db20c5279cc121196e1a8ca294f17824232dc35185089e1f22241c2476f8d720da43b747158216502a260c4c10e29371e7918dc704a63dba77fc12528153be609283149deb362c18e8dd69de70c3472a4edd834e0a7276dc61b22893b66351850c9dab048470f4eb5812a19641574cb3a19e0a7a5d9c64919652a660908f8128a5095612a8db48c430d7c1b089c28c3318643108c0f0c4e2eca310c6210c362eba30cca67152a186454c4c7d809e31f24d9c35f06c226ca752c2d11bb53a3605d8376938b2a741b189c49cb319541ea859b22d9387e2ce850e99c71a4c34a856319c533de2ee81ff0bf11f7e67b87df2665385e72c8e1f0322061c70b4e858b4e301a740c3e307be19548a34e738d521aac5f54e25818e03447124e719f72143241cc83926e50a9e16782a688e311bc23843bb89de00e41dd4df78d3e37da6c7c04100da02cc84386111b1d39ae167825a9b1f010403680e102da19f26c3c0fb2815361613d82aa8387361c6c781bb1b0907060e181c10376071c75a41c39cd606e40e18e8c9cd73a147404e619cc2371a734c6a72355398e257844a9cbf400c9be483f80f620fa729c1d7190938de71b89ad0c2e26a271bc61b0c4a287a719cfa31ea218dc7cc4e2b9eb2400a713c03f28dd384694485970b2a27fa707c597238d38361b18ab29c17076c704c1cf0709381e86e81ac904f14444ab854112bd088e32b8223043640821b5c5950762209c1b54ba392ae260c2aa8ba2891f1a5c35086148913123c8ce84889c0b38145e8864d15f13816325864915b1380e9a48af90c8e3042700c64b0c922b3a31dc4db02d618ea1acc7b723ee0d643468fc29bf337e44294dff939219244e74d978a92359238fc6230e3e365a6fec9f10c3e267a3d4c5a70f51088e2fb8cbf044617fa6fdc21b261d1ef63de94348f5305ac2c687a89ab303046ac4df98fe635926fbc109236d27662c989d89a3305f468c4df59cd64fbc7484df394aa190c52c4df19ce23b6c0a48e9c857b0b0415e8f189bb71a5c34e86a327c136de35086970d3a1a8c1069314820b04140c04da986d247426d2c36920b9145635884db0b4a1b4496d8514983f192460f49ed81ca27b2468c6b511a11f360dc87cc84e3155c1384d9983be53d26cbc58f255d365635b92a69b13162ca2b4d7d8196511a6b3c49b265534a61278d289a0f10846834d638b364d72449d0f31125358606094389aa30bcca0e4d4b8056513a67fc55d19fd34863298d208df7069437d4d4581b652022b8c6a70ae134be3298d2e8a6f03b429b4d41860a4eca69cc653241d21e632188789a6b12d48b74d338c924a4a246c059091934ae35b903e9a4f25ec97a4d1b8b12476a548c6231521343e328924a9a0f12944174ba18b522e8267ac0d724bd339620d8b4299ab035c8c64cd18096418214fc1c1287d005e14f801699930a0ca2041a383b203e40d1817a998f0b4c6584cbb872a42ba659c5910762152468748198aae4914838457b8aa6206440a881710422154930907a88b71e5c955880308b615ea657c5cb0af632ae25b84311cf13296269869f1fee13c22afc6c30abe1b6a650c65318d132063d8832098eb1af477a4c7185ee193ca3e4c678b520da48af4c638256312262cd1af22b13136100944c8edb169c3b647298b3a47d20c5d215031632ea26ec4d50d6215242c7904f258e214c428885b0fe61fe44068e5f224e145c26e85cb007206ec0a4811301a21d2c3944c4986d20bec9fc4c2f87a2142a615c2fb1ac1308e3558cc8984316340b5931a983f165495442f18d560bc2601c6a7246927b6254802892eb0d8c387496187aa456a4a9cee31d4a053c6ea48e580f2014c060913e91a3175c803429386c602142cc8fc70525231e326948a912f0f2c89b4325845e04ac192431b867a0cfc16a831a90fb3b5c74b814f1b5d1b7e1a5830f0d2e1b7a31dc43b101618ea437c5d306d521b62d3907090d7138467a850710c70134430c39507c1212e17e932290770da455f482d85f6212a39dc037076e1cec044482b8aae3312054c5350151206e8218386836306c48d881b49033164496447ed861a0cfa3f2c15710e51f360aa90f68f8f147490847c18d420c1418187bba04244da3d6c3cb28a91ea683788750f6e47dc9aa83588f4f0d8c1b08abe8a9f1aac2a747879bba11646ed47838f061e1c53647a398ca0fea3c5c01d004204923c3cd390f060eac5304783a39e34e23bfc0d701391dde227848a84b309642f3806922560eea22dc45308b620ca3a4c0ef0e911da624e8caa8c7b012c02381b281fb03f493343578c7a1eec1ab47598c8a) (ReplayFast.packedGroup 6 0xde485f4ac5958a15245ed50cd91fa259c0428928a18b403c06a842ea18316544fd4bbb8b1e16445dd50bf899a19fa857c5570a7e25fa4b9c54912e542ae1df938ca14f0d8c835509d8c924fda176c65305da19fa7eccfd90c2e18942ab89149fb3155c8484855974e27ca382c025003e089a194c599177104f619483651fb2196c09e8303202a0f5c09e86cf1fda4244382887710aa20aa7f6c6a70c2e18947f68a5714662a2c356835f207d4246489861f13190ca61a28328a0f32a0c30f8bf8865308e41944fed8c2e18943258a329fb33fb41ba93eb027a1b3c3538303202a19dc33e86410ca20b741be82f706f2410c19794050136084c113802500da41e4a0b83ed175e42447ec8449213a08b420e8d70a13b23f41498928a1231b3c35386170c4a38dc5378293146541e61f2842f07da15a27f6d3eb06513f665e6861f14d90ca61a2940528160ca41c294250d962eb688d8338974f185c3128a918b2229ba531cfeb23e929862ae84e11fda47d2525c2d70c3e185c2ab8912906307b41c243039522298c5488bad14c10b6e5d38a4a827b0b6c09e86c9098a1944266906306ea0c0c194c2fd068a5014a12833a86070dd41a2823885b70b6c1ba813d1e8a0d1411c8302827b1b2416d8375065204f417e91f286533f641eb940b05b647941ba86c90d9e15b44ab876506510b6ea05909105b6425c84e88310d92424416d909d2816425c83c509da7d64f541a2829c85b7131c26782db0ca6418a848d40b07ae3f6484b909110631b2417e8345280a0cbc2d99425236e20c419f861506e6149c3348c6d017a410c84e8892a1233f64a0590970d920f5c83cc6cf0ada255c3b29078a0f7196c334866b1f7e410c05e836525d941e617e8345280a0ca4a129077975e0cfa7ecc3d706050d0e17b867e86071b241a29405065e509411383f10605095e09e83750ca21b24a56941509d23f6412b8343030218440f0837f0cf1418e821947b01790b6e80a9063202a131c3648d3920864f5411e82db0c2a178413c5063898e206a812c5570a7e25f4312890e82731b2409c501586ea0dcc69c413986760cf411e81390179402e0f781ae997335ec65c4e3d8142402a6a9c6a50de214222efc6150d3e17842ef8acb1aa537de18f8892985f1a7c6178df69aa7108420d850a9a9b3ee49df4d39898e133c05e4d1fa7ce21d265cccb917e1339e5d2903724da32e63128a8098d3152453a862526cd29d629f8a7498b3007462c45cf83c6173a62cc21f062a011469c4bb5862227c4a5a4baf85fa0cb492181409597048c5654ba9933a18944f04ba78c46295252fc6cf174e48cc3128a5e974f18a4311854d14f12e9635685870b4e40da5cbc6f30cf12d66668850c8607008418193ce96af12943d14b5581f206025a9c58718b12c761a29416962b16a426e4b018c9a0a4a565c11b004d2b162a2853912e527ce2c8858f177127c607b833e93d735049e744e789ce4d82467c0f9024920b66f68f55296248047b4480593e20d8c56345ed83d22c745ac85ed13e62eac1acc36106d24e142d3816b06b221d22f6c1e9175e2c745ac8bab100a2e7c5da85d50c86048417d86a906d21ae42c393850b4e34dc43a8d4d159620843298c690bda1a7465c480585f60da45d586a90d72169c26b8d4d0baa2ed23d4c1d1075f42440f841e983d20ebc402882d119e1ea42ab89588f530da43d448cf8aae2502416c1e9075e4054402ccc510a6216c3db880d100a20b41b483611f7e50d432d816b13d625642c981e720f520b64028cc510b62034428817d10a62d5471e85c1155e2d4c9c28d1306ca49fa402c9d7285a227a3d4c3610f5117061b192b2875f20142e041e983d20ebc2ce853319ce255a402c55712610ebe2e08805075e0da4662885102fa4e1417d90570d5a0c841148fbf10a6196c41086ad0d4e2ea42ea865d105a2e9c32181210bda084c2478cb6900b2d5c2e0cb1716023314428817d10a61ab458a90250b4e35ec83890370cb641e454f41e9a4a220140f49062875f0da4662885102fa2e920f4c3691f7e196c17d8d53198a216c406885102fa214c3f9907703d216142cf9385214e2e5c4ac83af029213da0f4c56f113e0da47df84a1198a214482b86b305f60c841618d530392507c0be885321564e142e08959119e41c40f48ac5223a194c1798d1f0de942ae1b48fbf0cb6331442d880d10a205f442990a786d24e14997907ba0e2173c5629079896e48da83bc369174b4e145d25063900a2d5e3598b5520c62d5c1b2907696af49d45578a4b24e62d5a83bccc510a205f49c28b52a0c7331442d880d03c6344c5a945eb8c8617aa402cb1716022c449e08cc50b1e214c402836520e22a7c93a81e320c541c61af92b2a0c74f04662885b101a344c58a4805a78220142d38b149743169c5d0506182564fe281fc5a722513ede09585af0e393b2e0b5858d1d9527be2cf8fb693d727bc5d24327864e40fc4f5505d8d721e548af87af10ea168c19083230e0208a4093865b1cbd40fe2cb858d172d16061328580a07b083413c480b82d6136c40545818876136c0b5926b0b0140b60278fb898b314fc62c4bad8c3e2eb2405c80b1ab940962c38b148d7f05ac35f501f89c24d8280ac9f30aae23ca4adc95b175d38f62c989d693d3164c2c889e89c77143476c84e509c6))) (q (ReplayFast.packedGroup 6 0x187c1938a271bfa297c53d8363221508ee1938b19047620145cd86b30a9239ba30ec1e904ae187436789b284af194c18182210436519498286990d42176c684804d1596095c99343d58d621acc59c41518b3619441ea8e59260a046c0a846298c9a191457d461d8c3a18a40f489c714660d8c4d449c7938e1acc0f489e8938f187431481e9138d297e0f48a650c3e2ec209ec6a7209e04f442949e98c3a18a454b8a33200a26a24e3c135148926ce22a830292c32ebc15442db83d20c0a105c1351476187c58c41e9826a1b3c16d820b277a07a22a6c0d70555083e2ce81211dee3c5c28484e51fb9082e1078a5f22b60f6c983821d1f72193c9a38acb27520b6c4b089c704260e9436784550bb204d410589e90d662a4c73789b30a992a4e29988270d8e354a105c6cf08aa1a9c10549c7938e2b043228ac8938f191c3268b9284172c6c54f89c7161e191c149905905ba082a52fc2db227115661e382ff15950b6e16d93bd0ab1275e06d928a8ab30b6c311862912262c5c2ac914292eb224c1c342db8aa60b6c107915b07b6193c9a385d9222a4c1c10e93a915963ee496e831121a6456c32785d9001a4b04352860f147d25565238a2313364e3c48281e70c8e429a16dc5530c4618a458b8fbb208a0b6a2a6caaf13660d8c4eb420f94be4c1c8ad864f026a1a9c2a68955041e2c4469f8ac3173a2d3c7b582fb06d2099469b8757196925569de8a5e841f255409a8a5f0c9e4c1c10e8a930a9a456c1d286cf08aa083c88c86910dea161451f865b162625d22c0c2fb0b012c4e9f48b511f7d25d658d8a9f0c8e25d251fd43b0ced083e09a8a5f0c9e4c1c10e8a9322b634fc02785d90d8e083c1fb83f9225e3f7422784e90d4a1d5418f82510ebd153652f93bd0a9a18a452f930722b604d47b586a71a7e28fc53e8a2b149e0da413282fb0eae34dc2c28d0a8a9b18a42a6820e952746eca3d823e841f297c8ad86cf08aa193c54982f327d60f5c3358d45041e0aaa549ca5f22b60e9409a8a9314be456c1d286cf08aa2804589913594b226ac1ac8a8c96271acc5898ca31cde191c4cc8359145d328e1b0835f13312c4e512899d14a6191c1b192aa9527291c5118a390c8e0d7c9558a4085b728c4549812d05b525d63538b11153e2c4c4e38597194625d252fca5f026a1b3c0f4913f162e18a489a9143a7d6196c7df836914a944fe09a86cf0c4607a289cc1350d9e07a258bc135148618a458b5135826a1b3c0f486290c460b6c89a8a7915263fcc5185135826a28ec3118a42a25f0fdc9d4512b81ee53aa27cc5f309f10f161e2948ea25303ec09251198bb20e54975511587aa523a438c59110e23652819c5db09c640ca885c6471cdd441e5348599134537ee2ca89a09b0f195c90e4bdb8bb635320edc6571bf5019e34986a10d321a7c18d80f7028202dc0ed806694eb152453a4b919ae2297238bcacb0e2d2d6600d83db02a2361a3e0ca5d0c3e2e4211dcbb10c8e2b1a0a8d3470bee1a7c34c869316b104f63ca948d0c8e2b3a08cc11928a504d609a813d02a2193c19783452816501410e8bdb04761f0480ad02127691f0601180f721fa405419c423ba80a1f0432786cb04760fa47ee51019776163c2c8861f14d143fe3f9879509ee4c0a87ed4db0ced0906120939f25a143de16b861f21bb15242ab890ca063077c8b540678bba090403341358d9e04f40a890310f82193c82f93e5074a107c97f83f10ad20a9c3b288d509a604d432d90dc826b193c09a905e96cf14fc5b350ed863e150a875c6c90cd608f430a50dd998a3ef4429917b17b140c644b85db0d261eb492c87c10c9e08ec7ee4eff812e42c49e4423b868a502c07b823a9c5712cc9e54d8f937e19344fd44f989f21a925d7d28b0555054609e864f02a24d1ca02940b02363f720a8c34502a1082e25b854282a3082c367813d08aa05448189405009e3bfa0a8c13d0d9e11540a8820b1c56193c2fb86a10d26177487583751b1e2eba715c64f1c5644dc17e90312969434e1b2837925a63efa715c6a11c55361e2ff85f907b632fa2c1c5830c3e18a44ae45839212187448a420b868a04f43278d870b06434c0a8820b027a4ddc86e50eb867609041778382a1bb193ca2a85f70bba2f6c0338375028203dca05458387aa160c9f950d382a21b3c09e8455068a193c17e94b50476008c8e94e2b8d2608ea105cd8702a21b3c09e820b24a2193c869813b1c56151c3b290d79fba176c42550d38c9e159489b85f920a61d9442550d1a45e19da867c777217f4a0c2454e2b8bfe0f1466e4d8f8d960d1417e94b5027608ea6c3c6cf027a193c2b7934707aa39642fb8d4d8bba2b2a69fd0830efa150a69ac29d19ef4fac1eb89ed047108ee19f823b06792f6e9e688399a7e0e0a2b2c5db1c550f7e26684c5017908ee67b93cc82a31b3c09e915b260e013c2ec86c90c9e05441ef934725d608ec6a6921307f50f7e1ef915b260e013c4e943dfa2b64c1c02785d90d920f541e2856524424bac11d8d8f004e1d946c3425787ae11f46854151a2b64c1c02785d90c9e0fe40a88257268e13849df945b06ea410c831867f01c2036c449425787ee0f7a0a8d15b260e0f542b7925102a2151c3b24151a2b64c1c02783c5274a176436483f90c9e23549c8883902a23d6469a85270cd60cfca3c8257017a) (q (ReplayFast.packedGroup 6 0x29c09a81fb0d5a05445258493252221546628e6f10a20c9c82b84af06be0bec1b483211f7e180c519862515e912be2578a550c2e295a257c6250c3e2e0a249c651099221947eb92410cee02e4257888900191226367849286530ca4501418da932281209ec66d279602dc56040a7814e07ec0a8813d0a663f6432793f1268e35340c6413d8912054405393f10bba1a64327934703f61ab45898d0b0b0a04f4827885310a21fe45658cff12aa26fc30f8ca3138d26fe4e589bf06c22aea4e5c36306be278a4aac1350d4e255430f8b251552231c4e8448983f6272c3568489209d272e0a881fb014e2c4c4e586ad02792c4e32884c921a20b7a0f4c549165d04f672781e90c3e2b2409e8b0f94e2193451a4ac9934219144d54ac78c522c92557c0471dfd25ce2ab8972814f029c0fd90f683d3363c314813d17a5029e0a881e9155e193c0538ac6958307c440d40a78c9e1a6436a91370782029c5604ac78b421bd2560c6990eca44dc224842721d92abe0fd81e913ea4a44356904f1c9e12264288327155e05f47df9385091119a60128023003e089c77c44899fda10f20f4c1fb02a2194426488650cee490417b865b095e12242c281e90f5a0f2c858848a83d33efc557866903d12abe193836917520d8c56346699582393a0fdc13502a2095c0fd86690a660b6c54fc1211432387c69e8d7294f7048454c831112f70f441df93a88cd31ab44bd815104ae07ec9f2859d02424d449488a7b1cde19a45ae4a7b998a21443fc885323ee0c9c557835f138e18949368b8516be2dd46c48b7a938f241c5288d2b14a519a614386b3209e214c3db945925ae099455742878b22271a0fdc1fb02a2496414341fb83f62a4c0a841fb83f60a1e97f828683f704d412b8a19050e16140a886cf0ca24a844328669208607b437a83f10ad21d9403681fb227929961878317023a4ea24e7cf99062919c67cc93a906210a1e4bd825702a204d450c82870c9e0fbc8ad930720c60f0469e81ed02f308747ee8f9902f10a1e12b897b02a2273c19386b31526413c428817d14f6298454f82870cb641ec3388fbf03da485a143c257026a2864193815115261acc827885102fa2984367856907de2a7c379867d20864e240f685bd0b6a075c5328e31155e0a1c783830d27052abe9d78ac6953f19dc32d8fbd0b5232e253dc9cf14c20c9c35984b7206e16a46734a658d9e15a41c48f87153e05b4705822d266929861f8815094bf418c86989e983da0e1a193c32706be27a24e7c97b25220544353879510a6273a50cc0b3016202d40f783771035273e53286b31526413a4bdc65104ae054495088650cd23f5c4bd837907d64f424bdc69d061e05b405148058b262012477d45b1a15124e2c1862511dd095e0a8825712f64f9424989cba57618944cdc5910b2626824bdca0104ad23be2d190230b32280a2d1c5970b2a27e212bc25702a24f9492c915b07a6193c63883f10d9e01b42b482a70b421d9437a43af91de24ca149c293154e190c55542938c8e192c5a3420b861e2b2418841e983d20c9c10586471395095e12b83af04ae0a4c3b88ba90d6639bc29986a70f2a214c17d836922ba41742d14771a57e28622d1cfdb26690ebe5d48ca306be18944de4293826a266c31289ce84af2c3c1d7829302a22abc249929114f61acc09a86a70f2a39bc43a853304ae168c2d9830d060e1dc41c390190c6a11340068533030230bc96090248ee30d94380865b0cfa2e5c2678ce50a1d168e9488151209a297c091830902164a4435387970ee21e5443a88530d6639bc3c9897b0b460e1c0f19209162606622d1c15106ca42ec380915d0cb6168c33e8b9714c240924bdc6b31cde14cc353897a962745dc3538b17010a51641328ecb17910ebe14983830712074409a83ae85270544557849314f60bdc04e8b1916260dfc1bc82dd25220544149904d0d661a9c7378a5f0a66048c8f18309163625ee56382fb06d23b2c82e897a96371a9c3c991770f2a214c58b945906d20a248ae85c51c452c5e58b80850e82407c8124b1985ba084c149d2910d4e1e543c888530e120a4c5638ecb1fb6249a149c6a705260a3c58b826514e218945e74b179fb6250a589c30f062e0bfc588c3eb15952abe5578b0f86c60d845634ac98b6652ca563ca250c4a2ae2557ca7b02a22abc94892a10cb62a4c5604ac385fe3fda560cfbf06d237cc3128fbd0b4e2dea557ca7b0d6605445498e6e953f0bbc09a86cf061e0c5c351869d0d2e1a8417f90db07e20fac24793a91c4e19cc0268569085d2a4e1f88c6894f707a4193864706c61a9c3ca885314cb04d45328625105624ea532d4971209297e18a86a307d61ab49d48e6f07a24b624f4c1351472189458344938ca2132443292a10b360f2416f82f70cd2113c249801f012d272e2a48e4e938f04d49618b2293672e5c1c1867f13da0e22402c59113911f0699f8adf0c8e2fa230ec61d163e16644e5461d8b2e16544e44583a20e165c6fd4327826a2a9c3128a2285b7409c16f42579a1a431211dc42f07e215a2105c13526822cb20f4c135168e1894523415183d21b3c4d9861d02a207a412b86a71bfa082c3e0823b0c3e289c46388531fb6160a11dc1e90c3a082c0a887c11bfa095c3538ac7118e214c7ed895c82a304d40f482570c3a0b6c0a8823b0d5e) (ReplayFast.packedGroup 6 0x95e948848f0cb6095c54a8a87135a2a6c52d8a73151e175431d4e219dce3b3c7238c2d1bc1386e6f983031b9a17b270cc64f22b6150c685847d274d38363c092e90c1e0c7c6324a47948e36d2704c47d07b937f602582030d4a33442ed8226948f3cd42058f3685cf3bb471682891e310b0e89a8a4680c7032c12782e724f2018a15dc2bb05860b047a64dfb82f222ea6f9d35707c537be1b089e29bb746ec84783829b9b3e846f6840b28963eb26e4c6371f6123d6011801f024923ce2058c151f591c2e27e836312390eae6a3870b11e623dc1d588f49b6f02cc05b81f09b1f0d8448e4d6394060bf462c4d4d85fa1b2419d837505fa1b2483b4d3f805a00ac0004d379b7a37bc31b8de49a670134027831699cf339c20584171c8d339e72684111c8533767d98f5b0c6e3eaa619cc3319ba105c2048dc899bb374c2058f7a99b32fec2d78c0686a7140c1e183528a7b155429e89829993425c2a383169973425c2a39053062a1a8c2854caf95960c42651c12b150d31f605d917298d3077c74685be98b30c3c1888c4380963fd22f4c3cf06624f8c98486f3061a17a2341c4d50d06308a619cf851b9a10447ba4b17962e0c5a27ac3b109e915c62b88a6a978f16442c38bc6936f26dc2cc8acc97372e6c2cc858b13752e6e4da858d15a127664ec85990b16277a2f4c21d1ce113062c78b9a874f0e9c26044f590421fcc2f4868b09e914e629c8fc293df35948c4810b13dd0ab62ea8ced055a452a617c64515610f6e77b8ed907b64e5a1c9c219072530861e28fdd165d0d4e1a983109243191c3228920924b14fc4924be98aa623ca5e9c53f11f11c5e11083cf0e2d2f3e02591be977b191c7334bb18bb24b025d7c12b14592ea654c83c70921234611788d0974f4e4c0908c7d15312e8e2c98f4e973716445de4b939bb60c525b3c3e927512d7632b85f90d422d425acc6470c8a2a82156c213074a0ab2462c145118a506ca144b51a6324eb23a4c647291503163a480c493ef2d8c55e474997b6459a39bc58713ed1c5e826873702de1a84050421b8cae4d1c10d85ff07b61c5a311c0c10e910d4e35183528acb17642b246198a922e8a181c3030c31145629f85148af7188c2bd4b4f81823322597c3c519b92cb678a923a8bc317847ac4b258b3a3c5a1e2c5db07892c8e3538e728d03161c657425980a643a202fc05700bd00be017825886571a0419546138b1e184a3a4c037188514de0168536846b05643a441c5849608d2003c1c5000d2c6e2c5932c9633032c890463f8b2a34ca248cf4b14c90ab6156863f09212c5e0268c3293b7276c1b08e0c93b7276c1af89b6961f2c3c1b1835f13c92c4e1b089ae961f2af41b089c096132d9c29c8551128d2a7e478854513b908ce3518309153d085e7538e931d363a646c582b703ea08cc10b4acf854e3e221f2c841009a0f92119d1a104652b1e79c897b196d2b060a58eae9577084c18692c50bdd2aa62c3859314212a7e6b1835385fe2b2c1a993a8952f0da4615497797be04ac4bb4a93827a300a530c9071472294c9888a5094bf328c4ce83631449295e133948893df0e944f749bd937a27841b18ab8937b0d7c1b089bc82e3359468981711a35292e494835f129522262ce88889467164c47e4a07843a2b0a502c58f0b2229a2501c145265238224f1c4db0b5e3082198c225066127461f593a8926b15242ab8934831b0634a4c90c08b47168c503859513f9168e2cb859917790bb64d3859914d905461b08eca827b054405382ed027a16740908e3b07a20efc9cb8219271a109c1eb413d814e0f5c0a880a70b46133c263813c938f157467e45df879e4c122d1c0a707ae0bb405381510b461674090841b1c75168e053815105da04d417985a28b9f1a8c34b90db091d168e26784c90ca62584a158db718b20264157821925f2177c3638b970b461a4c2ef45a388421854a1d937a85db0bb40a880a7091313241eb42ed814e0f5c17680a702a212dc263910127d61ab49e590f7209e49d442d81e324a90bb605381510b46029c1eb80a7277a0bb43298151099e0bcc69a8a9314bd0bb60a88489099e029c05a80b105d9122605381510912168e26383d68913029c0a889c70b461ab4053815107ae13246348489209e216c4068d3507ae12dc32990d30b9e49d24e3c2230036086c32982f327d60f5c264809912ab513415545a3814e298409ec13d27d50d0e267834287ab396c70c8e211d650ca61c1838503da410a193c4c90f5a0f2c44b88652162176c3bb41fb8b460ca20bcc6af07a9029e0a880a7050e05e408cc64f0b3a4fc41e78b590d3e046465f4179850e029c0fd86ad02a20c9c249931921ee44048278c7110a2026c0be89c71cde25540bc865b13a2187c4f141798c9e124c98c93ad043a40540118f4b0cee19e4263837f02f2410a4e8cfbf1af633624aac13512aa2c241af8aa8938f271c4e8861f13c6197458749e39f7e35ec1b48a5293a318a456789cb8c8e2f4a4e3c135158e255630f938f255a291a15fc5a7057d124e35082ff06021eea193c287014e215c0a8428782a2124c143853305b6029c09a8a9e850f029c24981fb02a22c4c143859d02a212bc1b482fb064e42440999079111304849a843278d4e185c3128ba7146634dc54b42878d5a4a4419382871cdd215626b8e1a8927)))) (q (q (ReplayFast.packedGroup 6 0xc58b8ed90612048c1a2904d0286299c1a587650a0e111423d84e3013e11245d084e30d2a1d9425c87a3182a02e4258901916ae041c2088172962f000c12b8a6706961bcc378859b0ada2c5c0e18d6309c643d41848c6c9ac71bcc5cb86770e370bbc7a2871a974316d42b68ba114463e7c7888d431bd533de34d84e3009e11141f04cf3a5ba00348799093251533c65878fcb13792ebe6a3890094cf2ebc5334ce7888a007401288ab272e14146854ca39232328c5244baf8c9e17742fe4a678c9e17f435085db175d297652e8a2714ce267c2cc88f386c6300a25ccfa111e637b2125ce1704960f521b8c371024612e2664ca9517a226440308786995f363418e8db8990b1a8c2718baf95960c5212bccc904ad270e685885c90874ba433e4839a11220e22d7c9830b5e262a31dd0b12385095e001863b061e0c5c17f812312ba0e5431d830f0d3a000c2228d35280a0bfc35086a313861b7c283853d0de617f4421867f0cee48046798da304ae3e22421cf45094a210c9b249c391ce15b2413d2cb125a2bcc5568abf15d61afc4e1463b80062ebc2b6853d0eca111469a863b009e4d6410e83c712b918ee0018baf0ada34d431d88270246456c04682270e0a081497586950a0e30ae37981c3982a4ba433b41739b26362c6f28d751bbe37ac2b581c31b3615dc0788172975f1b8c69a80030dba1a5c34983110a0644dc3828fa507fd209e31d8b1702460874819895c8a7b14f44134b17a9420c0c511853d1b99288e4138ba10b6a3eba4aed3a9195d217661985ec8a7b255c29e463b9f02142a2b5cddf1aea11846f341539e56054c74b45478a8e36cc2078f328a8f10542038db08577151c03a9405016602c417b80dd1cb90aae7068cf2842f0d2c1c440038006085c85c8d2115865014664909700ea0d2c18a80b105ee03742b59221190a09e41c38d471c520d9447689c3135e26e44d880a70d661b4442e8c2a842f0aec00188e70ad648843b2895d042e193c2a182ab0bfd085e00194051586239c15d8c6112ba367c910856b0bda18ec00188e70ad648843b2821707ba123e3288eee842f0aec58b837b0006501456188e711f231844ae8d9f04f215ac9108765091e19bc67986f51086180410f81cf1c52085c5118baf12052c5e4ae8003280a2b0c15d88f918c22c5c1c189ed091d2576001940515860aec47c8c6106fe25743278ff098c336dc11f48f99aa251349f5467587ae3484590847a8577000ca028ac311ca239c910856b1a5e09e463085ed1282257415d863b8cfe19441ee83778f062d5a15dc00311ce15ac91088f9280a2b0c4728d2f18c225741c38fc704f21d941bb83dd057621321bbc00311ce15ac91088f9280a2b0c4728d2f18c225741c38fc7091e3054252867505b2007c18483771caa02c404b863a92bb000c473940505ee2572630c0030c9e4c1c9bb85fe92bb2b0c13c92210ad617b44a0895d18c20f741ca865125d228fa630c78116ae1e0c328848b0cee546404b4b579f423e6c20b8dde92bb1d943398c3b1c12123e2528401091e19d24a0cf550c4e029c5c38c1115f2264413280611b7923e65618d2f280a23944738d631b4608b47c480a71231239e1a594910db9239690088e7070d095612a91251b4e093c77e42559e3e095477844dd8612013433483e28577351423e8e2927b60c5472a8e531a8e23b213dc04d07c5087e15d88428007151c001821f04f60c1c1bf88e50006087c2b394a124421d9413d84dd060e19d247bc3450bd919d660a84a50802456c33444dd809e37cc155cd0b108611f47a2427b8006087c13d864f04160bfc113801f055509ee13d821f0cee13749748cf3072a456a26ec20b05fe5464113427b843e159ca5092210eca09ec327866f0cea082c1c186a30d2e0bf4a38848f289509ee001821f0ace528491087650dea210c05b81d11e8a0e0c23e867304f6456ca25427ba4421d9410582fd0b9e512a10fc00305e60f5c10c821f19ee0d2c2b592210eca09ec23d42aba0320fea13dcc611b6e09ec75440e98d2e082a001c0e906960c1c2b5922100060aac26e88e58a8619f433492e88c770d9432d82d9017a075c6a38901014e34ea26ed44b00060e1c31d80e9069615ac91082ab0eca0c1ca0588e51a161372472c56b24421d945cb82d906ee02c470c84dd8cd23052155c3870eca0f5c10c821f0ca611ec89682ab09064a1a1d7d12d06ee0aac15dc4831e89000e074834b244215ac31d940b05e60de485882ef000633c426e801b003e013c11281430bda39543c092e9182a0fec2458a47017212542588237057605ec64a8ce71a8e43341d788e5120223fc9af88ec89bb03a41a592210ad618eca0584dd1caa050c0a2802301720fea26ec94101d20bcc1a5856b244218eca0584dd1c36193c679867689bb2504074830709ba193c706867689bb03a4179863b21620d2c910856b060e19a42d983fb017205ec6a39335120223dc26e88f8928303a4179834b0ad648843b2830716ad24c6484895d12be2504790893096af19cc33a8b57147e305434991370cd1389e69f8e23056a018a711d4611ecd03a631d8d63053a39941c48385062242c47528e530d2e1b742b592211a8e240447f88f111da029c074463b8096049401183ff061a0c2c0258125053a082c2b3896f0eca193c8ad8c6f147d) (q (ReplayFast.packedGroup 6 0x41c01d837b2032516c222403b820e0094026816e804b0d1401d870d203236dc1a580250ade49445618a6704aa1d941848107000619442f686750cfe19a488182751922405c7148531145628c451b84d30e3d00ee1c39239069600942b79251068a2b0c53382550eca0c2408380030ca21bd45cb86750cfe0b648ea84a90cd22c841ef900303ae4dac80b931501be38a40538a36804b0c24083834500064134091817b06f636dc80c870d004a111463f873f0ec24f443a8875f0e8a1cf43aa910d01e20e2c01d8249063a017a0bdc107024605be1c39239070e0d14222920b24521d44849875f112631f4886809722e2463c2d88d2f05b24754336942b087207cc3b386010eaa1d8c24e8de2820f0d2c1a28107062a1a8c17f817b0ade08240b78db7203220bc5338273074a33d469082751b3e34841f04273aa5a14320b7c34b020e05ec2b7816f041308241ed416f820e0c541a282ff14ce367c08383150d3a05ec1a5856f06ee13fc37a8641070e14cc17f8273060611ec807816e84e70ddc1c38003020e0d2c0bd856f068a0c5417f8a6709fe0b04024869d0dea0e94350847b04e64df433783e18fbe04f41e3c9ad14922a3c1ac8a5a873f269c5d18a9486ef0d2c0bd856f020e0c54351823f8a1a0d1411f8386858344bc18a423f8de619fc5cb8f451d9905ee1a28003020e0c5434b83010d4605ec1c38635282a074c8b5417b8d2e1a8c85d90312829041e1a58003020e0dec6db9019105e05ec2b78123209a13841604025847e091401293d1203d0b069d081c78d8e0fdc8db866482f7041c80c882f0df60d143868db706f60d2c0bd925115864f6c5338255038e361c13a8e29145628a425f8a26838f09543c18ddf1c8a40bc7cd8f911d563d9479a805300f20b040e3831d27da28ec51e8a490af6290a0bdc107203220bc6db837b00061384826812302f632fc1b8850511dd0dc628386f30bf905ee091904d00060c240bd93a086a715542a9891882f7407c378886a820f0d141c3810721261be2083c34b020e15bc091904d0a02000c2709175070e0c2444986f526c205ec1b883031b3e19041c38d2114ba34841a98e2b0cf90d4e6cf84b706a623ac4898917122a242c4818599010a1d621a9cd9f06a642dc0074353933228c45148a35146e16640f3871308c505be1398a5f001e26645d18a36820f0e1c91c834b068a000c083925115864f6c533825506ee011404f827d06a61e0c2b2816e86a73aac6ef8f351eca0d4c77243778696494412a93db2472000c1bb87830aca17ea1bbceab1bbe3cd47b28ee5205e0d4e78582b5029e2c62083c123020e027c38883d6820f048c826800309c20e1c91c830906960d144499361020e159436a417b85aa510a083c38709c248e4690810710c2141a083c3030de614149dd867f1b3e3d140bd80df020e256c7f08a5c820f1554489890b075a388206fcded1d5e3ba47288ed1029e30b2001c1070006425c03980752172006c0f780df1c0e0e1a155cead1952362a151c25707ba22ac0908b25205a1422033c5d900cd08de5ab82370812102c6f642379bce10447d64107800608dc2b6834b020e2ea498b4107820e000c11b856d0ace095c1a5812127260d4c18893590d3a11ea143c1210b3a06bc22283c3111e4f4c1139396846f528411b42578b3a167c1ee4237820e000c11b845504ae04845928cf70a11095e0018455020e48841ee8765109908de08380030b3a167c22a83dc83872e5c1c489ed0705041e08380030ada0d2c54c8566820f000ca508455046e34d412b8107284a1c146a683fe820f070c00194a1046e2a6491087650dea11542f68c330ca2041a12bc1c30006528411b8a9924421d9437a86511a6a1154a02830f0bda0bfc1518b5724421e0c6d18257055508de00181c3294211541a28287061a387c910876508f61c142f684b9182a4ba41fd8b57108612c42088379046d0a1e1a280030386528422a8f3924421d9437a847b0ca217b414383150d461a5c17f903d054648845ab878304ae2504155d2010cf90a8e328944b168619bc05985ce850f000ca508f392442070c22a83450eca11ec37a85ed023a48843c08651020e2d5c3c182570cfa4e2415189412402009425c82870c4e332212bcfcf294e25020e1c0030b3a159c00181c3294211520e1c2ab1a6a095c379870503850aaea508257000616744b7859f0de21bcc18383c70386358c1cf8c6c84af000c2ce896f0b3e1bc437994050dbe095c18783171a6a1a8c34b82ff0bda069c45c838904e651c46b186730555095e36f9405000616744b7859f078e2e8412b83151ac6529c25982ff14324be426888f9055725041bb42578de60c2412b867f055619da1e3c3031b9a288a12bd4050006167c083ca191685000e00182570696041c2b68cb8820f095c1a5856d020e1e8c0278257061a000c1e385090d36138c2228d0b07c10f1e12b87a3061a000c083834b068a1bcc2cd8acb078e070a565c53d28664d640a193eb07ae196c2548d451e8a20bc0bd8e5524ea351c1b28e8a8fbf19f46cf800f0cb628a45178a310fbe28d23d1c00304ae041c1a5856d0a7a1d946738c850f4614241ca8aca94cf318447247a3820e1bcc1ca81c282e74fbc6c6410784ae041c186834b000615b487a8c2b0a1d041e12b834b0a7a095c1a5856d04ae) (ReplayFast.packedGroup 6 0xd148dd90b106f20dfc1a5930b00be00941bf834b014e49440c08e55175d017e67e867324a239547578f951e76023c18e893c80a30004012837906fe0d2c1a2800300be33f418a8ac30d460c042f692f10076129423880df00a2071c08283030ce6494473f8e511e263ba49ce8f57011e09ba06fc48509061bd202fc001004a0de41a583450006017c86c85270a5e02dc3d981f70bda438c01d8673204e49444a082c31e1a34dc04780a71a8607e47c8408f9f5237247ab405f86960d14160802501ce426c0128c3b004a0c24000837f06960d14001859b15864944334867311ca316c72f92f1034617b44a080df014e0f1a01ac2210d425192000c05f006a00041a5808f0bea1bd427f856e811f00d402f808f0001070628193da811f1b5468586a10bb613fc9eb8314806b000402f8003006a0c1c112821d04aa147ca578c650be2316c8738676806b4c14000c05f004a023c1ee84ff0dea0004150935880030094179802500be023c1ee8503062a1a5c1bc80030a4222ac978900f0d420d141bf88e509fe50cc299834b18f218540c083030382000401a81e1043e083448241e191fa23b447f88eb177a240201ace951d22363472b8e891c2a00d40648eb90681000600082ab1b5609a41448dbe811f00941798025011e0c1c001805f0b661c1428f85190a42146ca57820303c108361ea831d1a9107862f1837906fe0fe4821818103c1023e01282f3011d07de16490da811f023c125805f004a0bdc04e80030a3e146428d82d907ce0d2c181856f03ee0c54028850d27521bcc1f9924083ef41341a282ef21b614cc1bf834b061214040918c650dea31e40138641041a0fd452f82c303ee0e7c1d68e3285b300941bc834b00060fe42b7904d038e048c028424b869623da047c025187619cc6b1405f8006023c12582d900be0c1c112821d0bea0ebe12a83ab8b7219da02fc08f068a000c327805e85b3092c0478025068a000c61d86f300be0c1c112821d04aa3faa062c9ad027a031202fc5f9228e017a125c24b00060d1404782d9060e087411282550c9e44dc33b85db21cd0b662fd930900bd023e012808f05b20bcc9ac434181de430a047c02506f20dfc1a5834506820c5417f85ed11ca0ddc77d8049020a0eac047816f9a8e0bcc978816f075e105c05381071f2601840fc408f86a6087c04743af82de3b444168ee9108a39fa1d5c0e719c90dde2f6871b00750d0643182d984960d141a582c1807617b2125c71b004909261b18085276d08fe4fc89fd136a27fc9af89c8843f092c6b441f994b60da452441f794be29bc5388a2914e6191c2b8416f9b26375c6f38d751b7a369c6cd8e25031207da062ca5f0189018e6b48063011f155411f40639a6e0922012c34b068a009418680630e861ccc047837b02d300342188788811f04f43af920b0e7e1d341c38187211e26b4128875480c705bc012830d0696000c0478063044a08741108cdb0cbe36dc2b7854307be11f464881cf2006523a031c08f06f605bc012830d06960d1400185110ca219fc37a84451b6e4064266847d043e11bc2b79251211a32447fd923d0bda05a409e82c11a7e10447558e7b1eca3cd47c8814b056e018a0b4cded1ed23e5479d8fa91f5e3abc76880cb093a05a2047c16f004a0c34183800303f2195461084e9011d0b066c08dc31b6a094448c8a7f021e26b2047c08f070d07e60fc838685570aac6fa42699bb236346c18d771b3a32bc13442ab82aa053c72b41f982de0d2c0fc8273888a15ba0fcc02502de0c34183800303f213a42d98659011f19fc33c84cd098a0b6404791ef017907e61a5816f00060094186914124a20d2c328867f0dea12dc24181f8849336046c98db51b7a35d41a08dd683f342ec0c08e551a8e041a01dc03b046e106420684131bb9000600093ef1c2905be012830d06960d140fc8249203220bc2a19019105e36dc928856f07ae05ba124c34b03f215bc9288025061a0d1412491df21460c0c7748ded1cfe3da479d81550ded09261a581f90ade49443b28025060e000c1248225043a09562ec817a84930d2c0fc856f24a21d94012830d068a09241c3821907ae4fac329847b0cd60eba124d2070b660f74928856f070e423c85d8e551a3a0eaa0fcc1f9203220bc2a18249004a07e480c882f061a000c1eb935b0de64902124c02503f240644178003061a0c1c1eb84e120320dec1fb93d1176220bc9ac8272847f2fa448041f9804a000c18381f90442089404f89751762428a0fcc025061a000c0fc823f0ca63a3a11fd35b0de63a3a0fcc003004a0c1c1a286c703f250cc9ac88ab19e653c20fcc025061a000c270823e83af07e43cc416f87ba42341bd85b30e0a1dfc31a844b03ae17b4523816f049e388a0ebcdb50ad6360477a89c91266043c58f416f8556291c0eb8e27091a052c0b78a3c83af15ac77a8a3c82f738d4273802682df39f466b8e76820f24045d288fa818b3d3c4d6403b846e00ec20784071bd100ee6f084151f3900961a58107004a03142b792510eca19541a580c50ade0d14001930700be00ec2fe405f8d42176c2b29007062900ee32886f508fa19fa012c34b020e009418a82330ade0d14180869d0006194437a803b070e36dc31a9415192219fa01dc56f217650548ea8b96804b0094026803b024a008c1f1403b804a))) (q (ReplayFast.packedGroup 6 0x26b45438a4914b6160453942d9a0862e5a164cdb7070d05e69489369238a42ba053d291041a029c06f882702a20a84164817905b2207c8a591ed1ec62e2c50f8b4b0d7e302a16cd05705b22d146058b8117ee0bec35e832485b31f5c3fc82d91aba2ca49888bc285b32c349888b7882f32e346008b4d14421afc60640a7a52205e40538cf11bf50b265478a87149226b435f8a5a841b4af410692ba81a708741128e711f720f3c06942699f4609a498942c397de165c51042c197ee04ac4c542bb943e16645ea42ab8d52217a150cbd118222e1c50d8b49180e2be42c08bfa8513152c5f54287980e2fec4c892df16910a062b48ace84e71a1c0b7426f967e4fd459b41e98d5e1acc0f44269809207fa12bc59311d90956353855109ae1a3a125d4210b563ef211bc62d178908ce32884c90792504210fc593120108368e28bc682e70aac0b98d8283ff3e8c04d80b1030507e67f98b4a83ef1e442a78d170fba13b20f0c6b90e02320443b41c7838e19243258acc838f2b7c3268bb88383192c32489b515622a841ac8ad083471a84351855906e105be354901082a3265c4808983131625444c8896d101624b207ec4d71f4d01462b485b500a1023e5d6838080c72e141af8af680a3445c7c3403b85023c6a014c9950a962fb2002cbd503fa287a001c36306be23c2000c2bb0006001401d8001282e0144836802880a3001401d805120da1152028c00100760014a0580511dba11ea028c00500061b2c19782fd00760004a058117280a02346fe8527067d001601d80010006001434e831102423f44014c56f00c5001601d8001000a11ec179829d047206a475481ed2819001601d8001000600147e88454800b00ec000800507060e240f78c7d005219e4888867c800b00ec0008003011e03f417b8005062204746f98fd10bda01445a1859f18750016000803b011e0c2c38293a9008e001405c86970d4616cc07e8003027e0fe47e8856f26f1001682180050651047e1af8b03278904167308e9c81fb00ec0008ba6811f00ec000800327260c3c532869705de0bdc1f980bd0652311c0ef94150dba15ba01dc001014600040018fd1000234d4001803b065e502ca02800101f900ee01d80010ca2213404789b281bf18843d389e6818b286c6038b8702a22d22047c03b00020bcc06f83e7018a0c5c18890b1011e047c24540c581be0bcc01d8651259a0314082811f98b60f14382410587ce0eac24540c585e64b3406f83e705de00ec3288001061e1a8c34b86a1011e438c2fe848b060619cc062811e81bf0bbc082800100061b1c1fc90431c1605bc18880df0d460e142b78d010a6105be00082f300061b1c082803b259a05bc00183f707f21b1c18786a30d42023c0fb87770ce64a020b7c30b04160c2c7ef8dfd0d4a03dc2b78564823f3e3c161410799e222ea082c445007503161878da305fe480201dc03b00023f44001403b8002000c06282f300765014a05832f01fb0bf436580fd0ade31641058565225103f636582fd09c2046c6fe40df83be15bca0a40618b42342a01dc06101fa168468585ed07ba00ea030c0c50002018405c90191e1d018600080fd00c20c44350808f226e000442e408f9a663bea030c0c500020bcc17782f7017a382c00180fd00c20e14680808f09c250548018531061e405c3828395226d018608d8123018a000417982ef05ee02f470594690006138407e80d906fa077c8148061011f070428089c280c35054116853126c224c480b839501be33ec047810500c21e1a082c933045e25a207ec0c505ee3d140f880c51e8a000478740df8a8e291a062c0010706000c062940528160cbc17e86cb01be3fd409d833709c251b41d08cd081bf1b2c19f81ff01fa3194306936a818b00041c187a90711023e1a98b9080c3103c20a8f74804b06e40dd873f23821d12000c061004a00041a5800300c615bc090869b28a60f0c08f86990d220d2c22a828706f60dfc0068d0f0cc9018e82d92510ec901860128345204e003463e909309a20de425e40258002412c012405180a200ee2b7803a804b00041a58455004a0dfc000806104ae0f7437a81211c710186001800100a20d2c2b78025068a0dda02fce7f158237b2012c001004a0d2c22a40258002009412b83dd286604841a2847b2626017c927838680bf0dec0da8a191a79009600080250696000c2b7805189c235aa012c00106960d14001905b004a494411b85ec804b2d0c00083451431000601283791d8e000c0008051091e018402f9039184219541ec8a0706020eba02fc0010696017c0318659186d018e000805100c6013c2228df280c7017c0008051069645d42b782330629017e0008051091e0f5c02880010006017c186804f228237ca02fc00100a2017c028831500060d1477d8049069617b417f800122820094247837906fe49440319415190605ba031c001000645041a5925100a20c541a28efb009200942f6848f062a0bfc1bc837f06960d146e2816e80c311dc23a405f888a1372028c001004a01441e29455291e42c42ec902718b6122a028c02505e60144000834b04e501461a583450582000c028830d19fa00941a291bb216200041bc837f069612dc238805f1906488c2f6867324a2018c5008d470ee2041c03080c480bf00940008471000601441868cfd0b66) (q (ReplayFast.packedGroup 6 0x176c2ee89ce81b329045468a2f025a294a030c06100020f4c1e093a9062a045c65f86d4813b027487280d880c35014367800f0f5a0002007c00f00c205e20c6c6490c9628a20bcc00102f2068c312861f137a063495d86a70f2a214c00083f1105626320d1c1790002068c0e0820d07e207ea106d08110a6208400083f1137e47b44d8891d156e169c40c41c183461ab49488e6913b220143568e690b0a420442987b710420da48d991510ae638745cd92731fca0e948fa8be483471ab44de92bb252239a20bcca5f034603140bc81c10c2e000435383f1095e26a45228ecb151507063538a551486269c7658a888347000437385850b060bb48fa83a507e242d4548418d87e22bd43268bcc82f3380405340c58d5a42047348853014e4acc3248a2880c3003c0308179018a04f435686d310a6068c0e081fb18061874790818c83f70fd479089be83831fcc000930309264c1418a83a50216491a0d1c6ad027a1b4c42c87e710a6003c0308179018a1a9c0a889f50f2a0fd458788d1137d05e600086c70bb2451c1f183310dde44a418a415193ee2d8c61740c58b06297c09e80010d5a1a9c3698c0310a6124c9829303062a0e9408590ff0aa2123a030c00109c20f3c8268cff0aba0fc41b881a30d260842007c061001e381406f80c50d520a1a062d2bd0f2e203406289e712a22de4097c54125c5029e518864d14d9003e030800f25221ab4053812f02a214ec939937e82a305444fa8e6e82a318944ed8fc3047d04be948858314be04f473440a7937a07ec5628e4e813f3c84550400f814e003c03080010d460bfc4bd8b110d5a3b6428585850a66027c09783f5137a413c42887f902f2413c42887f906ee214a097c585025d029e007806100021a8c17f897b0602050c17c8243014e0c24356809f02a21bac1fa89bd14be26fc8e2822f0756085474b835302563c8455a41518d5a0834097ce691cde4da43128380813f07049b4809e814f1ab476c850b0b0a14cc04f8e4f07ea26f452f89bf209e18942e991c5045e2164428885b042a1f9c82b87f9101a181c19086fd06fd027e35681c1209e0f649368853113e47dc1374061801e124c000400f801e029c0a88e1101be006c04f8315021603dc09786d50d3201820a8c0a7062a0a8408589f50d5a0542150c13d02161ab436a86991a164c142c283a5054e1b4442987f309ee276c98183e6814f4134007c0a7062a003c1508e1101be51ac0858143260e04be702812f054e2c8c37682c90e420b02164cf530a9e0ca45fd42c192f22f8454b8b328543003c18a80a70d5a042c0928001066204f40a885a30b0607ec67692731c1e26da0a8c13d0da6214c9488e6913b626f452f84f5047d003e18a814328d6054400780df1c0a0314097cb0d13ce25445c38b79157e2d9452d812b042a021470940c5a57a031450d8a1713aa283c4ff86a906d249c2062d36f018a1aa43c99057025e2cf44f18b44825f0bec1b48ecb05820c8a062c0c51692301c66c868506d205ac3de400f862a0544187946b027a4a4435686d310a21fe400783f5137a297c587823f02f249cca0382fb06d223b409789b8801f1b4c42987b71cd220145cd89d928b20da412f8e4106f2003a0bcc179153e0d8c48e8545156905e637581790e160d8c55b8d2b156905e647889dd1a56277a0a8c0a7000217a418740a78592029c1c0817902a215046938107941e2de41ac8b3c814f4a4410680a70d5a0cdc09e86d110a2216c3fc880d06820a841c8810685930c54366821100022b0c2b4812511ea408401f88688423048c65f8001079e17f437786a505aa3ee41088277271242dc16444398242167465b8439097b16cc25cc4711f46011c0ff44b3908211f2247c921122d08364cd92bb041a08545cd439f873e4bda246c98b087625b21c0c381123215045434483935a29cc0428a3688fb080c63544718c7a4c021c9c1211c760f441df8393004d060e090859d01a60ffc7d184710162060c8054471813634f4238447b95ea0d7c5c144778aae46a223ad1ed282511c60238f3887ff16cc8264337827a0e04368885310a247dc3fc8a61066e28d45148a2f08760ffa19bc3371fcd11be8e0817281a700040908b2d0b3a083c2ae80d288c712bc51c8a550d660fe221ccb2d1752083c91d830709f10ffe5168fb5145d0fe65278bb3149907a67a781e91cd10fde5df854b12d90fd64e2835f16250fce1178b7c86530ca45f043e78d4e1c3c45d87f50d121ac435984f316550f8e19889d0847f08fc1b1836115610f8610a816e820f04f4083821506fd0dde35984fd20e223b41bb89ba87bb04f45a38b310c322c9a1edc24323be519a1eccb7513c2252c5bd81e716a50f562ab8bd2878f49f45f543c381420c3c10c895c875f155c29f894684df37fc1378b06875b4824a4442ef843a0c0a150c13d0da2214c410821523da33c48a58ba314390a1e1438c07170e05ac50d40a7904e0a841778215014d05e60bc83aba6d208541cfc55712490e062ab853f121d0dfe2e68e6f06a6079c4dd89af06ef4c444dc43538e1623b21a0c13d137a4aec7a742d5a3d6091416a82c8866f161c2c88a6a86530ec45e1432595a23f0c56e42a181be4aec15042ef81be0bbc51b40d981b2343433d431d94ea2a1c29a8a7e860732fc3dd42ef951e26b42c68a8f1536) (ReplayFast.packedGroup 6 0x8b448444e78286051400d80b100d9138e2ce8e3a89bb23ac2cb890c87bb1a541ee41fba0ce012c10e81fb1095134e36582fd280a0cbc18f833f1a6a149c45144cd8ac641920fdc69f0d32176c0fd43718b4e0dc20fdc6cb274a07ec01344c18a9a258225fcd1320a23592257c0970036011c597448f90ae0fb4193448989ae4aac4198fd3074a32aa1c4c3a50d010cee1d282aa84df1b24137431f9a6a5092102c6cb28160bf419d831b040a0a7432981a5034e229437a420585fa1b2c19d833f280a295ca05832f044e1c1410284890892123c18f8df7034a0e22247c527213112262cf865123050c6e17e86cb067e0ceca028a57281600041978c5909c230c469a88a328d60c6a19cc33922360e1219ec6a9213901ae6bc806b074a10c47a0424785fa0cf483382470432313a23dc58714ed11d63e99051025d118e35a86b7150911062d486b724ee20f48af41f78d5207da19ec2fd08be110418985b3279e4224843833d016e050222fc2fd189e419c08e8117011a4f3a220c78b048f091c9e689f1279d091e19e833b048e35ba21cc90b076224321fcd3250e050fd61ba883087bb1a7c35189ea879b347c6ca431ba04e37da16bc8eb0b1a2442001c0031b1e23b2152c6cf0aa6161c4b289591862349a143c593063509be95180f7279d096e2da8cdc83071a747434129a25a1ed419d40f3a156503a049c59f01260f32062c13d0002036436780c50a6604a42ce8121158e03cc2848d7303061a6c1524129818a04a4007821304b619248e282d68253000423b893507b239d2062c00101b217940628a7b02422b1c10986ad0da2214c428882102fa452c07981290c8219249488bc905e6090a094c213060e04842ce85ef157604a41d2869b1c7610e2079c65107924592062c0d901e6003c1098001018a4204428817d04de0bcc329828704861102143c0d901e600040078213018a1ab47e5826f05e6194c840885102fa214c41087e107e20a1a137d08110a620843568fcb0982179494887e118060fc41f140c58bca0364079800f0426061435686d110a620843f9914b07ba03144bb8bdf18922dba079c59f109a28640798732818b031413742d78d9e000415383f105ad0f9e779822c87c72e241af8afa84b71b3c2ab825a835f48e48d181ae87c3192c1f0427382d6346a06cc13d01b1063632c82f3099209ca06cc0d906ee06321bfc989025e2fd21bbc4890001068e2c98c0281b34204428817d10a61edc35485e500020dfc06c837728121704321829303462bc206cd08110a205f442987b70d5a063406c83d91af50dfe840885102fa214c3db86ad07c60ddc83889bb034626ba1bbd2d506fe04b41bb43e393ca26c4939899c87b3196c95040d9956e2dfc93980d887570d8455b43778b260dda1bfc5870b2626ea1bbc58713990d4e6cb8d1b030e344a0c6c18d06ee003a192ceeb18f5063609e8353001e084c2f2929106fe0c940c6437f801e084c91692e086a704f41a943718b52282a1a9c37106a50dde179865304320f5c9f589d712a90dc61798653001e086432482130d5a42048e2919510a217540be828707ae4fac4eb866b1b090a1e604828713250d4e007864904261ab48ca85d525c22c3c6014325801e084c35683251f9a0d8c2ea8ad686830b7458043378fc2346440f43318d6214e2194cdf90dad0c9635689fd134249cc4da431b8b221cda184c22116b9086e110821a860b138c41242ed99c641d2079c06d00821a740794139860a04e216ac6a921950b2635b8c6685830c2c7fc42a187e2298a017c411005d0a1e2ab824284e748dc32d85ea801f04f4007426f962a2f02125c53f0aae2602007c00f27d634846a8865b05a634ec1b292750df62e4a121cd7b25362e9211fc4b71749084632d8e74841b10ec3b141c783ce06620c6c2731cd103162ca83b127363f0a007d405027a00040c6800f041a071c502803500021ab4062823f06be0fe2106c001001e071c1068211041a1ab493984c12102214c10686ad24e641c45b74211a102214c4108fe5076208442c781852102214c83883f1162a2d6a106c6cf282608345518ab3113e169c56e420d8d9e504c3568fc315422ac444f85a70649071e01a89f30486092c0e3820d1805092e121803513e60844125929118060d7c5af424b830a000400780350c9a300c1af83f1162a2dd2121c03512e62a9c55c889f0b4e2bb211fca2914561ab47e183f115b506365638210801f06343678001158e003a0c6c13d0d5a063486e8035047e28148408853048641c4231424394523f0c515423f806a28140628a3106be118a0c6d08110a6208401a86cf031a25cc23a82d6831b4204429818d047e20841218ae116da2eec8384243a3da2a8c7908ab2847f42044298c1f104208fc5dd8ad520e22d8211fd1ed013e2ac20c6c03513e606340e38adf03d208361af8b6a831b00d44f986ad031a07a484088590fce11ec106835f160e2344031420d954e3c8455c418da102216c40688530fe600042028035251e083411b8d6500721b9c1258ba5194e117c3ec40a7831a029a108c6cf001d083636888530fe6071c8c482370c960c920fdc13b0635070632e85d71aad068e1b4938482f328ac3268a68806b05e40d1803500c1068e03083150002348463887ad0df105e60bc86d480c3018498241798d42))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd460b8185031e0acc75d41018936126479893991e59016603880591b5e040474b8149220a39b20adc07100d9055e230873a820301646d78071020239b40ab8f2b187a48fc7968155085a03720aac07100e9040602c8daf00e2441202cc1e300b205540ad887d1cda3cac07b82b91e5a04042908c73028209bc05c840108420372080c05903c6056c79581551cda21f407b82fd18e503762e38f2881af0404290900c817f146c295815281631724795407188263cac0388e2d01ae128476b407180e202d405f80b3095e3b5c6808f1d01ba36bc0df80b1088609f41458283045a3bb2058c0bf01ba36bc2098f2b0162054c0ac83331cd901c605f80711e52114422c84611e4e12b479244bf99de1bd2257c4131e561286038847b8b923ca206ec4131e5601c479480dd086f172476b42b99dae0ae46d74413817e146c97980bf80e23ca405a80b101663cb424c85c71dae037464c80e31b5e38b478e8413037e01c479480bf193e0c9a209c0b1016602d40388f291e5a171c76b8c991c5a114422c8411a0523c9a204d17f064d0eb61d68eba864f34a46a541bf80e23ca40df8f2b04b3104c79741bf80e23ca47978417081236bc79280dd01cf480c76b80e58b8e3cb206dd0531e4901c607380db01c23c747168daf086e01c46948d5880e310dc12c8f3101c236bc0728ed701b638b405f8cef00e210140df84191e56128473684110a063fac1ca943b009a183c3058e810a320c9a208cf2508223cba20cc4191e5d06fe0df81bb08f63cb474b8f2b081e500479240718e4e458c0708daf01ca3b5c06d8e2d01ce3c7405980711cda06446668c8d169e3bb413e822d99623c62038c07104590d26221808b04fa0a0c7768189998e3c62038c18901c2039407383490f023b4c0384349873a096479884cb1cc508b6393916301c236bc06d8e2d01ce3c74793800108363b4c792845d191244c4045827d050617947768bcf1e3101c67958ed7045a14ac038418981ca3b5c12c8f3108f602fc06d8e2d086e1284736872b0ef602c40f5818503120d2475d44a18e561dec0c881ea88f706fc0de81bb1e5a3c8c74b851d1b3110de0708daf01ca3b5c058815b10fa05547958c1d1cd90ae643e81550a3a44ac736425985723cac12c8f2d0a364bca12cc2591e4a039c78e80e11b5e014c06d8e2d01ca3b5c25081bf21be45fc6458f2e8573096479280e71e3a0ae40708daf00a6036c716802b00f2039476b80bf081e09ac39290091e5a12840df8738875b470474b432781f6334212cc0e71e3a0ae40708daf01b638b4015807901ca3b5c05f80b519de106c1ca943b202e144419392030a4214647968e9710fa12840df825923023704075820311b10c9ea1d841b01ce3c7415c80e11b5e036c716802b00f2039476b8cef1e56056c1938c191d2e0eb424f8fe31e4d0eb60dd8511072a02fc12c91811b8203ac27688d8864f039476b8f2b00e317147964061864e09f42c283ad280a10dc23d8071018a0184998447b86961bd434e830e886f194497f43ada5fe19441d643f98696119436e43ad875a4cc450092ff00020f2c42443ad8b0a0eb4038834b0dea0f7e52b80a2875b11ec19386ad24e64b921a3d0f107050c9e95b837725fd0c6e09a915085773ad4626902a84734e9421b417f8d3205fa012c0250e9905fe11086d4800b00145c5402983ce14ba002c17f181600145a582fb00020da49c2887b101a21d43f985a7132a3edc38e8bff11122fb40148d7f0292344a0fcc6b906d240fa0bfca1f000a2d2c1ac8c0a825352749c2400582522fb438a8995181635fc3f8817d005212fc0f185a7280a0014a058117068a0eb41c280a306ca0fe486b84d282532c74002409d8b4a161c3cb8c9d1006078c99c4005800a2f54a02809d0442303c32486a9068a00045c58a1f06c208e418f837506e634e491b865b063621c45ff409da80a084ca05810b068a001415d8bd51716287c1b08afd28d6021462e80850c9a1bb4580877305ba41a40cc4005a80a084c1a2940b013a304c5c58239000a20e418d8338813b0dcc1ba808f1826287c5c5865107be04a457e8265013a19ec1bc8c0b02fe3f0204ecb8b18262bf41328a1f21ca30a404e8c0b02fe169c75f412986ea0dcc1ef83d6813b05ac605408f8f6a0bf4a058345280a08049118129225a1b2c047400595fa0994327800118e207e4002864f09920f2c19384af217d001650f8afd17aa001404e80850a463dac62b41f98002124c3278afd02322d4498c8bed05de045ca0581f8848f0d1c3628001090e3e9426682468a8716a49378d9483ff0e3422e8769268602220c0c1ff030114fe03e8c3883df206c0f780bc8a773dac36a4539827a34ea298c36920c114be2a584be8a5b088401a43378cba190c19b452986d231d21abc36906ad149632292968a4707f40428c508a3f14f49f882a68a1b20ec556450b86d22542273c453294a0e34661407389ce158403a80730162006c09f44e5826a0312134c59d1f8a387c27282688a130484a0580c48a0f372c6e885771b2111ae1e5845484bf19241d88eb704260f5c9f58d511a4212dc32d825f010241f4674846a8a0b14d42d4858f09aa365437f887510f61fcc406931f1abd140610a8a4889f324b4132895089ef186c2e9860889eb1494296820289db14a42918202845b) (q (ReplayFast.packedGroup 6 0x4e4072801111ea146c2b48fa5189504e600381451e4a01c46778185188a38b40d081ab0271051620e80d681e33ca406b80f1083a3c92078c0f1241236ba078c00700e2014c066947f0e4a43e4142813f1fde07c479681b7039e07340e884991d2e3aec791829f01e21e3441f83670b4a05da09fc007030a069409f40d780224c5c06b413f988a38b209cc5bd0de9035e06b80110add035e795801124a2353c795801112dd032e288851307f612c479640378b863cb2008c011000100ae2e485c31dae531c7964011805600446a780370196035c1e78f2f1e563ca400383f1027240a479384591c5a1bec21b413992ce25b430b896881af3cac794842f0b92170c76b8f2d03a612c42db872928c5032e618802a802300dc79484eb00e2140c27d8f2501ae15740658451002204c68828dae802300440038cef019a00c4a3f87270e5e1e7c3e283b7077a0e2c1c68f271e5e509c41a85e71e623bb4637860f19a1035e01b8f290262114406b4131806e3ca42818f25002213ac003807127b236bc018947f0e4a1c9c87c879f076e00541c68f270f0251cc28885211e5a16b40988e96802301c420580111b5d035e2818f2500e2035a065c0cb0a063c9401b8f29000e01c42ae896301af118471681210df1032e01b8f290a22032c2b185031e4a3cbc06b84530821035e003813d12d9032e2818f25006e3ca4275800700e200443c08daf1e4e102c018808ba8fe114c1c6911f0e4d00de00080cb01163c9c01584051e4a0e34275800723ea2c84716803708ba0edc3e1872f1ac2108c6d7402b800e16d4015408b811640a2065c08b00e23392057c5c51dad022e677844480b334b474b402ba66a3cb2003ccef00b23b5c0038f29015e36bc0658f2b02a60564736870d0056419492884a5088a20ba015c0591dae02bc6d780cb02a6073c79581591cda1c3407b93c700b23b5c0578daf01963cac0ac8e6d00e2054c0e781f103363aec0d3818522361c34365808b1c5a00ac06080071e5233bc1b983350dea43247938fe91e5a0a840ff8f2508fe0f942fa8c4e8197001c7948421000102e63398f1c815f001c7948c7700b23b5c05792091cd902be79580071e52420c79280591dae042c0a684ef1d2e073c7fe8e1f015e167c0cf8ebb01723c9c2519043038502e6795808b1c5a11745db85570aee0fdc3708f2c815f001c79490830216016476b8f2b029a3a5c7fe8e1f011606cc641906508464942045c0071e5202bc24280591dae022c0d484be815f016476b808b034a39b40038f29015e36bc0ac8d071e5502be69a80d48117016476b807103e2059c6d78053000e3ca46a28f2500b23b5c67781b7039a074c0e881cf1d763cb47918e9700f6052c7368c3f0df63c74228847301960adc793838d093a324c3b44007800e059c00380591dae02bc73681a500e23fec00380591dae02bc736910304fa06946d7808b1e4a00c4066805300e23a5c7f78f2d1e5e12640e481f1039a074475d8f2300f602e478e8ed3056e42a205cd0b1052e368c15e9520815f36bc0458f250816033402c8ed70296056474b8f2b0a42403466080231d7602bc625942729b63cb47938f310aee114c8d3936d106902be02c8ed71b5e052c74b81cf02b23cac290814501ae40340008cef07ba12dc03883ef027231b468a867c8117001c02c8ed700e20e540458e6d0296056474b8f2b039e148420e9203028a33043c091d31e5a3aec79385771e5e04d420b86dd1755022e1ca81a5220607c40e78153083a140c7a8827a800f016476b808b1e4a001c74b80af0172074409f8daf02a6052c736804d0a060e5420e8c9704f6405c1fe85190bb2199209fc08b1e4a03ae03894d0815f001c74b808b1e4a016476b80af1e56054c0a68daf1cda107c8b440af815e016476b80071d2e01c40458f25085636bc0a58e6d06fa3c8c02a8e2d018e33bc0f88185033622e475d80f124063cb424c87db1e320b1c14c8276800f016476b813f223639b47168cc11d76063c0e7814101d6022c7928007083a107c0df8f2a800f30643c08f2d000e3c9a09fc0591dae073c0458f2500e2062409f90d9003639b42908f2b02b20d446d741898312502a0dfc1591b5d06260458f25015e016476b8cef03120e641cd9098831301341be8238815f01c40458f2529a236bc05780bf882e3cba057c0bf030a38b4038808b1e4a53446d7802b1e3a06247768dc1015e486ca6f4189817e0614716807101163c94a688daf1e3a013c0df8f27072e0c9c3939163169e062478c41bf817e0614716807101163c94a688daf0056116424b815a8313080433840bf9e5e01c40458f2529a236bc78e8e2d018e016476b9387017e105c193899f0e5a1cbc38c87c51fde3cb424c84c3010a0ba205fc08b1e4a10746d780591dae3cac0a981590b8639b479680bf2235056e0638eeb0111022e038808b080a102c03a8dae811738b40ad808b00b23b5c0808461018e062413e83248313016476b810108c2031c0c481851dd6305a0c4c0591dae04046d78461018e130c3f587c522fe352c02c8ed706fa3c8c6d7805300f2498c0db8747057a3dac6d1408b82b636bc78e8e2d0812118439a87eb0f4a022c6b3827d05063bb40c48f3082b738b40ad8041007e3bb47368f2f0bce05542308037037e1f3c21283bd09de3caa0dfc0591dae) (ReplayFast.packedGroup 6 0x3ca400a8e2d010e3c942778453018d013602a8e970a563cac0088e6d2802108c60a8f2521ea13bc466404b81a2033c025403d9e5a004c79884b5004e3c8c0de80811e56409c793807f002239b403891f10e721c643ba80331c5a00f40268185030e025c75d827d03b202f416682e51e3901360de90271e4e01fc39c8775000e02c42e4804b9e3a19cc7944033837a004473680070322005405880b88027009c79181bd01023cac8138f2700fe004473682c500263c940268e2d0066030c00a80d50096014e02980d681ab0044736804d1c5a064406180131e4a009c79182c5037a02047958f2d204e3c9c03f840501aa36bc029913b0a6e306474b40d5880a004c06d404d80263c940408f2b01aa013403884151e52120467240d5804e3c8c16281bd01023cac8138f2700fe004473680d51b5e014c01680c901af429413540d580263c940408f2b1e5a01c42e48f29094e120421484d0810f107c85c4013804e3c8c16281bd01023cac8138f2700fe00447368007074a13bc0438daf002601540048e97015a38b402280c708a2114c6438f291c3e108c46640c7a04e3c9c1c680111cda00e400383b70fa209b408a8185030e495c75d40ad88ba3092009d0271e4e01fc0408f2b004e3c8c0de82c5010e36bc0088e6d0026011471680c308ba52149184013a04e3c9c03f80811e56009c79181bd058a021c6d780111cda13bc1d28f2d0026034406180cf1e5238b478e803d10ce3cbc211877d1b423bb42ff850f1731004e8138f2700fe06f416280871b5e0e340088e6d09de00e4003913b2462326c3a587cf22a61dd41db845108ba38b401e8c8701aa061413e80b110e63c740098d2302ea3c62043c053081e032485280ac804f02047958f2d00e2077c04484a711d23c640138f25010e36bc029840f019202b48bf8c291e6214fc0dc81bb0759021e7968071010e30a479840bf81de3aea043c0271e5a077c0388089094e23a40408c351e32409c79386370cb600447368f2b1e4a13bc797840d08462e5c2878b9c804f022402580811e56106406480111cda00b479681df00e2022425388e901023cac135872722c602fc7168191010e009c17340bf8e4e427c392878f002239b401681df00e2129c4748f19204e3c9c00388471a8a30a413e81851e6205d400981128113020423d8f2a8103201c7964015802239b40c8801480ef1cbc3e294a4809b36bc022c4052171010e2118154807f17147954027802a012c00a80111cda00cc00380271046114401f8f1d009e19cc65d85f308360e5425292811fd500fe13e82831ed63c6200acf29018e00447368033000e010c795803f1e4a101c2778c1702ae1cd400a8136807f010c7958f29002239b4019803f1e4e116424b825902b500fe01f8071008a00447368033000e009c228902880873ca40268081018e00447368033000e109428d85211e5a3a5c03b80ed0ea6458c84f8c1701120454792845109d6010c4e94081809a3ca406380111cda00cc04084250f023c9c22c80890e621f2405f877901cd02fe21287811e4e3ca40038f250916469c2da8f2d0b4a258a026cf29002239b401980071b5e311479280bf004e1164793804d083a1e0205fcf29017e36ba03bc0111cda001c288852118363a5a026c41d0a2200447368007007e51cc2908f2d1d2e072487090130e5635842158dae807f1014038803f01ae013201fc40500e23cb401f807701c900fe81484050f021444255807108a211b423c8f291c5a031c24c81011d2e01dc01f410180f20044736800700e203b40e488df21c20ac43a9923d22c645e476b40e59b5e10143c08511002239b401680071d7640a4228846d08f23ca401f8e2d018e3a5c0c781310111035e202807128e63cac20a8f2908da4e8a060c007059a3c74058c0cf03d501d62128074815f103479740ad806209aa026c0771b5d012e8418dae808b53446d7403f9e5236bc20a85211e5500de8418f24804f35840608c408023035c0138011099240a2008c011015a3caa008c03f002207740e780af1e59004601b8e2d002200fc0228027007e129401b8e2d034a3b5c2e2901b1e5901160228ff4806f3cbc0388011007e441401b80d71b5e3c94793838d080a001c31180c108ba061489985e718863bb201fcf27006e3c9406b84051e5e02b4795804d008a00fc0258e2d1b5e3bb46d185e7226102b6013842101ad013674b804d0a22144c796853300221b84153404d804e035c2118e971e4e00dc79280d7080a00440038daf00620134052872521f20a7c4678eba814b36bc00380691ac23b4c6d190b11c59013601b8f250062035c2028007030a188c71681a503423b5c75d8cb304d500de013841b01ad009e6778f2901ca3cac01b8f25009a02c479685c91dae029407b870d22361b2c17e8c4f09ea210401340a59d2e035c79480371e4a039479585c91dae02940588f2d096204e42889000814b101400380ad014a126c25d81011e623c7420f8f2f1da636bc6be87270e5a458c38c834905c6111c716413981623cb40e980371e4a3ca406b800700e2107c2588daf019a02f41588d2d18fe3aea078cf2b0b863ca2058cf2901ca170c795403781ca3cac794803701623b5c90480f08263323c14f40f180e202c476b81d31e5236bc09f81f081633ca405880e59e5201c407881311dae))) (q (ReplayFast.packedGroup 6 0x23ac37282d5042610e40c1830e8163033c06b80b1090e243a06bc0d700c22434067864f0aea243c36d84d50a6a1a4c94f85f70fe6229a06bc0cf05da0002067c0cf01ae0e04000808719fd035e48c8cc510a6033c48c86a70a5a034c47589030e92245a067c919019e437403089191216035c296890281af24643268e4f01ab0d7c48340cf81aa000406783cb0992243c008842e81ab246486e8cc510b21f9c356856f24b2245409e88970ba2245c32e8604819f246409e85151221032e486806109aa47f2064d15b083a0002063d3e5000102c6327853300020bb403a806111ce0d2c10980af0442087411286dd07f2008c3388693016244dc16e83a5084e19dc32d929f079a1e745348a2b0492268a061c58b10a900a60878028818316741c940bf8b12314a05cc4bb074d02c637989b2815f089417740ad8aae0a22055c1531b5d00ce1af8032814b04d4840403f8fe647dc01f40758af201d204ec6451ab5025e30d91ed0f362342045c369199d0226a02834520ce0004047832f14ae045c79f82ef1b760234694408187b6012203ac3cb24b21324022407196f225440958b0c80a7014c556405da6424c42021c5630aba010c4c1853300e201742ce81190242264427186a9131624b4325809d06be254202ec0430ac6017403a892d0c8e265a03ac05d0ac6010c38b89910c86265a02ec0430ac624042ae898300ba1c5c4c886a900ea262a02ec0430ac6087c480855d130616a435b8919111a222c2998405125a0d8c040808713221aa410a8833193a457c8ee849b01a2078c0f28365058a0e1c1a0805c810f046c09182ef0bbd02062b18043120215744c185a9131616d403a86a913224fc42ef8e590746481c02c80691c9501d66f7895080e3158c02183a50792140c1e7842712f625b44c885910c9201c448083d7062a24b44cb821306c617541554071884e0f5c56383cf0792140c1e884ff0b6606042384043827a01c403a855d008501c629986d710a601c42ae808111fa252c4be91f727ea2612040cb1d00eb01c42ae853300ea25f449b864f27e24f941e786b30d32011436884b710b62034040407580e2157429986b10da2216c40680750c9e4fc49f283cf0d32011425b80818dea161499a85ca80eb1ac4368885102fa24ec6d4894a80e3031458e807105be10c429986d710b6203442991f70aba01d4040898111fe3ed41bf40818dae063442c40758dae214c410807500ef452c109940480eb23fc49585930b8101c6299855d0a121b5c42d880d10a647dc410800f0426452c4c0896b11fe0cf40c5898880d312344cb4067923e17e2032c647180501664b6943712010136100804c80a714045a4404d84ea4bc4913404b827a1cca024c22f000d01163279137074243f2021c00128160d1403393f080830e9473c403f89ae27ba01ec3db000d00de1a2940b053a06941a340338bae1974015402f868a009c140402d8db610748ad402b8c8e099417d8356804f0fc400a8011014607ea00ad305260e193c7f583ed2481004e9df90da8023004420f930480230fc4020806d02da03849e44009932e2fbc0878a20800f00240038f2c8013004c792800108360054078400780123b5c015845100263c94000841b1e52409c79384591c5a33d40248007004e36bc20280111cda00b406680650e4e427c0c28cd51d7603bc08a8497002a3cac03881d3096202f480e82b10a6a0162015c007004e36bc0008405002239b401680131e4a106c79480cd00ca1cbc3e29027253a3c9a009c0151e56000420280111cda009c6d7802d00123b5c8138f27000e33bc1c684ef01163ca4797802f1dda00ac3938d6100d202947168ed3008e004a015c0111cda005479584ef000e009c6d790271e4e0e34000802d080a3cbc0178eed00123b5c038879f213e0edc228845d1c5a4a2c0c2819d017e21ca00ac001080a009c6d790271e4e001c210841d1e520054792402781d6009c79580431e52409c79380111cda001c7928039071a101c22984ef076e1f443d58f2f027a156c288802a804f01c403a4015a8fe033403b401390ce317a004c00901ba00040048421007d00268138f27002239b479680811e56002424b8f29002600546d7802d04d61c9487c80271e4a106c60c83951d2e032c9ba40279e5a02048138f270012125c794849f1e62004c79580111cda00546d7802d04d61cac3bd87270f3e1c943c780ab092a01c4277838d076e114422e8435086638b43e68ebb03b2481405e81d51e32030478e818511a64a2c77640159e5a02048138f270012125c79480131e560044736842321063c94277801503ba14ac6138c151ffe008c87a8f2f173e04d40a34015802239b479584ef204e3c9c0038e9701da42e40568e2c80273cac20c8daf210602bc792400981023cac00484191b5e004c00a80451c59004e0408f2b001210646d7803701023cac057800980263cc40138f23037a02047958f2d204e3c9c03f80111cda01c40048daf005a032413580530e560adc15e877b1e3a481401981d91c5a172475d82971e52061c11a88471e4900260098f31004e3c8c0408f2b1e5a409c79380111cda01c40258009007a0adc15e8f1d240a05b40ec8eed1d7603bc0c3808921063cbc79285e7071a1f941dd87c30e9d00260408f2b1e5a409c79380111cda01540048e97009a) (q (ReplayFast.packedGroup 6 0x1dcc02e88dd0276235c0808889115222441b181e7032904ee04588e300f601fc669880310f620243fa85a70b0e135c2a584f30216502c45f8da51195017604588e300f601fc66991f7102a20243fe85a70a82136c02e86b704fe04bc28b88bf112205241a294171996235a045d4a10a6600041a584871d6241b41ed8563032e04ec030808b027e1aec0a2889d009222d20a2c5a900f601fc26d805d0afa4cf445881491995022e03d8887110a022c441413f9166012444d413b9132012445640ed81da099c02f41398b6a0afc7c5411ba0ce41b4002831f06720d9415f831a822b04e40628b1d027603140528853104204d409c811b0c9609f42f286a7001e084c8e285ef074a0004a05834505fa509409f811504dd04fe4df93f713f504ee06281350d5a04e408d864b04fa179409d94050002502c1a282fd0426509461891c51f9a09bc1ea8a0d0d1616a43ff413b818a2c7409cc0c504fa1794a02940b068a084ca12810b05fa04d409c80610c961ab40528c031f9a4714429835f0d161fcc58484f304de2db209cc0610c96031409a94050002502c109810b027247141af84770dae4a14429868b0fe613cc1f88b6c827304d4030864b1805046e0c280d90c960d8c09a81a2804314cc010801b023643bc1e7853c826f064c3b59494826327a40f74113800204061eb841b138e0404185830d07d20f0a080c2f323ea1bcc3948c31138e0fc41578b21055e41fc37c404f89c21b2c17e8101280a0004618855d022a0efc09886991aa6112400683f10d9642243f6804f0276044c19690848263501417e81010002045436584e107e212ca08ac6cb09c247d437883f107d211f2089d027014642ec006410185fa342417e817f17b642b207fc96d132e4d8c4c540f181e22f9a079c5d30c360f82078c54b131502d60628972816702cc05a84cf05ee4e8206ac0f10a6604f4367827101aa092c9b4820f0a5a0f541cf864711e50356125864304e214cc09e895701e64204429882101a903ce32180f1027a300c1ea8361075d03c636785871a4d03be09e86a70dae214c1b885a90b4e0e443a48bf481db06d40b3817281d32a9c0628aac81b7150440940cf800210148c5402d805a036c00180cf0d821b0c36286d9129a24bc4a385a9016208bc1ed8f3d18d21f1c75140e5a542000206dd4a1000501d602180f2805b00b400180b100020bb4021894b0c361e144a6402d81ca251406d894b0a6a01844a78003000201d44a18645005a25342d4865d217a0f342298542805b000c360802c81cb000c243894681b702c430d894d00061b04067d08b000502fe17e8345280a1b242d9831f279d000e4a88003129d00e61f880008007000c321864501ca03a40678039027a0ddc06d80be81d3000c07480e7019e00e4001864301d21b3c49480eb88d6213a074c6450c860396490852d12cd000e0678821027a000c8a58213280a0312001c0cf007204f4074800301ca02fa001c0cf007203a4353825700061e52074c0e9019e47dc09e86a70a5a259c840859110a21e540be894b130a169c21d906f069a334a074c0cf0d4e14b407388fd146650244a540e780020bcc26480d1857648da067c6ad027a47ea01cc6a70c8e03441af87950b0e09f4067827d00710346353874904fa00e447840bf924e247405f885310ea02946d2891a817f161c43f888101a202fc49140d1a3ee161c35686a7103a4ad439190350cc61984068836d0e721dd4850940902d618bc2bf40bf8d9e1a9c299839f000230c4490940920b623b201cc647027a039435686a710421fcc8fb80e71292161c3ca800101621014a3a8a4b023211dc4a292b5065240d48c480bf01a200e427340e78c8e1b3c353835f0f2a01842c380d30a122612072c6ad0b4e249c4a4864706be184c4b880e510a61edc0968b1d1271039635686a7014a1b4449c82a51eed036e2d386a7000623ec49380cf1292164c32388530f2602948bb812d1271033e47d8749124d032e10c82ae8163032c06d8919019e02c448980c501c3412c1a2832f2831032e06d8919019602c4489890b067a214c06ec0a50189036e84580cf019602c448986a90d221b0c362904b121e241448586490b220b2448340cf81b63ac4067890d11d602c4489891901b2029442991f7120e09cc48840db819e137406580b11226245406d891901b2185c0528c0310a21904325817d1206437417982431221036e06780b10696035e36e8d3501d1033e00080cf01ae0d2c48c40d7819e02c4489834501b1033e058891301ae246406c8135019d035e02186e2819f0b5c02180b11226036417e908110a61ab406580b1122639a495986491206242c18283c2819702c448986e90002032c4868043019e246406b908110a6208406a88eb06c2241a06acac714f63b54090830701fd033e00080cb121a010ca5040cb816213ac06780d71232032c1a586dd0d221a5c8258d350415032e06a80b11226000406780d7123215e448784eb08721bac32984eb019614d49a940d78162139448940cf800202c448980cf1232035c4858331121e4204429882110de0fc448a40d781ae035606a890281af033c48c80b1122603140528853106e208435686e9120e0d8447582ad122d033e27586e90162244c24382471d620d2c4878905122a118c26a85d3120e0d7c1b082fb1206) (ReplayFast.packedGroup 6 0x502ca02863b0466082a06cc04501b203bc5bd800107b20522077c045009701fc0004045850e011409d8a92808b00040a3811b0d5a003c112821d06061b9c3678c712166012c2d093e5010e33fc1e78021008a03bc7a1404b8096342a0a4cb3f06d214e20a3c52d04fa1ab409d80dd01b22cfc5bd8a1115122aa417d83691e4200047248bf102022f8c2a484fd1f76227c7df885310a216ac3db905728b20c8431881d6827705240a5836114a604ec5c08247007a3ac41f98b048277052c1b0814916f6051c06c940502762dfa0a5c149134a28440a58a1701b21894052940510a6084c410914b1429052e4d28149048e00f475889cd045e284a0a4c1490a5a08840a5836111ce285a0a5c8e7170105260a383ab1375051e1af836313bd0516117803c827702944298821027a084c8a58b7b0a5a2ada032c13d06be019209cc001006a02bc08b940a825b04e403b8001025a2bb409d8037167d04ee09e81331cea2fc41f8843c806f0bcc3298036825b2f14322813d0d5a1b4c42987b706be04b46018b3f163a27ca09cc077027a1ab436988530f6e000426486510272024c42b813b04ca04b459f904b068a023c8428756827701ac57641398002132403b813d0272191c03f8aed01ba48dc1088b3e827304f435686d310a6000403f86a714222aa4a044077818a1ab409e86d310a6208403b411b846e18b43258ad08207016400040ff958a0f1a07dc3b103ed00fe2a5803e81f3043c23a40cb825e00ca01fc5a7007d032626b85a70712462204cc9290c8e263a041d4a1000215e404c88e7015e008c041409981921e12041d4db08424ae200ec961289a007404c80ca8037000400d82211aa1006e9f583d70952088c00d8c7105e6195c10382d310ca026404186f50b424f8c33640e181f20384542906d007a0d2c129807b057e16d46e840f981c20d2c09c40e1800a03845fc80f9000225fc08c813d141a0afc40c40f9800a2f742a48cc510a61fcc07c940b021635945f940f996722ff40028bdd01c22fe42968ae91fe62dda070c005018a17941a2811b280903761a28d348007000c383405b8006016a068c003087d02e600187468143000c31940198006006204ec0032239009e00190a8802f2f5c56c826516c9004e2ec91370d92313c20f80a30782004c1e993a511aa04d42ec841d1ffe02747ee40138bb2004c20e91368027004c69886c90bb218446a081db22b6180420f8dd3080a004c30880070632009c7c280cd038a3c142fa83cf1f123ffc1f88d310bb243ac167831d19623b4c7a48017218e38fc87d87251ac1009e2ec80a08027009c2ec86c90c2a178411e80130143106c89b40139f0a0fac2ec861524b240a4050841d083e004a050cf7f24b21764a178f7b2076114c7c78fa517ad004e2ec86151a623ffc21783d30026408404ec10301f60a540194027804e49641f783eb013a3e1406a84050bca3e2420e84251ef6374c2258031019a139c7bf409d884203547c44089a69e0c5203ec17b0bb2089a03dca5711cd01e650d8359170d01d68a58c0915e247b4546403d86963ac401e4069948a2a1409590610b521a348f44059810e0f3c67f8209043a089473890ef0de64f8c2108044806701e401980690066264403c802d1a6a265c1a293eb0baa24fc32d80590d72142c43c834f268a03fa019c07912da0274496864d000200b4058807b0066001498393e5042625e44cb86ab1fe613e403a81fd127e0b7404489008067000404e807d1ed6265c03d802d125a0d7c03c896d0c9a13e42eb80330cba32f449f83451a0501f603d85df290e01f204ec079000208846388309260a497c6904079800200b44c5807f13221aa404e807901ce25e449684d7132e03841af85d509f224fc35c87b928b10276000807f1316240404e8c31017224fc050940481730d6401640a185fa0d14365831f176902764c5802d120205ac2c68361130616bca4a880f0f7e46cc49f834528162d542da8ec880ff132424792590796011203ec979260a00541d28983054e0f3203dc21f00f20182035c2f301a100fe01f806b102a0bd203cc12100f601e4000407b8002034c02e806880f3010c0e5405d958e29ec183805c80eb24b401684f906be3f22034c92d00b20d7c0164059800602c44b685911322265c2ea86430d52222c3c887930fba1f8c3f7904700ea25e403c892d042a2e3c155895f074a0ecc0218ed5131601a49a2890100b23f5404e8cd308ce137c130826302ca02e203cc991132e25b403a89790c861aa42c88793208e044c4c185a91b12262a03ac5910c861aa43c887dd016218fc10a825f125901760508cb7043201d2001c05d00f6000c09e807d00f2499445b400380f6017407c80031056220a001c07b00ba3f6c02e86cf0006221c1b4813a80fb01ec06e805c80f701fc42987b700ba01e406288b7028a230a03cc07b00f201f41a2940b011e38bc8de8ebc81f303e402e407f80ba214c03f80f9826a0004197852d280a502c10e830301f23dac760407f80ba14b48fb87b70f3a01ec03f814719a623020a3c05d000200d41098147028a22820a3c07b00f201f41af835b05220a3417d864d05ba2194457414580f601f41ae413f8a6a4a7a09dc07b00fe334c8fc938481173dac13c82ff06290176045888d0116238c2c3807b00fe01e40008cd3101e)))) (q (q (ReplayFast.packedGroup 6 0x2a0c0998b1d1485015601f806100ee01544d38a5514f201942a486ad209e216c406885323ee1fcc328807880cb1524356904f10a205f40328e4f0056029a032c6ad209e21440be803f06be00ac518405580aa293c2a48cc510b6203442991f70fe601dc032807d149a025452c405580ee0194296805506be28ac0488a29146a025697e801881231524662885b101a214c8fb87f300fb195403cc0c90031015601a821d00aa14b4000806100f22a4c0bc80af0a92008c3388019194e2e942d38457113e0d145ac8a7080f3215c00040658a5a01844ce899900ca26aa03bc03f030a01dc52f83610a5a295203bc18500c200fc03b8a55149e000429685491c9e289432680d9149901de03b8549198a214c8fb8273003101de030803f14f214b4515806514f901be06c800080ab089401a4051801a328201fc0c501ba045406285e5000201dc09a8abd007e2b8c58e82db13824a44a038ad6807f0314a05810b0d5a01dc00c90731255009e2ce8cb7024212f2012c055117a236c62488c8801b00fc37782f3055e059c01f86ef05e60aa43da82af01223ad413e875f01461d443aa8057056a46440fa800d004a45c48c7802705c203d2006c37b19aa003439f844d263a443c66f8495004d00fe01f804582da1bc4133838702ce06c201fc0a302d21bc4377827d06f606c41bc8895035e009404a829b0ebe01bc8a4918f22e247543b393c3013a12743b1402980662e1c00c803f143605ac028800100f200a45a48beb0d96502c1a29405065e01145aa8cac807f3a1400c800100a222245f58589170e01f401f80c280a32e1c5fd8cd901962d24a058345065e00cc0698a1b163a03fc02840d3821600640c2858d06c205ac5aa8ec9026e4bcc895806d1d06053c6c840cb970e0bec1b48bfb00323edc01940818632020400240c397d600646088bd10186200c43d8da5006e2d22056c1211daa2c947e28269054625ec71e407d97d601f450d80a98052006203ec07d015a2fac2c78b2315f219445c38e0300323a141af848880fb3a147028bd1015a2fac5918af9003201d41af8b8680eb135c2c7845a80d72d341b48b8c80cf3de47b985771d85017608c800080932a1c0628a82808b040427088a280570bcc32982430033000400c85790032020c0158019048e0d2c75883db00ba011459a8a810092038202ec0191d6202c449c8145130d01162da804514822d042d4861b1f1501161ed85b5025601149c58049057d00ae2da926d130a2fc400c824706962cfc5018f9680330174033802b018a18040528853104204d4a02821300ea00dc00c40678056017406280dd0056017406285e50032000403386c9068a0fc422f40678056017408a8aee80bb0174035802b027a420442980670d4e006422a885700fa2bc496b8bc906be36b203ec067003200ac22a80351ed631c43278185015228bc0698493044a087456e90b302722c543998aa515ce3c8403e8aee815309940328d11196901ae02e802b027a420442c87e700ce00640c28b7f14a6115463880d3092600d45b49319043a02bc8598b15022e1ccc5b9940b00fa2c144688b7c80cf14b4015405d96f600ac00c8985025a3012015c02b259e01745798b8106be019c6038a8f042a00ac5e586490d521e443ee8709181a099467c8ce108ba0a4202ec0dd168a00ac5e58067180e2e0402e8be701522fdc0358039000902a605484691b5101765c0801902262fdc0658b4505f60004298805c81972c7400c406b97022a3c0158bcb00ce301c32480190c3601ac10987e1103e415c2948b45163a2a3c5c0802b1796019c60386490c3601ac10987e1103e415c2948b450ba62f9ca05810b01e20daa035ca8f00d6207c82b8529280a2d12035c067180e2a3c30d802b179600644378001158e2f9a033c019061200ac967864f15e618ac00c8b8106be01ac00285d922b614ec033845501a60f045f38c0d0d5609947f98797168a1fdc20f875707e24efc28f8ca480d72bcc5c0835f00564b3c315801901a62f9c35581c1181900ae00c802b01d6301a015cb8100d62d1400c8c0d0baa039c579835f0056196c072406b8ca200642cf86f501962bcc04a806b05e643cc262800d073a4f42065c0190b3e303432886f51702099404783451a0901165018ea0803303bc0008019008a0d2ca50856304161a5c845404580320d2c69a4019800203bc022813b180e285c35492cb00322f2c324833d0f2220543ee80f901962f9c12f8c0c81f3011400c8bcb01de301c3548a8f142e2bcc10a811b03f9006602292cb01de301c3548a8f000204ec00c8af30c9608543c8870902360a3c16e8864803301140778c070032190c606401984fa114402292cb01de301c35488e1151e285c000813b0f2a20540658be700661aa437687730e1e1fd43d8875b03ce152c07c810f032641ac56982f102c20574195819903920ed41d4868d09b21e9439a87312246006414290d5045605dc1b48320819704040658bf682372e041328c0c81df03bc10d8001010603bc1108045142e2f9c00a803301f22fda077c001008a020c50b805917ce1aac57980d91796231c04285a12596193c09f8bf7002a004490387410de9036632787ad099249641e583c5155e433a022c147008a000426480d9006a49641e58aaf204e122a06cc0d905fa00040228147068a) (q (ReplayFast.packedGroup 6 0xb6c2af80cb12f6022418a40cb8aba416c08082db0abe33f4044c03302160222064c55f0aba416c35a810105b60e9467e80330216022411784f6811300940448078814f157c019855d20b6009401480050ba60b6c08080950676157c2ae905b004a00a400285d30d520b6c080809519fa042c376816f0ee6186c71b8089814e071a027c1030d96013c270808902465014451830d07bd0226365804f09c20bf40009351138e1bc404440c79efa3e0c2bb8ec4818b10141dc409f880a130a048c4a518a901de2c78682804b0244012806080a301d41b48062809b0fc4002401d8c360cda006c00d0001006e2d3876e801b0034004400f809a00dc3248034801b0bcc43293eb001e0bcc329867f05e6194c26393cb24ea00341aa84c0801b003437a89e903525144754400f803600a42ea82f30ca600741eb93eb10ca0d0c25b84c70cb619ac05e800f00a227a41b283f10032018404f936f014a2c6c735876c801f194c007401d8ca60d0c9f5866b07ae131c05e82f310ca0dd4098801c805b01dc2cd8075005a0d64031407780ee02141ac806c804b0b6c000400380060092040c003010100a600180288187000c08340178006005a05ac003277100ce001803280a7000c0294071800601c2056c0030a1900160018004814f000c24140a580064ac204fc003222d027600180de8133000c651409580063812049c00325dd024600192bc811f000c5f0408d80062cf2043c00316f102160018b2880fb000c56c4079800626b203bc00313fd01d60018b3280df000c572406d80062d92035c003157d01960018b0c80c7000c5b8405f80062ab202ec00313cd01560018a5a809b000c539404b80062baa024c003150d010e0018a36807f000c507403b8006275201bc00314fd00b60018a088013000c004801b005200b4510800d19422fbc7438bd70762006401b8b4d00d600cc2a58128805b000c5c6801900120d6406e8b4c8013000c57f8b8d06be00040168a21006600ec02c8bef05860024355804b17ae4bbc04281e719d500ee001802d14422a6c0008b8d15fe00a410a803b000a47b440f882920ae1e842948b4d280a0cbca058345011e02342d981250c76295c00382db17ae02141248e2f0c7235b201dc02d00765014197940b068a0bf4364808d0b6646dc092941928d900ee0018b4d005a28845c68359003100b60018033005a012c9778003000200cc016805917de2bfc5c6835f29562f5c00186ab0032493403a402d80062a6c0008aff171a0d7c0148e030d5208540168bd7006a2fbc02e8ac6806b16442a580fa805b000c00082db0ca2006492692e517de52ac244402b804602bc382402184a6373a001c0030042000401583cf003244dc2ed80870c9e271c06a823f21f900ae00180c70043000c296803b0dd2000c0158021007e1b3c3568001006a0fc406a9259027a1b4c42987f300c21a9c587804320be1bcc462856905020c3423880ed02c600b4495811f1279010e1d28569003216d47d7918917b100ee001802b004200fc356800107e2035492c813d0da6214c3f980611c9e19040a8930320be0e9401d9127167500fe001813d004217643278001112e4c1c1f7804d24b64204428817d0032169c6bd865b07e2096a01dd15b0c9e39d432d83f1147d008601080030a5a00be000885700dd00860158003027a008401a821323be006c7b5908110a205f4017803f007619746bd801880770184356813d00862d8c58581e9045e00ec12e4043827a0d7c734864d1e422c9a01fc13d007e2aac7908abc807f420442c87e7008600fc04f404391a22a7201fd08110a620dc00c843b0a4900be0178ae115f6025456a402f80c204f401781e906be0f8c5b6809516c100be31489ca8057000c09e86cf005e0002001c0010092010c0158003007e04f416d92912576300a024c02b000600fc4de40438006010c0158061007e04f44de8c02808700ac00187710f82010c00c402b8ca6000c000800f85e621949f583430039000e001803700a202d4662885102fa00aa001c03f027a00042028055001e1904373929100920a4c04c8fd708a20b6c26480930d660bec2ab8fbb00321a743e0825510a621448398111021a135c3f99057021613c4a0f8315071e089c0f98002801f015450c8001027a017c00786510992024c825806d0e65017e02a8a1900021b3c01f813d004242cc02e806112e6300c6628063149621643f380650e66412c02f830d07e20a0202fc0010d9e015402e8a1921661c142d9813d0fd2017c03b823b098e34940d681ed27aa0b6203bd24f08dd017e367800100aa017401f8973143242cc09e847119060fc402f4065807e1b3c032835f01d23c8457a4065960e23445c1405f8ad2017a02ec5b30b3a048416d84b880ab2c7402a80a510a61b3c01f813d00421a9c03089730f2a292ca059405068a045ca1283f514ae4f1c102856902823d7c1be83e680ab04f432092910b3e50141a28465284a081422f4049970a191c55c40438a92331442d880d10a647dc3f983528043010c02a852d00ba297c00082db00ba266c09e80350d9e300c840885b010e02bc4068cff004202c4564886d0031010e02a803f14aa010c01f89a700020b6c53685910d5a1b3c0588557105613f442d80a7101a0374080812f0091010e00082db007e295405688890086) (ReplayFast.packedGroup 5 0x2ac74f8dcf1f12094c04c40118006003c0048061001a00bc591801100860124220835f00a90046001800b1bb6001c00780090ad2295c0108280801f0024153400b80120a9c0048061001a00bc007806f006e023c0058b2308820d7c031400fa816042c0048061001a00bc03b804b010e0d7c0528c2280170004004940b0c9e0874057801301ee0904019856914ae0a0401080aa80130024006800b280a502c17e94250d96295c824833f0146149c101400b80660004007830f062e0fc45b3811d0015003e0048029001a0184000802f0e0a004404e820b05f20fc416093a9000a003c02386b508a2132400c934d01fa00b2008ca570146000482583f1001f003401980090052084c007802f010201d402f803500c9003e006804300aa0d7c007400b8016020403a80a90075002e01b80a900f10026000801100fe00540518d0b092602bc18881170b41000e001834500ea00dc006806f00020184005806300a20d7c0048127002e00a4079804c802f124c00a80af061a0fc42748109000a058c2948d552365002617d86b906461ebc3db8f090011002e1a280750066023c631806280071aac019834500020034017858f014e043c001800b007601e404e805d0dda1c841f885290009002e00480330a96029c0858001001a005c328904b099201fc00c91ff008a00a42d382130056002c020925c802f0034053810b0116000400e801923fe011404685a70056002c1068016803b00342c786ab000200bc00e80290926006404485a7000a42f435a865d08764774036835f00f90076053810b001a163c35583450002179400e821300a60c5417c83f1000a19740358f7706d2024c021401d806600341a2802f007200140358085015a0074021406b80ca01ac04b8054810b163c3558f77006b0d7c01a8084811b47fc022875680070d149b78033014e152c2c786ab001a00bc00180a100be0194046835f09aa16a43ca92770ff64cea050c6ab001a00bc050804b010e0d7c0fc80188143152c2c784d50a0a318c095945d0b524104162836f01b61fec40087fd09361fcc8fb875d102e057c050910902e2006201fc03b007e318c02e40a7814e00cc1a2800d005e02d40648008816b163c03280b5172a021a064c54b0192012c631805e8193163c3558f7706be3d4c04640a780020fc40198019000a169c6bf87f102fa4ab40044093845e0782017c02f001a024a017c02f0052190c004402f801a00ba044d34b260e176471a8fdc809f000402c83f10abe04042ae905b013a157c2ae905b004a00a400286a905b6040404a804f014e084c02986ed0e1e1dcc3ea881101923b6c2ae905b0202))) (q (q (ReplayFast.packedGroup 4 0x18e46e8400980f6000a002c0031d62121ca13800900060004a5080050ac6035a004c00306ca0e0c1c280e3002602ec2438009059a0bac1588eb100220004a508a03083a0244212840311ce1b74011801f07161c1434b8c21013617941888c7f0032325401e8d710a0e019c06380570062031406687cb0f9e016c0688f8c8027000c1b2838503da3ac4243800129420e0c07180bd092a12c420e8091084a239c36e92230d2e0c4463f81a50032000c24380010022280c1b28c951d620f6c01e82bd1ae2141c0638057019a02e43e2809e802341b4001400f9b8e02c2006c3110cce04141338df08017050ca0d83010625001604180038006013c00082db00b200a4354800b280a0d14a0b8213004a003405f8095284a027400280070d6a174c00c800f0c06169c8ee400f813a00940b7400b801a000400180110026027402c82db012a00a43548033001e002a009c00300b20b6c56380c114f60c1c01340118006000402c800d07fd003e0128003009e1e5c406812f01860062005c003009e00fa004c0b720a9000e01780030012002c18b810b001e00dc18e80770091003e00482a700020034a02830f092600a40048033140615a474f8f0300e2014c10a8c630095002e0018009000200340058ddb0056003c008849109263164019856914ae) (ReplayFast.packedGroup 3 0x1c0028f710c06005c00a400d8c02002484a400b80060024122800500e64ca4005941b001a003a00bc00504623dba00ac601000e00140488425002a005c7b886031edd005e003801b0c06005c770401b9dc6005e1be867c802b078c00a86031baa254c12980b0802b3e2c2e38f848013002400c40139ede08a412682511b8e3c040b68f5c801f001400740119f4a000a004c5a70006004405b80bb0b7600147b682cb28ee3d84003801303c636dca5084870002280c0048a7b0a663a846e88061049e02c4095801b14a1004e00180051eda0b2c10b4011816e02ec2dd85a7000a3db41688f4728ee001c1658f610012)) (q (ReplayFast.packedGroup 2 0x15e47d286e30dba4ca42b186910d2e31f42df88e7016634d452b80bd0056082c8e681b703a20614825844f00321fa428380670b4e00c476f9113019d00160018009002209140038001000a15e400980110016001405880e10a8201a2005c001000615e400186e300121804122800d0016003c1188014801f) (ReplayFast.packedGroup 0 0x60d2c001906d0006002400080050106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42289 : (runProg 6 (evenMask 217) (s42289,get4 s42289 0) p42289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h69 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42289 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5013 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5812 u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z247,(R Z3983 u76 76),Z247,Z247⟩,⟨Z1078,(R (R Z5157 u84 84) u109 109),Z1078,Z1078⟩,⟨Z1963,Z6148,Z1963,Z1963⟩,⟨(R u57 Z2933 57),Z7173,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4749 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5419 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2175,Z6452,Z2175,Z2175⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7522 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z4872 u76 76) u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5564 u93 93) u109 109),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2320 u61 61),Z6744,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3498,(R Z7759 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),(R Z5052 u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z1849 99),Z5918,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2676,Z6933,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,Z5211,Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6232,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7254 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4773 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1363 u28 28),(R Z5456 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2224 99),Z6524,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3339,(R Z7586 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z683,(R Z4910 u84 84),Z683,Z683⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5672 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6795,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3534,(R Z7813 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5094 u84 84) u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1893,Z6016,Z1893,Z1893⟩,⟨Z2772,(R Z7007 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4391 u93 93) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5247,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2045 48),Z6300,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z3046 121),(R Z7341 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4814 u76 76) u93 93),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1392,(R Z5483 u109 109),Z1392,Z1392⟩,⟨(R u48 Z2249 48),Z6600,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3385,Z7639,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4933 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5721 u117 117),Z1741,Z1741⟩,⟨(R u48 Z2458 48),(R Z6829 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3608⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1027,(R Z5132 u84 84),Z1027,Z1027⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R u63 Z2839 63),Z7068,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4641 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u32 32),Z5272,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2112 121),Z6368,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7451 u28 28) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4849 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 Z1510 62),(R Z5537 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2276,(R Z6704 u116 116),Z2276,Z2276⟩,⟨Z3443,(R Z7694 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z754,(R Z4973 u93 93),Z754,Z754⟩,⟨Z1761,Z5759,Z1761,Z1761⟩,⟨(R u121 Z2548 121),(R Z6861 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z5019,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R (R Z5828 u109 109) u117 117),Z1830,Z1830⟩,⟨(R Z2637 u35 35),Z6896,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z269,(R Z4031 u76 76),Z269,Z269⟩,⟨Z1082,(R (R Z5166 u84 84) u109 109),Z1082,Z1082⟩,⟨Z1971,Z6176,Z1971,Z1971⟩,⟨(R u57 Z2940 57),(R Z7186 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R (R Z4756 u76 76) u84 84),Z436,Z436⟩,⟨(R u90 Z1317 90),(R Z5426 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2185 u122 122),Z6472,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3318,(R Z7537 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z654,(R (R (R Z4879 u76 76) u109 109) u117 117),Z654,Z654⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5577 u93 93) u117 117),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u62 Z2354 62),(R Z6754 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R (R Z7764 u28 28) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨Z1857,Z5964,Z1857,Z1857⟩,⟨Z2686,Z6955,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z314 7),Z4247,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z5217,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),Z6248,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7262,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z499,(R Z4778 u76 76),Z499,Z499⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R u99 Z2232 99),(R Z6548 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z693,(R Z4916 u84 84),Z693,Z693⟩,⟨Z1720,(R (R Z5683 u109 109) u117 117),Z1720,Z1720⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6803,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3548,(R Z7838 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5100 u84 84),Z971,Z971⟩,⟨(R (R Z1919 u69 69) u109 109),Z6032,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u62 Z2789 62),Z7023,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4413 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5254 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),Z6316,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3059 121),(R Z7359 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,(R (R (R Z4818 u76 76) u93 93) u109 109),Z547,Z547⟩,⟨(R u96 Z1427 96),Z5497,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2254 48),Z6628,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3413,(R (R Z7650 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4955,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R Z5728 u109 109) u117 117),Z1749,Z1749⟩,⟨(R u48 Z2472 48),(R Z6840 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3620⟩⟩,⟨⟨⟨Z165,Z3876,Z165,Z165⟩,⟨Z1044,(R Z5138 u84 84),Z1044,Z1044⟩,⟨Z1949,Z6092,Z1949,Z1949⟩,⟨(R u120 Z2857 120),Z7078,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z386,Z4703,Z386,Z386⟩,⟨(R (R Z1208 u32 32) u56 56),Z5280,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),Z6400,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3192 62),(R Z7484 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z606,(R Z4854 u76 76),Z606,Z606⟩,⟨(R u63 Z1566 63),(R (R Z5543 u93 93) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6715,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3449,(R Z7728 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u48 Z776 48),Z4991,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u99 Z1793 99),(R Z5775 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2581,(R Z6876 u116 116),Z2581,Z2581⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5030 u109 109),Z859,Z859⟩,⟨Z1834,(R Z5858 u117 117),Z1834,Z1834⟩,⟨(R u99 Z2658 99),Z6900,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,⟨Z1101,(R Z5178 u84 84),Z1101,Z1101⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z7200 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z455,(R (R (R Z4760 u76 76) u84 84) u109 109),Z455,Z455⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5444,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,(R Z6488 u116 116),Z2189,Z2189⟩,⟨Z3322,Z7561,Z3322,Z3322⟩⟩,⟨⟨Z663,(R Z4892 u76 76),Z663,Z663⟩,⟨(R u1 Z1677 1),Z5658,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6769 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3519,Z7772,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5067 u84 84),Z938,Z938⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2723,Z6978,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z320 71),Z4331,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5224 u93 93),Z1129,Z1129⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6264,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3021 57),Z7293,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,(R Z4801 u76 76),Z515,Z515⟩,⟨Z1376,(R Z5469 u117 117),Z1376,Z1376⟩,⟨Z2238,(R (R Z6564 u28 28) u116 116),Z2238,Z2238⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z702 u94 94),(R Z4923 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,(R Z5698 u117 117),Z1729,Z1729⟩,⟨(R u63 Z2415 63),Z6810,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3575,(R Z7851 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z977,(R (R Z5106 u84 84) u93 93),Z977,Z977⟩,⟨Z1924,Z6045,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7032 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4495,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5260 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),Z6336,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3092 u64 64),(R Z7393 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z553,(R (R Z4824 u76 76) u93 93),Z553,Z553⟩,⟨Z1459,(R Z5523 u93 93),Z1459,Z1459⟩,⟨Z2258,(R Z6668 u116 116),Z2258,Z2258⟩,⟨Z3422,(R Z7665 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),Z4961,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z5741,Z1753,Z1753⟩,⟨Z2507,(R Z6845 u28 28),Z2507,Z2507⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3880,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1049,(R (R Z5144 u84 84) u117 117),Z1049,Z1049⟩,⟨Z1953,Z6108,Z1953,Z1953⟩,⟨(R u120 Z2908 120),(R Z7128 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4737 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),(R (R Z5288 u109 109) u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2157,Z6416,Z2157,Z2157⟩,⟨(R u126 Z3198 126),Z7497,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,(R (R Z4860 u76 76) u109 109),Z620,Z620⟩,⟨(R Z1574 u32 32),(R Z5549 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2297,Z6725,Z2297,Z2297⟩,⟨Z3456,(R Z7740 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4997,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 Z1799 99),(R Z5790 u109 109),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2593,(R Z6881 u116 116),Z2593,Z2593⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z895 90),(R Z5043 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1838,Z5886,Z1838,Z1838⟩,⟨Z2669,Z6919,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4135 u84 84) u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1106,(R Z5185 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1986 7),Z6216,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z7223,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,(R (R Z4766 u76 76) u84 84),Z473,Z473⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R u99 Z2217 99),Z6504,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z678,(R Z4904 u84 84),Z678,Z678⟩,⟨(R u65 Z1694 65),Z5666,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),(R Z6783 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3525,(R Z7806 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5088 u84 84) u93 93),Z943,Z943⟩,⟨Z1877,Z5996,Z1877,Z1877⟩,⟨Z2738,(R Z6993 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),Z4351,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5229 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2031,Z6284,Z2031,Z2031⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7305 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z531,(R (R Z4805 u76 76) u109 109),Z531,Z531⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨Z2245,Z6584,Z2245,Z2245⟩,⟨Z3378,(R Z7625 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4928,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,Z5711,Z1735,Z1735⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6816 u116 116),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z986,(R (R (R Z5111 u84 84) u93 93) u117 117),Z986,Z986⟩,⟨Z1928,Z6056,Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z7054,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4603,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z6352,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3107,(R Z7421 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z561,(R (R Z4841 u76 76) u109 109),Z561,Z561⟩,⟨(R Z1470 u61 61),(R Z5530 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2262,Z6688,Z2262,Z2262⟩,⟨Z3428,Z7684,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z4968 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5753 u109 109),Z1757,Z1757⟩,⟨(R u121 Z2535 121),(R Z6854 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5151 u84 84),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7147,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4742 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2164,Z6436,Z2164,Z2164⟩,⟨(R u63 Z3229 63),(R Z7510 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z626,(R Z4866 u76 76),Z626,Z626⟩,⟨(R u96 Z1637 96),(R Z5557 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2313,Z6732,Z2313,Z2313⟩,⟨Z3471,(R Z7745 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1808 99),Z5802,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6887,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5015,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5823 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2620,Z6892,Z2620,Z2620⟩⟩,⟨⟨Z259,(R Z3991 u76 76),Z259,Z259⟩,⟨Z1079,(R Z5159 u84 84),Z1079,Z1079⟩,⟨Z1965,Z6160,Z1965,Z1965⟩,⟨(R u57 Z2935 57),(R Z7178 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4751 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5420 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z6453 u28 28),Z2177,Z2177⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7527 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4874 u76 76),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5572 u93 93),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2321 u61 61),(R Z6746 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R Z7760 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5058 u84 84),Z909,Z909⟩,⟨(R u99 Z1851 99),Z5942,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2680,Z6937,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z305 7),(R Z4197 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,Z5212,Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z6236,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4774 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1364 u28 28),Z5458,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u99 Z2226 99),(R Z6528 u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3341,(R Z7588 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z685,(R Z4911 u84 84),Z685,Z685⟩,⟨(R u65 Z1704 65),Z5678,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,(R Z6796 u28 28),Z2401,Z2401⟩,⟨Z3545,(R Z7817 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5096 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z7011,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4399 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),Z6304,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3047 121),(R Z7354 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4815 u76 76) u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1393,(R (R Z5484 u109 109) u117 117),Z1393,Z1393⟩,⟨Z2251,Z6608,Z2251,Z2251⟩,⟨Z3386,(R Z7641 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5723,Z1743,Z1743⟩,⟨(R u48 Z2459 48),Z6835,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3609⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨Z1030,(R Z5133 u84 84),Z1030,Z1030⟩,⟨Z1945,Z6080,Z1945,Z1945⟩,⟨(R u63 Z2840 63),Z7069,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4643 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),(R Z5273 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6380,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7452 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z599,(R Z4850 u76 76),Z599,Z599⟩,⟨(R u62 Z1520 62),(R (R Z5538 u93 93) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,Z6708,Z2282,Z2282⟩,⟨Z3445,(R (R Z7695 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4974 u93 93),Z758,Z758⟩,⟨Z1762,(R Z5762 u109 109),Z1762,Z1762⟩,⟨(R Z2556 u117 117),Z6869,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),(R Z5021 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z5830 u109 109),Z1831,Z1831⟩,⟨(R u99 Z2651 99),Z6897,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z270,(R Z4041 u76 76),Z270,Z270⟩,⟨Z1088,(R (R Z5167 u84 84) u109 109),Z1088,Z1088⟩,⟨Z1972,Z6180,Z1972,Z1972⟩,⟨(R u57 Z2945 57),(R Z7192 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R (R Z4757 u76 76) u84 84),Z440,Z440⟩,⟨(R u90 Z1322 90),(R (R Z5427 u93 93) u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2186 u122 122),Z6476,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3319,Z7542,Z3319,Z3319⟩⟩,⟨⟨Z655,(R (R Z4881 u76 76) u109 109),Z655,Z655⟩,⟨Z1659,(R Z5579 u93 93),Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z6760,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3506,(R (R Z7766 u28 28) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,(R Z5063 u84 84),Z919,Z919⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R Z2689 u56 56),(R Z6957 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4313 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R Z5218 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6252,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7268,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z503,(R (R Z4780 u76 76) u117 117),Z503,Z503⟩,⟨Z1372,Z5464,Z1372,Z1372⟩,⟨(R u99 Z2233 99),(R Z6552 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3355,(R Z7593 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z696,(R (R Z4917 u84 84) u117 117),Z696,Z696⟩,⟨Z1723,(R Z5685 u109 109),Z1723,Z1723⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6804 u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3550,(R Z7840 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R (R Z5103 u84 84) u93 93),Z973,Z973⟩,⟨(R (R Z1920 u69 69) u117 117),Z6036,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u62 Z2790 62),Z7024,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4415 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5256,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z6320,Z2069,Z2069⟩,⟨(R u121 Z3060 121),Z7367,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,(R (R Z4820 u76 76) u93 93),Z548,Z548⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5501,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u48 Z2255 48),Z6656,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3415,Z7656,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z5730 u109 109),Z1750,Z1750⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6842 u28 28),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨Z166,Z3877,Z166,Z166⟩,⟨Z1046,(R (R Z5140 u84 84) u109 109),Z1046,Z1046⟩,⟨Z1950,(R Z6096 u116 116),Z1950,Z1950⟩,⟨(R u120 Z2858 120),(R Z7080 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z387,(R (R Z4733 u76 76) u84 84),Z387,Z387⟩,⟨(R u96 Z1210 96),Z5283,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,⟨(R u62 Z3193 62),Z7490,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z609,(R (R Z4855 u76 76) u117 117),Z609,Z609⟩,⟨(R u63 Z1568 63),(R Z5545 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2292 u76 76),Z6716,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3451,(R Z7737 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z779 u32 32),Z4992,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u99 Z1794 99),Z5777,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2582,Z6878,Z2582,Z2582⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5031 u109 109),Z864,Z864⟩,⟨Z1835,(R Z5864 u117 117),Z1835,Z1835⟩,⟨(R u99 Z2659 99),Z6903,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z291,(R Z4121 u84 84),Z291,Z291⟩,⟨Z1102,(R (R Z5179 u84 84) u117 117),Z1102,Z1102⟩,⟨Z1976,(R Z6196 u28 28),Z1976,Z1976⟩,⟨(R u121 Z2955 121),Z7211,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4762 u76 76) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5445,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2196,Z6492,Z2196,Z2196⟩,⟨Z3323,(R Z7562 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z675,(R (R Z4894 u76 76) u117 117),Z675,Z675⟩,⟨(R u1 Z1678 1),(R Z5659 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6775,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3521,Z7787,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5068 u84 84),Z940,Z940⟩,⟨Z1873,Z5984,Z1873,Z1873⟩,⟨Z2729,(R Z6980 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z321 71),Z4335,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5225 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6272,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3022 57),Z7294,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z517,(R Z4802 u76 76),Z517,Z517⟩,⟨Z1377,Z5471,Z1377,Z1377⟩,⟨Z2242,(R Z6568 u28 28),Z2242,Z2242⟩,⟨Z3373,Z7607,Z3373,Z3373⟩⟩,⟨⟨(R Z703 u94 94),Z4925,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1731,Z5700,Z1731,Z1731⟩,⟨(R u63 Z2417 63),Z6813,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3579,(R Z7852 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R (R Z5107 u84 84) u93 93) u109 109),Z980,Z980⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7043 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4535,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5262,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z7398,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z555,(R Z4838 u76 76),Z555,Z555⟩,⟨Z1461,(R (R Z5524 u93 93) u109 109),Z1461,Z1461⟩,⟨(R u48 Z2259 48),Z6672,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3424,Z7678,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),(R Z4962 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,(R Z5743 u117 117),Z1754,Z1754⟩,⟨(R u57 Z2509 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3881,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5146 u84 84),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1954,Z6112,Z1954,Z1954⟩,⟨(R u120 Z2914 120),(R Z7133 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4739 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5290 u109 109),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2159,Z6420,Z2159,Z2159⟩,⟨(R u126 Z3207 126),Z7498,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R Z4862 u76 76),Z621,Z621⟩,⟨(R u96 Z1584 96),(R (R Z5551 u93 93) u109 109),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2299,Z6726,Z2299,Z2299⟩,⟨Z3458,(R Z7742 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z811,Z5000,Z811,Z811⟩,⟨(R u99 Z1802 99),(R Z5791 u109 109),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2596,Z6884,Z2596,Z2596⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨(R u99 Z1845 99),Z5898,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2670,Z6923,Z2670,Z2670⟩⟩,⟨⟨(R Z296 u69 69),(R Z4155 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1108,(R (R Z5188 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6220,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z7244,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4769 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1352,(R Z5450 u117 117),Z1352,Z1352⟩,⟨(R u99 Z2220 99),Z6512,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3331,(R Z7576 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z679,(R Z4906 u84 84),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5667,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),Z6789,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,Z7808,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5090 u84 84),Z958,Z958⟩,⟨Z1879,Z6000,Z1879,Z1879⟩,⟨(R Z2740 u61 61),(R Z6995 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4355 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5230 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2032 48),(R Z6288 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z3032 57),(R Z7322 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R Z4807 u76 76),Z535,Z535⟩,⟨Z1389,(R Z5477 u117 117),Z1389,Z1389⟩,⟨Z2246,Z6588,Z2246,Z2246⟩,⟨Z3380,(R Z7628 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R Z4929 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z5712,Z1736,Z1736⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6819 u28 28),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3594⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨Z989,(R (R Z5113 u84 84) u93 93),Z989,Z989⟩,⟨Z1930,Z6060,Z1930,Z1930⟩,⟨Z2825,Z7055,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4613,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,Z5268,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6356,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7444 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z564,(R Z4843 u76 76),Z564,Z564⟩,⟨(R Z1472 u61 61),(R Z5533 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2266,Z6692,Z2266,Z2266⟩,⟨Z3434,(R Z7685 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z748 71),(R Z4969 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z5755,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5152 u84 84),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z1960,Z6128,Z1960,Z1960⟩,⟨(R (R u120 Z2928 120) u128 128),Z7148,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4743 u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5303 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z6440,Z2166,Z2166⟩,⟨(R u63 Z3230 63),(R Z7512 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z4868 u76 76) u109 109),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u96 Z1638 96),(R (R Z5560 u93 93) u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2316 u61 61),Z6733,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3472,(R (R Z7746 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z828 1),Z5007,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5805,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6888,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5016,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R (R Z5824 u109 109) u117 117),Z1818,Z1818⟩,⟨(R Z2634 u35 35),Z6893,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z267,(R Z4015 u76 76),Z267,Z267⟩,⟨Z1080,(R Z5160 u84 84),Z1080,Z1080⟩,⟨Z1966,Z6168,Z1966,Z1966⟩,⟨(R u57 Z2936 57),Z7179,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4753 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5423 u93 93) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z6456 u28 28),Z2180,Z2180⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7529 u28 28) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4877 u76 76) u109 109),Z652,Z652⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5573 u93 93) u117 117),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2348,Z6748,Z2348,Z2348⟩,⟨Z3501,(R (R Z7761 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z910 90),(R (R Z5059 u84 84) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 Z1853 99),Z5956,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2681,Z6942,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z306 7),(R Z4221 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5214 u109 109),Z1121,Z1121⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6240,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7256 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4775 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1365 u28 28),Z5459,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2228,Z6532,Z2228,Z2228⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z689,(R (R Z4913 u84 84) u109 109),Z689,Z689⟩,⟨Z1712,(R Z5681 u109 109),Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6801,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3546,Z7833,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5097 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1895,(R Z6024 u116 116),Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z7012,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4403 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5250 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),Z6308,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3048 121),(R Z7357 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4816 u76 76) u93 93),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5486 u109 109),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2252,Z6616,Z2252,Z2252⟩,⟨Z3388,(R Z7648 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4952 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5726 u109 109),Z1744,Z1744⟩,⟨(R u48 Z2461 48),(R Z6837 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3610⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,⟨Z1032,(R (R Z5134 u84 84) u117 117),Z1032,Z1032⟩,⟨Z1946,Z6084,Z1946,Z1946⟩,⟨(R u63 Z2842 63),(R Z7072 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4675,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5275,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z6392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3190 62),Z7464,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z603,(R (R Z4851 u76 76) u109 109),Z603,Z603⟩,⟨Z1553,(R Z5540 u93 93),Z1553,Z1553⟩,⟨(R Z2289 u112 112),(R Z6712 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3446,Z7708,Z3446,Z3446⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4975 u93 93) u117 117),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1763,(R (R Z5764 u109 109) u117 117),Z1763,Z1763⟩,⟨Z2560,Z6870,Z2560,Z2560⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5024,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R (R Z5833 u109 109) u117 117),Z1832,Z1832⟩,⟨(R u99 Z2655 99),Z6898,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z287,(R Z4043 u76 76),Z287,Z287⟩,⟨Z1097,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1097,Z1097⟩,⟨Z1973,Z6184,Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z444,(R (R Z4758 u76 76) u84 84),Z444,Z444⟩,⟨(R u90 Z1328 90),(R Z5429 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2187 u122 122),Z6480,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3320,Z7553,Z3320,Z3320⟩⟩,⟨⟨Z656,(R Z4889 u76 76),Z656,Z656⟩,⟨(R u1 Z1666 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2358 62),(R Z6762 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3512,(R Z7767 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z5064 u84 84),Z922,Z922⟩,⟨Z1862,Z5972,Z1862,Z1862⟩,⟨(R Z2691 u56 56),(R Z6961 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4315 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z5220,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6256 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7283,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z512,(R Z4782 u76 76),Z512,Z512⟩,⟨Z1373,Z5467,Z1373,Z1373⟩,⟨Z2234,(R Z6556 u28 28),Z2234,Z2234⟩,⟨Z3357,(R Z7594 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z699 u94 94),(R Z4919 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1724,Z5693,Z1724,Z1724⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6807,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3572,(R Z7844 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R (R Z5104 u84 84) u93 93),Z974,Z974⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6040,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z2792 62),(R Z7029 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4473,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5258,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),Z6328,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3069 u127 127),Z7373,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z550,(R (R Z4821 u76 76) u93 93),Z550,Z550⟩,⟨Z1450,(R Z5504 u117 117),Z1450,Z1450⟩,⟨Z2256,Z6660,Z2256,Z2256⟩,⟨Z3417,Z7659,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R Z4958 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,Z5738,Z1751,Z1751⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6843 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3878,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1047,(R Z5142 u84 84),Z1047,Z1047⟩,⟨Z1951,Z6100,Z1951,Z1951⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7097 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4734 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R Z5286 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7491 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4857 u76 76),Z615,Z615⟩,⟨(R u63 Z1569 63),(R Z5546 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6721 u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3452,(R Z7738 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u96 Z787 96),(R Z4994 u109 109),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u99 Z1796 99),Z5781,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2585,(R Z6879 u116 116),Z2585,Z2585⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R Z5032 u109 109) u117 117),Z877,Z877⟩,⟨Z1836,Z5874,Z1836,Z1836⟩,⟨(R Z2661 u116 116),(R Z6915 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z293,(R Z4123 u84 84),Z293,Z293⟩,⟨Z1103,(R Z5181 u84 84),Z1103,Z1103⟩,⟨Z1977,Z6200,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7213 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,(R (R Z4763 u76 76) u84 84),Z462,Z462⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5446 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2210 u35 35),(R Z6496 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3324,Z7563,Z3324,Z3324⟩⟩,⟨⟨Z676,(R Z4896 u76 76),Z676,Z676⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5663,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2365 62),Z6779,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,(R Z7792 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5069 u84 84) u117 117),Z941,Z941⟩,⟨Z1874,Z5988,Z1874,Z1874⟩,⟨Z2731,Z6988,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),(R Z4339 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5226 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z6276,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7298,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z518,(R Z4803 u76 76),Z518,Z518⟩,⟨Z1379,(R Z5473 u109 109),Z1379,Z1379⟩,⟨(R u48 Z2243 48),Z6572,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,Z7608,Z3375,Z3375⟩⟩,⟨⟨(R Z704 u94 94),Z4926,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1732,(R Z5703 u117 117),Z1732,Z1732⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6814,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z5109 u84 84) u93 93),Z982,Z982⟩,⟨Z1926,Z6052,Z1926,Z1926⟩,⟨(R u126 Z2815 126),Z7049,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4571,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5263,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z6344 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7409 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z557,(R Z4839 u76 76),Z557,Z557⟩,⟨Z1464,(R Z5526 u93 93),Z1464,Z1464⟩,⟨(R u48 Z2260 48),Z6680,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3425,Z7682,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z6847 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3882,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5148 u84 84),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1955,Z6116,Z1955,Z1955⟩,⟨(R u120 Z2920 120),Z7141,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4740 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 Z1224 120),Z5298,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,Z6428,Z2161,Z2161⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z7499 u116 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z623,(R Z4863 u76 76),Z623,Z623⟩,⟨(R u96 Z1585 96),(R Z5553 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2304,Z6727,Z2304,Z2304⟩,⟨Z3469,(R Z7743 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),Z5002,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1803 99),(R (R Z5792 u109 109) u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2605,Z6885,Z2605,Z2605⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z899 90),(R Z5047 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u99 Z1846 99),Z5906,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2674,Z6928,Z2674,Z2674⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4159 u84 84) u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1112,(R Z5208 u93 93),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z6224,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z7248 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4770 u76 76) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2222,Z6516,Z2222,Z2222⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z680,(R (R Z4907 u84 84) u93 93),Z680,Z680⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5668 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 Z2393 126),(R Z6791 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R Z7810 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z5091 u84 84),Z961,Z961⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R Z2741 u61 61),(R Z6996 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4361,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2035 48),Z6292,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,(R (R Z4809 u76 76) u117 117),Z538,Z538⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨(R u48 Z2247 48),Z6592,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3382,(R Z7630 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4931,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,(R Z5713 u117 117),Z1738,Z1738⟩,⟨(R (R Z2452 u112 112) u127 127),Z6825,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨(R Z992 u28 28),(R Z5127 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1931,(R Z6061 u28 28),Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z7059,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4615,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5269 u109 109),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z6360,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7449 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4844 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1473 u61 61),(R (R Z5534 u93 93) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2270,(R Z6696 u116 116),Z2270,Z2270⟩,⟨Z3439,(R Z7688 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z749 71),(R Z4970 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z5756,Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5153 u84 84) u117 117),Z1076,Z1076⟩,⟨Z1961,(R Z6132 u28 28),Z1961,Z1961⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7158,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4745 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5305,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2167,(R Z6444 u116 116),Z2167,Z2167⟩,⟨(R u63 Z3231 63),Z7518,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z4870 u76 76),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u96 Z1640 96),(R (R Z5561 u93 93) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2318 u61 61),(R Z6738 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3488,(R Z7754 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z830 1),(R Z5008 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5807 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2611 u122 122),Z6889,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5017 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5826 u109 109),Z1829,Z1829⟩,⟨Z2635,Z6895,Z2635,Z2635⟩⟩,⟨⟨Z268,(R (R Z4019 u76 76) u109 109),Z268,Z268⟩,⟨Z1081,(R Z5163 u84 84),Z1081,Z1081⟩,⟨Z1969,Z6172,Z1969,Z1969⟩,⟨(R u57 Z2939 57),Z7185,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1316 90),(R Z5425 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2183 u122 122),Z6460,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3317,Z7535,Z3317,Z3317⟩⟩,⟨⟨Z653,(R (R Z4878 u76 76) u109 109),Z653,Z653⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5575 u93 93),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6749,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3503,(R Z7763 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3782,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z913 u84 84),(R Z5061 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1855,Z5960,Z1855,Z1855⟩,⟨Z2682,(R Z6944 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z309 7),Z4235,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),Z5216,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),Z6244,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7261,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4776 u76 76) u109 109),Z493,Z493⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨(R u99 Z2230 99),(R Z6536 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z4915 u84 84),Z691,Z691⟩,⟨Z1718,(R Z5682 u109 109),Z1718,Z1718⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6802,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3547,Z7837,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u67 67),(R (R Z5098 u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1897,Z6028,Z1897,Z1897⟩,⟨(R u62 Z2781 62),(R Z7014 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4405 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5253,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),(R Z6312 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3058 121),(R Z7358 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4817 u76 76) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u90 Z1424 90),(R Z5495 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2253 48),Z6620,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3390,(R Z7649 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4954,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5727 u109 109),Z1746,Z1746⟩,⟨(R u48 Z2463 48),(R Z6839 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3875,Z164,Z164⟩,⟨Z1038,(R Z5136 u84 84),Z1038,Z1038⟩,⟨Z1948,Z6088,Z1948,Z1948⟩,⟨(R Z2848 u56 56),Z7073,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4695 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5277 u109 109),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),(R Z6396 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3191 62),(R Z7466 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z605,(R Z4853 u76 76),Z605,Z605⟩,⟨Z1564,(R Z5542 u93 93),Z1564,Z1564⟩,⟨(R (R Z2290 u76 76) u112 112),Z6713,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3447,Z7723,Z3447,Z3447⟩⟩,⟨⟨(R u48 Z771 48),(R Z4977 u93 93),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1764,(R Z5766 u109 109),Z1764,Z1764⟩,⟨Z2576,Z6874,Z2576,Z2576⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨(R u99 Z2656 99),(R Z6899 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z289,Z4103,Z289,Z289⟩,⟨Z1098,(R (R Z5170 u84 84) u109 109),Z1098,Z1098⟩,⟨Z1974,Z6188,Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),Z7198,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z453,(R (R Z4759 u76 76) u84 84),Z453,Z453⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5443,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z6484,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3321,(R Z7559 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z657,(R (R Z4890 u76 76) u117 117),Z657,Z657⟩,⟨(R u1 Z1669 1),(R Z5655 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6764,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3517,(R (R Z7768 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5065 u84 84) u109 109),Z926,Z926⟩,⟨(R Z1870 u116 116),Z5976,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2722,(R Z6972 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z317 7),Z4327,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z5223 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z6260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7288 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,(R (R Z4799 u76 76) u93 93),Z514,Z514⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨(R u99 Z2235 99),(R Z6560 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3359,(R (R Z7595 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z701 u94 94),Z4922,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1726,Z5696,Z1726,Z1726⟩,⟨(R u63 Z2413 63),(R Z6808 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3574,(R Z7849 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z5105 u84 84) u93 93),Z976,Z976⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6044,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7031,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4483 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5259,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),Z6332,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3071,(R Z7375 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z551,(R (R (R Z4822 u76 76) u93 93) u117 117),Z551,Z551⟩,⟨Z1455,(R Z5522 u93 93),Z1455,Z1455⟩,⟨Z2257,Z6664,Z2257,Z2257⟩,⟨Z3420,Z7663,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z736 71),Z4960,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R Z5739 u117 117),Z1752,Z1752⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6844 u28 28),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3879,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1048,(R Z5143 u84 84),Z1048,Z1048⟩,⟨Z1952,Z6104,Z1952,Z1952⟩,⟨(R u120 Z2907 120),Z7103,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4736 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5287 u109 109),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2151,(R Z6412 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3197 126),Z7496,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z618,(R Z4859 u76 76),Z618,Z618⟩,⟨(R u63 Z1572 63),(R (R Z5547 u93 93) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6723,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3454,(R (R Z7739 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u96 Z798 96),Z4996,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u99 Z1797 99),(R Z5784 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2586,Z6880,Z2586,Z2586⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u26 26),(R Z5034 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1837,Z5878,Z1837,Z1837⟩,⟨Z2668,Z6918,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u69 69),(R Z4131 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1105,(R (R Z5183 u84 84) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6212,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5448,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,⟨Z3325,(R Z7564 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z677,(R (R Z4899 u76 76) u117 117),Z677,Z677⟩,⟨(R u65 Z1692 65),(R Z5664 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),Z6780,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3524,Z7804,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R Z5071 u84 84),Z942,Z942⟩,⟨Z1876,(R Z5992 u28 28),Z1876,Z1876⟩,⟨Z2735,(R Z6990 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z6280,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7303,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z519,(R Z4804 u76 76),Z519,Z519⟩,⟨Z1384,Z5475,Z1384,Z1384⟩,⟨Z2244,Z6580,Z2244,Z2244⟩,⟨Z3376,Z7623,Z3376,Z3376⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨Z1734,(R Z5709 u109 109),Z1734,Z1734⟩,⟨(R (R Z2449 u109 109) u112 112),Z6815,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5110 u84 84) u93 93),Z983,Z983⟩,⟨Z1927,Z6053,Z1927,Z1927⟩,⟨(R u126 Z2816 126),(R Z7051 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4583,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5264 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6348,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7413 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z559,(R Z4840 u76 76),Z559,Z559⟩,⟨(R Z1469 u61 61),(R (R Z5528 u93 93) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u48 Z2261 48),(R Z6684 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3427,(R Z7683 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4967 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5748 u117 117),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3883,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5149 u84 84) u109 109),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1956,Z6120,Z1956,Z1956⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7146,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5299 u117 117),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2162,Z6432,Z2162,Z2162⟩,⟨(R u63 Z3228 63),Z7508,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z625,(R (R Z4864 u76 76) u117 117),Z625,Z625⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5554 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2310,(R Z6729 u116 116),Z2310,Z2310⟩,⟨Z3470,(R Z7744 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R Z5004 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1805 99),(R Z5794 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6886,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z907 90),Z5049,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 Z1848 99),Z5910,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2675,Z6932,Z2675,Z2675⟩⟩,⟨⟨(R Z298 u69 69),(R Z4171 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6228 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7253 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R Z4772 u76 76),Z484,Z484⟩,⟨Z1359,Z5454,Z1359,Z1359⟩,⟨(R u99 Z2223 99),Z6520,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨Z682,(R Z4909 u84 84),Z682,Z682⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5670,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2394 126),Z6793,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z7812,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5092 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1888,Z6012,Z1888,Z1888⟩,⟨(R Z2744 u61 61),(R (R Z6999 u28 28) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z334,Z4363,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5233 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2041 48),Z6296,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3034 57),Z7340,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4811 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1391,(R Z5482 u109 109),Z1391,Z1391⟩,⟨(R u48 Z2248 48),(R Z6596 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,(R Z7633 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z5715,Z1740,Z1740⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6827 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3596⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨Z1936,(R Z6064 u28 28),Z1936,Z1936⟩,⟨Z2837,Z7064,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z366 71),(R Z4631 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1194,Z5271,Z1194,Z1194⟩,⟨(R u57 Z2102 57),(R Z6364 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7450 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4847 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u62 Z1509 62),(R Z5536 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2271,Z6700,Z2271,Z2271⟩,⟨Z3441,(R Z7693 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4971 u93 93) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R Z5757 u117 117),Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6859,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3981 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5155 u84 84),Z1077,Z1077⟩,⟨Z1962,Z6136,Z1962,Z1962⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7168 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4747 u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5308 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2173,Z6448,Z2173,Z2173⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7520 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z4871 u76 76),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u96 Z1649 96),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2319 u61 61),Z6739,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3489,(R (R Z7757 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5809,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6890,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42289 ok42289)
