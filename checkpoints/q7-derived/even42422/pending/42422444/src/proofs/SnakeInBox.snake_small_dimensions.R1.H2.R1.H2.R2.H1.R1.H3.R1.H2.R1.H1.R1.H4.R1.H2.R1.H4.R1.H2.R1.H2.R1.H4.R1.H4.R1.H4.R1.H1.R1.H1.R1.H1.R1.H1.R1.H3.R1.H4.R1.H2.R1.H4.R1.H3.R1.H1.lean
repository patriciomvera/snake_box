import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s33632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060286504) (lf 1071957878195994672) (lf 90117)) (node (lf 55528894275589) (lf 116554004594728) (lf 55528894275589) (lf 55528894275589)) (node (lf 126457193447558) (lf 1103489670777962516) (lf 126457193447558) (lf 126457193447558)) (node (lf 206716307161204) (lf 1044926382947483668) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9195012228) (lf 100064618414134) (lf 9195012228) (lf 9195012228)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470487) (lf 7453160220494521352200) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293467) (lf 1044926383081701398) (lf 3293467) (lf 3293467))) (node (node (lf 954848892909928580) (lf 1117018061242564708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716796102272647188) (lf 981884780365283382) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15772442819) (lf 8781505937789120135176) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 7305649331493499338784) (lf 3211591) (lf 3211591))) (node (node (lf 103914386137229) (lf 8043735265026314502172) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144030826654) (lf 1026940568519524424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315742821) (lf 7305658327697637818380) (lf 7315742821) (lf 7315742821)) (node (lf 3506547) (lf 999900283352629284) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597573) (lf 136348502523944) (lf 118760007991358) (lf 1597573)) (node (lf 56628003282983) (lf 1053968763756265512) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772377291) (lf 118758396829734) (lf 15772377291) (lf 15772377291)) (node (lf 7449862207) (lf 891813891221798932) (lf 7449862207) (lf 7449862207))) (node (node (lf 10537246853) (lf 105562176667712) (lf 10537246853) (lf 10537246853)) (node (lf 3288719403) (lf 1053942375476805684) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224209946) (lf 7010483398720960593928) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 127555698081814) (lf 3260711) (lf 3260711))) (node (node (lf 14563942551) (lf 1035913683047612444) (lf 14563942551) (lf 14563942551)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099004218327990436) (lf 6051198665889813790732) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375445) (lf 828759099197227040) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 9150611967044938924060) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 8634058127770183745620) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927409) (lf 909828289194442764) (lf 16040927409) (lf 16040927409)) (node (lf 3506557) (lf 828759099599880230) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630585349) (lf 1026915282100977708) (lf 15571026104) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 819749695953223724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 5682227753418909384712) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 8191246162823429537812) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 126452897726536) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 136347495497780) (lf 16040452267) (lf 16040452267)) (node (lf 14832803997) (lf 828753600028393480) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 127557845565462) (lf 3457325) (lf 3457325))) (node (node (lf 972878684649324680) (lf 85766739230748) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 954868679890862144) (lf 16711622839) (lf 16711622839)) (node (lf 135805324288167) (lf 828744804203675660) (lf 135805324288167) (lf 135805324288167)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 4832264232) (lf 2214830097) (lf 2214830097)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 2007219) (lf 1071984264059142156) (lf 2007219) (lf 2007219)) (node (lf 85770967089180) (lf 8781505954281794551846) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 13221798021) (lf 9328836660) (lf 999917877686157380) (lf 13221798021)) (node (lf 15772016811) (lf 1026915279751938092) (lf 15772016811) (lf 15772016811)) (node (lf 14698569875) (lf 828743704423596040) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 7231844335302459260950) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 119852807929867) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 1035953265466703924) (lf 12953460911) (lf 12953460911)) (node (lf 23623090208) (lf 972874285662470152) (lf 23623090208) (lf 23623090208)) (node (lf 3473719) (lf 7231871359099246788634) (lf 3473719) (lf 3473719))) (node (node (lf 18143888236557) (lf 9150404801462079504412) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548461) (lf 8634103152771341254720) (lf 1548461) (lf 1548461)) (node (lf 136355080093924) (lf 7305631306099873546252) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457383) (lf 1044926384021225508) (lf 3457383) (lf 3457383))) (node (node (lf 12013838499) (lf 1116992771199516712) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 1103490769484300296) (lf 15369674949) (lf 15369674949)) (node (lf 2023543) (lf 6272613642368306118676) (lf 2023543) (lf 2023543)) (node (lf 1026906483658555403) (lf 1044957170481479718) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 548871) (lf 116557561364520) (lf 1044942877501194288) (lf 548871)) (node (lf 125905692565637) (lf 1053958868151468072) (lf 125905692565637) (lf 125905692565637)) (node (lf 180324806475844) (lf 1103503964429336596) (lf 180324806475844) (lf 180324806475844)) (node (lf 136905775456441) (lf 7010528441314304147476) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 352267) (lf 954863185889493046) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8634103141776224976940) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672326) (lf 8781325793804024987656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440925) (lf 7305676347593705472022) (lf 3440925) (lf 3440925))) (node (node (lf 10256777031044682629126) (lf 1117019160754192486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 1116992771199664182) (lf 30239992635415) (lf 30239992635415)) (node (lf 59930162520101) (lf 8191246156226359771144) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342663) (lf 8781388857392947822624) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615939732) (lf 9150539909450900865052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028256) (lf 1035953265466703944) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 1044939578160955428) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597575) (lf 819749693805658123) (lf 909834889216999492) (lf 1597575)) (node (lf 56628540203047) (lf 864785690750517292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1810635) (lf 16443441336) (lf 1810635) (lf 1810635)) (node (lf 210014103650366) (lf 127555698065428) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 647185) (lf 1026926277485690944) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 105558888153140) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 972865489569316872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424553) (lf 1044939577221431318) (lf 3424553) (lf 3424553))) (node (node (lf 12416458901) (lf 6715389547731715719196) (lf 12416458901) (lf 12416458901)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029808365607) (lf 828743704692031500) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 1044931881311010848) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 94561490010152) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 958563) (lf 7305766414088694906892) (lf 958563) (lf 958563)) (node (lf 3408255) (lf 1044931881713664038) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483200005) (lf 1116987274648551468) (lf 130857454469230) (lf 2483200005)) (node (lf 26940786647049) (lf 8633895976193365557292) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 8781559987581718446100) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 136348770959432) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 1035944469373550644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778331) (lf 7453232278088559411208) (lf 778331) (lf 778331)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569))) (node (node (lf 10404098780955983101962) (lf 1026906483658752028) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819341467) (lf 8634031095177303195712) (lf 12819341467) (lf 12819341467)) (node (lf 135805726941351) (lf 1044917586317459468) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 7453376406470775062560) (lf 3490145) (lf 3490145))) (node (node (lf 10805829789) (lf 125351036878888) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 9150639022727563657306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859795) (lf 7010438369321756573716) (lf 1859795) (lf 1859795)) (node (lf 864776894657298443) (lf 8781532975879558823974) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 188423) (lf 125351036878859) (lf 999917877820375110) (lf 188423)) (node (lf 26941055131685) (lf 954857684774584364) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531287650685304900) (lf 8191020976244990836744) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227925) (lf 6125057705276382412822) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 128651921014870) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1117019159478976564) (lf 3691421747) (lf 3691421747)) (node (lf 1859683) (lf 882806691161735176) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 891813891624452122) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305635340) (lf 8043645193033766928412) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12684992669) (lf 9150639008433912496192) (lf 12684992669) (lf 12684992669)) (node (lf 59930565173323) (lf 6125057699778824273932) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457387) (lf 972870989006585892) (lf 3457387) (lf 3457387))) (node (node (lf 15235080355) (lf 981890277923356712) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 134705744773128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147447) (lf 972865490374623252) (lf 8121147447) (lf 8121147447)) (node (lf 1053928081825431563) (lf 127555698245674) (lf 1053928081825431563) (lf 1053928081825431563))))) (node (node (node (node (lf 286739) (lf 125351036780551) (lf 972888581998198832) (lf 286739)) (node (lf 125355399856260) (lf 126450683002920) (lf 125355399856260) (lf 125355399856260)) (node (lf 180324806459400) (lf 134702523744288) (lf 180324806459400) (lf 180324806459400)) (node (lf 1121531563521933496) (lf 1044928581970771988) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 9150638997438796218412) (lf 103915728511117) (lf 103915728511117)) (node (lf 16711885013) (lf 6493947543058389352456) (lf 16711885013) (lf 16711885013)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785))) (node (node (lf 12282159251) (lf 85765396955164) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 8486457137089800208438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13134604253569890156580) (lf 127557845450760) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457353) (lf 7305658338692754096160) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 1053928081825906716) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 1117021358502264904) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927759) (lf 828759097855049740) (lf 7449927759) (lf 7449927759)) (node (lf 3539321) (lf 1044943976207532068) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 94562832187399) (lf 1071964475802632260) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 981879282806980652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832722061) (lf 134705745264708) (lf 14832722061) (lf 14832722061)) (node (lf 3227907) (lf 1044939577087213588) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 1116998269764829248) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1053947873035026484) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253867162) (lf 6125057697579801018376) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195179) (lf 1044942875756363798) (lf 3195179) (lf 3195179))) (node (node (lf 14564139157) (lf 774704903586414620) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 9150620988537844842550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13208400242012121219110) (lf 7453151215494289850380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424599) (lf 909828290536620064) (lf 3424599) (lf 3424599))) (node (node (lf 12819095707) (lf 954857684640038952) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1035947767908483158) (lf 5033746499) (lf 5033746499)) (node (lf 974899) (lf 972885281047347212) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 909828290939273254) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000343173) (lf 105557411659787) (lf 1044943977952362558) (lf 10000343173)) (node (lf 1400875) (lf 864785692227010604) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 7453115184498247565320) (lf 5704933395) (lf 5704933395)) (node (lf 3195149) (lf 1071984264596013076) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 1026937272333533268) (lf 1812111379) (lf 1812111379)) (node (lf 26941055115281) (lf 125351037157428) (lf 26941055115281) (lf 26941055115281)) (node (lf 778271) (lf 8781397851398063046664) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 972865490777276442) (lf 3391797) (lf 3391797))) (node (node (lf 10537361555) (lf 7084369465202851627036) (lf 10537361555) (lf 10537361555)) (node (lf 12819194011) (lf 1035933474257289280) (lf 12819194011) (lf 12819194011)) (node (lf 8781695141208057757862) (lf 828747003226963980) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391845) (lf 999917875270238240) (lf 3391845) (lf 3391845))) (node (node (lf 1335331) (lf 864791188308672552) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 9150639029324633423974) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007157) (lf 8781325800401094754324) (lf 2007157) (lf 2007157)) (node (lf 954848891969896476) (lf 1044943976341749798) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1237127) (lf 126450682724363) (lf 999917878088810570) (lf 1237127)) (node (lf 59926672416805) (lf 8634031084182186917932) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530437) (lf 5903633718300100444168) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 972867689532129302) (lf 3227927) (lf 3227927))) (node (node (lf 10182981046450943836164) (lf 1035947767908483083) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 864791189785149494) (lf 1499315) (lf 1499315)) (node (lf 7181492323) (lf 999900281473581064) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 7305793443383040573466) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638235) (lf 9150449837458353291292) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 1035944469373550664) (lf 4362592303) (lf 4362592303)) (node (lf 13355938164705535475754) (lf 7010501415318493364236) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3162479) (lf 7305703376888051138596) (lf 3162479) (lf 3162479))) (node (node (lf 1351717) (lf 1116998268757737512) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 134702523580428) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798679) (lf 1044925283435839508) (lf 7986798679) (lf 7986798679)) (node (lf 94567328481320) (lf 972886382572257322) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1106053) (lf 126452897726504) (lf 1044957171152568368) (lf 1106053)) (node (lf 25841275035683) (lf 1117012562409111592) (lf 25841275035683) (lf 25841275035683)) (node (lf 12175328519692063694858) (lf 134704671260708) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007261) (lf 7453277320681902964756) (lf 2007261) (lf 2007261))) (node (node (lf 80999653353768227677749252) (lf 1116992771199516683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 100061329932340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232909840411) (lf 6125039683181291503624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 891813891356016662) (lf 3178789) (lf 3178789))) (node (node (lf 10805764245) (lf 954848888546983964) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 1026920777310191670) (lf 101717107957927) (lf 101717107957927)) (node (lf 128108474425509) (lf 1071984263790706696) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 828755800662294560) (lf 3244363) (lf 3244363))) (node (node (lf 6375612447) (lf 8634058096983858167836) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 1053958868151484500) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040943791) (lf 972874285930905612) (lf 16040943791) (lf 16040943791)) (node (lf 3391869) (lf 1071975469576732708) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1089541) (lf 94563771711499) (lf 127556637884486) (lf 1089541)) (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832672909) (lf 134705074339934) (lf 14832672909) (lf 14832672909)) (node (lf 3318163) (lf 1044942875622146068) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 9060401224) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 119852807815220) (lf 12819243183) (lf 12819243183)) (node (lf 14832853205) (lf 972867688592605192) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 8191246163922941165590) (lf 3326251) (lf 3326251))) (node (node (lf 14564139145) (lf 8633850931400998748188) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 1026926274868215872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608643239) (lf 8781316788803793485836) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 1071957877122252832) (lf 3440987) (lf 3440987))) (node (node (lf 14966841503) (lf 1053936877918584872) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1117018059967332438) (lf 13624713411) (lf 13624713411)) (node (lf 13651122103079349665842) (lf 1044946173620207628) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 136348502523915) (lf 1071957877524906022) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 11074117765) (lf 116557292929076) (lf 1044957172092092478) (lf 11074117765)) (node (lf 11611234467) (lf 8633941012189639344172) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 5534689829625983565832) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 6051252714582900473878) (lf 3162383) (lf 3162383))) (node (node (lf 5570224147) (lf 1053958870097805396) (lf 5570224147) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 1026940568519524404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967062686) (lf 828759097586614280) (lf 14967062686) (lf 14967062686)) (node (lf 3522869) (lf 828752501724708890) (lf 3522869) (lf 3522869))) (node (node (lf 14698111123) (lf 8043600157037493141532) (lf 14698111123) (lf 14698111123)) (node (lf 104466222497946) (lf 8486484164185122619456) (lf 104466222497946) (lf 104466222497946)) (node (lf 15638257893) (lf 6051252709085342334988) (lf 15638257893) (lf 15638257893)) (node (lf 3539301) (lf 6494001601647080685604) (lf 3539301) (lf 3539301))) (node (node (lf 6644097059) (lf 981884780365135912) (lf 6644097059) (lf 6644097059)) (node (lf 11953940565910645915652) (lf 1103469878763061256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 958517) (lf 7305604288900155785236) (lf 958517) (lf 958517)) (node (lf 981870486713761799) (lf 8781559997477323096102) (lf 981870486713761799) (lf 981870486713761799)))) (node (node (node (lf 40134925950981) (lf 136347495333895) (lf 1071984269562069086) (lf 40134925950981)) (node (lf 11068532859376786292772) (lf 1035922479141011500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 6493929528659879837704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162395) (lf 7231871356900223533078) (lf 3162395) (lf 3162395))) (node (node (lf 10537312389) (lf 1035953267681312868) (lf 10537312389) (lf 10537312389)) (node (lf 1466515) (lf 8633941017687197483062) (lf 1466515) (lf 1466515)) (node (lf 15369789603) (lf 7305766411889671651336) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 6272631663363885400096) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186381) (lf 1035913683047874588) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 125351037157448) (lf 12953575599) (lf 12953575599)) (node (lf 130857656139978) (lf 8781388846397831544844) (lf 130857656139978) (lf 130857656139978)) (node (lf 3482023) (lf 882806693040783396) (lf 3482023) (lf 3482023))) (node (node (lf 55528357437477) (lf 125351037042728) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 134704671064076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130743) (lf 7231871355800711905300) (lf 16712130743) (lf 16712130743)) (node (lf 100059182333963) (lf 891813893100847152) (lf 100059182333963) (lf 100059182333963)))))) (node (node (node (node (node (lf 155653) (lf 9328721960) (lf 7305766433879904206896) (lf 155653)) (node (lf 88255274378863047984037892) (lf 981901273039798312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15436669062) (lf 1103490770289606676) (lf 15436669062) (lf 15436669062)) (node (lf 206716307161204) (lf 8781397857995132813332) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1138699) (lf 100064886849590) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 8634058105779951190060) (lf 103915728511147) (lf 103915728511147)) (node (lf 47834326425623) (lf 972859992011096072) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326235) (lf 8781397859094644441110) (lf 3326235) (lf 3326235))) (node (node (lf 1237015) (lf 1053968763756265483) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 1026920777310076982) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 972867690203217952) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 8412670146501176623132) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1035947767908483144) (lf 1581121) (lf 1581121)) (node (lf 7315742765) (lf 7453232280287582666764) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 127555698196516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138823) (lf 136347495235595) (lf 999903583229689918) (lf 1138823)) (node (lf 56628540153895) (lf 1117019159478976552) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 1103503965637296166) (lf 129207314768067) (lf 129207314768067)) (node (lf 210014640652382) (lf 909828289731313684) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11610988677) (lf 105562445103168) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 1116992771199516724) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 7231844327605877866504) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 1071957876451164182) (lf 3309863) (lf 3309863))) (node (node (lf 12416376969) (lf 1053928081825529884) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 8486484158687564480566) (lf 135802102669479) (lf 135802102669479)) (node (lf 1099005867796758692) (lf 6124985642184786214924) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391829) (lf 7231916398394055458848) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 8634112140179386712092) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305052832) (lf 9150566961834990714964) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1958065) (lf 118759604977676) (lf 1958065) (lf 1958065)) (node (lf 3539325) (lf 7231916401692590342182) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409392645) (lf 1026915279751708683) (lf 130856380727406) (lf 1409392645)) (node (lf 26940786663461) (lf 8043600165833586163756) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 5903588682303826657288) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 1044943975133790228) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 126450682888203) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 116554004594740) (lf 12819226791) (lf 12819226791)) (node (lf 1810589) (lf 7010510420318724866056) (lf 1810589) (lf 1810589)) (node (lf 3506477) (lf 1071975468637208598) (lf 3506477) (lf 3506477))) (node (node (lf 972878685320429704) (lf 954848888547082268) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711688377) (lf 8043735284817523802176) (lf 16711688377) (lf 16711688377)) (node (lf 128108608413863) (lf 7231799293808627335180) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375457) (lf 7453367399271520305184) (lf 3375457) (lf 3375457))) (node (node (lf 4362346525) (lf 116553870114856) (lf 4362346525) (lf 4362346525)) (node (lf 15235342531) (lf 8634103167064992415834) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 6124994653782087483412) (lf 2023651) (lf 2023651)) (node (lf 85765396856843) (lf 7453367402570055188518) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 7231862348606289805445) (lf 119855827861556) (lf 127557845942340) (lf 7231862348606289805445)) (node (lf 15771984035) (lf 1035922479140896812) (lf 15771984035) (lf 15771984035)) (node (lf 981901281160872082) (lf 7305577260705321746440) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326223) (lf 7305631311597431685142) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 125351037157387) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 1053967664244621364) (lf 12953460909) (lf 12953460909)) (node (lf 23623090208) (lf 1044931879700398088) (lf 23623090208) (lf 23623090208)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 864776895194464284) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548445) (lf 9150611986836148224064) (lf 1548445) (lf 1548445)) (node (lf 1925227) (lf 7453205258689818394636) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 6494019616045590200356) (lf 3359083) (lf 3359083))) (node (node (lf 15235063971) (lf 105557948629032) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 1103492968507588616) (lf 14295801989) (lf 14295801989)) (node (lf 991351) (lf 828750302298767380) (lf 991351) (lf 991351)) (node (lf 1035913685262712860) (lf 828759099868315690) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 155659) (lf 9060401192) (lf 8781532981377116962864) (lf 155659)) (node (lf 94569074278532) (lf 1117009263874179112) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477220814650114056) (lf 1103489670912180246) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905775325369) (lf 7231889370199221420052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 614411) (lf 100064618528822) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 9150611975841031946284) (lf 103915460059277) (lf 103915460059277)) (node (lf 12618104422856248672278) (lf 5903651732698609958920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473693) (lf 1044928582104989718) (lf 3473693) (lf 3473693))) (node (node (lf 10256777044238822162438) (lf 1117021359509012586) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 954863182332723254) (lf 34638307581975) (lf 34638307581975)) (node (lf 59930162274341) (lf 1044943974328483848) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375433) (lf 6494001599448057430048) (lf 3375433) (lf 3375433))) (node (node (lf 8117414157133615939724) (lf 981870486714236956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441187619047604256) (lf 1053967664244621384) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449960551) (lf 7453250294686092181516) (lf 7449960551) (lf 7449960551)) (node (lf 3449251) (lf 972885282657959972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 864785690750451719) (lf 118760410644548) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 94562832252972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663117) (lf 16443572408) (lf 1663117) (lf 1663117)) (node (lf 3162371) (lf 1071957876316946452) (lf 3162371) (lf 3162371))) (node (node (lf 253963) (lf 1035933476472012864) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 981890277923356724) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 8191075019440519381000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 7305793441184017317910) (lf 3457321) (lf 3457321))) (node (node (lf 14563942549) (lf 7084324429206577840156) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 8634103147273783115830) (lf 105015642742935) (lf 105015642742935)) (node (lf 65428391780423) (lf 7010429357724455305228) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539285) (lf 855785095008075808) (lf 3539285) (lf 3539285))) (node (node (lf 12819112095) (lf 819749693805658152) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 958547) (lf 972881982512414732) (lf 958547) (lf 958547)) (node (lf 3441023) (lf 855785095410728998) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630683653) (lf 1116987273641295883) (lf 972885284402790462) (lf 4630683653)) (node (lf 1333091880732508196) (lf 9150404810258172526636) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5839167571) (lf 828739306377019400) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 999917874464931860) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 116557292945492) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1053958868151468084) (lf 1450033) (lf 1450033)) (node (lf 6376054863) (lf 972868788104249352) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 828750302701420570) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 1035913683047710748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685041835) (lf 9150539929242110165056) (lf 12685041835) (lf 12685041835)) (node (lf 131407143297191) (lf 8781325796003048243212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 972886381901168672) (lf 3514795) (lf 3514795))) (node (node (lf 12953329823) (lf 126450682724392) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 8634112179761805312100) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 7231799298206673846292) (lf 1859763) (lf 1859763)) (node (lf 85770967253020) (lf 7453376409769309945894) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 319495) (lf 125353654517812) (lf 127557845958726) (lf 319495)) (node (lf 26941055131661) (lf 8043735273822407524396) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531287650685304852) (lf 1044916486537379848) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3277077) (lf 6493992586751244533782) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465171) (lf 136348502523990) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1117021358502264884) (lf 3557187603) (lf 3557187603)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 8412580074508629049372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 116554004594760) (lf 1564735) (lf 1564735)) (node (lf 61030076801099) (lf 6272631652368769122316) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506539) (lf 828759099465662500) (lf 3506539) (lf 3506539))) (node (node (lf 12013887651) (lf 1026926274868150312) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 1103463281961631756) (lf 47833655337027) (lf 47833655337027)) (node (lf 974951) (lf 8781370836397368541204) (lf 974951) (lf 974951)) (node (lf 1116978478555529244) (lf 7305766430581369323562) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548883) (lf 125353386082344) (lf 999917876343980080) (lf 548883)) (node (lf 1026915284114751620) (lf 128649974693928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1103489671583268896) (lf 1663051) (lf 1663051)) (node (lf 1121531563521802424) (lf 828759098391920660) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1663115) (lf 1035927976698888203) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 864791188308672564) (lf 103915460010125) (lf 103915460010125)) (node (lf 16644776148) (lf 828747002958528520) (lf 16644776148) (lf 16644776148)) (node (lf 3211553) (lf 972874286601994262) (lf 3211553) (lf 3211553))) (node (node (lf 12282224791) (lf 819740897712603164) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 8634031089679745056822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 107598678076771388835266596) (lf 1071975467697684488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490121) (lf 972868789714862112) (lf 3490121) (lf 3490121))) (node (node (lf 2214846491) (lf 1116978477548617756) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 981901273039814740) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927727) (lf 7010555458514021908492) (lf 7449927727) (lf 7449927727)) (node (lf 3187075) (lf 1044946175230820388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 94562832187403) (lf 909835988728627270) (lf 1597587)) (node (lf 100617059360931) (lf 1026915279751774252) (lf 100617059360931) (lf 100617059360931)) (node (lf 1810629) (lf 134704671539270) (lf 1810629) (lf 1810629)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1116998268757737524) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253801626) (lf 6493992579054663139336) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244331) (lf 8781532967083465801750) (lf 3244331) (lf 3244331))) (node (node (lf 12416458889) (lf 8043555121041219354652) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 9150639002936354357302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400238163494748198) (lf 972858892767887372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 118759605141536) (lf 3490135) (lf 3490135))) (node (node (lf 14966579355) (lf 94563771711528) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 1117012562409111638) (lf 5570617411) (lf 5570617411)) (node (lf 811091) (lf 1044942875085275148) (lf 811091) (lf 811091)) (node (lf 85770966892555) (lf 118759605190694) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 11074084997) (lf 105562444922932) (lf 1044946176975650878) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 8043645201829859950636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 8190984947447971807240) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 6051225692985136201750) (lf 3244301) (lf 3244301))) (node (node (lf 3422724115) (lf 1026937269984591883) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605713) (lf 126450683002932) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376087639) (lf 6494019600652427411464) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 1044923084815204378) (lf 3424565) (lf 3424565))) (node (node (lf 14698127515) (lf 819740898920677404) (lf 14698127515) (lf 14698127515)) (node (lf 12013887643) (lf 1053947873035206720) (lf 12013887643) (lf 12013887643)) (node (lf 9076843046387410583718) (lf 7305604284502109274124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 127557845647392) (lf 3424613) (lf 3424613))) (node (node (lf 2617548835) (lf 100060390408232) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 1103458883646619656) (lf 55531042021381) (lf 55531042021381)) (node (lf 991349) (lf 6125012668180596998164) (lf 991349) (lf 991349)) (node (lf 954848888546885643) (lf 8781541983078813581350) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1368199) (lf 126453166161972) (lf 127557845991498) (lf 1368199)) (node (lf 59926672416781) (lf 9150539918246993887276) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 6051207670890045292552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 1044925283570057238) (lf 3277079) (lf 3277079))) (node (node (lf 10537312403) (lf 1053962166686400523) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 8043645207327418089526) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 127555697967112) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 972886381498515482) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 954848888547246108) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309023) (lf 1053958868151468104) (lf 4228309023) (lf 4228309023)) (node (lf 13355929156955920744490) (lf 7453223273088327909388) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3285391) (lf 972874287541518372) (lf 3285391) (lf 3285391))) (node (node (lf 29139809902627) (lf 116553870278696) (lf 29139809902627) (lf 29139809902627)) (node (lf 56630687899719) (lf 1103486371706159116) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798647) (lf 6272640663966070390804) (lf 7986798647) (lf 7986798647)) (node (lf 3489988619) (lf 127557845729322) (lf 3489988619) (lf 3489988619))))) (node (node (node (node (lf 1138821) (lf 126450682626059) (lf 882809992917844030) (lf 1138821)) (node (lf 30239321546787) (lf 1035953265466703912) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 134702523793446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007229) (lf 1044931880505704468) (lf 2007229) (lf 2007229))) (node (node (lf 9887580933094851559428) (lf 105562176553024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846771849111306380) (lf 981884780365135924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033349713947) (lf 6272613635771236352008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 909828289865531414) (lf 3162407) (lf 3162407))) (node (node (lf 12416376981) (lf 85767678656540) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 1035927976699150390) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260747) (lf 7305676353091263610912) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 9150566931048665137180) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1117009263874195540) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911023) (lf 8191147079233580695564) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 1044957170347261988) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 94567328825388) (lf 1071965575314260038) (lf 872488965)) (node (lf 1035923583015338118) (lf 7084369473998944649260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120959836651660) (lf 16443572440) (lf 120959836651660) (lf 120959836651660)) (node (lf 3326211) (lf 8781532965983954173972) (lf 3326211) (lf 3326211))) (node (node (lf 1433735) (lf 9328836680) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 125351037042740) (lf 16040468655) (lf 16040468655)) (node (lf 1810651) (lf 1044925282630533128) (lf 1810651) (lf 1810651)) (node (lf 3375405) (lf 1044943975268007958) (lf 3375405) (lf 3375405))) (node (node (lf 828750302433935496) (lf 9150359765465805717532) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 1035933474257174592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777095) (lf 5903633720499123699724) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 7305766425083811184672) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 1116987273641295912) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1053968763756265558) (lf 14161584323) (lf 14161584323)) (node (lf 2023669) (lf 999917873928060940) (lf 2023669) (lf 2023669)) (node (lf 85770966990876) (lf 7305766428382346068006) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 13221601413) (lf 116553870114827) (lf 1071984267414585406) (lf 13221601413)) (node (lf 129204227498147) (lf 9150449846254446313516) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 5903624711100845686792) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 1053958868151468043) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1035947767908483124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826974) (lf 7010555456314998652936) (lf 1826974) (lf 1826974)) (node (lf 3359031) (lf 7010501423015074758682) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 8412535038512355262492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103366039781530) (lf 8634058116775067467840) (lf 103366039781530) (lf 103366039781530)) (node (lf 136904835916005) (lf 6125039685380314759180) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 828753601907441700) (lf 3359079) (lf 3359079))) (node (node (lf 3422904355) (lf 1026920777309929512) (lf 3422904355) (lf 3422904355)) (node (lf 14295802051) (lf 1103473177297993736) (lf 14295802051) (lf 14295802051)) (node (lf 2040053) (lf 7453178241490100633620) (lf 2040053) (lf 2040053)) (node (lf 981870489734168604) (lf 999917875672891430) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 40134926016521) (lf 136348502523956) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421184014633310388236) (lf 1053936877918928940) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9002984002601856041108) (lf 828744803935240200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 7305658333195195957270) (lf 3195163) (lf 3195163))) (node (node (lf 14295474325) (lf 1035953265466703883) (lf 14295474325) (lf 14295474325)) (node (lf 29140480991253) (lf 9150449851752004452406) (lf 29140480991253) (lf 29140480991253)) (node (lf 15772475619) (lf 972881982243979272) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 6493992592248802672672) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230797) (lf 1053928081825792028) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 126450683002952) (lf 12953575583) (lf 12953575583)) (node (lf 130857656139946) (lf 6494001588452941152268) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359091) (lf 891813892295540772) (lf 3359091) (lf 3359091))) (node (node (lf 55528894308389) (lf 126450682888232) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 1103473178103300116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781943) (lf 7305658332095684329492) (lf 16577781943) (lf 16577781943)) (node (lf 100064886702120) (lf 118759605272624) (lf 100064886702120) (lf 100064886702120)))))) (node (node (node (node (node (lf 286725) (lf 116557292929064) (lf 7453367408067613327408) (lf 286725)) (node (lf 88255274414894044026257412) (lf 1026937269984591912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457193447558) (lf 1103492969312894996) (lf 126457193447558) (lf 126457193447558)) (node (lf 206716307161204) (lf 6494019607249497178132) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 9150566939844758159404) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 8191029983444245594120) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375389) (lf 828755799991205910) (lf 3375389) (lf 3375389))) (node (node (lf 47832446984211) (lf 1117019160485757030) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 1035927976699035702) (lf 1499191) (lf 1499191)) (node (lf 8634112179769926238370) (lf 7453376393276635529224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260743) (lf 8191093047033168429088) (lf 3260743) (lf 3260743))) (node (node (lf 6936696433977169445004) (lf 8486457122796149047324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356162593) (lf 1053962166686400584) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315693613) (lf 1044926382410612748) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 1071957877390688292) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204359) (lf 94567060111404) (lf 127556101013566) (lf 1204359)) (node (lf 30239724199971) (lf 1117021358502264872) (lf 30239724199971) (lf 30239724199971)) (node (lf 1053962173196812426) (lf 1103489672657010736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 210014640652350) (lf 118759605043220) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11611119757) (lf 981890277923356683) (lf 11611119757) (lf 11611119757)) (node (lf 4228259887) (lf 105557948629044) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 7305631303900850290696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 7231979443291280621590) (lf 3326247) (lf 3326247))) (node (node (lf 14563860617) (lf 1116978477548240924) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 8634058111277509328950) (lf 105015642841255) (lf 105015642841255)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7305703374689027883040) (lf 3424597) (lf 3424597))) (node (node (lf 6375858207) (lf 9150620974244193681436) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 8486529211176512684116) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908913) (lf 127555697999884) (lf 1908913) (lf 1908913)) (node (lf 3359103) (lf 7305703377987562766374) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 1026915282369413164) (lf 127558248497246) (lf 2483134469)) (node (lf 22542605918217) (lf 8412535047308448284716) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 8781541973183208931348) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 128651921014856) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 981901273039798324) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 1044957169407737878) (lf 3522861) (lf 3522861))) (node (node (lf 972878685320413320) (lf 85767678754844) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136352328261814) (lf 8412670166292385923136) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407143526567) (lf 7305586270103599759372) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 1044942876427452448) (lf 3408225) (lf 3408225))) (node (node (lf 4362346513) (lf 5771788328) (lf 4362346513) (lf 4362346513)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 6272568606372032331796) (lf 2023635) (lf 2023635)) (node (lf 819740903148535836) (lf 972885282792177702) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1105927) (lf 119852807651339) (lf 1071975471724216388) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1053936877918814252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 7453151213295266594824) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 972865490508840982) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 126452897726550) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 1117018059967332404) (lf 105564995961004) (lf 105564995961004)) (node (lf 23623090208) (lf 8781442887394336833544) (lf 23623090208) (lf 23623090208)) (node (lf 3244351) (lf 7231916395095520575514) (lf 3244351) (lf 3244351))) (node (node (lf 18143888187405) (lf 7822284264148849655836) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 8634112159970596012096) (lf 12953559213) (lf 12953559213)) (node (lf 61030211084387) (lf 972865489837752332) (lf 61030211084387) (lf 61030211084387)) (node (lf 3391851) (lf 828755800930730020) (lf 3391851) (lf 3391851))) (node (node (lf 11476983971) (lf 954868679756480552) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 118756383563784) (lf 15369543813) (lf 15369543813)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495)) (node (lf 1035913683047514123) (lf 882806693443436586) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 286731) (lf 119855827861544) (lf 972886382974910512) (lf 286731)) (node (lf 125355869642914) (lf 119852807929896) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477220814650114056) (lf 1103490770423824406) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136904835801273) (lf 7453250299084138692628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1155211) (lf 981884780365135883) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 8634112148975479734316) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104419007622332438) (lf 6051225685288554807304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490077) (lf 828759098526138390) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044239291965446) (lf 1117021358502264843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424633159703) (lf 8043735279319965663286) (lf 65424633159703) (lf 65424633159703)) (node (lf 13134604257418382426180) (lf 8781541966586139164680) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408201) (lf 828753601639006240) (lf 3408201) (lf 3408201))) (node (node (lf 8117414155484147122316) (lf 1026906483659030556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926222913568) (lf 1117018059967332424) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960527) (lf 8191120057635816423436) (lf 7449960527) (lf 7449960527)) (node (lf 3473785) (lf 972886382169604132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335435) (lf 864785695515344940) (lf 999906881764573252) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 954857684640104492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 1103490773510832196) (lf 14832722117) (lf 14832722117)) (node (lf 3195139) (lf 7305766418486741418004) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 1035933476740448320) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1026926274868150324) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 1044923083607244808) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 7453367393773962166294) (lf 3522857) (lf 3522857))) (node (node (lf 12416360585) (lf 774704902646890524) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322663) (lf 9150611981338590085174) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 882806692772347936) (lf 3359063) (lf 3359063))) (node (node (lf 14966595743) (lf 864785690750451752) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 9150639019429028773972) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 1044939576550342668) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 882806693175001126) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630814725) (lf 100064618266676) (lf 1044942878440718398) (lf 4630814725)) (node (lf 1333088032240467976) (lf 864785691287486508) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107603027) (lf 7231754255613330292744) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 127557845549076) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 116554004594699) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 1117009263874179124) (lf 35737416622121) (lf 35737416622121)) (node (lf 778327) (lf 8191102041038283653128) (lf 778327) (lf 778327)) (node (lf 3309873) (lf 7231844337501482516506) (lf 3309873) (lf 3309873))) (node (node (lf 10404368998033136959498) (lf 1053928081825628188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685041819) (lf 981890277923536960) (lf 12685041819) (lf 12685041819)) (node (lf 9076870068535266394310) (lf 6051225687487578062860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539297) (lf 8191246169420499304480) (lf 3539297) (lf 3539297))) (node (node (lf 12953329821) (lf 128649974415400) (lf 12953329821) (lf 12953329821)) (node (lf 46734143692867) (lf 9150621013826612281444) (lf 46734143692867) (lf 46734143692867)) (node (lf 1728691) (lf 7453160227091591118868) (lf 1728691) (lf 1728691)) (node (lf 85771235688476) (lf 972886382303821862) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 581639) (lf 126450682724359) (lf 1071975471858434118) (lf 581639)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308434414017740820) (lf 8781316786604770230280) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162391) (lf 828752501456273430) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 136347495612427) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 864791188845625398) (lf 3691405347) (lf 3691405347)) (node (lf 7181475939) (lf 909828288926007304) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 127555698114586) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305586188) (lf 8486367050803601473564) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356211759) (lf 981901273039798344) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076604459) (lf 6493992581253686394892) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 7010555471708161441828) (lf 3539307) (lf 3539307))) (node (node (lf 15235113123) (lf 1035933474257109032) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 1103464381473275916) (lf 56629748359235) (lf 56629748359235)) (node (lf 974935) (lf 828752501322055700) (lf 974935) (lf 974935)) (node (lf 1116978477548142603) (lf 1044939578563608618) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 548899) (lf 125351036780555) (lf 127557845778480) (lf 548899)) (node (lf 125355869642884) (lf 136347495612456) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500754599946) (lf 134704671227936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1121530463204868280) (lf 7231916391796985692180) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 100060390408244) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794139) (lf 7453178234893030866952) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 1044931880639922198) (lf 3244321) (lf 3244321))) (node (node (lf 100615985488019) (lf 864776894657396764) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 9150539923744552026166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13134604257418382180388) (lf 1044957168468213768) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162443) (lf 8191102054232423186464) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 8412697168098940895260) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1026937269984608340) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503516619794991923246) (lf 7231916387398939181068) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 999917875538673700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 954857688062918700) (lf 118760544862278) (lf 1597603)) (node (lf 127005875298467) (lf 1035922479140732972) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613965) (lf 134705745281094) (lf 1613965) (lf 1613965)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675))) (node (node (lf 1302667) (lf 116557292929096) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 116553870278708) (lf 11879702699) (lf 11879702699)) (node (lf 990912328639266970) (lf 828752500516749320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260715) (lf 7453376400973216923670) (lf 3260715) (lf 3260715))) (node (node (lf 14563942537) (lf 8412490002516081475612) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 954868679756546112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012120989734) (lf 8191020978444014092300) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359067) (lf 999900283084193824) (lf 3359067) (lf 3359067))) (node (node (lf 12819095703) (lf 981879282806915112) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 1035953265466703958) (lf 6644359235) (lf 6644359235)) (node (lf 811059) (lf 972886380558991372) (lf 811059) (lf 811059)) (node (lf 9060024331) (lf 999900283486847014) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 13221568645) (lf 9060286516) (lf 999917877283504190) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 8412580083304722071596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 1044912088490803208) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 7231817313704694988822) (lf 3260685) (lf 3260685))) (node (node (lf 5570207763) (lf 1035944471588290644) (lf 5570207763) (lf 5570207763)) (node (lf 35737416572945) (lf 128649974693940) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827034) (lf 828755799051681800) (lf 1827034) (lf 1827034)) (node (lf 3473717) (lf 6125057707475405668378) (lf 3473717) (lf 3473717))) (node (node (lf 10671579283) (lf 7822239228152575868956) (lf 10671579283) (lf 10671579283)) (node (lf 104466222563498) (lf 1116998268757917760) (lf 104466222563498) (lf 104466222563498)) (node (lf 9076870068535266164902) (lf 972862191302819852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 1044957170078826528) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 954863182198259752) (lf 2886000675) (lf 2886000675)) (node (lf 11953868501719538221060) (lf 1103463281693196296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 958565) (lf 828747003763834900) (lf 958565) (lf 958565)) (node (lf 85770967367708) (lf 972888581327110182) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1630343) (lf 128651921014836) (lf 127558248759390) (lf 1630343)) (node (lf 59926403915789) (lf 981879282807259180) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 6124994647185017716744) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293463) (lf 6494001593950499291158) (lf 3293463) (lf 3293463))) (node (node (lf 14295408787) (lf 1117012563415990362) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 15772459235) (lf 1071957875511640072) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 999917874867585050) (lf 3522881) (lf 3522881))) (node (node (lf 103914386186389) (lf 85767678918684) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893667069982) (lf 1117009263874179144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13355938164155175485482) (lf 972867688861040652) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309935) (lf 1044931881579446308) (lf 3309935) (lf 3309935))) (node (node (lf 55528894275619) (lf 5771952168) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 1103490769752735756) (lf 56630687883331) (lf 56630687883331)) (node (lf 7986667575) (lf 6494001592850987663380) (lf 7986667575) (lf 7986667575)) (node (lf 9328558120) (lf 855785096081817648) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 1204357) (lf 126453166161960) (lf 891817192172601406) (lf 1204357)) (node (lf 56627600613411) (lf 1053967664244621352) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698504387) (lf 1103489671985922086) (lf 14698504387) (lf 14698504387)) (node (lf 1810621) (lf 8781442893991406600212) (lf 1810621) (lf 1810621))) (node (node (lf 9887652990688889487364) (lf 954868679756480523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580074636) (lf 1026920777309929524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1558297154224275530) (lf 6493974564656153624584) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 118759605059606) (lf 3211559) (lf 3211559))) (node (node (lf 14563860629) (lf 981870486713860124) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091735) (lf 1053942375477067830) (lf 105015777091735) (lf 105015777091735)) (node (lf 1099005867797004484) (lf 5682263784414951669772) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293515) (lf 972870988738150432) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 8486529180390187106332) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 8412697198885266473044) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407344877742) (lf 1044931879968833548) (lf 131407344877742) (lf 131407344877742)) (node (lf 3441021) (lf 828755801064947750) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 981879282806915083) (lf 127556906319946) (lf 1409359877)) (node (lf 1035927981061849222) (lf 819749695013699628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 7453376399873705295892) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 125353386082376) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 126450682888244) (lf 11745452199) (lf 11745452199)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 8191264178321450680342) (lf 3391789) (lf 3391789))) (node (node (lf 972865490509791368) (lf 819740897712701468) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 1053947873035092032) (lf 12953526455) (lf 12953526455)) (node (lf 131407277777063) (lf 6051207673089068548108) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 972881983854592032) (lf 3490139) (lf 3490139))) (node (node (lf 2214846493) (lf 100059182432296) (lf 2214846493) (lf 2214846493)) (node (lf 15235326147) (lf 1117019159478976598) (lf 15235326147) (lf 15235326147)) (node (lf 2007267) (lf 127557845483532) (lf 2007267) (lf 2007267)) (node (lf 85764591550475) (lf 972881984257245222) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 11074183301) (lf 9060401204) (lf 1044943978355015748) (lf 11074183301)) (node (lf 15772000427) (lf 954857684640268332) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 6124985639985762959368) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 6493974572352735019030) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681310224) (lf 1053962166686400564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967062686) (lf 7231916385199915925512) (lf 14967062686) (lf 14967062686)) (node (lf 3408183) (lf 7453223280784909303834) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 8486322014807327686684) (lf 1286173) (lf 1286173)) (node (lf 104465551409306) (lf 9150566950839874437184) (lf 104465551409306) (lf 104465551409306)) (node (lf 16712016103) (lf 6493974566855176880140) (lf 16712016103) (lf 16712016103)) (node (lf 3408231) (lf 7305658340891777351716) (lf 3408231) (lf 3408231))) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 134702523547656) (lf 15369543875) (lf 15369543875)) (node (lf 2007269) (lf 972862191839690772) (lf 2007269) (lf 2007269)) (node (lf 981870486713761803) (lf 127557845696550) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 9740061023700435124228) (lf 136347495333899) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532857727317475340) (lf 1116987273641639980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002017000365523092) (lf 7231799291609604079624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 972868789043773462) (lf 3244315) (lf 3244315))) (node (node (lf 14295408773) (lf 1117018060974129252) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461703204) (lf 954863182198407222) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504007363) (lf 8191210127429340741640) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 828752502127362080) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638229) (lf 1116978477548503068) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292335) (lf 128649974693960) (lf 12819292335) (lf 12819292335)) (node (lf 130857655943338) (lf 828753600296828940) (lf 130857655943338) (lf 130857655943338)) (node (lf 3391859) (lf 909828290805055524) (lf 3391859) (lf 3391859))) (node (node (lf 29140078338053) (lf 128649974579240) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 134702523645972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136356019617974) (lf 7453232284685629177876) (lf 136356019617974) (lf 136356019617974)) (node (lf 105557411561483) (lf 999900284157935664) (lf 105557411561483) (lf 105557411561483)))))) (node (node (node (node (node (lf 548869) (lf 116553870016523) (lf 972885283463266352) (lf 548869)) (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 134704671129620) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905775456473) (lf 828755799856988180) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221195) (lf 954863182198259723) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 8486529189186280128556) (lf 103915460059301) (lf 103915460059301)) (node (lf 65426780905495) (lf 1044917586049024008) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 7231889371298733047830) (lf 3391773) (lf 3391773))) (node (node (lf 10256632915856606773254) (lf 1117019159478976523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 1053942375476953142) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876069) (lf 972886380290555912) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 1044925284241145888) (lf 3293511) (lf 3293511))) (node (node (lf 8117288054694580748428) (lf 8634031075386093895708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028272) (lf 1117012562409111624) (lf 175926223028272) (lf 175926223028272)) (node (lf 1639370194860933164) (lf 8781397853597086302220) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3408249) (lf 7231979450987862016036) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335431) (lf 94561490010123) (lf 891820490707484740) (lf 1335431)) (node (lf 56628540137507) (lf 819749693805723692) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663173) (lf 134703463465030) (lf 1663173) (lf 1663173)) (node (lf 210014640521278) (lf 999900282278887444) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 774704907278172292) (lf 1026926274868150283) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 954868679756480564) (lf 7449485359) (lf 7449485359)) (node (lf 121510733373595) (lf 7453205256490795139080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408169) (lf 7305766419586253045782) (lf 3408169) (lf 3408169))) (node (node (lf 14564139159) (lf 774704901304713244) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841239) (lf 9150566945342316298294) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029808365639) (lf 6493920523659648335884) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473749) (lf 972874287273082912) (lf 3473749) (lf 3473749))) (node (node (lf 10805829787) (lf 9150638988642703196188) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 8634103163766457532500) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15973810352) (lf 1071957875780075532) (lf 15973810352) (lf 15973810352)) (node (lf 3383707) (lf 972874287675736102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 1071978769453793374) (lf 4630618117)) (node (lf 26940786663433) (lf 8486322023603420708908) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 1044946174157078548) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 136348502523976) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 1026937269984591924) (lf 16040583343) (lf 16040583343)) (node (lf 6376087639) (lf 7305658325498614562824) (lf 6376087639) (lf 6376087639)) (node (lf 3178801) (lf 1071984264730230806) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 981870486713958428) (lf 1269787) (lf 1269787)) (node (lf 12819341483) (lf 8486457142587358347328) (lf 12819341483) (lf 12819341483)) (node (lf 135805726941383) (lf 972859992279531532) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 8781532972581023940640) (lf 3440993) (lf 3440993))) (node (node (lf 10625612834976808796176) (lf 119852807651368) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 9150621008329054142554) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603)) (node (lf 819740897712504843) (lf 1044942876830105638) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 73735) (lf 125353386082356) (lf 1071984267817238596) (lf 73735)) (node (lf 1417261) (lf 1116987273641525292) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 972858892499451912) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 1044923084546768918) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 126450683002891) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1053968763756265524) (lf 1466419) (lf 1466419)) (node (lf 2883616) (lf 855785093397463048) (lf 2883616) (lf 2883616)) (node (lf 3277119) (lf 882806692369694746) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305635348) (lf 864776896133988380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559197) (lf 9150620994035402981440) (lf 12953559197) (lf 12953559197)) (node (lf 61030211084363) (lf 1044923083875680268) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441003) (lf 7453250307880231714852) (lf 3441003) (lf 3441003))) (node (node (lf 12013854883) (lf 105558888153128) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 134704671031304) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121147479) (lf 7453205263087864905748) (lf 8121147479) (lf 8121147479)) (node (lf 1053928083772227612) (lf 999900283755282474) (lf 1053928083772227612) (lf 1053928083772227612))))) (node (node (node (node (lf 548875) (lf 119852807553035) (lf 1044943977012838448) (lf 548875)) (node (lf 1026915284114751620) (lf 125351037157416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 180324806475784) (lf 1103503964563554326) (lf 180324806475784) (lf 180324806475784)) (node (lf 1121531563521933528) (lf 8191120062033862934548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269899) (lf 1026920777309929483) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248573974) (lf 6125012661583527231496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522845) (lf 7231916392896497319958) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 774704900767809564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 8412670160794827784246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 13134604257418382426148) (lf 999917873659625480) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424585) (lf 7231871362397781671968) (lf 3424585) (lf 3424585))) (node (node (lf 8117414157133615890572) (lf 1035913683047989276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421881) (lf 1117019159478976584) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960495) (lf 1044928581433901068) (lf 7449960495) (lf 7449960495)) (node (lf 3506553) (lf 8191246171619522560036) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 864785690750451723) (lf 127556503666756) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 94563771777068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624713357) (lf 134704671522884) (lf 13624713357) (lf 13624713357)) (node (lf 3219847) (lf 7453340371076686266388) (lf 3219847) (lf 3219847))) (node (node (lf 647199) (lf 1053947873035026443) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1035933474257109044) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867210) (lf 8781370829800298774536) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162411) (lf 972885281718435862) (lf 3162411) (lf 3162411))) (node (node (lf 14563844233) (lf 7822194192156302082076) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 8634112154473037873206) (lf 135802505322647) (lf 135802505322647)) (node (lf 13208400242012121219142) (lf 7305577262904345001996) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408215) (lf 891813892027105312) (lf 3408215) (lf 3408215))) (node (node (lf 10671579287) (lf 94562832187432) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 1026940568519524438) (lf 5570601027) (lf 5570601027)) (node (lf 974931) (lf 7305793435686459179020) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 891813892429758502) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 105562176487476) (lf 972886383914434622) (lf 9463472261)) (node (lf 1333091880732491784) (lf 7822284272944942678060) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5704933443) (lf 7305541231908302716936) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 1044957169273520148) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 981901273039798283) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 119852807929908) (lf 35737416605737) (lf 35737416605737)) (node (lf 778319) (lf 1044926382142177288) (lf 778319) (lf 778319)) (node (lf 3375413) (lf 7305631313796454940698) (lf 3375413) (lf 3375413))) (node (node (lf 10671595675) (lf 1116978477548339228) (lf 10671595675) (lf 10671595675)) (node (lf 12684976283) (lf 1026926274868330560) (lf 12684976283) (lf 12684976283)) (node (lf 9076870068535266394278) (lf 6272586616372495335436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 1044943975939096608) (lf 3375461) (lf 3375461))) (node (node (lf 105563922088092) (lf 136347495333928) (lf 105563922088092) (lf 105563922088092)) (node (lf 55531042021443) (lf 9150639028225121796196) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108019663920054450) (lf 1044917586854330388) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 954848888546885639) (lf 8191246172719034187814) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 1122439) (lf 126452897726516) (lf 1044957172628963398) (lf 1122439)) (node (lf 26941055082509) (lf 8486457131592242069548) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685190164) (lf 5682272789415183171592) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211543) (lf 7010501420816051503126) (lf 3211543) (lf 3211543))) (node (node (lf 10182836931262867980292) (lf 1026940568519524363) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405331) (lf 7822284278442500816950) (lf 3691405331) (lf 3691405331)) (node (lf 6778806307) (lf 118759604944904) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 972881983451938842) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 8633941003393546321948) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592311) (lf 1026937269984591944) (lf 4362592311) (lf 4362592311)) (node (lf 13355938164705535475786) (lf 828752500785184780) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3195245) (lf 7231916400593078714404) (lf 3195245) (lf 3195245))) (node (node (lf 8338730055520019054755) (lf 1053947873035026472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1103473177566429196) (lf 47834058006599) (lf 47834058006599)) (node (lf 974903) (lf 7231862348601457147924) (lf 974903) (lf 974903)) (node (lf 94560953106443) (lf 1044942877098541098) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517800) (lf 1071975470382039088) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1053962166686400552) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 134702523777060) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25502318700) (lf 7305703368091958116372) (lf 25502318700) (lf 25502318700))) (node (node (lf 24740957921293) (lf 1116992772206690358) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 954863182198259764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909905995) (lf 6051252706886319079432) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277089) (lf 882806692101259286) (lf 3277089) (lf 3277089))) (node (node (lf 819742003734659206) (lf 85766739132444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503480342) (lf 981884780365398070) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 128108474425541) (lf 8781650052977196253192) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 1044926383752790048) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 8486484144393913319452) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 1035944469373567060) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040943847) (lf 7305703363693911605260) (lf 16040943847) (lf 16040943847)) (node (lf 3375485) (lf 127557845680164) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038923) (lf 999907981276201030) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1053936877918650412) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810573) (lf 134704671572042) (lf 1810573) (lf 1810573)) (node (lf 3285391) (lf 972885281584218132) (lf 3285391) (lf 3285391))) (node (node (lf 1433739) (lf 116553870278667) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 5771952180) (lf 11879702695) (lf 11879702695)) (node (lf 999919527894007962) (lf 7305649318299359805448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 972886381230080022) (lf 3309867) (lf 3309867))) (node (node (lf 14564139169) (lf 8486276978811053899804) (lf 14564139169) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 105558888218688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643271) (lf 1044916486805815308) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 127555698163744) (lf 3391835) (lf 3391835))) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1053967664244621398) (lf 13356277955) (lf 13356277955)) (node (lf 679987) (lf 1044943974596919308) (lf 679987) (lf 679987)) (node (lf 9060401163) (lf 127555698212902) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 10000375941) (lf 4832264203) (lf 127557845893182) (lf 10000375941)) (node (lf 11745468587) (lf 8486367059599694495788) (lf 11745468587) (lf 11745468587)) (node (lf 6107586627) (lf 8781280757807751200776) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 7305604289999667413014) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 1035944469373550603) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 136347495612468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967062686) (lf 7305676339897124077576) (lf 14967062686) (lf 14967062686)) (node (lf 3506485) (lf 6493992588950267789338) (lf 3506485) (lf 3506485))) (node (node (lf 14698143899) (lf 819740899860201500) (lf 14698143899) (lf 14698143899)) (node (lf 104466222563482) (lf 8412697187890150195264) (lf 104466222563482) (lf 104466222563482)) (node (lf 9076870067985174806694) (lf 8191048000041778364428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 1071984265401319456) (lf 3506533) (lf 3506533))) (node (node (lf 3422871587) (lf 100061329932328) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 1103464381204840456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 958549) (lf 7231817312605183361044) (lf 958549) (lf 958549)) (node (lf 85767678558219) (lf 1044946175365038118) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1122313) (lf 128652189450292) (lf 130857454731374) (lf 1122313)) (node (lf 11068262641749675245580) (lf 1026915279752052780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406084) (lf 6272568599774962565128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326231) (lf 828753600967917590) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670547) (lf 1117012562409111563) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 8486367065097252634678) (lf 1466531) (lf 1466531)) (node (lf 15369789635) (lf 7231979435594699227144) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 1026906483658915868) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575607) (lf 119852807929928) (lf 12953575607) (lf 12953575607)) (node (lf 131407411765419) (lf 1044925282898968588) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342703) (lf 855785095276511268) (lf 3342703) (lf 3342703))) (node (node (lf 29140078370853) (lf 119852807815208) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 1103492968776024076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791)) (node (lf 100064618266664) (lf 882806693846089776) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 1335429) (lf 128652189450280) (lf 909831590682116158) (lf 1335429)) (node (lf 30239724216359) (lf 1117018059967332392) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246211) (lf 1103490771497566246) (lf 15772246211) (lf 15772246211)) (node (lf 16376365244) (lf 882806691967041556) (lf 16376365244) (lf 16376365244))) (node (node (lf 95118293049477) (lf 105558888153095) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1035927976698888244) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275482) (lf 828750301493461000) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943))) (node (node (lf 10805764233) (lf 1026906483658653724) (lf 10805764233) (lf 10805764233)) (node (lf 135802505339063) (lf 1116992771199778870) (lf 135802505339063) (lf 135802505339063)) (node (lf 1099005867797004452) (lf 5903624713299868942348) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342667) (lf 1044928582776078368) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 8634103132980131954716) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 8486484175180238897236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1958121) (lf 891813890684928012) (lf 1958121) (lf 1958121)) (node (lf 3473789) (lf 8781415882289246978086) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483101701) (lf 1026915279751708679) (lf 122060287705182) (lf 2483101701)) (node (lf 1035927981531652230) (lf 7822239236948668891180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 5534653800828964536328) (lf 6375989323) (lf 6375989323)) (node (lf 3547567) (lf 972886381095862292) (lf 3547567) (lf 3547567))) (node (node (lf 95668115947654) (lf 125353654517832) (lf 95668115947654) (lf 95668115947654)) (node (lf 12819226795) (lf 128649974579252) (lf 12819226795) (lf 12819226795)) (node (lf 1810645) (lf 6494001586253917896712) (lf 1810645) (lf 1810645)) (node (lf 3440941) (lf 999917874599149590) (lf 3440941) (lf 3440941))) (node (node (lf 972878685320429716) (lf 864776894657495068) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184567) (lf 1116998268757803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 135805324288199) (lf 6124994649384040972300) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 1044939577892519968) (lf 3539291) (lf 3539291))) (node (node (lf 4362346527) (lf 105557411659816) (lf 4362346527) (lf 4362346527)) (node (lf 13624729795) (lf 1117021358502264918) (lf 13624729795) (lf 13624729795)) (node (lf 2007251) (lf 1044957168736649228) (lf 2007251) (lf 2007251)) (node (lf 774704900767711243) (lf 1044939578295173158) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 13221666949) (lf 5771788299) (lf 1044946177378304068) (lf 13221666949)) (node (lf 11745452195) (lf 94563771940908) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 6493920521460625080328) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 828750302432985110) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 119855827861590) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1117012562409111604) (lf 11879702701) (lf 11879702701)) (node (lf 2883678) (lf 7305703361494888349704) (lf 2883678) (lf 2883678)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236565) (lf 8633895967397272535068) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581245) (lf 8486529200181396406336) (lf 1581245) (lf 1581245)) (node (lf 16712016101) (lf 828750301761896460) (lf 16712016101) (lf 16712016101)) (node (lf 3424615) (lf 972868789983297572) (lf 3424615) (lf 3424615))) (node (node (lf 11476967587) (lf 1053942375476805672) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1103486371437723656) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007253) (lf 6125039689778361270292) (lf 2007253) (lf 2007253)) (node (lf 1026906486007955484) (lf 1071975469710950438) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532859376786243596) (lf 8412697176895033917484) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834291348) (lf 7305586267904576503816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277083) (lf 8191102048734865047574) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670533) (lf 1117018059967332363) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703188) (lf 100061330079798) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15504007331) (lf 1044939576281907208) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 7010501426313609642016) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638221) (lf 954848888681562140) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292319) (lf 136347495612488) (lf 12819292319) (lf 12819292319)) (node (lf 129207784521898) (lf 7231871351402665394188) (lf 129207784521898) (lf 129207784521898)) (node (lf 3424627) (lf 118759605174308) (lf 3424627) (lf 3424627))) (node (node (lf 55528894341157) (lf 136347495497768) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356253318) (lf 1103486372243030036) (lf 13356253318) (lf 13356253318)) (node (lf 2039929) (lf 8191102047635353419796) (lf 2039929) (lf 2039929)) (node (lf 105562444922920) (lf 127555698294832) (lf 105562444922920) (lf 105562444922920)))))))
set_option maxRecDepth 524288 in
private def p33632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c338819d00d60c2c8ca440580ea1012372d13f0dc947560d684daa3a70d841ac46e98e821ba28e8cfb106163a6a89ac1a12269473e2668a748e3f1bac38f46798f2619e28e6c0cf020d472e0fd908ea393077410851c78582167224dc49b2121197e04680be8167197c05951578186455a8d2c06b23490206013801f010145568aa809c8cd71dcc33551c584ce0b628e1c08f017d470616280bea37f13345d851b9804a02fa8d7c6ff0c8544f62158298a2570ec48d746cd8d9a02ca38bc2a922551c0e3ca87168cbb0ad48dc4659816644f408440078166196432e87930f06190c381807f000e0fda8c6c073231946f61859134a37700ec04e51b9812202fa8dbc093236b0b1c05f51b381220b0405f46638cc602ca8d8c067021146be2b6841a8efb19640594215842a08b2351c79b0efa16e232bc6570d4546b60338245007e01f28d5c2e3074546a632386caa34f031c12382a32269452e1c282dca26b019c8a587410d4608ac00880052269452e033864b0cea452a366c6cd045d1b9e3b986e6a34b035c0cd8089061605248ca913f0cf918be00b80b30c5e18b235bc7410d6d1bf63c186fca347083410881df05311c263758708a2ab455405951a180b20a248cfc1df0415196e32d80b2a33b0b8c14c513183ba44c28cdc05d22d5466603380c1013201fc8cbc6470ca5465606b8106a327114c263849ea24b01cc8925191814a0a6a129c08904a5463e8be824b02361e328c6c2b7017d45f62e9917ca3170b3c1c6518980de014404043ff80ea0edc1ff51878d6e195e3a08656a30b0a3c172515d811a0a3c8ae51838f121bc2301c6032303185c3c3879b0f311aae36a811b8ef21aaa08cc11b02320e82892c2b7224945fe86284e0a2fb178c301517b8f521cde3cd8736a2f316242a7517789a62b528bacbc909a62efa8b9c33d06691e263c587888cc3198405951718e661d2c3d747238f361c8a8b7c5ed099a189a3d2c7a70f4a442a8b6c01b214945ae0ee820a8d630954059862f0d611abe3c986aea2d3075429682308d3f1e0c34f46478f06191a8b3c15f038d458e035824722c5459603480b3227a043a8a2c5d905fa442430146518ca2451416c5163807a01f28b0c7950ca144a689482d8a12316e430b90910ef519063208626a2bf174c320910aa25f16e4897874ea2bb0164053515b8d3a45663ca86b08d9b1b3434f514d80d645328abc19302c202cc04d91558cb21e4c3275153818a09bc16c404f811a013c05351518cba02ca8a7c7830e0545360ea822ca29701f40018106a293014c85251478ca245163ca86c8a287024c05f5141a27a02ca31bc637016544fe3c18670a27b19c4366c7830cb918de31b865e85b702cc33082db0c7318e4366513b8b1628d2336c7930cd918ce0348632a27301a401f80c7224f01f405991270c8544c61618073063608e233fc7730cfd19ce037804f010118de31b8673020d1a6e898869aa26f066c083471b8f261a6a33dc7950cf51bfe3c986fe8c5f1e5432d4009829619ec33f862f0c6e196c38d80b300121052319c0d70166196c32e862f0c6619ec338814b098e0422350c6730ee61a8289ac10700fa44ce33691318f26190a333c7950ccd44be3d3877a884b024c212512d8c721a8a3b2c79b0ec9085635180b30c721982106c20d003e0852895c1d5045544a605986c7224f1e4c32c512583ba08e2891c0730586077411d51218bc6189488fd0890c01447626484dea237008401a820aa233015485251178c4a19063d286410f2f1e5c30b511583721372371c2c70b3918fe31f86e2a227079c0f485cea223176c1a18612a21f177c30f510d8bca1802885c5e30c4d44263c386d18f361b4231ec7890c7a1bc41c3510785960e1a882c5f107e61222877c5db0682184a271c61709c643bc3cc51038bf2176c19f8612a1bb176c86e510183c600da87fc1b909b543f62f78626a1f71bb436dc7a70db5425e1b19096a1f30d8c87bc5db212d43d625e861ea1e7137c878c72321df1e6c3a250ed83860e22369c6d3071218f437850eb8f4a1e9c36750e985fe42be30b90af0da5439e26a90e58976187a871c2e904460c423bfc77f0b711c963c587248e6b1cd43d38684a1c31c8486fc7a70e6943762ae860ea1b718f436f8312a1b31224390872d8f4e1cb286bc35706b20bdc13250d58f161b4a869c2e1017d43460f682c104c9433e2de9098a19b0d9c30f50cb857a0992864c601218f137c862c7890f161d1a28ec5dd0a39430e2f7836f062143062eb844b08d136c66d8826f200d42fe0f081df06b542f61ab835b0122077c15f8264a177024c1df8424a1730d841ad50b786ca187a85ac7050a6f1dcc3394401880214dc29f85cea167175428a90b18c2e1d4c857c78b0f39078e0f081e30b9d42b603a83fea15702e40e746158bb61852854c0bd039d429e03a83b7080142960378080a14706b426c50a18c2e0e1c3cc879b0ddd427e2df909d8986426e1b4861ea1330d9c84bc4c30c3d425624e90938c2e1cd4848c7a70f2d423e2e986030a1e42363c387518f361d42845c2790c2e1b043bc879ea1131e14843c7a70f494216073815aa10717242e285530a9a0b1411c46058ba617a4302445d88b6117401b424183ca0af41205081898e41fe229849ca0fb088c12546018ba6180283dc3f30811) (ReplayFast.packedGroup 6 0x4aec95b87e4a577021c042923da47a05aa955c08b22fa1e1c39b808724f64acc46b923511e21e1484387650e4617740448469089216cc25d92ab120615cc2c192b9a4ca211a95bc4bb014a4ad60a9818ca55712ec2f184f5084212bc9558578a567021c045927d24fe23c425c92aea5631164957c3e108f94ab626684e0a55716242628622a5530ba41b78312a54f1dec3b485728d771d8c35d52a58f0e45f2951c3e10a414a8688788d6a53f097485c529d898a12c293cd27908d54a662c09298a53713d42bc52998842240a94bc5c10c3d4a2e1b58356a4f74a2c93d88d6a52b12ec21084aea50b12f494252938d1a1e62948c723251f1334946c74509bd4a2e0748087010a03ec3f2816b0d124a263c4917ca50f0f2c23b528582a612c2941c4f9006d4a06478927f8992128293ec0870116112422c84a311e149ee074927b08d6112c473527b8bc649e6394878f0c0149de22692758e7249ce392846aa4e303fc23e526f89f213dc01b526d88d603a4935c18f0376139a934c459095d499e16f80bea4cb0d8430f5263a182239a930d1830711497e07d8478a4bb03b40b5525b8692187a92cc7690ef5495e25d88f0a4ab09742bd525389ea147a928c25d06a9493e0ef8264a49b022c0449236903709f40fc881aa4971e243b35249a4721a22923c1bb0745491604380852487070c0b45241a32648fe91c8738a47b03b4438523b83760e8291cc7890c0148de2768572a46b1134251470780d61c1c8a7912d001b4544006822ca467022c220874aa4630074105522f897612d2916c05d042148ae02180690186489c3be92298cda193a913c16501314896152838506e9488e27d8578a443011c3ca521f8082101c1fc91afa35e01fa90ed00d080e401a90dd21b194e03046b1521b818e030c628521989564212109c5cf03c600dc27b8212a42f06841858106a3af140c8eb5215892a135a282c5050b9d0f0e1e183c10b9d474618580cf0e2e1a84083501fa3a2407a909c1ab017d4846226849ca41f19fc32a809a8d37074c8d6869b045548361cc861ea41713d428e51ff87020d8c8ff520985760b92903c64f0135481603881b5017d480e148861ea4030e048ffc2f106b547f615c91fb837202fa8dac1b9236947e61d583f6a3ef036c08b432f877a0fa2193c32f064e173a8fac4f50afd47ce3348652a3e312fc23c51ef806a0842332c6650d2203bc0e391ed85fa1b443778386a3d71a841184635821214dc31a42938526187a8f4c3050689479e2ed861ea3cb1214087466b8cd618d28f1c0270415478625f861e8d6718ec367433986721aca5f1cbe30c3d47361638380a377146c1f451b18e6616e28d3c665233303c48b4c4650925455621b861ea297035c0c987a78f4e193a89cc0992257194c323807c8f4f19e40a447a38c2e1bd41c443bd877a0eec2e747a180fa44cc89b479f8356073a3cec6db0d9d1e6e3a484de8dcf19148b0809a86731a7c38b43318662171c19c46b58d6a1b9c1ba4633833e18ca004c08b00111e560429154842b01ac10a46cd80d61b32200c07508011e4e0ca91388f170a948a54783811644aa3c0c06d22d11dfe04291988efb06548e64779832a46c23bbc195234d1dd604291ba80fb019c03e407f80ce01fa288c5d50a21144e2ea85128293021c0a4422b80d608aa04ec0850139095604482548297021c0a5414d810e05321fcc06d07f102660428098882f022c20b43f780da0fda1fec06d07f90fee03683fa846301ac118422d80d608b2117c06b045d043e034810e821301a4084410b80d2042a086c0690219041e0348106882b022c20a44198116106204dc08501350c062ec830085ff176417f43038bb20c0a237c5d708dd11b62eb846c88d7175c23542fd8bb20bf220dc08b083511a62eb84688a2b175428a450d8baa1432287c5d50a1d1dce3c5877e8ebf1e2c3af47318f161cc2387c78b0e1d1b7e3c586de8d531e2c35447538f161d4a3b8c79b0f011af63cd86bc8d0f1e6c34346318f0618c2334c7830cd11d2e3c9877c8c571e4c31547158f261dc237bc7930e291bd637b86f48db31bdc36c46c58dee1b12356c6f70d591a3e37b868e8e931d2c3a4473d8e961cf2399c74b0e651ca63a587288e271d2c389468d8e961a323b4c7790ed11d863bc87608e231de438847558ef21d5231dc7a70c751d8e3d387628eb71e9c3ad46eb8dd61dda3a0c7410ee91a5e3b986968b0f1e542c3462d8f2a18b237dc7950df5185e3d186168f331e8430b47818f32185a3bdc79f0c2d1dbe3ce86168b731e042dc463b8ef616e22c3c76f0b0d005e31d80168c6b18d400b46318c62005a316c62d002d18ae3158016a3bf067415583748e2f01ac38b513781ae01a489b51d983264762868c09121a1432e04890ca8a3f177428f423980e608e211ec073047908ee039823a847f01cc11f426581220992307c5db0c1d11e62ef8478822f01c408b40a7811a029a291c5dd0a4514862ee852088ff177c23f447b8bbe11ea23bc5df08ed11f62ef847c8c23176c30846138bb6184a842c08f2109056e047815a880701d420150dd8bee43728eec3bf215909060398240a3b7099c10551d9810e03440af8148a3af140401b51958daa1b063bc86c0a2c703248b1418786ca0a520c2c1870c3a061216bc2a501960e1416b46718d66)) (q (ReplayFast.packedGroup 6 0xba417e81f103f6148c45e53a19102222c9cc88849033235444888ab10de0ba426f87450e8e1d3436887310dea0bf4121838711ca112c2fa830b0915204e03a807310162004402844b09be1d143a387230e62430488283d11032204c9cfc4f30aa54e7603a806f19d6091c7fc539b8032009c10851b18be246c48825399889644149cbc4df272b1cb43a15225832e48929c9c2a30e0d4e461518214a71f17242e681eea71b0bc49c5c36106ad4e260e98719856208b237ec6fd0e314e1e2a19304a70b0a9c0629150a707444c11c471d882e16543a0871c802309ac9c18149000600448c353838d0219fc35b865504a6001404c5381a12e029a9bfc4990299461e1509186821f066c06b810ea67301a40d186608d730aa411842d180da14b4045856d03aa0b4411686a5a6721a92168c2d104aa1ae499cc6eb0b290b4616893390b294df63bd87690add4dee3b4873aa5830d7c960537986be187a9bbd33f05fd4dd62da8300a6e70f449b8c4ed0a194cc62d785b126614dbe0d592e0a6db16cc2338512a6d7108421d5369899212729b3c369014a0a629b2c58503f20b3c13f536386de0e229b0d03119ea101c81d535f99823eb42038fae9f3b3e747d8856d1f714d761118fb6a6b71dbc86a82fca6b3174c30153578e5a122a9a5c09301224d2a9aac26f1b114d4e27585d521214d462fb8610a69f4aac92b45b98b724d363948468a697170c2bf53498b1218926f1c771254937566f18dd502c234a29a3d31505fd4d16046801b012200b49a1c21105354d06287933f8eaa1b528cec36523394cf617482fea67703a40c653398e82198299bc5dd0c3d205e99b81f703fe205a99bc7f503f221aa99ac4ed0a1d4cce226846aa657024c04784b926554cc6235932f85fe4cb636c872aa657116425a5329803600b41055327811a024414d4e539daa0c2c72953258ef61d5428653238ed215c2990c01b005a084292cd2590ae1467604680912339046630e8118a1b7436c3d553158db24c5298fc6010c7e1e42777c4c9093d36ae7778f3d02c236aa98ec03b00fe465c3ba531b839a0e8298cc7730f5549ce939876ea62f4aac23453158f221802989c1631ac94c4615e81e504754c3e8998106a61b0adc98242758bb21b443b8827506054c2e0f581ed0b9d4c2684084c70e6e4c1e3a284e0a60b077411d530380d6074c3155301873a0b9297fc441076214b41fe52fd81ae196297dc08b087e1d2a97cc0c50196310a97bc56304c94bd62f586248f4b1e943c252f39fba14b4835508da11a1802978c4ed0a254bbe97080bf011e0d6a8c0d1810c0946be8d783f6862f45ec24f40178e3e005a187c30f0b620c5a701c2a3054e380a976c4990829461e1358099230e094a975c2b905c94ba637a873ea5cf1d243cc52e5818200ec0e7815d01354b8e7d38fdf0192110432c52e181220afc05f52df858608e296ec0cf01ae347296dc62d0c8919660348658a5b309ac0ea8252a5af018428d8210a5ab018401b52d389fa4b462fd85cea59f06bc0718116a28306548a0810ca59b137c3a287470e461e2423585af0c014b2e2b8836b04a20d52963c5ad0c454b1686a86f0a5830ddc1788354a573130c052818ea503421c311523b86d648ea93ec1bb09c1498e275850ea4af112c235523d8eb61d3a40dc44b10352fde266916f11cf138446bc7490f5d206e8b7846b0e4a1eaa3f2c5f90abe184223ac47511ae206c3f28087010a48f4347874d11ce241e26684de88eb2fdc483849108e923c634387449037206c47880870116132447dd27f11871cdc9464871857e0e02423c45908ed206e1b184bd258d1afe1df840488eb4a0407488c3010e022c042847524ae235c26084b90fca23c493f873f0d1e05aa23acbf7120e176c95c84752582235c23b881b0b8a1afc47d481b88ee49f439d86c110351afe5fb89070abe183a23ad28117ee241c2ed86bf108e21c446b847524c9224e3a9876690e31afc42392c511851afe94083cb0d7e235c44985d72556498a35fc3cb01d20f8447d86bf10e1206e2c2881a8d7f1614042808903fe09f435f90d50ea60c042da8512a593176c84d481b810a022440d52c586c2495c963528191864a0446b9257258a0d84963cbf723ce241a962d28111ae211c960c5d717ee241c042808911261dec360827d03e24b0447d855f2587183c2e1851ea583022404285d70ef61b0440d49038abe494a449cbf7120e16142c188fb1206157c27a860f0a3a147c2fc83cb03e2239c44990c110e21cac95ec2e90db20bf2955c7290f314a862ed929986c6187a92bc08701164a6491a9256a533495c39c872517ee241c226846907960f4447d855f0a3a170c3075281897e4934478808b010a11fc47384d309aa41c42178dbaa4f71324270524d8972116423c4bf797ee4a92602c58124992fde39b808701162fdc25d928097ef4af495588fb0b0a211c1b0873724f6022c04292a111e24a6496088d70c3e30145fb8871014a03b43f252c1a57a4aac47d8585108e443e1b0910ea543021c045923525414afe0a9922ea57b174c3b852bb89a61292959c45908f949ae052926aa5574aac1e5808b22fa1e1c39b808724f64acc46b923511e2174c3b892bb108e160c48184f5084214742cf8578a577022c8be87870e6e021c93d92b311ae48d4478868706c2) (ReplayFast.packedGroup 6 0x33d466c81d3032a1114296824301961ed49c84df982fa16940df8df900e601bc6658ce104864b326fcc1bf01f612fc6fa8df907961fac8be84110e271c4c3c747eb8fd6070c4584df9817201bc23b845909ae343a6fac4bf1b8b177c9bc452b810e455a0becdc50a5604c40be452b9ba214aa6f7c0fb0f8137ae381869c9bcf13ac2864de180e601c47d39007202e3a4c7b98427088a0ac4808808b0f25374e15791bc8a57374c2038de11b8a05f40df8073004e37ac482852b1bde379c6f9c51b245937be2cf90649bd701cc0138559245a379e4108c219842091412485a51f4d30867af82470b4a3dca295c4450b1206fc3dc840700e60fcc29685270a563f142d284271f4e3f54153887b00e63e9c06480711cfa308403281291e2606548a092e305d2036435982fe9ba737840df807500e63f342d28dd3201937860be8dc50262204c83a4ddf9ba224126e2cdc51026393a2aac6d1060515462aa85c30aa137160df8dc500ea169470b80731bf6374e1238dd29baf10ac6974dd390423746863917c9b8b101c3648dc3805200642ef85dd07d23002364c5a50b3e01cc00c80271b8637e471d8e15088a03241238dc51c6a10a4215861f26f234b41b18361010a42ac364826f041637ba6e2c0731bf214b4158844500e2372c05d80b900ca0094013808b07621c742b1856d1c16099413383612252187c872819b0986056c6eb4dc38b4a109c21a84331b86187a364c07100ca032412382a322520b6436491610eea347c0ca8d1a9b8702e4039807100ca0d8c1b0835f039e37146ef8df51b8637f469180c7032a380c045843d00761e548ab826b1ba60d3c6f94dc580e201946e28dd11c3a37ac7248d390192091c1518195011610f46e6c03b224d3716038806f00ca11146e2921b1bce373470c8d31032a091c042803b1c0d371629682b1088a02ec0388065004e022c1d8871d0ac615b41328dc51a4a38146f0803b0182091c0ca8e0780fa191c9c2417d817601d4039802702fa38845fe8df7080e387c71484270866167c711861f1c5610f41d882b10a5a1c742b1856d1c0e0d84132417da7da04ac05c8075185240d4203902b0866187c0be835f039d4fb6038806f028606fc03a849308e64fb49f7d02f080e40e29f6c0730b4a4fbc9ce840727d94fbe03780750b3e4d842d280b91d32136c8164e9980ea01cc0388065080e01047d78e991e5e3fe415880c7032a01f432186450c9648cc8b0863920660b7421581c30136367a9f6cfad048e3fda8ddc029003246ea9d2c1c527494b3641092cd10094e4e9c9800f07f94fae0c080a6a73b01d40398faf273a169481c53e9804a00640ba8100a7cf146c9cd53e5810a00ec04d86530c9e191c89f874b00fa087c08353e3895e056a8f9c16523e53b3e9f18ecf02c635829f1c16502be354a9f0c61f02ba05fc04d8db4a7bf16dc2d88488a7bb12ec9e752af897e4aba9edc5e30c454f662108578a7af0a4417253d5837e124a9e9c47109254f461d88414a5fb066c97e53cf817200949e6d09702b54f2e22684690e42437c8ec849ea7931e1c9e3c6d105f94f169e28c4302c6322a9e2c16502be31029e1c1ff0b0a14528f9c09b23e603c29e0c06f00e231ec0cd81951926327c0b890aaa77f0ac41518cf50b4233629dec1bb02754eae1b193aaa76f010403f83d70df619129d1c36b10354e862259104874f0d9417183a6a43f17e419f8610a3db0ba48f650798abe0fa282ac3ab243d411e03a807300de331c7ae82491f4906fe40981be99fb090c1228ce091f34cfc17e481980ea01bc689852d1a0d1fde1b5833a837f20641a181bf00e63f6c0388ebf1156206405d80b9068223e43fb830b0702415247cc24720ea23562d29012915701bc68748918682202c445885d048e0914185886f861247b240cc1bf207e204e05c84da8f9701c40378c85061633f2305cfe120de14b483c41bf837e183405c807309b63ed40df860b0172136c30680750b3e40dc29690468c1706fc30680b90922136c01480190aba157c46088d511f20fa41e8902c837f01d403984910f960d0c3058341026204dc409886f112206fc2aa85890bde22aa0dfc819037d22ae9dc8622912301d4039888b112217b42aa84df0b12226e940874290df14940df8223110a4e8c44547cb89224edc9a887cb274222423e5d351276e02e426d80bb277e1f2c1c0902310de226c2f983f32781226e1b7889a90df0dbc45547cb8172136c9df84910c2217842fb93bd27821f2c1f988d509be0d7c3a283a10e46073492b87e301da21ba3e5c491116a137c1af874507421c8c0e692570f9603b442a53c18172136c03988e509be1d0c84386230a5a3f829dec36b27794efe03a9036a77b17849ddc62727731e6c3d753b78bf218429dac36f21fa4ece1c393b18dea1ec29d7c24319c54eb61b480a505394ae61b492b8a75712f40a98188a75312f49bc53a7a1e611a29d2c07300de33047d082491eb5071612382451ed506fe039806f037e230446a88e51122112c2fa84df0e8a1d1c391873108d212242038cce837f01d40398071274a22e43db888b114221742f982e91e2e3a047e88e0109be07140df80cf07e21d1c32c86df06da0c429d2d3a5116a4e8e9d184dea74b01d403983f31fa14e8e22587450e8e1b44391873108d244141e5888110aa))) (q (q (ReplayFast.packedGroup 6 0x1c463f80cf00e6331c0328c5b189e10d4681842b19be341466b83ad18d1337e00c80a704ce01cc03a806f198e34341428cb719be090c15180cb05b1316e0b28c5a9a1b0064683c289014d2f86037807517c2425a634c08903aa18b2631c04318b7030c04d4c5980ea01bc09b8d068f73010c0b180f08e170064013829304151b26021840f818647ca1c7c17d00de01d40388c7f019e01cc6638ceb17c201946838137194a0654364860d0b3e169420784931a1a337c386870b0e2212fc15880cb0da21cb43c6861f22fa1ee41c783050c6e208443d8447048630869ef82fc871f01cc03a806f198e01c463f8897061633e41c783630fd51b2603780751a150ed628e830d8b9211f2168c5830c050a2e1f08c6482fb01d4037817d061a1b241458c2105a201bc0988c6a85a301c403781370262316462d84851c050a2e36483b502fa01d4039807100de01945ee8c6119d6330463d8ce9088633cc0d184850756167c2d293bf26c2336429683fd0e12318c62584370856187c6768e3505a20a2c66a4c63810a0a8c0628662984304c463146c9861a01d403986c918423ebc0988dfa98431b241868c2118d201d409b81311bc931a6364830d00ea38840958f2e984331a402086c9076a0c340be8075037630849f7939d0b3e169474c903a98430664063807500ca04c47218c210b3e16947228e17088e091c03e864325f61d2c71e80851bad1dde185877698db09bc04e4c6980ea0ed43649027061a04c47194c6589e6147262ec2a322ad1b26203817d08860ed4186807500e601bc0328c5d0346121436493ef1f5a167c2d293611fee14b406482472726000a364c30d076a101c0988dc30d9238e262ec0711d2e04c46e547b58b4a3fda1dac7b5061a04c41da471380e201bc0cc81a318e10ed603787131c3a0f2c0be8071076a121462c86c91b9d0ed60be87131c3a0f2c1da86c918b9317e05d920d24060b9262ec3b5088601cc03880651c02373c21384350346391c69b808b0762317497f8e510b46000c70d4c5d8182022c0398e01017601940138701229e1c0c8b09151082e1dd4154856304ce099470843b580de110c0388c59076a109c21a81a318ca30f4635806f00e63174032859f0b4a31b462f92ff229e4e12633c1d30455308603980751bf60a8c1588e170b42391240cc0b9004a20361b1815a8e270c340be84c50f6a01d409884271c7a203470e843308e212bc24883cb103223d48be87130811206603a8499279e3762406c131092601d43068e428f6b38740be80750866206421387b51c42308403a939d2066131477484b309322032402c6d906051ed640c806f061a2014630806f19e646ec095859f0b4a32d43da8c9e98434fa430f480582fa110c21a842700e601c40328805207a3a847db8da50116068c24280c11842000c7ff4c2180e63edc0388ea1084e40f403285a320920ac438292fe900b00a400c881907d20f2c8dd855f0b4a4e94402882118d245f240cc06f061a05f403a807300e211cc6308e211b8e37dc71485a51032384a472c3f31f991ede2f38600861b0c3421987b700ea01bc6338e3f080e38da3dbce0506190fc60e184e6861b4b340be830d07e22392319d10905fd0fc603a807300e2344c2cf83f11c7e40346198eb71f9a41b406482470546187c0d1844702523d2c8de904f06c20d1c1a48e351fe23bcc6da808902c218ca1f8cd130b3e101c80886c9025237841f8844300e601c40138e7d1f8a3f7c78984851be60a9c3db8c210f263d7a1f8c0c9080e01c40328027048e20647328eaf033237cc21a8e711a8e00fc1f84de1880e01d40398027243a3c9c6f98c211bc1000e064824705461d2c32c8643000601f2689c07300e248b480a8fdd10323b025f2c64300f923961868075259a05f40398071206a3a747d98ffb10331214123880a861b01bc67792e3259a05f403a807100de33846838c830886068c2428d110f6e01bc5f28073199601c464180751a0e01942cf81291a26206465488e50196437418688eaa5c701bc63352cd82fa01d403980710b4a168c2a8922d1fba3b0483b84850a5a2392916c07520d5431e2039062a0cb14b49c4501783aa085228ac58503fe0c0c99f8514a023387461750078552453234dc2450d353d7672480c900ea01cc7ae8d81007e3f56137912b0ee939261658247208d38ee0d091bc8f4b1e948be43f18546074c13783f09c6b00649f543f18f2a02741f886530d3e08b2715c2432721388e38884109c3b00a400c85df0bba0fa270cc15305e20d5a6efc7870da24cf2634c7870e4611ba1dac085011630f42178c6483b307640eb863a861b14b41589151229e0ff400983b50766459418683091027180431d878482fb01bc0be8ddf102631a2701c07100de31640ca807318ba01d463180650b4a167c62f8c6d1c06032c222852d0e0a0ff400780130cb11c16382914f0a6e454400581089bbf05f403a806f1bbe33ac0988d069bf31b5408d824c9bbf06fc0be8df900e601bc70c8cc1196a33cc2cf8cf50a5a377c2ac939a9c3305f403781311026343a70ac4ed0b02143a6fcc17d1bf201bc70a8cef0256327a70ac131025232a26fcc17d00de37e467981311a21381e279851e9c0b009400c84bf098604026fed3af199d37e60be859f0b4a37e409887b580e601c40378cc118f6) (ReplayFast.packedGroup 6 0x1c463d8073198202e403a859f26c2111429683fd090a136c678417f871e01bc03a8219015633cc3ed859f26c211142d28cd900e633049df807118f605f4067921719ce33a40258bdd017201940bf8c4b010a089406284290c3e0e449e081cf0e960574903417f886e187c0bf8391215508961c7806f015633b421e808b02fa0864674804b075633cc0388c7b019e01cc6608bdd00ca0254112843b0c3a4efc2d287b319b2324c062819b0cb508660be806f00e202ac63d80cf00e633045ee838f086a312c0218427086633b421e83b1044a19bc90b821919ce066c92d8c92844b0214039806f198202ec03280270e0645843168c69082e074c66a8563196a09941338281013a031466c4219815601bc032817d00e633040388c7b17ba10d4625838f084e33b421e83b10216327c06792170212339c2428cef19e206fc851849308b248bc1a490e48217010c04280cf032a316c06186530c9e44fc318874b044a041a055c0750156030408593ef086a3692085c0ab019203041c784070b4a3fdc21a8d90815705f4055838f080e01d4039810b27de3eb48b187b4821705f401e80ab00fa042c2d293e72749042e70e810b084e40f2085c38f015605f40398fb722c63ffc8d68f8300e23a84067803d00fa0194045843d0762042c3379217204a086479b877d032a313c10f9150843302ec05c8397039e1c2c84d82e4821701c475080731f6e02ec032862d18d2086c10c8fe90c6e0a040ca81a105ca3cdc1cb902481570e3c0be803d017601d4039807100ca009c32186450dee458405593ef1f6e3a840678427086a40f46d2843d0762105c04e8c690ac6099c1328fe881570f343ed864522c2190c38a817d007a0e3c05d807300e2009c21a80ab1cee35042cf84270b4a3a8c04e8e9b1d1a111429682a70b2a15b4133856304ca3a12055ce1d0c8a199c321866d02fa00f41c7807300e2033c5f084270866187c60f8109021602ac057819b0dfe3bac1a4901e8dff190c37b86ff0c8a01cc03283b1082a0ff43168495044e4f3c76f4c1f82fa033c1c7803d090a06fc249846501e205741af90aa97c301bc0be80e900e20502357c1a3090a04221e6c38f080e01cc7d6864b0c72190c38a871b017601d403780270b3e16949b08ff7088a14b4153824705b245342ca826725ee3f921c7c17d017201d4039838f007a0f343578c271f5e2f849f7859f273a169481d8ff9054e03248b186450c96458431c82dd0706073c385815d0c3e026c0bf8d9e97c301d4357903902fa1abc1c783cd007a01d405c84350b3e367c9ce85a52076030403e8ff9054e191432591610c720b741c192e48d5f0f3403a86af186a403461a8be1079a05f41c7843500ea36d405c807500e63f3460f9163072a19148b092e4986b04dc1e64c2d84de02625f0c3cd071e05f43578be1072a01d409b921d183f032403a807300e23adc7e6904f048e0a8c71d4be18d5e00f403a8073026e48740648c331f9a458c322916100ea42ac38593e08d5f2f842d286ae981b0a346524be1873a1c2c05c861f039e0da405d93008e1702e426181ce8d5f01d461a43cd80ea1c2c1e68f2500ea16947a743cd82fa01d4038870b1cc6033c0398f11071e458c15186430d5e19b490b8f3b079a2f846b08ecf06a24b6478d4be182fa0e3c3858075079a05740398f1122c6192c31c82a3048e032400c91c5014d0f3603a80711cc6033c0398f1122c6190c322866722c2032401e806501e22f847a083cd013631a46b08f1b23423c04981808b08563d225f0c075086a026c6b047df832a033c063803d00ca190c322866d0e96199c3bc80f108ca132c9ea47db82fa03a4038806f02751eee00c817917c11c2e03a80710e1606540c981971cae3a9c1a4870b032a01c403a81931cae01c403a8c0d0f674f7430f470b871e05f4063803d017201d4012870b0fb6307c3ef861f097e130c25d843302b63b3c3d987d1185a0f34663865318b636dc2d28d97048e1eea663c0c7007a01d403880650c8e01f48b18c4f1d7616947484c4fa27e033c3be821b0c6130b603a80711b5e3aac778914b18b52fd662d919722c51f7e074807500e2177430c8e1d181a30b45fa818f019e05948f983d10fbd307e03a84370c3e177c2ed849318651f6e1c7807502fa01cc60f87db22aa36023edc07100ea01cc73d80cf183e031c01e816518b647cc3298465227e1de47e68493037e131c30f90e509861f6a385c38f02fa01d40398019004e1c2c66385a5189e3e947ae83610415313e2d2807500e2337c9ce8247048a335c6cb8e91189e4e6c13383650abe47a49154cdf818e00f403a807d0c861914325867922c218e462d8d970f1636a41a48cde998f1c2c1c7817d018e00f403a80731b6e3f4462d8cc72255337e8ec8d52998f01d49ce8247048a313c807828d1f21313e30e861b00ea329462c8f708e170e3c0be80c7007a313c66386490d2e071c1c18c4f19be1c2c1b187ba8e17187430d870b19ad337e05d93d699af392403a9047048a3dc2663c61d0c3602ec03e939d0e16331c90693d6998f392403a9047235a3dc2652c01923c5316605d920d05c9313e0ae801917c30d84053438f80de01d40388c7f02fa33ac1c78c59194a065406781090cea18e4337806f00ea32945f08cc70086012c62784351a05331e8b0806f00ea)) (q (ReplayFast.packedGroup 6 0x1cc03780650c5a12141f78c5302163332316c195019e01cc03781090cde458462d8c451892314c15184430ef10a36057806f1946012c0378bd9195a0fb42cf842b195e11141a48664815f033c037828d075618b4057844507de042433a86e90f961f7c37f8cad0b3e32ba3efc06f19c6167c67246ff80e601bc37f8ccf0fb7167c66847cb80de33fc2cf8d008dff0c2c912428d819e01cc0378065198a328c66e8cf7054606540658385051a071c0b286fe8c5b033c039806f00ca012c3e58c99193a328415181a1242e0c2c31b866f25f218b463481d31936468464b47cb8096033c039806f00ca06543e58cdb197e485c18582af0cde18dc3168c690186074c6698c49234232ca3e5c195019e03a405c807300de019406587cb199e330c3068385054a1de41468485038e33340b2849309ae311421b92b28f97032c0ca80cf0172019415186370ef2121426d87ca8c9319243ed861b00320d849c047db8c3a10ea3bcc19501961962385c20b0a4119261c780ab072a003409b817d00de192421d8619098612ec25f93cf278a1c2c0df84850fa91c2e24983948ccb01bc9e2807300ca326464e8cad19164be4151860d03360a42324c4370c3e14de2ef85db09250f3629b83cd011601bc21b842b17c514de1e6808b010a01bc5e98c5107db10a430f43cd810e0214044806f079a31041a78c46879b021c045806f0f7610ac64a422d8cde08b432d4291819e1d2c8d3428d8d2a1a4489f874b045b0fbc08440ad801a0e54055838f015a05f210dd0b507f902b609b807500e601bc2d28be90b46154468c80ad0c3a43949e784c3086e4f143f1852d199d02b603785a517d2187c0378be906c23162006c395015604dc1c7817d080e003405684351e8a086c2d28f22843701cc21a8f0f1826019406491630546190c2cf84370856187c7a38f430f7648cc0cd8ecc815b00341c7840702fa00f41ca80ab026e01cc0568f171e1e356c9f380c11dee169478582491fa902b6006838f080e05f401e8395015604dc067821b015a16947a240ad826e019470e84330b4a359c06080ad1e0e187c1468c58843700341ca80ab026e0e3c0be821b045a03040648d5c845b109c09b822d007a033c0328d5d1e5202b49f38efa845b00f40679163048e0a8c321864b0c720b641168d671ac64f9c04583b126063562116c0cf22c6190c33692170c8a458401e8065015a026c1358163045a4f9c7698f3f06a23c7a116ceff1df20d44764421b801a0e3c203817d072a02ac09b80cf1e8a3c8c3069163048e190c3368885104100361c7840702fa00f40678065018e065410d8433086e10a41e6800d0a6e36548028165087a4f9210dc0c7071e101c0be803d072a02ac05d8065004e08b4006821b086a10ac1f685a50b4630c482f90670c3e10f41d8852d05621c7414885630ada09947f743ed885610d40ca817d019e0e3c0329009184a40142cf861f011610f41d8900b0f760ac477286370cb61d2c0af830b061218b40e986648437019400680c7080e00f406783ed0a6e365410d80ad1edd14de0ca80c7019e16942d18db320ce059422293e487db019400680c7007a38741f6866f0a6e45843248c5b235a1c2c2d2861f18b20a346bb470b9b3a4f9c6b643ed884e3874032800d019e02e43578779242e06fc1f583ef0926042c23883ed09ae12d430f870b0692364a385c5a5069236b21f6cdbf0b4a366a116c38f080e05f41ca80ab032a031c01e80cf00e608b41e6842707da36147eb869798b647cc21e83b10ca6193c89f86790dee1abc9e5841487db109c70e8195018e00f406780730c1a167c2d2861f0fb60fb46bd916923e50fb6039870b0d2e0fb23edc445087a3f62385c0850116360a34bc073054a0a9c1508fc1068e3e7a1f6c0c7007a01cc032865b22a245843238c5b27ce01f41248d68879b01cc0328fc71afe167c2d2808518b63f247d1864f088a0a9c3a5422d832a031c01e80cf00e6019421a842b1f8e30747e1860d0b3e317c30f808b087a3f247d187bb054e3b8432d815f079900360ca80c7019e458c12382a30c86191c336871b0ef20fcc1f7800c8437059404281f1018e00f40328019004e08b403e821b0cde45848ed809884370654063803d019e1df43bc821f04360fac1f7862e879b199c8cc422d82ca02140ca80c7007a033c03286430c8a19243ef866d0cce1a5c15182af0efa03bc43781c6815b02140e980ad235a0fac96d40ad83a6091404280c1235a190c336871b260604241f680ad04590e6e0b2815f1aa90e560be83cd071e101c01e80cf015603a405c807300e201bc01480190fb60e5424286af0cde23ac09e86670686073c450815d01e222442328fdd20f23f121cac38f0fb60f340be80ab01d201c403781bf027a06ec272874d0dea0e6c0df84072022187c039870b08660e5419e8fc520960c2c44b439b837602e41cd88b1039e0da4424918b1041221635792170f491f6e0be80e900e201bc8be813d0f1e06ec3dac74909cd1ece1b7888a8e2b4a2437846ff885631321e6c17d01d201c4037813d00de2f9c0398ccb015605f41e68395073633ec30f830b067a073425f88850f8a03b442643cd80de02e40e7870b17ce4a62112c38d09ce1d2437942198b8a173419d417f86d61e92055c0ab043205fc33b8709071e01bc67483ab19e6) (q (ReplayFast.packedGroup 6 0x429409e48d9a14a04ea468c49302791f9e16085a68f37070c27388f102cd1dae06e81008ba3069c0e74065885612ec128809304ce0d840ac835306a2187c63985dd0b76176c2e88413003201c403981010676109c3b587e711a201d4039806f00ca1e6c5ea80ed001223625eacc0917fe30045fd8c0317aa069402382af088603043ca479b80e601c45f98beb17da2fbc076830b0f891dae4338c5910ea21742768573099a1e6c3b548d191ba2344474c5e30b02180a46cc07300e201bc3bf87c517be2f6c1858bd68fcf23643f388e901da13346044c7384ae055c05f4c71958e2b2c637c5d518bf160462f4c6d88d631a62db82fe98c71e243444c5f89da4a9a62ecae50b022baa62dc1c30c593166433858110e91c76220871c80230a940084c57836e045a324c0cb0c91314e062918698a306848e848b18b9622c2246c5e709191ee606887b8808b01146364c4fa18e41aa0cfc19f26fd31362c09372989312ec9b54c478086489a622c4532575310e1b192b698830aac129478b81961e2a3c1c43d0f051e0615687808eff00ec3bf471389721c4a448c1e7112130fe0d98656815b06cc0564c358086316a618c58125e130b61b790fc984f06e48e64c25835a073a3bec0690ef91dd6060877482fb14e40be4c1f8366486260ec5b30945304e0a98c0d896217341ad4c0b83fe09f25fac0e906051c4e0a9871297d3077411c4be385e20cca5f0c1fb0fdd2f762e2860e97b307e42c2926297a70adc11f490f806200741084007800e000400791ae91630d5c1ae836121a1224618c823c910b077411e486fa4961802424c5cd066d2086899807e903347dc0a242d784d20b5a35cc1d50d711f8e02e8100891b112c246439b87364c4c76847df8bf613cc2a647db95762dbc07689768f9703b440d4665807619923ddc6a102191c660e982af0455083e0ef820e8e27116425840b18bc602c237fc53b08091a5e0f290ca8ccb030489c4657895a1362328c501083e15e2207c40f0ca2249c0fd89348ca307dc0fc8948881f243c48f81ff12210e560da8380871f097414a417d8b8616f42e4911301570adc11d40a985d24242006c52d0e310026039807102fa0e3c0068009015200f42038e7d1d5e3b0421a85a51a8e3a4c06082470b3e3b0c29693e71ce231b432b9388815301c40378c82801301c4037800d01560e3c00480a9072a04dc6384395880e0e54038813708663982054c009001a0e3c0be80a9007a101c20786510c3e103c038807300ca12ec9e78433085239e47588d431caa3ab42d28085087a31747474651886e0e56203840f0c3d02a60be800d00e201bc0548c3f02ca010c5eb800918b6193c33c839509764f3c328439580de01c45eb861e8523130c0c740a9801a0024037807117ae4552004c00d01560e3c0be80b900e601c4037813701520f2c203804b18ea31c464385a50b3e31e464480cb0546111414887bb085631bc64080d102be064c0048499092a1364642429180de01c40398c750b4a31e41518c7101960a4430e8065187e10ec0b29157072a31bc3898819095a3212054c0ab026e01c4037800d071e05f40548c7118fa10d42138c3f1902010c0b2843d0762316c32786790dee105424a88190ca331bc0688193029119260b28c2c815300f40388073026e192421a86511cb6399c69d85a527ce030472e8e59049209bc15180a88ca301c421a803d00e6031c3288d491d02316c3298647235a458c7398c0d1d291946038843500e616949f3859f0ca2199412282491ce91996063803d00e601c403e86430c8a1c6c8b08c5b1a7e41946a54651807a01cc0388d3d1cd22fd4735464980e204dc0398e611cf23ac406385a50b3e3a3c75982470546458c29686430c961c6c31c914d0f163a1c1a38ea4881f01c470e8c0a879b091c1519126872b01bc038807318ea01942d28c790546196c8b08c2d013231cc1338ca4852301c40378089010e31dc1a78c6e851b12fc23e422d889a11a2085c7230e8a139a058d11f0c4502be0e98e2a81531944636400d872a05f4055838f001a02a40588137051a042c00c802907d21194067807300de010c057840f193102be04a80b900de01940578ca7087a0ec414883cd193a4be411681a309b632aa1e6c06f0b4a32b2148c2a3056232742d18cae851b0a341e5813700de01941f082910b4a0f340578cac8c5b4b9c27343cd80e601bc66742918086033c039806f0522326466480c30d2d0a4604a806f00ca02bc64e8ca725f20a8c21e83b1045a068c9ea422d80ca02bc0218095010a033c0378637045a0c2c8b08c691942026c64d8351278902be0218085019e065406180af18b50a3609b810b819e02e4039806f00ca10d46288c43188a022c21e83b1032a042c62480cb05461de411684850e06314c90a8414821701bc21a85a518a902c621380a8815f194c8b0913f045a042405883eb021502b6256815a815300341ca80ab026e05f4067838f00e601bc03280ad079a1924057828d032a10ac0548cc519ba313415180cb02ca318c8b0822c815310ac0ca80cf00de01941d5804b0c5a13140df8291016202a4222822d22c2316c62a859f18ad0a46215819500e601bc0328665188a31245e982a301960fb41488349278919960ca807300de01940b280c302160a446678cbf054e1f6a316c04b0756) (ReplayFast.packedGroup 6 0x419655692c106ee4de434b85bb20bf0cf45f15009a08e4022825c5d71d36313451581f91381411e2c0901f8bae316a804c5d7082628cc2c1877b0ed23dbc57085fb20122b94808c55d20170d0430850098bfe175c5728a33200b178c1684ff18b1215ba7f7c5d70f321dbc39487530a2616cc2344fe983fe3f9617482fc982712f41b18c12900b201430b4fdf8b063f5e3bd8fd58ed23dba7e4c1f11dc93f1652a8a8b1f870d7c8f34fc18892051c2584fa38c2215745c44f9f83fe0c0a385c03500421c2a7b7c4f10b1615ba7aecf2515593d261b1815309623d1e2df861e9e874af430b4f4186be0bc41bb83568e170f1c1dc870a9e5303b46d74eeb85d23baa792c1c30f453c8e2c086169e374cfc1804dafa66236ba787c58b155d365e1b78d9687171a3c37a81c306c242e41aa814706d6490c1c5809505960a62779c5d71bc53bc62c58e869dd707c417e4ee589e6156428f4ee188c205642584ed383f6498a6a9c1fb1aa53b4604a829c9d9f31a42364d5b8aba356a766c5d90c053b0e955846e9d8313342714eb795ca31bc5754e33885238ca759c15b24013ac62c087709d5f0dbc58644a1828e1282756cac5158e2a9c54b8acd159613242c0836f22bd3aae2c48e869d4f0bc41bf83549c6738cc1b080651d4e06c47554ea786c23a9c1aa4e3386c201947198eab86b63a9e2e092649c673034719815a88630d841718295053210c414984250b8200cc85c8ea586aa06c40ad4c0d89763034751c5dd24c93a3e9338e8f040e0a52606c06506c230342158019004e4d0a74dc4ed0b023a66858850e9d2f0ba49e44c0d80ca0d8404984bb181a055c933913c9d1f499c01b8e8d81460a62743c4ed0b024df2742c7c3248a214273ec4bf084e11dc22d8459084939ee0e18f509cf3350c3004e758126117423b8479077203dc01b4e7181260ee4239803702a20632734c5ed09a6190272dce5b133d398e3b887a922dd398627090c50c0139762668bae9cb72d846728bb69caf0ee47234e55897e0f8c9384e4986ca479a723c49108ed39162e985d515c9331e66386009c7f12fc88748c78012231a71ec1c31c770dbc63a4e398012231271bc5d30bb221ea71ac5e70c0538ce01984249c5737948be4e0581d20bfa6efc2e90601375e052836909864ae40c580e9028e0bfc5eac5b70945285e1b5862680cb01945ea8dd704a237cc50b8e051bbe38762f180a506d2130c20984c90c021e1c3c787370e9249fc27081470376062a6efc3690986479c2ec84131bbe317c5d44e138b0248da702c25719b637cc2ec82510826384c7028c5f173938162f185d9014a0da4128841318be2d5c701860103e21e1c3c88de5053a1b4437a85b705960bfc702838c99b7336c014c0290849384e1b484c323ce17642098c5f1789285e0328bd509860da405291e71bae104c50b8ddf175a130c709927f26d2051c2db818d031603a40dd82ff0dae385e3a4927a9c274a2439c4e11828e48d2702c1bb01d24ae250bc4c306d202946f991e71bae2e845e18bc90bc6285c701c6010f0e379436885b705f9285e0fd8a169bf717bc1b786249baf375c6f9c4c306d24cda6f2c4c30f0e1e3c391874924d9375e12884131bae31c26f0c44d0986350439c87370e4a1d149364dd7882609442eb8dd71bbf104c6ecc369098635046b3873701d21d149354cdb8986024c66d814f017d375e56e8c5f15b1307627885e5102516ae89785108b5330742d485ab0ae64dec2514c1d8f2e4a9c86f8c1c9b9f178c91f8d409b970f2c28e4dc7866a370e0d780e302b536ce1b78aa09b5f18043c386d10e4631b26d6d32d08d5367684090e124ad366e9248bd69b2f1b4c99e4d9582b64e2a6c9c5e310dd3606302893c9af7156c2798d5a9ad3070c0b64d67a4ee3502632c55b18c9358e8498d409ac3183464f4d5d86fe0cd26adc5f70a9935560768e269aa743541814d4b8d9e0bf26a4c4c9099a2e4a6a3cbc5089a0e3497493689a8715543c34d41889a4da269fd08722dd3406030821097ab01945ea8d0108521094014809324ce00cc0108101190a0d8412b91e70c3e1704852938b06fe4dbc9028cdc97ab01942128033004204041b0815b035e069c6828bd49a7b0e348c186009a77248c4af935d1345344e5b28af926ba27ba686c9cd15ce4d745504d058852479a680c06504b20d84215829d1a0217741f64c8988963222680ccdf084933de86f874299cb070c9844cdf8042084266ec345027532161b0825701260b8c2128029006632142148cdb817e42dc1bd85c1271532161a8815b034e0e8a032cc8500c9335e2258c82903320640a14cd389ce3326862917c998f43142734c858976054c84f84b080cb01946424cbf8f6245ba659c3f30a5d32be2af851e995713c42c58574994f421c31d87990aca188a652c4cd21e6495a651c0ed24ad32861e890c0993703b464ac1c30217042c92b4c8b817600da644c0ed1905321625d84b10b7e4992641c5e724f132066ef860498fb1cac36c933c8c670ba407686330c0931ee2f185ed15ad31e63d6916e98ef070c63ad2610c0931661f28c0984121482601c5b505fd30062e985d715992ffe0f8830297f701a48a04bf3867a0cc242ac00910a92fbe2f1908e97db133456a4bdf81da2f6e237932d060522d600488b497af070c0b34bd58926))))) (q (q (q (ReplayFast.packedGroup 6 0x160c2ea8c5a8c5b3034168862d0bb221642ec906d174e2eb4868c5851bc541b62ec8c71175240160ff8e9a98e31764802485994da29c44748a728c5b104c60682d1097618b40498859154e0d7c9bc8c710b7e170412884b106aa055c805c379017d18b6316900b20da2e9c5d690cb8b0a3322836d00b0bb2411e2c18c5aa01729b45388a731f931604664c5e31d9918b65168ac71802161462d43138eca3dba168cc0d06261e2425d862d0bba4de42eb82d112de24ac2c18799120e259a168c2d1062618b46648c0d0f12104c47e900b1f9226447f7895e9f93175c2c186170f321dec36c87691ede241c4ab898f1f923f92805c93112523fbe2668c2d1f831ebc483c749120d3bce266864099930b4460683130f1218b46644db38bf645e42b74cc99992175c20989a71276160c3cc877b0e521da47b789a509e6156428e83cb2182264a664c5e30c021e3c3a48ecd1992160c48389909993178c300878f0e92241c49842d1862618b46068789124e25342c185d708260b443bd87691ede252c653c42718c91e261b1878885a330342eb82d106c6249c4a69005129d0b466068789129e175c16847898976054c60984b10b92173485e83570a420afc21782650316009c9b742d18bc6249c168894c8c5b12ec18985dd26f21e2431680ed1992104c6538db3097617749bc841301da23f477982e91f822d4c7e1cc7d24ad3f062eb85830c2e1e643bd86d90e521da418092571ede07c47728b509de7175c57c8af10b064d3a6d9c5d716d2160c30b87990ef61b64394876908d63dbc2db8b671f920c02653c0ed181a12ec2ee937914b2296c2eb8a5111fa112c2f684cd24ae28ec390872905d2329a664c62d0f120c4c0768c0d0976070c6cb8db31de612ec07681c31b2e332408588fd16393bce0e18cc902162efa6d9c1c301da36cc0e180ed021623f45204db3821629f2664c5d70b06185c3cc868f0e52059c7e0846a8c5b303425d8789062617749bc85d7082618b45148ab11566160c3cc877b0e521da47b78aaf18ca0f2c836462d981a1e241898cc9038618b457588fd1b662fdc56a462d8bae160c3164cc99472070c47e8a2706de2fdc51748fd86821f923c4cf29181a12ec18985dd26f223f46068cc903863bcc3c484f30ab2109c28e4ef38b063bca664c1c3145e133466484e091fb175c514900515611e26573910d0f1e1d245f684e08b1f175c98b43138f1223f425d8c0d0626163c7e18f491fdd3f0e25d8f490976163c823900b12763f0c4955047929e3f0c49f458f9e9225ac7e189a086271e2447e85d70976303418990471fde0d8c0a991e709622efc54885cd0bda13342c2858e9fdf253449c81ff0b0a3fbc1e8897aa08f2f3c950899e86271e2447e84bb181a104c189904710cd25068b78ad690cf219c8058940a18f1d3c3b18f6ea01707fc2eb8e9a9b0317e480549418b02175c3bd8755189a24b2433c5810bae1dec3aa8c4d12810c4e2eb831306c6054c8f384b117722a2c2e685ed099a160c2c7c35706d61902189c5d7129226843f089350b06185c3bd87970dea1b6431f8769210e3dbc4ce855d0bee18441a0895b05d217bc1b793631bf60c4c17f838722de163c2c680cf0ef11e2647e8c0d0f12219c25d90c71b02432a74bce970c09432e49c85851de5431e4cf85e306c6054c30084b1176e1e142e684cd210e0d5c1b5910a9ebb07fc174914490cf1e2447e8c0d1eba219a823cc1304a231ba7aec5811de5219e25d88671b03054c60984b10b9a0d8c1ab82bf04ca009c9b7818901d236ba433c5d7200a24d23c4c8fd09761e247a4894c904b21bc709478991fa12ec6068413104a219c27685810bae1dbc953878904a2304c6c048679e922522412c867104a13b42c085d7254e3a6c12881f918262442412c2f1104a3d74493486785e225244338f5d86c6054c6098357057e0dfc97748fd981a3d7447e8f29208d43160ff858501da0c0c2eb90aea08f03b42eb84bb208e43148338a911f862962862cbcf1f862d82823c0ed0bae3f14823906783fe1614402504781da26e40fd83030dae1ca492b8a7a9f8b2a240e18a1d03ee462c962830298db1a5c5f148fd981a3d7407685d7208e23f463685810ede43543928f9f01da4cf48338a3c98db23f407685d709763f142c18c6d0edd3f165228fc52137070c6cb48fd81da175c20988fd0b02317c3b7825121aa1d4c960909b1f3e3134526509b8bae16043b7872521aa0bc4076909b06060bfc0fd85b7135e0f4423650b594ce419e1e8846e91fb03b42eb84bb0126419c7e285830ede185c86a868f216a0d7c7a0837723ce051c0ab88fd02ce434c92350b593d607dc181506785e2104c833909b8bae160c30b868f0ede4354076830305fe16d4953825104da09a492e90a1028e0dac1ae506781da419c636d0d50e4a31b2833c1c30e8e4ab453b5047981a3ca47aec5d71eba28dc57185850ede1c9455f83d121822b52804c1bb07193d768048f5d208e16042eb84bb20ce1dbc3a9872520f20d7c8f38c4d158141e655283d120db43045544f0fa096176c9bc8f0ea0cf16042eb876f0f121d4c62686051529411e7ae84bb14662ab42c1835f23ce3bcc5724f5da08e3d72832c5cd06b9412e2c58ae89ebb0e0c2eb8a33153a0dbc2c18f5ca01312ec80490650b02175c3b787532095) (ReplayFast.packedGroup 6 0xb041aa83590b824f322d4c0d308620d7c03280292176024c2098429084a4de401a83c70b8216ec642837906aa0d5c1288697028e155c4378ff10b0616a2642c35f017e09941bd83548863336c642843099b70b8c66d48e980ca300456688e9158d21be536886f14dd3fc65ce886f173d18f631e86008943034c2508fc58bba10a46ebc42524ca1c2a437c5e30b0221bc7b744a180ca12840698dd70b0217642098fc917463e7e3cc873d21022e6a7a4c2f106b93c3e1b791ec9c3b160484693709baf034c03284a1173a2ea4664858314da38747194d479c66351c6eb8ead85964022250c0d310ce01940698ac509922b342f18c0108262b1c2c0864118be3ab43cc836b04a20bc439e84a106b93ace2c287709c072efc8408bc89ac70f449b8934d0ead2a060ff81fb13592666858937080cb034c03288679ac634fa032c0d310ce380c2ed8a810826019484b85d7133224e44cf8d410b0a424a701c86701a6019469f84131c06350426488c29c07175c5418bc321a22f22032c36101a600a40498e031a8e019471992650b820d6c0a7926697eb0f44234486797ea2a040698f0f1a7e176c209909710ce175c4ca8eb312693c3e5fa8e138bb64994701c4c31c6537ce49d90051341376603083e897eb034c5fa8d3f1ac62fd26cec58b0bd6188a6b1cdf31c65204e174881297eb2fd406984131b3a37642eb8dcf1e1e16046b14de1a6da42426ecc4130bae376454290051e1d37667e48c7114fd36766ce82d10bae358a6cec2d10bae378c56f4bf597ea0b8c6a34cdba6ce095c66d4d479c6601949b34bf59b3a37641b085d701a6104c7198065014a4d9c14d82cb03e23a6c5b18bc51a8e35040dd8739257243545fa4dd98bc60d847198065014a0a6c0f88e029b3b034c2098e331b3a376456f4d9d8bc60d8406984131c660194052829b03e2378456c8ca78b02300e276908e9503034c6538d3f194e2a040698c031b39359e7e28b60980703b42098c030bae419c6b38a829b3b175c2098add15c628dc22685850f2e437c8bb849c994f05747194c039ace2f0a5e0c14706b12a060ae8e3301a634fc709815d1c66329c06980ed0bae104c5e085811d0e1dbc2c4858b21aa1c947cf90bb082642d421283c71ab6359c5404bc18bae42ec2098f0f084a0f1c6ce85830ede1e5c86a87631ede2f042c48c030add2f066ad8d671781367653f8d9d14ed3c3e2eb8a8b178a3ace2c18d629c273ca46534e1185e20d6c753815a9b67160c52a4ca782ba034c85d8e111c66329c6d98e130706175c209876f1d0e1d4c2c48eb308524de478785bb0b7a1532759c58b1d65329e2eb84131b661dbc3cb872521be34fc653901f20f13ace6268abd0aba2b02708c15d01a6104c7a4835f1c6636cc70984ed0bae317c3b7879704a21d4c86f8c4d0bc63acc55c8e1106b53d262eb8e130b021dbc3a98c4d203e2a92759c5d705ce1dcc2268ab898f3056c63c4e1382ba175c06984131c6636cc3cb90df1a7e329e56c844d194e12726d9c2d11a7f1c2c2124ca789a62b4263cceb306b1304e2428d34981b17649ad48b583ee281241ad32f08dd209648387988fa31334311476d87e61db430047898eb61e123b6c78d0ec214ba3b3c4eb0bca423a354c2e90be618ea189c22307e63e92168c5810b0628ca069c4bb1dc2107460682d1062620942ee878926f224bc4c3894312ca160c06988351311034e4c3892f0b06250c3e885dd083a024c209855f227207c4213851d18ca17242e585c3130a084c7b780390ece1db448c90d50d521bd436282cf04fe0c0c17e824f071a034c06391f2906b1f4404984130bc618043c386d10eca3dbc4c284f30ab23b9428e81f107ca3f9417e803712aa16d40ee8db2904b0c4c16884bb181a104c41a88251e9224bc4c389830b0607fc20988b509da477460987670ea6143a609cf6f0ade26142c485f70b4e15442a68611056e07a41a08238916b13b42ae850f218e2612412c4bb05a20c4c4128987175a0d8c0a985e309622e642e683570c020dac69f8784904b104c60682d1062612ec41a88251e92160c4c1898903fe13b45f7482594da29c4539892f0bc6304c1288824906b2b2c4a18ac706c6054c60984b1158609442e68e1306ae1da41b58c788c5b13c42c58cb286270b4425d862d0bba4de46068ee10826443c1898aa71692293c2ec85830ef61da47b78ca7168d0c4e1898835116a070c273906d0e9922d62098313106a024c20e855f116a44e40f885830bb2185c3bd86d922121da417e82cb0b6a3fc42d34835812610742af8835227207c40e1842709ce14743a285c30da218447f28341147d0c4e5168acb0b06070c209842709ce31943a283131591443e25d862d0bba4de41688c0d22562d2c5a4910f149d44ae1688c0d22561764899913d175a160c0e186170dea462c505513d981a44cc2f18c71038618043c7874909c213345cc51098dea1b1436c838d221209fa89cc5230a3e0f94941510786d6441a899ca730bc6070c300878f0e9213842668a68a2570b446068a2d15962b34887c58310b3178c9ac462d85a212ec606862d0bb64de442c8aa716922d1452785d9200944260b2830290b3411c42c50e194da3bc453750478bb2411c5388ba70b0a070c30b906d8dea462c50450478bb2411c536858118b521665168acb158e)) (q (ReplayFast.packedGroup 6 0x7dc7f24d438bd23b3269fc7711a771bbc1c64c6da5820ddc6364d1384de0c0a686c7310e7133962f38ecc98c745f484787870b6a4f1a4d1c057014d23a66a1917c8e27132432044cb899600a403285df082612fc72b871311d22b745718e451346499451b49a38b0a1e5c86f908115a923a64748713005201942658e571ce217642098c631522268c5e74c639bea104c6648c630b0a2964541893919ca29ea631ce5b1785268e2c2879721be380a416c0fb08fd1c4e03284cb097e177c6eb44cb8996019425c87130052177c6fa8d3f24ca20b4558894d146e2b8c0e185850baa3b0456a482d8996019425c87130052177c9328d3f105a267c49c81ff092225ec86e86bf1346264410683f31f1920b66fa84b908b212c42ef9265028e318c6868585105a29645eb86891aa626e2686c82d1acd318e2ec876f21aa1d4c63184b908b22d844168a5903fe0c042da851309224a1a631c5d90f321a345eb882d81d2124492645fd8bb24a4a265c0650972116425880291bea1c4c71f842708fa03a40a384cb1be617f4558879b129917f62ec85fd0f362da45b090d114b117f64cf8939105a269a265c06508b212e4213847d01d200a46fa8713096238e40498157017e39f420e81471dc2177c26580fd0262047401b92651a7617f488985611a1a318c2ec85611a2534ee119837d0661344e6898d3b0386316c6cb85851491318e5b08bcf133e318c5e544cb88b212e423e84b11c72055c05f8ee10bbe132c07e803705ee13e412f85cf0a3a14842fe859f0b4a466c1be82c8805300a40328e471cad39762648e5c9caf12fc21283c51cad391e0328029084e391a7e2c36f22dd3e7e2fc849121dd391e25c84591c8d3dbe2ae859b0aa23d0e15b85a69a7f12e422c83e11c8d1db65428fe9164d06f686a93748053019425f85df24ca00a43b681bd1472160c56f84131a7e39143cb90df21022b5a3b6c0650bbe425c3b64ef1964e0dbc5ae4eab899230b2639c5fb09fe173a3b6c065005206f47558c730bb216043b790d50ee21d143b68427097e11f4074911d267a2c9a3b6c5d90b021db275bc1ff03f626ea3b6c2f11bea1e5c86f85df08261094969876d18b6266c84089929d57019471f85d9005206f42098d3f178a2a2c2c1879721be42045dc4e8f8d2e0d5273ac5df212d38ce2e485c51c6500a60328e3f005138461788e1101ba0d6a709c35b06ae0afc1324029805206f469f82d110b131c61f8894a805301946fa8028926b07ec4db482d8bc607fc73c40299f9200a2250c1ff136900a60328e3f037a20b449a836300ca12fc01484131f8a39d41f1842f1c260bdc63885e314fe48e4250493580ca12fc2ef92651a7e24d2738ce711ceb31cc25f80fb08f939c61dc84249c6708d42ab4e1386c639c473a482d9f9220b269ec36b06b131ce22d8424905b06f44164c5d838634f2416c0650bbe12fc932882c926f243c63c49318b960d52416c4131a7e21642c18db314fe070c9848a76837b01942ef84b926f206f2415c0e926791db67eb8b66837b06f462e806508b212e425881471dc21c4c0498413083a0f8423e8df301d21db443d8ab3129e2ba42658a390b062f5c7ea868a8edb019422c84b9096210740de8c5d1dc2024c3b688c709951db62ec83e11be61c4c209882b0eda24ec7ef89a490570f842ec8df314b63f7c5b3476d89720f8422c847d0bb203a4258814717ae070c347874d0c2e13842c184cd14f906f60de88588997055c1b08c731d1d06f662e806507c237cc22c84b908fa03a438984b102ae051c04985830eda23a44958a4d105620b452b910d0f0e1e343c786870e221d240b58167018606f452884df017e132c83d829f24411db62c1806508b212e438984b118ba0f846f9847d01d2051c4748e13126e24b427885e50b161db44984e138bc6366a631cbd718c644326f9c4f30ab214726a3d1dd0aa13176032871311d2116425c84b11a8e31742ec8e131be616042ec8e330f321d2426f84cd16a938ce2c085d918b5384e032871311d2116425c84b11a8e3174545858316c61c4c4d085d903863b045dc4c5d828e104c51c894f15ca2acc62e8e450ede1e6475b81c30ea61a340b3816901d209b423e83cb1861351e4748d471c2601943898935999216042c189349c27334c42c8db38b0236ca669c1c319a5351e2e988e905a2378a66dc2f106fa0d52474ce3f00c9219e06580ae81a7070c9b1406581a6219c03244a189921ce43d5927f0863442c1e3c1472515019603284a11596034c5d384310bb6425c7198a7103fe16142ec8425078a0f1c2d488e8886301942508ba708622b2c5d690cb14e110c603284a1175a178c30087910dea1e1c39b86d100ca128456580d308622d245d084131a8d32162ec8f4291d33d0c589486f86de4282250c0d3190a34fc25088e910de3214250806501a642ec2128035078a0f1c2d48cdb0aba17dc6ad85530b3608e2682c2cf2141336e2ed90970bb2104c87085830f2e1d8c7b78b47208e2612642ce13094123a61af8d0490df019425080d3158e175485d8413084a0f1c4378eab1ab521be0328ac7159217542098ef08b53176c17885f90b9d12860698fc509420194069841311d217642d48ba3175216047cf45a981a610c401480930b52109401a803310de10a464285c126f121be1af80bd06f2) (ReplayFast.packedGroup 6 0x3b32301c5850c0501961e7836302a60d5c1b580651992160453d85af899a1e92032c585097a054c2f185d50c821314032458da6ae1e12289c513079e17542c690d1146116361b1815306ae0df41bf836302a6384c01392ef06ad144e2c683cf0bc616bc0f686291506160428946298b0a07fc60180ee8b5f0f3c2ea8571226a2a0c53a85811c6916361e785d50b1a07b45188a9b0b0a46022c6c3cf0ae244d4518457186c6054c25e887121d20192077c0ef1eba2c92289c0ef1d99126e2ea81ff0ede1d4c86a830305fa03a42da851308f90f3e73a802883db11648e840ef8bce17a458b4029a44200a487c8e391752175c5e78a8b0b060d8c3b887a901de2f1469e86290ad6126c5dc40ef86c6054c1ab836b22de2ee2014d0f9245a489c2ea802901de28e454884ed244243e4548836303da2a1422684c9079e051c77787390e761cf43b487af1fbe2a3c1e98a4b06ee0cf42fd8e8e87a70ba42f78772879f3d041ab8a4b06d60ba42f7931921f907b687c836302a63d0452591d114fa11242668bc081df4884014922721f248b42ea836303da03bc5e484c90ee21e5c3d490df1dde051c7a0835716660dac87e40efa1f248b40ae84ed01de4b041288697079e3d040a392c104a22b7c777873b0ed215c482585fb1ce103be27690f9245a17541b1815d01de07fc30b87970ef61b6486f8755079e09442d78b2705d217bc6f08300879f07fc2ea877b0eaa30c41e983cf0f2e1d8c86f86170db21b142768c5f0ae2302c13c858d018a026c32786790dee10542648eef09c6476418140efa1f20d8c0ae8aa315be1db40a380ee8edb13241ab836b21fa1ea439191cd158107b61b1815306b61a5c70990bd216a054c1b1835b03da0d5c1bd90c684fb16fc84b4029a1f248b42ea8363005209f45488a8509da34f424d8a7c84fb00a487c9227245a175430b86d912820b9c1788d0d0eda17543cb90df1dde051c226836309da42442618d3d0c5217bc2b6827d1545250687c922d0baa489c3cb90df0c2e1b643b887a900520d8c4a08aeb17923fa42648eef1666051c8a54941a1f2489c91680290baa1e5c86f8941028e3bbc8028adea3db45bc5d94941a1f200a491685d506c60d6c12887710f520d5c1b5916f09862ecc26486410b6209f44a04029a1f248b42ea836302a6391c1ab802906d61dc43d4916f14f9391e2e691d0805343e42ea922d0c2e1b140a9836306b609440148aeb16d247b4512402986c642d40a9835706b6384c0f68697217a00a41bf90c680530d8c85a84bd02a621c47238029096548ce35e86eea45b16142c08a90a44f175487c8a73175a401456652218b82425a805c37b201533962e9858323022a746728b18a43b0b3c50f51358b0a175489a81ff225544d68c08a9a9a1b2bac7f48b328edb16142ea8adf215e1db243cc6f70c9d204e2f4881281df175456b8adf10fa21e45758aa30896131c8c984ed0bea44d46868739079e0f4c08287250ee603bc92b52198b0a160453846038baa180a906c5f70aba1842903d32d08d91ace35983009a1b343424f4e8f85e23a3c5f152058bda114c26983170c4d0286050829097831dc43d485ef21fa42441b58bc0894307ec250520389824de2900c8e70c4d47de8b790fd162d47ce1a1931aa3db07fc167827889371e5c86f87710f5217b48b7919323da126a808c5f7202147b61b5814717830b9c1ab45af89920d541ad836b028e19042d7849e8c5313242eb87710c521ea4963462989921dc43cb87a921be1d8c3148eef0ae20dac5e045138796144a44dc89b09c109f60ff827ca39f13248e751e9985a43ae8758fe49faf13247eb51e389da15c28e2c1fb2389019603284b29cc7398c5ca51db8d8a1d628e8c15306c64a1487484daa39b0f4411651c59fca4cfc99a48f991f24cd28ddc77b09da4c8a8bcc2230a613436686848aa26b45e489a51af83ee28728d6cfe503ee27e28d3c3c308093a6e2ea8e9aa3430b149c1519b8a3a018410551998bce49028cbc6ef2315461e86f849ea3074a4486051798e721c94116487186b621c41ab51778bd62dea8b4c031006a118a8b1c2cf2769457e0ee85528cd71dc4176c7a90c4503be176866b01dd455e1628238a29b0ba482f514b95220bc41ab836b0c4e16c417e81f7144945060ef901ea27b0f2c6f95135889a127a899c5dd09e64b42895c6170db20bf42d886029ddf1134777511d87ba1482887c2e90bd20c42884c2cf070d43a605a8e46a1c3135481f4023811e008c83d50d7a0da0d52863c02703de097c05f50bba15a154285ac08f005a384a849ce9d1f6633bc7fd9021055e0c2c06491349187464c26388c2a11f13342648acea0f70d5c1ac809120d941e6047809106b141b617b82f9006d419e27c81eea0bf17648745047884a10ea80fc2b504c9402624883430c2920b6260882c9fe3131c461908098d331a424f4fdf89e2162c96592f4978309445e04e05889216dc7024fd7899a2d327eac14706ad3f269d986249ce30ddc82f4e5b83ee0bf25ffc0e917fd395e85685529c8f02f40dc90d69c73177484b4d3d8f2e437c3bd8769099249fc9b481470b6616bc2b9864104a234f2702ce0508f9380e0a384a2905b12444164dd781da2f5a32fc4bd0cbe063213ec5d90ede1dec86a86c1060209f404a933a9acf03a40dd81889aa7))) (q (q (ReplayFast.packedGroup 6 0xd5a92fc4130af11306260925e9a2f01cc0388fdb06163afa482c3771a2d16ee2dd8905257b17848644d1780e601c45f94d0980ea01bc684852d1a2d4aee076933c9173002445c52b788961222955c58901614aa629680b08b1b1e94185858d0f6d4a2e038830b1d3d241694592a90172136c943849300ea01cc0388fdb1d7e41a49dc85e10c4e188c185852d112e17ec48252a98b7606fa953c4bd23cd16ee46f85bb252312ec9bc48df899a132446f528980124a22945c8c7037e13342dd84c911be12e49bc5289899a22e2943c4cd11d54a0e6fd8bc3218549e6660852d19d549de91e8532a4c716043a8876524c649c68f181f104a20a52936c2e30b4d49ae39190c0a4a30d84928430d861a1482930d25504ba24c2324c0430c91492e0528bb68adf16042b751e38b02478a924c58126e10e3e1b0838e808b03140224c478186311a423c4b9108d39162ec8e4481531764054463780d218da382c0690e09491e0ca8f5ca483021c97e405380a64402689cd1304eb09cc13a8d3a9a271dc43b786ef21aa344c1c64eb38baa3aca761c5d71d8513f627e90aca47f070c2705239899243f291bc08d012610ea918c08f012612d2627cc4f1a21489e18f85cea3ff044419b4c038762300a011c363011e024405a80b723fe008a910c4f707be1472008c0c50021480e59d858b1679322e05b8c8aa3ef19ec32251db8bc625022a4c5490b9d474627c82070a3d473e070818ca35f00dc0a8907aa33706ac43851878b3215ea8c0c22d14a545fe1ef845b08f945c61f08df2a297165c2bd5135811e02441ad511f9fc64d547b25031a03640b431090309fab024c7ea50eb83720d5a874c59f2535434605b82e4a18f136c25950bd856a0aec2bd4da39efe368c1378ffa9acf13d428f8d67216b018428e5091817a0b92825c5cb03c2466a802c03124613f561dc80369ebb033c0844f3385c60a72766c4c9099a2eca747c2cf14311b4e36982fc9ce333bc7fd82471f6530062ec8c00928317b44a04e698666049c19d4e63858608ea72ac0bd09b5391e2f792a89c6b1cec36082768f3b3f943ce92a89bc717ec6a185ce980715b438e41c5980632d40e28f5a9bc307dc6e7c2cf04ed36c60fb824a9acf13d42bf919f0a3d350e1798d429993044409e4c1d8ba63072601ccc91805350e17a80369a7b0b1411d4d0d817a1672001c06b000533967d98f7f048a33ba62fcc5f0289332612482431981320e6798fff048e3eda631c4c50161317e1a28113027930c62e68332984740847fd83851e65303e26684c91419300e7d081c519b1001e036800697871b7c3d540df81be03842e74bb7898610ea58bd0eb1bf529ee11190c294eb113418b484584a22112332c26f0cc925062f58bbc908b104c2b948419eca3e142b68f7c8adf13b42b747f7996a39b47ad8f6b1eee1ddc77e46c58bda1fda32fc44b141915c615c83808ad30dbc1c345139b623e2a18bd1870f2d09fe2f680ef0c4509f68ed827e83db17b42698453062e188a032cbd923b64d92014ce751c7243e40328029179e178c5d38363176e112c26681ed05e209f43628bc284fb07b4178802900ca38e45d38bb7089643e45e7836302a612f41ab836b17ee359c64141ed9c7243e40328029179e2a245958ae3235e3a5a014c1ed0052170484c40298052177c90181ec805307b44a085131c72019401485d304fa019471c8513005239742e983630ae215a42f18363158e2b4422586c48ae32c846a18ad88ad3350c58b8b188a27144c0f6c02900ca38e40f68e4705e217342b484c11846160c42088451caa03ec1e7906c8ad3174c42c827d981e160c5368a4514ee29fc2258dcf0ad2204a0f6c02900ca38e41b1827d03da15c42c18a7714fe473c2f18a748ae32164014427d8052019471c836304fa21642c18a6d14ee29fc22585e3239e1b1213ece3900ca0d8c0a984bd06ae0dac13e858314da29dc40d8d6717ed09f61b181531c26009c13e835706fe0df41b591d1089238e403280290ba61e64731872908d603a432f427d8ae207b401480651c720d8c53d8583148a29dc53f84cd08a609f43024a7b8ba61dc460187a9175e2d3c7558b188ae338e4032802906c615c442c858314da291453b8a7f089629ec3024c2385e2303c6018d431631303e6728a329807174c71a4029805237d403290f91c722a2c57285d90b062d8c60182f1165a17bc1b78e470e262f12601c06521f238e45458ae50bb2160c014836303da2f142648b1717712f060dd917e80cb48840324b1788a61e64734873d06d63f5424f47f78e5a421c22984d30916189c08187f694f7134c13e43cf87b611f2077d1710915019603283cf01de13242f1836314f62a0e2ea90d094f729ec53ac4530d89126e2c2849a8d8b09f43004431889a09f63c387850e6e421c218849e81df16043b683ce80cb01946fa8065079e09f426a86c501de250696086971ce216ec84b40ef928203bc54149418b021db62ea8de28d8b423c56e86c525821a5c73885fb15b6162c05846c595ba13b451885850bc60d8c54d86c5259e447c8fb836b06aa1a5c84b8c230616303a362ca9b158a2b3c22585d506c62f02289d1d10b7e4ea213ec27d23a101961e785130bc601940f686c50a2607fc2c283cf0c07178c6314065879e178c28980650c061b1654186298b02) (ReplayFast.packedGroup 6 0x27aa8f2c453091142f685e85990b4d474e2e284d509b606cc40051778bda45da3d3c0d70f4d472e00f803507d147162668488918303b482f439b873623028e1c4bf07c248da465c8cb185946ee05a8093011e431a8d5d23707964e9a8c3c35f22693a1e2ea8e86a2f3171c2e5854c804700bc00d8022a297114c24f4d3f838634fa89bc0c1263944be048808f05e242e2896ce6d06163d6a875c093012215fa86dc0b509b54366048808f23a542ae1af83589bf337e4180508d83f623a2186c4bf07c20c32827c5812389002673280091cbd40861b0828505720d6c0d880bea027024404991f498130f9c6044fbd89f2081c9514fa985d603ac17f417da62205f42bd428f8bba0a3a7bac0ed12253d3609083349e7b4f1c2da85109e3712b485141d783a6075c17e4f1580c247bc1f4428f851e083277ac5b505f93b2e0b2840e9cff07e45164e7ba25e143273cd1611869390627593249c6f16f48c34dff899612ba4ccc581133137f638184149bdf12fc8f34de98be645e26eec7f11b8b2f4c2d346ab8d5636c26cdc2e90be6088c72d85310eb61b3a6cbc1f91c2912a61e284a90849155e06f8036864b173c2ab91130649354612c90b8864b0b0c19282389a9f0b0c18d93828c0707ec3014d17897e0f8423b4d09836643aa67dccfb1bfa32ea67dccfb048e09147ba4cfb9ec209247d44c7f80ce01a40368c7e999b090c6674cc7806a00b4013801f06c6435a626c5df0972187a618c4c927b503be2f680ef0c4d285e22585ed22de133407746fd875a105c37e83d6921742346264905a18223ae22590d8917b13ec8a548b991d622e445e46cb8d960b6247ac597244523ae0b288bc91bf171461848dd9f063ffc1218fb688ff12fc23f48cba7624d8a463c5d70ee123168568021214923066998ddd02c237a245ecd5f02be354245cc1631d9522ae50f89cf03fe26ea450c1f703f22b9244bc897153a07dc522489783f607e4513485d807e2172445c23f04760c8c889488181ae042243dc0d70295218e1b3818a90bb092403e4855807601fa427c089010e353a426cf1b278520860f282bd0471005600780150429204e034806b0629202e89f863108aa3d72400c421245d1fc6162823e8fd7131c27047d58bb2204a3e2c23504151f0698c86268d6b1d843d641db83b61ad412947b389da1d543b492710a1d1e761b291aa8eff17548dd47198bde1e7234dc52d207119d62f790db21f916ee1308257005116360d391c28a4f444c11e44c18122023414b87f08963224420291a7006a0c8c11e43f780de47ea1c8c091057a02fa1bac43d07620fda0ecc0d10326052a0dfc3910c3d05fe0d191e482df30d4914877c829313d42bd40bb9f660c2c8104071a65a495a004c60d1ccd001e42a85bb198e22e40038009099a02c42c48148800f05bc0038cc7117202ec05c84db026204dc26692ab001201cc038806f099a02c40df8e7f1e2a33340bf8dfe837f01d4038852d1a123d3475c8e4102ff031c3be803d104105be2dd8cc711721edc3c290870012179c2e980b909b601d403882e9099a45bc0588589029205bc185852d1d7105be03a807300e23f3c73f8527090618ea0a4c5e700ea01cc40088c10aae13ec27984e9118a22f42c091ca81771edc3c290870172136c05d87b70f0a421c004807300e245bc1b58331110102ee03984cd02fe45ba00cc4fb24a9001e00380b909b601d40398071198e174c2f1917d0f0a421c45c84cd22de41a47ed8ebf1c96345c15784832552033c0d0810703b247aa003c0e90172136c0398071004a006401381490202057400384cd115606fc7ed8ebf207e04a40048f51018e02ec68b82af0eee1a6c8098f950416099c147877f1b7502ee26687a510362372003c0250032052408080e90172136c2dd885d119613041ba84d1099e36bc9439111017602e403a807300de05bc1a081290012222c1c087b310163cf48278fbd19f6087c063800682df12f405d80b900e601c4037814302de12c42e6833707021ecc81044c191be0dd60df8daf11d505260a488b882ff4a2c7da414982fe237c0df8e370172136c1ba814911ea02e426d903f08a617b40df80e901f6130444b82e9267a1b3c84390df0c76188c84084e90ad616242098579121513060df80b909b604a419e87eb1ea105261ba88ab0bda03a405c807500e601c401290691fb63afc241858d029205740ad8ef5226e19d489687a51cf2091438c41498bda01cc7ed80711d7e01d483484830b1a02e401280fb02b63bd40cd80d7226e19bc33d814886eb17b40df807310f6218c2298fdb0b1a21346f780b9004a05740ad8f4106e905fe05c84db00ea01cc0388459251206fc3ea85ed02fe21ec8348fdb1d7e120c2c6884d09821f044828375a15639ec427417f8b76231c2f68459097212c40a380e900ea01cc03890691fb63afc241858d02fe366c9a387a505d60abc0d092170dca0dd20bfc07308b201c426087c505e205fc19d47d5837e11642dd88eb0faa178c22c885d097212c40a380e900e601c46e288a103862f5c6cb92850d0a222c1739087142e0cea942c2ff0faa1b5c3468bd68b7716ec663d289118f06fc46345bb8b76331c95e84cd1141331e66388df2579331e95e8cc70386131426685c50fab4a143ea4cc78bc2331a3d9c7b311414b2e0a992c786c6)) (q (ReplayFast.packedGroup 6 0x346c0d1839d1a5e12140128d1d021e00cc12380150a5a34e4013819f8112022c6928d310aee05642124027a50e346c08781a3073a34bc24280cd0cb10056383801507f90096012819f1a4d00960138d390017009401580030015067e1568013004e34e40cf8d23250e346c0cd839d1a5e043c0668003058e0b046958d2506160e4c26e814d088612540f34027833e348c9438d1b0336021c1ce8d2f021e14b422282ad004e349c009832907ee30f418584b11a55009e156839d1a5e067c69192871a36066c0668003056a0ae46928d2b03aa0c2c01387811a6a1a7433d921502990fde1ce85431a5d067e018819f07ee004c0558d2687ef067c2a2803107ee13722a2c39d1a5e00940158003088a470469c419f9a6e067c00985a0833f34dc29c853d033e0e746978d390a87111426ed2871a36021c0cd8215819a043c31b419f873a34bc69c8445250e346c0cd808700d2043c066803300060c1410a8d270026208432d867b029a12542bd84251a62067c0f344b185720afc6938d250026091c80b4419a50e346c012802b000647f4695918d0616348a1fdc6a10d71085615b803104290fde182823c873b00cc85643938d021ba435b867d0d3e07541858c4104560b3c8ef4329802614b405792f885af4e2c13242ad804a00ac00180be843715142a441e789ba34d20dad38b0d2e0d7208ac71f0831043e001802b053e46e205cc2f31c6631ca013c2b1090a14b4087400b857602fa001c003259a30f2001c00b1a4601ac0c88d37004e34ac0d581b10372347c68e8d35018e021c0018d2f017216941ff8d271a5a0a8c1238041224d02e6223843f1a7202e46984003804e34ac0d88d1d010e06e469a81b51a3634dc0058d230322110c24280030b41009e69b80270b4102e61df86fe804f009c68d81a91a3e031c0d78d1d010e06dc69a8d370016348c123800b1a460abc03581910b3e1e2c69c92710d8d009e0058d231a6e009c12385a0804f002c6918d370322374c06485a08027032c0648d1f25a230f2007c0c910b9002e005800f187a4b8c009400f804e002c0d48d1f018e019c0db8d35036a34ac0078191017a01f432586470c7202e411c882103ba349469082d725ce349c22385a31a7102e6971800a804f002c05e80b9016a2fac01f80411a4234b40ee823b047217ec194811525a9002e9668d1b0016347c0d58d2b035a34d40139055021b188469c40279a3e06ac0d381e703ca0d72005cc3d001e031c0058d3920aa07740f28d211a4a00fc03e86430c9619b431c80271a560b5c9774027832206c401392dd0211002e61e92a9001600fc6098d208017003c3c980c70322043403e800b261d0436033800f0322031c3c987a1224e347415981b11a55004e05e80810471003e0098d1b250a003a009c10d0026003a086c0bd0472007c852800e8027004c69b853d0a8634e46978445060a4b4468f821b1a561c1406585a0802702f4040823a801f02f461e8d37001e4c145fd400f9a6e14f469c800f1a3606d40db8be51a55003e69b853d1a72150c6978445187a04340078d35037206b4009410d9a6e02f411c81dd1a4234a4086855d0689043661e8d290492349c1ce8393002712c468f400f9a5e121469c852503220c1408686770e120fec1fe807b001e004c31b82b3055a0fdc6955055817a08ec29e8d3687f712141fd4793860a208469282ad011202f411c81dd1a42007c11f90a5187a1e4c69b84450a8634ba258cd37187a02f4258830517d22fee69082490b43169469344b19a6e30f40638d2b17d6304c69082491a4e34a42d08d390e0a34bc2a184b08e0b064415984450e0a121469a81b31a3a4b7404386368e0b1c145fd8089001e34941fe85252621304e69b8c3d018e02f40ee9387260a34bc292853d1a72111482a92d71a592f963108d348a9711049454215860a08e2002c2150e9600145f24027805a009c96d854b18254b6e01a802d004e1014609cc131a5d45b60da811687ef4b6c69243d78df60f5a10dc2c325a2347c0ca916d223242941fb8d2d003e34d41d5823b090a149410d810ca5df4bbc6934231858a34e405e8621045d043e11886a1021d0b66150826905b14be68a48d20a5ef169469b52f18a861012977c5a11a6d4ba60cb82a50e954b9e04482ab22a14b961e190aca5ab0ef496a4c13a36a304a971c3211a514b6e410831b1a514b4e8ee8d2ea02f022480b46cd83220664117c4db1a69000611786cd0e3600045f252d1826634a2944c243048e4a2469052cd9a6604e469452bd8b3e34da954c445088234bc945d1dd1a614a268a48c3ca37b46f468d52879a52049c6995285824634a26ead109258a396a45cc8b91ba9439e1b090e692e32d2c4b880ed156549d68528021080949c6223874aa453015c080522380be040261dc5a50bb6177c2498c3aa42f176c1a28c2aa3f73e0c7db824519e5439e85c81b106a90a0e2ed828321cd47be825820ca3a704e467d5181889a49d424e43998b0a0f448c042839b020a0c2cb8589073213149dc86230bd617bc4ee44d989b246ec05f4283a3a6184414185a68733474c30891ef0732169c2cb83411bb947be8e9860f0c2204e48f783998b460a0e1cc84d50842136c2be8283212147be67d84d509b606cc21088010b9215fc1438d670419386e70d8c6b048e38028f5c9bf1502) (q (ReplayFast.packedGroup 6 0x2f061ff8550939b2a8451b8ae3139a2b9c1118bc115d6157c6ee83431f6d2f0655085ef0c021e3c3a48a3715c617749bc84df0992312251bcc9915d62b542668bc1146e3acc9474c999932341e2ae834326a132665738c990be22b5264ccae7157e326456583d115aa33de1f98c9d899a241264cc9cd0baa37bc1b28a37189b16148588bd8989312ec56e4bc18bc61e941b5879d17821802620c2e323463cca5f4c5f71af64e7c70382c517d130f63ab878f22fa2bac2ed855f0aba2b8c57389cd17b228dc609c4bb24c92fee6e88aea97d718446c0834315423fbc55845a186ce168211ac1c3119507be11a81ee97cb16d41884a758bee444243bc4eb1bd121d63a08594842728dc2c28ae31be62afc2ff85dd10ea21dc291851d2096446c80285c90b86014c109805d051a10142498c4e85430d94150489b81da059a42ec4bb083a0f7421d4833810a019c0608dcc905713c42c58530903f06640cb87a4901b17542eb8b6e8f430d8414e4783897e11da358c0890d611e0680287e2862b26bc5158781147a0ba4074883110661e0c36a86cf02361d8436d87a10abe15745308a6303f613ac11185f31bf2092c6f48533062a0c4415280c9088a068453d82da8f431e0c36b87290d9e1b6c07487a10686203430a47a194561e0451e82e901d229343d0880d94be124492b8a5c8f43437453d8a628f27098c0f7478394561e044158a3c8f0317e41a0861305e20d042fc80e90922047452e8a5f27460cd23bfc335066e0b0c10a471d8bae49ca383d0fb06211c162f493588dff1a9c12646e983f61b32372c75f1bd11b362ec877b0c2e1d5436c8ef50a1d1ae627485ad269215ea35bc10f0b922002352c7b10c4d1a860db84da8d3f434c00a469da3ae15fa267c4cf1ba11a0627a810f02fe312402c8d068ce314f43f8466d812a09ac88f465780be0cba2d0c33d263516662af84f50a3e1474030919e8a9710fc97643cd80ce0f322a4c1d50ce231022a2d1c70dc60d522a1c3651899137606e815a8963132444d449d89c233dc24e44198afe10bc14d432983f60ca418143fb8bae20920a5c14b07f632741228f0a87f709241218c9882973bec64b82471ded011e02380c302c2483c0a5427d84fa143a1fcc25d06c20a6a1fbc5810efd0e8e2ec90a0873b044c1788d5c8033165c00c43938b3202fa1c8c3e305190ca699f8510864720341aa42bd86be0e8215dc5c50b9a0cd215ccd3d0af50a86171839e80e70214150826b2251000e0398002855b09dc8ca82fc850b0ec438e4231a15e354a117c0cb225108ae1b7910883cf342426d41e584ba15fa0cfc0370a06098c087c4210afd02ae2eb8a7480eb0b1c9094027a2ba130c8669184804b032c0f3401586ce0e8a009c00110420a1415b82f1002617ec8b982e480270794055400b868a183409e4005861608aa001c1dd25a9000695e80011a5e004c00a8d311a720004697800300ea001401292e11a4a15b40878d23001608c415192cd187a091c3529006800b0054698808b000a000469780138a4a100a002c00b0462043c69182a3259a30f4123801300ce0012012cd2b00060694117401580024b4a005c0011a5e002c2a58d388017002c69a8231021e348c1518013259a30f41239287033e34ac0008d2f00ea009c8da400b8462043c69182a300264b3461e8247250e067c69580011a5e01d40018447087e34e48db8d30800300940008d330d9a347c0908d1b0346475469a4001821e348c156823105464b3461e82470026002c0018015022e0c1400042ad8a5a0ab200ac015055b4af469c40258886009200ac231021e348c68d82a30026000c2228015090a08ba012c0251a69043e08780730462004c9668c3d00ce000c5f591431a62022c15c8d2f055a10f41d882491a6e4af46908d291a724c148988be906420c6419182a70a4a14e46958d1b0b9e06848a8914f07f2101c6998d2d0c1a4f4a15cc073000602fc01792f11a6d0ab6039800308260e4405f8d25257a34e42b692bd0afa207a118d2f71a4d0856889823a83cf0a9c8a8419f9a3606848de417f89ea1482086c19925f5009e01780931a6234dc21e86ff1a5d009600184da80170e7469780251a3a002c221843d1a6a30fc698400b821a348c0058d35073a34bc001817f00260ab4693841905760ad426b8d391a4a14b435c8deb004d05fe9438d1b001634d40bf819523aa347a0bfc10d1a460e74697817f1a560ab415c82bf058e349c6928d39011207542969289272105fe9438d1b021a348c185800b1a6a009468e800302fe022c32b8d3082ff4a1c10a8d1a821f0b0c1188d2a821b002c69a82ad057a34941628d390112043c15b8d2700264a1c68d8069058634ac0d086630e3e009c00184d6804f009468e839d1a5e125425687831a61002e0058d23004e0b0c15640278016348c01380131a4e0adc15640279a560e7469780cd250e346c01381a3090a043c8b2819f0219009e0058d23060a00c411882388017009c693839d1a5e002c69c852d055a0e7469792871a36033415a82b91a4a34ac18583fb02fd002e013800b1a4d067e0128d1d0066067a013d2871a36068c1ce8d2f090a043c0668013004e30f49688d1f0cb202240f38d24802b14b4944801483cf009468e839d1a5e4a1c68d80cd06a234ac185817f0dca4892013c013250e) (ReplayFast.packedGroup 6 0x4f418e8144a5c7177c22e8de2a5c30b2c154526ba4d61ea296ec3cb21814b6e16585a6a5b30df41bf80bea5af136c0d984b482ab055405f454f82ae02fa154c29505520a6227ec55109fa153a96ac2d104254ace2f192b2a5a7070c4a251ff837202fa6e3c2f106ee371c7a0433386ee0af2077c4d308a60ccc19b836b020603ba17ac2f523fd16be1b585ae9a37112c0768d1b08d549861b09260a5a346b45304d038986340a966c4c90f494af61b581bb0f394ad6777927b02be4cca959c4c921911ece2c087b295bb132456e52b18b5e2de20c5c369014a130c0c552ab8992232a954c8211a8d4a760769346831b130c0c652978532078c154529385e206dc0d981b506754a2e6e1833aa51317549925287898e138a942d2e50aa11d9e0fc8766a4e70d9478552718ea238523b1c74f0ec6478a8c8d191138149be0f88eaca4d33f9499e81f101d23ab2933c3cb1c0a1f528c8c1ff135d3ab695c8ead275941f61b4919088fb07e45ec82cf0eb21ab483e4007800e11f280bc007202d401e00390069103001c4404c73800e31ca56ac00715a938ce0038e3286a7001c1a9469d800e1a7234fc0070d3d0e4e0038392a287001c8a1522d800e4b5203ac00700e9408600390209bc7001c6f15227800e49ba26cc00709b146ce00391b2a1af001c86b458d800e16325f6c00717d93f560038fd4a017001c8054d43800e350a836c00720d941ee003907aa273001c89c5225800e4dba32ec0070cb9487e00392e0a42b001c93351fd800e47f2869c00721a502fe00380be806f001c01b445d800e1172841c0072105484e3ae8de89c07051c94f4d03800e02946814d4b83f613ac17486a91a9506361b480a5249606342098e02a41f16142c08a64a3ef0d9c87b51cf8bba477c2e291cea26f0d8489b51df800e20040ab9295084212ec26c839304c215f28dac00710024a542108351236a15f2498c25d126207928e7c00723ae404c27a90e5239e1a028ebc36321e9473e08783e504c60d2c80b51c186c64ad20cfc007100205640cf51bda36e173a8dcc4b9256146de00391d6a36343c491f4819839e20621e2c259098602948d883bb078a10ea8d8c00706c62fb401b8351239d0ce61ed8782855f0ce415751af800e02949d682df0986340e95c858d03193316662852d1a05468e1d583d4a343112c38e519583e23a5a8c6d0351f6614b4821518581da3f0a8c0c4b9256545e67838cad048a3c5a70cc3631c3145ce2758328817702ec74e515da2ba3dea8b5c5f70c2545967bd8f5b22bb14b47c25153a7b2172494a4ccb8492332a8a3c26306b544de94b929e9cc3133473045538b96171c2e68553234245e2892cf6b0c1a3dca1dac3e1097e0ed2206c4eb0819444e82d90530ada3fb2888c55f09224b0a880c4f903ba147a2b7c8930add43ee0b08010a19b36940b28f36a14313245e2509384d235ba844c36106a90f5e1eb866ea0ab17542eb8ba89d7b0224042808b1b1511f622e847c9d6b3af475a843f1d713af6221843d1d79405e2e7900788c2117c01b4fc180d201b474847118fc6488c290440d8eaa1c443b08511081a091429942a980b2084212ac1d505520952703c1d923ee381a12dc50304b615ea41dc2410af51eee1b0825d05310c8e191835c852f023414b883a800b068418587bb00093cce27581fb0a213c2e2ef91e09deb0d7c1aa4e8d8c0a42246fd4e718996302a2abc1990346399a037c06f00a2155a719cd43244d381e01e80c700f937e612e81489bd74a4c5eb427d8b0a0b3c0fc827c9ba748b45458583179d373622984c7236135ee2f584c90c4d1c1e38383889abb4cb499949998baa266269cd137049d34de022914722a534d67bf8ffb04863eca0e0c1c10c5d1c5638a83889a6700cc01081009a63178c9a34d2f81da4602161c2bb05862122634c1670d121a1486a90df18d134b62fe889a9a571d2491f4d298b961dfa47cc1fb11f1349e0e184e29a4b175c2ec89c29a472d1c2c58b489a4325240e18aac9a3f03b484d4d1d819e1b2268dd32d060133360a3929c9933114c269848898e703d407e8036905717ac41542af85464b62002c2af00091f462f687d0989309246664011833a004261ec43d27a12ac62de8ab0879f12fc1e74855818221520c3c2e3030d07660af81d8981712e4934484f810a213a5fdce712125014e03780528b73175c2dc4bed86c646ba47cc58111f10f4e2ec83d297d716146054aeb86ca3cca573c2f318e52b8e1db83c108f92b762668b7695ab0d7c83d4acb8ba6176456f488180ba44020cdc19b1101198603481a10cc12afe2568424909317144244ab18b86172c8d34aa1858608fa109cad5099a084c5fd42258386089251bc4cd2775084e2ed90970425253636f8310842725341098ab115aa28dc2fc8aa111af13347e288d7247d28de56a8abf146e2b9c2f883f315aa084c55884cd17d648fc3a387490e6230f4244845315b928de2ae8bea86a70d4c746906c84272b5451b8aa10bde084c2c48fc10fa128de51b8ae3139a2bac56a84cd2556084a4e6c55f243d084e1098a3715c6157c5758bed1ba1084e51b8ae3139a312457385eb24da487c5758acb04264d62565ca3715c60f2c1f08acb23062b52624cdf31dca156427985fb00c249b48b5854e939b28dc57189cd1be63b942ac85a7224a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ba236c00d04260ba416885e90c024d1c3c386d11c7e11b40768ba688db267c233c5e90c021e1c36882132496248a1ecd29d169108161028990861316cc23642d1801a17a416886010f0e1e4436886f524d2084a102c44b040a4302183c30d07c23ef4104800685a300345a98369001a17a430080a505a22d242258de485a303ec8939195042508163ea83cb09d214820c6d333045a03a40c641d78ce63302075c4f10b1637a2026c3dd07ca00da006c4dd05a217a407586010f0a1b6c3c386d10d0e17fc314800d092601341748e97267a204c0f880491dca075a026c5e90c021e1c39187050b0615a45178309227a4302006c62909ba0b442ee85e901d618043c787490f0e1c8c2ff826707b2124c1a290410ab20814815800d041222147d9804d09ce119c6388c1d04460c1c63b891089cf270c1118ac8809b17fc2498e251a66040406d84051d3a40d4185804d18ea495c96942058796429c81a804d18264cc2026cac3156a0fcc564400d9efe15642ee85070a4240ac2e485c31562013429390351f66074c10286990e36167c2d290431ff6090c00643d98bd218043c286db0f0e1b4434385ff05d23a5c99e881303e20124772849303af0d140eb83cb214e40d41ec85e9221e3ecc1b58bd3047e42a461143d98bd218043c3872307b23ca4860898f0446246a1ecc5e90c021e3c3a483f112fe26141f9897283af4cf42ee85070a42139c81585c909d2170c3ea852701aa0ebc7d983d903ae1be431587d3a48a1f4a314ce3905a10c262f486010f0a1cb43c687610b0615a451a83091455139e290902b09d2119c3ea44dd89ba0b440758e39097e17742f484e726b2160c3149265145d18a625f85dd0bd218043c787490f0e1a1c314923f098e4994518462987c212fc22c918101d248fc6668bd689cf17a43008785210e3f144a244dd88aa0b462f486010f1e1d2416884dd25c6348427344dd85a213742f480eb0c021e14843862912163ca47e2898c92173f145ca42d1921613744b28ad1158e112c3828db305a1259607585e90c021e4437a87870da249a4014490b8bd218043c38765194e00a2314c5e90c51137671f85e901d618043c787490f0e174c01492e309ba3a5c96a877089bb103c8e0923f14ee13142638e7114fd0aae1b084dc840713b473d40eb9886242c70e85e90c021e14396878d0ec21e1c39180eb15522a945538e2b218103ae28385e90c021e14396878d0ec21e1c36885d3267a3f943b881f10092160c7728965257603ac59a8b41113a2d1c27883f304060aaa4b2c96312ce2594184896c9c3b242c2f486010f1a1d8422a8aa9154a0f846f98aaf1c3a26fa22ac5e902ab18040aa8786840714cc22a82232606075c34c8202921717a4300878724ce3ac45528aad12162a9a933c5e924ce4b7455652678bd212fc9338b4f099a4322758d2e90ba63ac2974cb451e5225aa26ec2f704b20d6c87384dc9c570f2c1848df3155d310e71c8c429b670da47154c438bd2310c300878725d236ca715c0a51c5536ce2f486010f0e1b449718aad26b23f946d981f1224d4ba639180e919022a9c92b8aa89887310c2f486010f1e1d2407d83e1061a46040f88e9715562aa426384de988717a4300878f0e9203ec97180292572310c0dd927b16ad4b8e2f492dd8b024d62949c2070a412e9e5d38a09249707ec7f24e1d89e238728e9cfe503e20c3270ec22307e614ca0aac6d11fca055499e4a81950247ac0fc8a28994f16046534309889617a41844ca7994e13b470e81f107962112184c4f1183a0fcc2998309091947062c1877082ab07c4074830c805700ac0aa51af86fe4a4a893c369235d0a5e0488296993317b464c50d7897a4702498c3611261415627b92e2a043174c82a43cf88b60f3a405c0d91015344e2ec8d12990b019c89343538b023212062c34d06a501ce0628072879b03241e647a7811a40820cec19d0f4d2fa62ad8be88cdb0b2c33648dd81964ba2354d1d311b90aae2ec86a883b70aac0ed4d638b02358a83ed07921ad211683e88452495499e8be87870da21d4427692672491413639192dc99ff414467f840720994cc611690c1159d06361e5818ca64b050c992916ca65f03a48c0532d961e2a74794895aa64b051406d8142a6470dbc4de531f82ae4c7425985cd1a114c760ab84b4a42b485414090e682ab0d84019801d21ae41ec12b8154a637132c25945538b82154a8dfc4c9237d4c6688c8522a2bf457c52285811491457e2c185851655420e8af9082a38b112c8e2531781da20d2989ca5f03ee27d2907d20f14c2160c5c5510fa63e443a746d101041538ee36786db21851816577895525ee2c2a2b4c2130b0628b2117c6050f221bd474684471c7615a40cc822ea61f072c05f5309825604c41d052e387ba147272bd31125c50f9e279939f076e395a1efc3df07cd4c061f0851ca5ff421c3e85007a00e12ba927c0bd249d4b8e11d82b705290f9e27983e725c53d0e249814085734c4415c4d3d847634f47a152fd922e4bdc4fa504b8b96412a89cc52307ba44e2825d04b0a3d4bee8c18a10a5f345240a04075a4da01d415052f7899a48fa978c4bb1bfd0ed691083e1076a147427c8c72a5df03b438e52ed9036285c5fb80e902064ef2973cbb524ae2e9215dc2bb0429462609f9189028531061b28c40863b) (ReplayFast.packedGroup 6 0x18ec06a801698c728ac51683d1199924e6210859f18c64f642be85c9069e20023b6c4bb23764052250c4bb084243942df85bd095e48bc9ec81b30725119e8be87870ea2119c70a81f10eda0d948ce818715d6095c21b861f201617043ce858d06ad119e250821308ce45f43c386d112724aec9258df5141124e67948df51625119e250846712bd1db6250917d0f0e1b4449c8df50eda141c96a915f2576486249cc4a122fa1e1c3a88507081e385410990cb1271335e6188cd726d1405621081e5126217248da4ff3a01649424b3c929147e4ad452144a192ce00644b388f5082613ec2cb93d91fe637d4865917d0f0e1cdc36890071d2e492c2508d411361401e4948f29147d3fce4b384fb0b2e4f648be87870e463acc5158a31239a37d4516496792ce0d946318f0b05c63fcc8038e9703e20e3a803d2b31ff72c3479489589fe70d9463182e322fa1e343b08ff32566141c56d89c709d637a42c4825d04b60aa27f9d2b31535318e87285bf0b7a318a4b3d17d0f0e17543b8917d0f0e1b44283858512ce3fcc74b924b267a103c0768df513613fce7f9892892cf16148be878f0e921e343b087870e6e1c8c4938a27146a26a42758de91bea16245168967256a28c24b3c9670976318c2de937898c74f6494a858918c53fce4d58a27211a03b46fa8a3e8e2b070c38a4fd5899a262a7dec58910ed3dce20993688f270bdc3c94ed184462b82758c2f11d3f4944883838e9d3b03b4181850b1d9d18f6165863c9d3313a492f4d4b938a28bc5ec8ad29a07404c8e74c2389d6308a3c9c5030f2513fe1b48d0283df13fc0f747058a021c1219cc45b0671202e034880a878b02441e24a378bb2352a147c5ed146d031604780c4808f064c0234027851e009a73dc407185d398619e83770541393619e83329c570dac2c492609c4b16242d98de89c3b4cfc9e14de5996a101c7bd4dbda47649ea00ac1cd002936ce0f4857a9ac30d7c869900b073d34a604780930965344600f823c99fb3f548034cd78b12497a669cc732301333651690c1145d332e2e48d2885e74b047a093111b860cc20f7c2f303dd32e61af8377073d32a607692072575329e209929a88333dfc67782491ff506a61b0825d083105060a281410352045a644d28b271531de98881c498eb167c213929a98e3169c629d0bd05c91c5e7478a8484ab1c5c8ad825484f309e491991088ec71d8c70a4c43a1ce056a282c1e30a09005e1d880171879308e2f9822324ee2f6260ec2df057e10dc14c4c1383f21e2232fc44d0cbd2e9e276926324252be657c8b1f0be22cc257cc5f30bea2ef2102d1b9040918a611e862922012ad64d081c316c52ac60e1928694ff0b2c7684a718bda17ac5da4a5997362eac1f98b74933f0e4c2bd402f805e0fa491b4991a1d61724918497f9b3a162c93187a892e71754720496f898a16248a949678b924f624b2c355070206c61aa81b106b525367578b4292172da41b78b3291d313ac297923d0a1d1f562f78625129a1eaa3c4c5d51d311c1620f857e8df300cc1f4469987a2460a315c59711ea4aa445e407580ea0e9a314c8210ce20522302d123261a0e7a2f3c4bf087515be8ee853b253515a62b48cfd1972091c7b945699f4e332c7af455b80be0fa20eace4d1fe63d4c6888dbd1fba40540ea848d82ca1234629407d854601f203ad19d00e90f0e97d8a0685bb100c1e190ac823345b408c407d8192091c16e91a900f914fe8118e9f06163ed2286d3250741139e1409140878714fc1e144dd8ade3852246c03d00760002236c5c90b8a420a22ac55b26a10f662eb877b0eaa0f4428685b30b1d0b466568d6119510a463c48600840b0c348e183e1097e45fc8238059000e3ef405340fb84923212006c00d040a03ec4af8cd315f103ee102800d163a179c30087870e462c1c07d8b1319420b4207dc205001a2c742f386010f0e03ec1488a491d660b4671c8b2a8523179c95c81bb1cc103f699788e881eb470c18692a301ea03f49134205840a0a44006885905a2160c0068205147e289c5208c89005224a2168d17d0f1e1d241688e3907b20fc449e43d99c720f645858f2912ad0f6671c917d0f1e1d243c2872d0f0e1c8c2ff86051912335c22590c101d20f2c6f9834512ba307417d849312a63dfc1f992f902061232168ca9315de2bc4794844b1b662542148c205001a174c8be87870f221b443b886f50b02457c57a8a9d265a2c3c6d98daf0b6e03a493782fc840b00348be878f0e92081442c85831c7e28ec71c83f11251081600688590b02457c57a8b1922fa1e3c3a4820525ee256a102c0a501f60da414881bb25590036006820505a2084c2f4860105d24d1c07487870da23f940f8802907b2354c22a846d001a081416882130bd218043c386d11fca07c4174934701d20f646a9892288db4aec5044455801a084c17485e9268e03a416886010f0e1b448e943d992723ca41868a7085a3003410282d1042617a474b802907b2267c5448c5d04e21c121ecd0cb1c7a24e2168c00d16c200341028a592196084a102c5e9001a0f6430087910dea1e1c34382131d2e07c4236820521da31741b582cb06c20a7404a80a32486051c9c5907b0b964472102c00d05a2084c2368455130e17a430087870e463a5c0f8820487b3003410982d108da115417485e907b2)) (q (ReplayFast.packedGroup 6 0x2c5c8088afe86370a2c5bc825b0b12297c55b81ff06362bfc58b8b370f4e341c5bf431b93ea297c55b828b16f21614301901116fd0a2e2ac8ab708da17ec27985dd11761f7c52f851f23a2147410483e720aa0a2c6a1911d16d6405c6f180df01ce4e3485c831b078a25d456e84d51aa91f7e23682670f8911b657f825b0b3615646f98ee503e211b48e88ab704720f9c2fb8e9716fd11b612d859716fa297c2c18ee51be601842ac84f30bba22ec1ee906d215a11b42e785f710b22dfa12dcbc111ea22f48ee825b0ab2351c3ef882084b73a3412d8bc09d1b2f0427d88f51ab747746ad4bc193ea2adc7468b7916fa13b42c081fb17de2dfc8088bc09d1b2f042a6c5fb09e637cc2ac83ff0a992f0655b91bb1be61564772806103e246f49368e8d178146f657f8b3725b63c3a8ddcab715fe2df48278b788c7b12ec8f3425b96fe2de48dd8a5f0bc6096c8de856124da2cdc930825d06c20dac31e82a8a37b46ec00c8a5ea377432c55b51b98baa176455d500f8922437263cc36104ba31e27e8c209040e00da445d06d06b914f68f7835c8633403c68582471fa10b1688c852084370b14445821b0a7a0c642a951b580da022c21e915098cf0a8c1218c66925f24bc8f58aad03ee29528d4c55d0c5522d653688b5158d418e2859062a17b1e9c0065007a00e4642676cced19e212646494c4f978e2c9c1118a18908b1014627477d8b0217544cc8e9b0ef60f2c0f88769108912262ac862a87eb4a7c2e581e487af112c2f584cd0fa233dc13f87a90f561ebc39187310e92495c24484e100961df41fa83d6858f0d8427a8df904ba3164382907d20da0b1c15948058bb22012026c04d2179466e3c387850e6e421c66b453b8a76100a8b4d16903c546567e682431f1909e61678278a2ff466c9c546f9803a1be273dce7b13d52f765ee847aa2b7019c0368ceaa2a7111c22290369bcb37947bc496780ae259a8a0cfaf08863ed24b2c5d512c944f61b582a0a24f13344c6425984b207ba891d3111cc60d5285ed0bd0a413f562648fd4a23b474401b82092271443e27c929298131724604845ca1e713248799332a21312ec72450f1a4f643c4999462d899a18b2883c0a7003a016489c50ed8b16160c33547c58bf637cc2ac8ee507ce01843e2462d8bda367435a862ca1a713d49ec42b983ba0ae2867c4c9170142f603192269a870f741f28d42a167175c2ec8ac6a107136c2574cbf84ba49441c5836b197d41ce4d380ed1759371e5d580ed13490bce17985fb1b8d410e0768a0aa04729cc076893a81ff161407f500783f607e45154e7f83f639fa7dfc1fb1d353ea62c785b325113d3626685ed1d8248ec3204935926a28d2755c0d7008d39ee4f283d113c50aee2fc85db05760cc2720c3d1151933362c28ccc86670bc41bb8f4d066538f622592ee99ef49ac3e84cdf85e24942666c1ff0f11318e02c80a69827112c2f885b8951b17ac67b4a81a5fe1c824b7c44b099a44124b3c0a70bcd200694a93d9021e20040d991b292cb26648598e41042607fc546494d82be464a07fc1ff0baa03fa49fc189005124be2838a809257006c01747d986c2097480a8c788b773a6c10941c9814a1eec61d926481e730ec84e402380921e9c0119217212d008e02487a7001a008c1b184c30b3e187c2de80f3039216ea079c363098603ca0dec13702624ae20c4c4c306c63d1c3ec40f381f203cc40f40ff8ede06f43c440f382a203cc0c440a181fe0282431c45d23791e9e02481cd00921e9c05284c310c60b8c3ce835126cd249e0fd82128f4f01243d38028903f19442bd8263006d03e607c80a08fb3108495f45bb8af616ec05f47a780921a7e0e690cf21d6402c34f437b86f602fa34fc4c306ce187c2e092c7029e433c875869e8edb39ec6194715806a337a284c92f17d9133e2c28c1288cf41442968fbe87f317542c281ff211507061e784590722067a051c36104ba0e3c1fc8705011a028c83687a720f9031606283588093012471f84cf08ce012400680190bc618043c387850f1e1e44843874903821422117c3f91d3e028c83641c188ce178c300878f0e921e1484387870da20d8413381c1045e1c5479481c324f62532117c785210e08bc4c08eab12a908be3c290870f0e1cdc3688467001a08bc264844d0862172c66b422f9ff61f643ee89971bf6492c6168593045d070600681c1099230c471587a48a131cdc39184670a0e1bd4006825d06c214243b681c307160e3417b92e08edb24f475589468a132a9c55592b5127d133e233800d0eda01221cccdfb12de30b2159c25d12c907065a18af3257625a2024c39908ce178c30087871d66259c23386010f221bd449388590f1e1d243c286db210e1e1c36885d518c624ac6408e9705d23ea4024850903ea18ec4098e3d14a620bc618927b08ae133c96682b3103e0702631c9291476290c49cc4c9247d249e5138939124d259e25f800d237611648ef492b925624cc1b792cc9273034c514492f84c641f21ccc4670bc618043c886f50f1e1d243c387370e462a0c42c893912ce0e6452780d3125d0e661cc8a2b1e5224b21cccc6306de0e62631d1cd07321c54499493988ce003421088f50bc6125454189390bfe124c201906b20e6022c03686010f0e1c8c3c285d510b2318c8038c811d2e0ba4024850903ea) (ReplayFast.packedGroup 6 0x45040cc86e70cb63d7414f8e77035e450a3ecc05f1bee10ac3becc351af91bee06786ae8dcf12142fe8fb28d5b04d466043a99f720a9c7d0418390aa0304373415d804e47ea02fcfb300be04ac786405f82ba3ecc0978cc1018e017c7d68041075234cc08e8e77032a42b47d7935f00fe086c32184850cf21bdc7da84db09aa06cc24a8edf10f630f40b08fb1030310ac6be415d8d5a3ecc0978cc1018e05740c0818323cd057602f8fad1f6604bc660804102ba1ab46be809b0ca6191c42a8fb726be157435f8bb68d5b3ecc1d4849282eb0ba471d933c80bf017c7d9410189b647540db918880bf017c1d4877d0925017e1ff8faf084e3ec41d884351afa10cc1d4812f19821bec02f8c1b0fb23ed430f810102ba05d43568ede8fb30ea42ad83bb084e135426d81b3245d1df62af8fb68df70ea437c8c1b1f66124c37d80df0a2e184237dc6071f6d14ee213922e87ab10d46be43a99f6611cc7d6812f19820104232811d025639dc7868195018e0ea49af8fb7215a4774201853b1f6215647dc85a501161c542208fa1038a0a9c64243a9818e010403f86450df6468c1ea8faf075242b23b1c59f1f711b160ca85fd824a39da273d10122ad0e8e133893e82a7054c89b411f9be231ac1228e00802f022c00b40958d8a17f41d18ae91b8e047c5b389a50386139c3b1836114461df40f8820906061b5c368868d0dde35a45eb838d071202540a382cb06d60a649c6907b26220d146998df72292091c630477d8bfa0e8c5748dc7023e2d9c4d281c309ce2eac1b0877d0e561d34999846b09c22f1c22484c525e11df60e186f50d1e0e3453f8d688ec72f343628bd115d217f41d18dc7023e2d9c4d281c31756175c27385811e4a4534696836b1662051c9c646c589ce17f45d583a3134a047c5b3890904ba40545e384c9046a2cc4178838b253e1cfc3b145fd9c7e139e5748a8f023e2d9c1d189a509ce371c362816d9a2605b4344868d0bfa4354379830304e20e32362c3a3134a047c0e18b6689cf288c08f8b670746269454784e70386462a273ca8f15d207dc1d189090dde1bb43688e5b1aa60c0c1738b3101d23acc5e683b501ea2ef41f082050a320ae4340828d178e171436243a387462e3c2618e39179a139c547858507b1139e0e4802917a2425c2ee8bcd09da1df21d1ce75175504a62ec87a30746185c0dd82cb0db24ae45ff93ac823f047c484900a823f139c3ce81cd06ca072c150812902661f645748a2305c6047c59889090b3e49845e8904f179a177405f91550fbf095c14c47d99446139c1718ae9023e377470d8df51b8d00ae01580bf02b6095c855469f89764cda273cdf515d22eac34f89a5151e047c59882e909ce2ef2184c7290611139e2738d1a8ec7051c777469f8d3e00a2273c1f71445047e19e8e4d04c24b049888cb909ce0ddc1988a230242047c672475992c203b458a4701899a4ee43e846ad807603042a586ab90f2026a354c5d52165053e0a7938c8c9b1c0c61e4625892a13522a7d023147109be7c2900104de369a130c3770b424b041788261230e3d042a782f386ee0cf41794599867a0d7c17891871e820ddc1d081a71ac113fe45584ff11423adc51c44ff943e228454544dd892227ca199cb0311060f5c18dc3b515f909f62fc833f0666440a12dc4cd043506a627a81a902fd094e2f78311178643f2127cc6507fe2fa2110c7230da23a74463421b84362ada10ec2230d56354a10dc9f504362cdc10e8b7904b617745bd937904422dfc4e6855f15fe377411184bb15ba13547f0422184362cdc1108a5f03ee093c4ba825b16f644343c386d1060637d40768b6a8443086c59b82211cc22bfa110c25316fe086c59b89f504b62dec886878d0ec20b8c74b80eb03e20882129c21b166e08745bc855f068601d2127c21d1c722de210dc21d16f2096c5bd821b0b12162c5be81491bf2094452f824f16fe38e44ba89f503ee443416787870f221af436886f504ee0c0c0b2918a849f37e42cc81488437086c12d9177043a2de41278b7f1c7202c44ba86010f0e1b4418180e901da2dac1028d0315b9093e10e8b7904362c5c47e8afe8437096c8bb81f1043618947e487b105961bd41c49313275a070c4ba421b86d60dbc57f824f070a0b2c0f8821d16f2177412d82530abe32bc3f284032586169c2e489f504361aa2129c2f1043a2de45bf8e39016245f44ba87870d0e094c1b0931284a7131410e8b7906ae051c56e889b1a0639c45b5424f86de2bfc12d9177043a2de447e8b7f1c7231744ba4221871e2df210ec25b22ee2dec275831b16fa162c2c089f503f6143c3b184dd11d21d3c3ac825106ea1d6c35687010e1203ac29891590c9a2bfc110821d2582094c59b82cf04fa2154127431b8a0e096c3ef8b7f2196297c12e836122ee0c6c59b86010f221bd43c386d1117627d40fd908d249645140748aff05ce336c7538e9f09fe243c3ec47df93ea07ec2ed831b166e1f7c52f83611e16439487b8b6b16ee2b744ba91e9038603b457f8c6905e2380a3efc5850dd10f161b58cde863727d428385d904b62dec45d828b189a297a145c35f04ba0b8c15482f71fe5096e18d828b16f2096c2c4859716fa0f145bf85e3217a4484300836b0f0e1d948f1825108db0bc484443c59a0e2cdc55b828b16f2096c2c489f503f6))) (q (q (ReplayFast.packedGroup 6 0x99602a81011bba12ec1fe825f218e00a40e7800d242e496c90b82651e0e3e247b091a709b64b3c7c88f9b1ce61214185895703862bc2132c147081e24bc27f81c30c1e184478b8f3f1e3e04e4112879b259e31246288e6684bf171484141eb8c3e17041aa4101897610844c886b70afa055c1c9402f80364cac01740b982ae419498e40918c3617041ad405584be0d7c1a5861b00aa108416b84cb03d60ff408085a5084212a434b841d0802024421384bb08ee46042cf812f0922158420d80b919a5040612f835f0696186c02a842105ae132c25481eb07fa1a5c20e8461017a4244132930b003e10041f490a502021584573841a8203181c304810088c30154210845f89b6132a20dc00d068a13fc0e28de513fd097e25d805508420ff416b861f0b82384c12f84cb1a12024405f42d7895a132a0f5c3fd00aa108420e84cb09521314160825f03d6007c34b8091017e47fc6848ad50c364c2c2f082d70bee17ec85d8e45001a16246e9866a85af0b0412f81eb238e169c684835f05c90b06132901f0fcd01561fe84bb0836475c30f937906960d1c1a784b3245e171422c845f05ae10ec612865707d2007c02a82c085af12ec1fe841b23ae187c1a784b3245e118422c834706964de40279229014e007c61282c185ae167c16091b304ca06dc14188d085af48bc2e484bb09664f6472a82d6883716fc25d92d7095d0ff620d84bb06c24c7c26d83fc865b0cb410a441b87fa0d8425d84ad0c3e0d842e08d092716487c1ad43fd897634a480a84cb09760d847a384ae87ab182c3108466878346c45fa43a9828e0dd61b5938c86db088c02142cd884e482a148c99307e625f2143d0910cb90636226818c846317941488530841f429400e805122da04fa04fc09f0531076693c8cf483af10b40f241a19bba3d820c1d2d919bd05e62ec823082a712f40a94163859e0dbc7e4415d938a07e4517410d8d9a16ea060ced71eb23d8c7b691a51cd502ce6468ed5048e3b5a04cc9250bb2349a03fc07f00971a6c8244043808642b41e084030096017c7db8fb3051a075a025c3ff00873ecc0218f0d0242012c03fc0431e1a04d47d9404b809601fc6608e77008e3ec47d7843d1f6e017c6fb80cf00863c340238fb10116306c21a84330c3e02cc6be80c10cb249040d08edf1f5605c40df85d0809739dc7d780431e1a1214025407f80be37dc73b80cf008e3ec47d7843d00863c347d6935f0a56012e8ea8fb480873ecc0ae8043008e3ec402f8df702c6012c6be80c3186a194c32784c7227e04349238067041e39da025cfb302ba02640218199008e3ec402f8df700fe3ebc0c191b5009644fc143935e80ff05e40ec404b82ba017c6fb80991f5a012c0218199008e3ec40c191b5229e191c03f416383b2011c7d880991f5a0eb402f8df7008610fc1668d7d02f23ebc6fe836c80ff01fc1ba8163198105e660d8178859b0eb461a8879082905e68568021086e187c0bc82cc86db05740238fb1008610fc0cc808b00da060c32d41d9808e3ec404c8fad075a010c02f8df71dbe12640ec86830e3e152a166d265014d0a1e09286e710f5075e2ae849282c71b9c021415d9f6e02ce2d2859f075102660dd805f0132446409d40999836446404c8edf0166125484b8dc28167010c1ff8faf099a446404c8edf0166011c7d883b1223233047db80c700ce010c21f8199011646d432d914f0e060ff420d858b0ec502ce0d7808f03ad026666080c700be37dc01e806702c6011c7d88043087e066404584991c0e076433f86790caa02cc348829f038e0e0c1668fa10b4a0b940ae8267013235f2107c1251981075e14f80be82c7017c6fb816507a9010e0218fb2820f1e2c46e86c68087041c7da80471f62058c7d7843d00da022c02f8df700864d7c3628fb70b4a167c7d08fb901960a9c32d9161186a19cc6be40439f6a011c7d881631f5e0ec421e805f1bee10cc21a8d7d0186059461a86530c9e19a489f86f7082e075c0928e770bfa491c241804323561ee20ebc04718363edc2d2859f0c3e19947ce80610a360a1c10741079f6a017c6fb810703ae330401e80c700fe19148b084350ef9075e88c8107820e060e06180c703ae35f2083c0471f62058c7d7843d07623eb40c186930cde191402f8df7009601b4045807f19821b1432d829f024a39dc06781070986023405f91ff03663eac76f836d22cd130e02f8df71f5a012c0238fb102c63ebc21e83b10306191403f8cc1024a39dc6be843b02ca17f426187cd0085060e38180471f62189420a416380be058a0c0d2d709a9058e856840309aa12ec571920d0925011e8ee842b1afa058c786805f1bee05942138fad00963ecc0238cc126be060a0b1c181084e3ecc09a816323ba4d7a0b1c05f1f66109c6fb86771dbe058c09a8cc11f5a012c0c14677810a3ecc02f8df7024239dc0678f1b1f6a068c2c6829f23ba3ebc8a084850cb20304356452b8d5e121433b870923f1010e034805f1bee010c04d852b033a0a7c8ff8faa8ccb33047ad8fa1038a19922fec05f1bee39dc2fe8c350c9e1bdc4618c3d118a3eba2fec05f1bee066e9238e790cdd011e209842708561f647d68d7d0ca6458404280c3227e011c76f91dd10a9011e02f8df701a2011c7f8819b0bf9215661f885490f7491c73b48559f5e01b402f8df71f6a) (ReplayFast.packedGroup 6 0xb060018b808567000c5c0919304350abe84482818502471c2d3407386c2151489a807284d7404c16342658446097e1508aa1008508de3918737031908ce47a859709f6356a0f5c36b08d907561b082b283a313ec2ae8c70837317c465941b797b248f407541ad86c20b7c3ef4161897e0c1a0acccd90c1a338a08ac6d12495044e1e8840c820f292c51c8a73195224ea080cf4f1e8a101c65640c18006109205cc339080a41a405bc00309a9026613087a68103452498c4073a42a169a037d0b50a3d018e6bb8d85048a3152030c2f1191101365888a071592354c537404b8eb22a8a023ccd51fc609247b2403b89ee1482017d0011f0a092467a4017816e1672004c5eb21d9001604a8a1507e627fa001c3fd09761254025893f041a40142ee93371a064de40178d29099639c498d84af009a1e040ab834f069a0d242e283cb00c2146c67e800307ce429c0e89119086a02fc0e78ebd053e005c2d18047043231fc00483190076018c0028fcf1e223e947e5843f020d018e75a8eb91d123a446a281a500e500ee8018e2d19f236a47f5848d1e750016002830b23062752004cc7f1d7a018c249806f0012406476290591eaa1ddc68a40098886002401d84851c360014718400980123aa474a8c87048e041a037ce011fc23a04221803a80c7183c1a28bfa808f4b3c73481d4802f005c10c88df024e41d483b862120ad005e08b80171c9e39440238e43090a38042968621177638bc2b68e08808f18846e440179d7a018c0238017088e01bc740803b819e00ea037c6211f7500ee0d184850d5e1964337864d2435005e63f8d8719a23f647418fd30076033c00b404780de370482d8ec7008e3d5a037c06f1d163c7c7f680471b1d01be63f855700de36dc75d9051008e3d3a037cebd0a5a01bc601921a80df111c31086632226045482940639fc236fc76290591eaa011e185816e805f012c1fe84bb127e0834017804d0a3601848cf818109560202017c4c50976012c1fe893f041a17749bc8d032236024c55f806f0ab2157c02384db249e00ba023c00d110a018c1a280950132088c023406f80de020687f853c80df077c160404d98c610ea025c0111a0612ec00885dd26f238e41fe804d0096023c0ab81592272157c1a2806f099639c425785c90a424464249881880df3b94006808f2272157c04a8345098a018c04c8223008608f4040806e8133003457d8b331546292c4b085d9059e070c8e08d3a80df0d1411f823d215213e4951871118ae04ea031c00d144a26ec4e789f10b060262025c4bb002217749bc804d001a3b9498d80b9068a02540318077018217242e184f700de149c20280430096040428b8a2513fe162c9b040c19dca12ec2ee9379001a02e404a83450a3e4a8c29083dd07ca10142cf80c10202010c120823f154202dc4454101848a4572060c3cb13c228944e78a0b09e20ba46098a1480c7004425d85dd26f24c6c05c8e3901ea309403140b98abe32bc29185c90a75018e25d931b002217749bc804d001a38e47728345012a018c20180c1002212ec2ee9379009a0d1405c82c48183327c6498c4b19d6058414840b99dca12ec42e84050bba4de4006809507fa17242e1806f0a4e010c02585a50926368c69a89ba80c7004477284bb0bba4de400680951c720ff40278063192501be61388b080c70ff40088e39009e327c772840319d60a440af89a318c1013602682f10976004403192370a424b642e485c30676044c26d8dfe80c70bc425d8011266e109c1ee83e500c648c4917834f02b2419c01b40638976004499b842707ba0f9403185c5235e136a031cd291dc212cc2578037069e4e3a026c4bb002238e477283fd2622018c037808f02ae056405c84af181617243888521017e10d488c8233009902e625d8c1f030102466ce86b5105501be25d84b31e9206e41be84d880c74c442ee870b09962afc2548f4906fa0cb202ac897137a26ac0ff89da805f4b647a4401180220154080845f0171004602a8101017212ec265841d157e02440dc8f49095202f41ae85c727060bdc2e583fd005200bc4459379212206b40db84950856109c008806300de106c06081eb1aea3b6c7378eab1f0d030676b80c102c235b20f5cd751ed20e1487d826b1ca628ea037c06f1d923bdc77f8e591df63be46ac826b0a9101be207892f1b5601bc1124063827204c4031406f9cca3c4c6b281eb1e390046023823700de103c76c8f771eca3dac0088d6e80df22e41ad806f0fed08de7958efd1e32397c7908d5f03d70c2c12182ae8173015401784bb03d602f40ab80b923fe12ca017c4bb005d07ae02a810107fa12ec05f825f03d60d7c30d859b218e0d341a48265046e17ec16485a5250909962cd82651ede17dc9724265801a0d1427f8f771082242a0f5c055020212ec1fe91e70c3e336c0f58379068a003427f8c1684bf12ec863825f0b820d3430f425f89760ff402a8101017e097c863802905ae09942cf85a50ac2176c8f3834905920c8411e8527003e1164053832f08750c8625d90c723ce0d242cf83fd00aa040401481cf06420d0419a43218642136c230841b1e6a3ce43108f2a88c33e141a5cf770c423e02132c3fd00aa040401482d7039e12ec05f825f04ca4b641a58e691f2e3d4c20dc40f06b7070c497434b846634f216bd00b1de9)) (q (ReplayFast.packedGroup 6 0x88c404900a870b09045508ef486172a845e9839e84ff45ac88182230086221411e8bd3003e429420c41038226184c30a85c30b8a45ac881810304fe2714111855f04362b441e8830b0122084c1c2867110750e167ed880109a90c2e56884c5211e25cc2c09295042509fe07681030226185413f81cd0abe263213fd16b2206083c0e6891a841f088c0fd8043110a3dfa0e6d1030399040e08181130896185413f817b0abe28dc05041cd86ce07348f9820f0a1909fe26693988207133422581130c2603a42f085c322d609fc2c4858b0426040c50b848b06d61cc43a382bd89c206ec15e4103820604fc0dd920106163ecc988857a84ff13343e8827f0f5e040c3a4927d027d044e30980e90bc245ac30a91030abe0e1454c8a9f137a2a5454e83f30782044c54b438581d2184c2e291f107090f0630983b58b8a47c21c2c6150abe184c2f0916b22060f045858b1115fa2c3c1f991f712aa0ed408184cd091e0e14399836b0f5e45ba1e0c6150abe184c2f0916b220603b48fb891312ba255c1be895307e6044e1e881130e4e43021dac0e922d6440c1da8a9715322a7c09f81bb099a13843a3873112de2a521dad1030c2a45ac0768b110abe2c3c19c8a3f111227547df828b16250e1619c82a1147d0df654e80ed12b50de60fb8a7686b702cc6488243191d0d36711872686930ba48f4836f276a090c129433ba0aa1c5219cc4eb19990cce4a687ea865f13ac92581fb26810ca6076830983f60c0c19483090dad0cb63a881fb1e790c861e28388863713d498043198bf243bc16f831902f6404426683210636286a190c4cd02f640442ed832108960f441e08a8d212e2482190c4cd02f64044503831b87e60d0480885f90bb60bc400191a709aa40da18cd01104fa05ec4f28e7b151a27b216fc2df060f23f412742df8abe3604248855f05be0c1c2ec85ed099a4a3c391828f0632112c86083cb0a3a13a435182e902f64e644ee431993aa0dbc4f24307937a3fbc4df42df939a157c0bd824f099a17b416f89cb07e60d0c24886111386170c6e5890485bf17642f684cd139a093c2af83430922184403a85c50b864a3c28e851f00de1b4439187370796467c1059005218200b402689b121da282434e88010826420450142c99aba4cf20c6c5d5031907462cb81d082c717bc0b1409f86d2027a160c67109cd05f62e1817c856743ac4cf411981b6046212dc26118d905868e181608407470c1da40fb8bc62be201fc03f01f506362c0820282fb16f4665417b81de176c84b817b0bb227020bdc21b099a05ec4f189171a4e03bc0be89d3031a23f4050418d82fa274c0bd89e3122e086c17885850b0226bc65f89fc82fb086c48b817b11ae278a0bdc21b122e27040bd89f301da32920bdc17b01de119426e417b81de29d44fd83430c2a157c05084eb0436440c4e985ef13820ba448b85d9099a05ec4f9817d0c821e241b582a1232105f62c29273135d05ee275844b18264d4c2858d1a81fb174c89540ef81de27044ff80fd22fa1e3c3a484bf0bbe278c94c92fc81fb27fc4f98f291b5e45f448b80e90f0e1c8c39b8e390142432c4d7818d014a435c4fb40ef938227fc07780a11c72245c7948df513e503be4ff89c10bc6432c4d7836501de4b744fe40ef9006128495989f681630284058855f1c722c244a9917d1e521e1c3c28afd0da21cdc84380f503e2146428d82fd060603f42db80e91602335c10240b1814202c4077824f043613345828ddd080605f4583828302f6182a0bec58b066505ee2c4833281df2bb44e98b091c720d142f1800d12a6494c315888500863174123914919e502c644180b1161238e44a98f29063502c61a190090c22086c57e85c3251e413428e40a182f629840588b39157603bc13e8b03235a1b5c39480ef01622ce40508b6f23ee000c3ed9333170103be5c685e3262a2aec0778b0302f64b42077c0b1167205ec130920f058102c60508b6f02f629841598b0305e2000c12d8b8101de2e342f1917d26b202c43c384310b061b44391873706c6484455d87db08820c0c76781fd0df903be0bd8a6105662c0c4fc82cf0bf2000c5c0825b05e202844068b6f068240446c08fa322ee086c26a90ed07ae3ff45c580ef0b1205f2159c25b02f629848b189f8814337d459c80a116060dbc159897706c637bc16f42b3800602845818df505662ce2050c0a11f3e2e32050c17b1bea2ce445f85e322fa1e143c790870e92000c5c08c31219e21642c48627241e19441b5927b0376070c4bb836301421422160c27d10b22e320bdc36105922e340bd8def16dd05ee55d817b16060b245c690f912ee4aec36b872901da4ccc16042c986c245f41648e7516de425c2e0825b0f0a421c885843106d64b2c5c042c985922ce48be87870da22aec0bd8b03267a37d43ed42c982f62c0c1b782c905bf4ac45c641d585be49941b081d5183a494216fc25d0b8238dc0ea42c982f62c0c1b0800321ee25dc159d0cf046905ee7308b3905660b240bd8b8885af243c0ad417b86c2479c17882d704ba494494f836b05be1ec437a838b070e25dc165817b0f750b7e97a8d7b0b122e04253857c85af0c145c5858b1bde2dbc1eb821a85934044159cb8d25620dac9c681470565061e1718aeb030e19cc63b42c5843613346e842b38bc618043c387370565) (q (ReplayFast.packedGroup 6 0x84c3f98869059e09ea1e2c307078a08341d182ad060e0e1404580851f3e0d048088f7d1ade1afc217804f1bca22dc86280a0878b23f41d142ad860e0e8c1c280890f7e1f0c15687c7078a0d041fc840c878b0e1400987c9060e1efc16787bc855b0e143e180130f920c1c3df87bd05d2021404482cf03ee0ab21cbc087011602141cb439f870a004c04380850f92214492e889c860f0f5c1d183850026022418387c90fba13241e287c705e210643f4825d24a244541cf441980260e143e483d70fba0f143e38087011649fc39d876907460224655901108e90c1e1eb83a3010e022c0448425248a1a2c342876921be49fc20c88f318de32ac477830708e910661eb808701161094922868521be49fc432868d0de6070c1b08419119e03b484d8321111910961b083d70026021c045808510a2229493f873f0d1e497444e84199bde0e8a206c7e50fc10f5e1b083d687fb0e140098e8487af18f41d1c01311660e143f68087248a1a1486f800307fa23da1c2d0f907ae243400188f70746212c1c28899010a0224264825d19be44540528d8c87af43e443e800311ee1764206873d0f3216041eb440d810e0ff68c988ec874743e443e90f9074623dc00988b3010e022c0428089104649fc16781f71c690e1687c887d21f20e1442590f9011602241fe890d18de0f5a1fed0f9002622cc0a983c511ed0e1687c808501120e1436a86c117d60f5e71c88fe878b0dbc043808b24fe45ec91c43c1a1aa354c3fe43b597d61f94453439f86823f9a1cbd2350e6a497213dc583010a02240fc8c050d7609ea009c00300260e5c045808711f623da1cbc003002623dc26388ec870b354c4114013870a219405c8491119e23841a185db010a022426a84cd120e1ebc8b7836b06be09f484b839f07424c2444687dd024214fc07680131c1d0e1605c84910686176c0438085070a1cfc3478397076a233492e90970fad0ed61a180b909220e141af87370e8a021c6de9204872f0e1439c87310e4a217c42b885b08a6131c5fa93a110d2115423a4385810e022c91a908111990de692e880686974664840814708260fd20b3c1670e6a452a185d2450f850af64be8b09046a2cfa13fd2970529099601b906d1aa1097e4f881c31249083e27584ce83c32ff430f41df83c2077c62190be81730d0c05c41cd8be217d44ee41b79c3a3fa202dc3e900b60a720aec3d106510506120889115424222081c0ff02ba2b4207fc1fb06f102ee185836c817302ec30a80ff0abe02e456884eb138a440c54c822310c2184c2e1916b02060834517815d1a9606dc3a782130eb637a42c4857b04823d7a081c36505c60a2c109858b174d02e630a855f01fe02ec081916b039a05ec4e483f3028213344d48585017246844e141cd8c2a157c07f80bb22d6440c0a0820d039a083c275825f0446289c44b85850f11097e7af840311ca401a107ca9d0142088c1f984031f9907361af830a828313341b282e3268a0a2c109862d12fe0282089c40320d103fe30a855f017645ac88180ff0142050415e81cd04ca044a0e6c34b141d050630a855f01fe184c2e285c326960a2c0898a0f099a200487041138c2a157c10680bb2206044c13f8054822718542af80ff017645ac881827f0142050458c40ff8c26171430a855f0176040c2f085c322d6440c12f934b0516083408980ff03f6083c51e8a4102830fcc2018f8c822707342ec82e90ac6157c07f811302f613ac0a08dcd100226d212fc385220645ac30981030176097c2f085d901fe0e5c1b282e30282284c2c0858b0f661dea1cbc9b30c5a26e20e6c1cd01fe26aa1c2d10322d6040c05d825f03f6083c07f8e9b163a390452492731625097e0bd8fbf160e088c07f825f14c90d2e3168a1c857b2c643168b2a839b05044eb411393660a2c50940bb8c2a157c3098113020645ac88180bb04ce08342e185c501fe2ed45948a1b099a07dc0bc8f810b0613544008bca8177184c2f0916b017626dc5088141899a0e9c15081bb02330dac90040bb822645ac88180bb112a2c6c5948a4703f60a2c5978e150e9e421c89e916e8177044c0a081fb020615543d48ddf0dae1ca436a87551c2a073492b80bb22d645bc3e8836b0542083453781190695073630985c722d629e45dd81cd21fa44248df41cd86d649420a0c1130176040c8b58bb5099a40fc26a884718fa4b9a08cc84709a902ee089861522d602ec2af820d02322a1c4db81fb1efd046630a855f0796044c081916b2206046408980bb0c2a157c10681f71efd04664ee8a1b05d207fc42640bb86ca45ac88185db0616446493982bd02823924884909d0872046426a91bf2446050c487829d039a0e5c05d89dc82830af4939911922061be40a042bd8abe18520e6c05f1f0209146784113839a45ac0898ac90c26171468b84bf15c239242ea8a350b0a0d7c7a641cda2d62b4a089d16b15a6040c266925710361c8c1b587450579040e08184cd00064382081c10301d245ac08983c1172d044e8b5810315a603b40e6898e8207044c30985c722d6440c08183c5076a2804111838500850ed630980e907690f1630980e90b8a47c408181130c26171c2e1916b22060e140218223078a16242c5852d141215e48ee9034878b0d7c1e283a10376133447387d0878b044c08186130b8e440c8b583850086) (ReplayFast.packedGroup 6 0x99c1c1829f05c9020e33990a500a2020c0428c2b212d020e7148083219902168528021010a42b481c4085a14a44648178039003a19cc6d283ab01063cdc06180851dda06cc0ad80ad092a40f421e86ab0829021600386731b4a429400f9119205e014471480831e6e030c1d591491f0600e40689041024a3a840b7809b060a193c0ce9303204a4b7c0214083826a4102038d13f2082049437d8ea080cb333c685852d1a31015e82189ce809f01c4181402ba0f200aa01bd3111b6608f201ac5d90c2e1a3c4028d6903f634da019d25104ba0dac1c586a4802708dc9464007800e1e1c04c4007813200cc0038687104e013c0098a83061638e44344033800e1cdc3438169009e004c185815310be0d2c432400781fa0194003803307c20832019c0650da2013c00381f1060603a417e85b701fa1af40428089230200cc41e8dcf101d00ce39b80870116128a003c065097e05a407e86d1000e0f8c0bf8e05006a108439b86bd010e022c0428089006500d625f86d107c6381439b86bd010e022c04280890bce015c8c0803380662fac251883c8067021c04584a311dd001e04186d100ca05840b485df000e00d4019845b0ca2107c28083db0792218c2a38402800f020c03284bf01fa1cdc3a88169010e022c042816b0b6a16dc01b826308ba029c18680070796067c07b800105f614446b98d4d11de15dc1a884a51af218846b840f7897e020c0b4803704c6001c043808b031210bc6ed82fb1db9029e01b808302d2098c639403785d216d40b4808303a203dc053884f01ba46dc01b92a3036207ba07bc1690106021c04580891dc615fc06e91b6814f05a4041842f02fe07bc0d8803701ee029a0f7c2030025074617485b5097e004c041830d03a207bc21780070362080e011888e83df022c0448f6705f638320e8c085011235ac17d80008363004c0b4808300621e4c28181ef103e085c23a8589046105ae03286d105fe03a418680fd02d506261a78f0a82d7004c36882fd0e6e07448658be082c3173417382ff01d20f3c1c8906c81fb013c03287910dea1b440b4808304ba1c14117816906c2020c80a804f01fa09740f8830305fa03a4173929f24a206c41b5838903764ae416b40fd835207c418180e902c101963438169009e020c07e8065202a05ac4698e390fa505ae03280fd0f221bd4467885b0e6e1b44043808b031207c45ea82fc80cb03f439b868702d2021c0458085246a05ac032925d04ba1f74079c0f326cd06260b48013009e3ac4011416b82d2020c80a40fd81fa1af4027808502d6062441b9365100d06260b586bd009e0214044818917d64d943f94189904e022c0438737246a20f43438169010a49740c487be81fb1a1c043808501fa1af402780850112080c42d8de1100d080e04580870e6e48d4343804f1c72000c92287dc82d71cdc043808b11a648d400188ee82d305a4009816b1b2630120b4c16902d7021c009917d0f0e1cdc045800324fe23ca0b4c0131b26004c0b48475010e022c0b585ad0b6616d430087870da21cdc0e88ee503e2128c17e800310c90746043808b000623bc62288e282d7004c0b48475011602242b985750b0616240e88843254a021c045873706c2000c0b541d18026013c1c1854d001905a604580891955013e00985e3009e18040094099a2fa004a027c04f02d2000c3c387650e6e004c043808b06be0744602809911e648d478588da83a30d7c043808b02d723bc91a8f0b11a505a62cc8e3900060d7c785878702d21cdc368868700ca05ac77585dd26f210dc575416986be1cdc36886871c7205a427a80031e1601940b58fe503e2148463a925282d317749bc8e39028a05a434b835f0e6e1a1c043808b010a000c7858065086e36e46c1855908ea05ac11183790f7905ae04380850f8e497444341698116021404484371b15051638580c0827f000c1794065810e022c03240fd904e20dc92e8e390f7d019642d923510c9013e02780fd114e0194428404f809e22bc09f80fd114d04fe70a88931809013e02787c9002603f44538023150620bc178815324a222941b592cc81fb013c71c87c8809f004c4288003114a0e5c44e84bf027e20bc02788af219645f4453878707c213d43688e052335013e09f882f10a2013c009858301f904fe4288003114a0e5c71f889c809f07c4428804f114e01960fd87fc809f21440098f2901ea2272009c06500261ff4032813f073e004c428804f10fe0c1c41783a3010a02246a986d50d822fac453855f040504fe009806510a2013c43f8307105e0f04344404f80ca07441cf83a3055a004c1838065010e02140e8816b01d205a40dd8341070a1244926813f028a13547eb8dc3009e355a0e8c01300ca0e8c1a088510d161b04009830700ca20bc1d1808501120ed2032c30700ca209c18380650fde0ab41838065248a1a2439283a303a220a47cf8837194620e20e8c30700ca0ab4922868921aa0e8c7f292bb249607c441b911110850196156924503a201943fc868921aa09dc0f88fe50fe509de34490d503a201943fc82ad07461fcc95d8fe9100e444440a41d1855a021c04281d102d21a34379918a83a3070c1564065874623f40e8806503fe07dc40a41d1878a021404487f3059e09dc361868d07f901963f9808503a211d4032886883a30c1c1d1801303a2))))) (q (q (q (ReplayFast.packedGroup 6 0x146c0f8855f0ab200ac283836100060bc4030914902aa031c07e8492818f1354063908f060603a41788c5f063a33246ca40c79a1e41c48308f51018e0eb49db8407022503860208e3900be081c2af855900560d8400182f101fa448c24984d51d9a45240aa8f511a1e3f6c12f824711a90106015826b00820b9c001836100be1564442855f00560d140218e3903e2003404a8c4f01c203f407a836d12c203dc58a40f5924a03dc50540e19546088c4e7404180060d8402f8559110a157c0158345008638e428d8209226a0b1c00680e101fa018402088711b861dac06dd149039e04ea020c361226a0644686914902aa485479c8c9f1e5a3cc47908441008208ba030c0030996342426b405f805615642af806103520d8402f910f1cae0d1429085cb09ee172406d40e181f6097a06dc00d012a17742a2840101ea4632030ce3906c2017c29085c30ab2443c72b932700064b64030405f86c24c9c0d480031c72157c2ac802b0bba145c1ee83e107ca44648368155027a0aac38880e10ed6036c891835700be38cc07a814280bf03a4006834510e2025402f8d0d214e313c8ae81d9048a097c8788a0a827b00ac71c8361264e0f941ee906d02aa4464001855f057e370c07a813c857f00ac71c8361264e0f941ee906d02aa44642af90b906ae099412b82bf068a0e5409d42bf81ea33220aac361215216340e7917f06fe0d5a07ac0f5092503ee04a822315f6070c4b04017a026005a015ce3901f60d940aa879d039600aa044ca190112271a0aac155057e46741bd430b8ce62baa0aac36505c60a642ee9154816302c454a40fb86ca1a7a011cad300462ed471c898f06162e5c07680fb16a2055425d8bb1038643c20aac023176a3a8c0aa430b82aa008c5da84bf1d45008e011830b012a45f43c886f50f0e1b4407d8b5115a6141c0aa8a110c0607ec2c082fd17760b9c1b0800304ba3a7c0798cdb1d4e24da185c15506162b4c07d8b5100460de44c78369068228440fd8b970bf2176c28392a7043646fc26a83d11f0240b48b48d0086173e7c01140af9bf630b4223836f05d21bd436c863f070e0e247f290c30196066405740239636008c04a80fb16a20dbc56985d502aa0d2c1858c2d177646fc2c084bb1e4a4b244c7434b81f62d440aa87a90f621b4437a926901a6263a185c0fb16a20dbc1cc9239176105565698a7902aa02b45da42f5a15e492a0aaca7902aa0c2c04a415594f205544c785dd01f62d4450882cf11fa2c6c9da91d7237d0556508815511fa2c6a0aac0fb16a2070c1a58ad281f703ec13e8b1b06be2b4c2ed8def212e4a445cb898f176203b416440fb812a0e145da82f507162c6c07d815515a50e2e17a8385176a02541c891bf0f4a0dac19e82a107150e462a1838b94f20c2e1858ad285eb2b4c04a8b97070a0bd45da4385812a2b4c011917d0f0e1d4450881fb1c2a09845dd4379972e070c076909b163643141108a790dde0e24178836b2716337c0a38bbb0b0234b21a5cd53258a462a185ce39061612fc1f085d922fa1e1c36891c11c0a2eec27a868123362ec2185cb9705eb38e4794898e8507119c1e141b986820bd2056c1ff01590246141809116960c2c5a385eb219102464f28091168a0de41a5409185060c2c5a38091169213c46918d9d0f561d7c59a81b916810a0e2668b408123024447e8aee8123240c0f8834b168a157c182830b168e27946ee8223168213340488fe105062d221a5caa706162d1c275834b15de3a6c5a487890b0a293c7f286d50d9e1d8436d89e50be6438c7158de886970d2c5a485810baa0c2c5a389e5154e42c4769434b8baa0c2c5a389e506963134527434b86962d2c18585f90bb642741b082f104ba4a7c0018ea71b8642141a0877e8697141c1a5917d0f0a421c1858b4719be000c1b58d7b16850de60fd8aa686972d14527858506162d1c3b389e486172a9c1858b4904662d2c00c8a4f15062d1477281f104b23a5c577430b954e0e141bc8b4509da0c2c1a5838a86170c2c4f2438b97de2d2a1c2c581168a0de6001855916862794264830b0926135483a434b83f62792185caa7241a0d041278b41168a4a3c0fd9270809b1b4439190c100990c1e1748dd485f70b7c4eb42e585be271216dc2e50b4d0b5e16f8a00855b08144b385e684b3177427985fb05e2173c15687c5225e096460442ad8f8a177427985fb05e2173c224917d0f0e1c8c2ff8c59225e096480b85591be6124c1e584d508d2352483a4259840e096213dc1fb152909de1a48719090228da136c2f106c23a6c4bd825d21ca439c66d8c78800f001c31a403f800e00fa11bc00710cd08c60038660845f001c1e64025800e0092101c007101507be003862e815f001c05741d1800e1de20e3c007267106ce00386368363001c32c419f800e198a0cec0070cb50626003874a82d7001c8a84169800e18c20acc0072251054e00382da822b322c11d40fd8bba478207bc0ed1aba0c02068c491017102b62c286cc814f16140ff93411fc9026e1218ff8813334fc5ae408b94d624cc0768d308113280c794891c810f088c08a81fb0dfd02160ac8ce08107447c336826d1ed501c600386731b4a42948a480511f0638a40419045118a40e422180710ca61a548208125026a3a842ab8f37219a033c24280c30c92311c0e386591ffe) (ReplayFast.packedGroup 6 0x5c05085d5016200043b88581042502c60bd804f0002149400a80b105d203cc36e875d14f6480c43b80a481e7013c05880150da2492c052404f81de17ac00080dd002a005c05091b909d6013c07982130b02496488b825103d503ce00a817b002e02847df897b06c2000c7858b8516e6132411082ec809f005400b80a102f603bc00080dd0b1625ec10981fb06c23c2c5b980ed009d02c60008b071f7e02c2077c0150bb6427406e40bb8a4a02ea073d0f90029000600a80dd0002005c8ce828a809f013c10d4001802a005c050817b01de039c0f880dd04ce176c932836104ba427400184bf12c6243c55281df01221f8c10882a9044203b402c82cb0d4e34e400040ef81460372073c17b01ba03bc073821b099a0dbc11183050706094c17381d481df0d8406e40e7802a005c05080dd01ce00542f580dd0bb6427400a8017014207c448783830bb609b400a80170142176c78590e501de2ae45b6822103861bbc19040ef899200ce178803281cf00542ed8a95213a3c2c872895315fa2c040e1822109924c1a06ec015002e02840bd820f1456028406e817b041e20c410680e5147a00540fd80030682135456e8f8081cb07ec2f58a3704460ba41b780e50e323c3c13b87070b26164406c81d081cb0dbc17485eb09d6175497a8b170f521eac3d8820103ea1b4435186df0ebe1bd4297933d01aa391c1c483b30906065400340a98baa185c36c87710f521b742f584eb015237ec99e836f1c8e30b43d1886f01aa164c2c8848103a103760bd80db014203741078a2a81bb037400a817b01a2005400b80150172028410681fb0672297418a80e50c1a37b407691f71259039600a83431f05037652680db0142083c0bd40db802e0052052c017014100561628015014a0ddc2d08015027e029600a8b3f158217641788003170e02944be81c301b6037405084c901c62e442c084e281c700644a0803281bb00541788003170e018400c91db099200ca06dca67167e02944be81c300062e1c0bd918b1c2e1bca052c003170e005456085d905e20d8c0528a671c721324050858503fe1e64606873d0b6e16c424f83c70e250296052825d01e5029600a8b3f158223245c880610142160409480a506d606b40a780be802b2b0406e8361002a3c2c5ba401581b6000c5c384c902f6037407182e316120ba42f780a10baa113451b809500322e4427685810f8223041b5801512f9038e5848003170e2cfc0bd84c9069103765848a6701ba2cfc1b78ac105d2375407740dd81b6028453380dd172213b456081ff16120ba42f785d500062e1c6fa802916ea25f422680ed0d65037606d80a1158207fc58482e90b0a000c5c3817b1cb60cbc36a86cf012a1d5486f88f50826143c2d9936881b72c240018b87018e299c06d8ac105d203742f784c902f6396c367908721be37d43118b750b12329c6a040dd9582299c5c8858302f203ba06dc003170e38e426482bc818f00ac1358060816f005c5ca40b592a203b4549408385ee451a040c13900e101be72181312071018e26380ab2342057c271405b977e41cc7e1404da23e020c8498d90804f376402d4017816e013405c8063024227342af92cf201202d41a186110b8632bc802851d23ee488c00b82e1004e000c45c8fd52089018e026855f201202d41a186110b8632bc802851d23ee488c994801701020b84987813a809b157c6c080b50abe412c00b90910ae2093c6ee80db24120b6c15a80c701024344014800306ba42a4883832301ba40140319179009a3f540b2811e809b005c05a855f049e036c00190d10052441c82a904b212215c490482db056a0d5430e90470796377403784910806182c011804d251d031e00b80b50abe093c904806f0922100c0408ddd212215c40bd80c719fe416c1e58282818f01bc063836f05f5036e00b80b509ea157c629406f802e02d4848855f2586183c2e1806f233e082c28e85c70ae2434421392c32236331c44583550c3a039a00bc0b50abe169c6c0824f002e0b0482580e301ca00a43718d0d099615141ae861d01ce1244883800308760c8c1e59119200a32bc67d84e907860b9417d82d705d2036a073d2c30c1e40142e293e281cb157c05a85a71b02093c07182cd23e9038e8e385771acd036e2f9865f0b7102d62ee9265016a13d403040b5808214740eb806080e7109c0c04061808200ac030851f0a3a039403983e70b8e17dc2fd83ff068a00341b0913503e215442c49215016a446464140b593c2273c58b89f080e70184020851f00e60cec1b0804100de147c140907c80e700ac06d804100c201bc28e851f067601cc1c08435035901ce05a906d00e5036e02080610a3a147c2ee82f101ea036c91083bb077a16a4193831f1c72124c69992f881b70dfc178912f008201bc28f802b0bba3f4407b90b902a2039c07180dd1c66036a07bc0410502147a07ac2f100820184157851e81cb01041b091d101ca08f4178912281cb0104037851d06c2474407292df10420d5483e83b70aa50396020851f229214748e885dd225e0bc42fd913307be48b406f80e701ca06d4898920d1e8503862668022818f0b7c4f3406189e60d842e58545226a01042ee92650b4e4854219852280bf392c7a88dbb24563afa020c361008217742cf83ed2535010602080e122fa1e1c3688e3900be)) (q (ReplayFast.packedGroup 6 0x39c0ac80e50b29022e01a8959164a290c0e18389071a0dac165836104ba494438280c48107020c2c2808b12b2290c05481fb13b102a6050830301da499425f8b0c811700d4925891d181e08d2041c08312b2492c48e4083801a00d404180ed0bb2185c3b786f50ea6022a04cc0a9015d022e2ec8f2501a63abc24889d921ba3b4c59140838bb200d499e81c31bd6185c0a3868f1ad23c9482f8d1306d603ca01ac00d002e020c555896916ae176401a8b5b0b021dbc392808b012203b492b8b4c8117020c55585d9001a005c5ab803516b6160430b86d91f3e27a49258af2806b0034041801716ae2aac1198b59006a2bcc045849113d2492c51b86d508921d543c183cb1e65022e0418091010600d4579808312d22aac076808a806b0284041800d04662d6400b8b570bf227a41078a5305e209741b0929f1d4e336c0ad9085042a06e2006c083159600d45ae809901762d5c5418a53169a00342d78cde8177020c55589691e52024427a92a3000207c48be8e970f0e1e1457986d10e5a0bf45a682591fae16dc8828b588133020c55589691e5202445ad917d0f0e1dc42c0804916ad00d605d899b15be070c01a8ba301da042c5d94035806a026405d899b03862b7c07580f521362c9c07b8a851d9a09d46b488f1247d03d64cd81c301ea0e24376908723d903d607484f501060dac77882f119be1f141f0828d08fe0c342e282b91cd103ae4cd81c315963b045d94099806a02ec4cd808315962f240308a850b0603aa01ac0bb15be266c0418acb178a03d45e4858101323c9415280fb174603b401a40fb959602ec4cd808301ea2f145e48581013238fc38b40f581762f1407a8a85133603dc59388d7176503de1788cbf176503d605d899b01062b2c2c280eb9d1e026205dd17d0f1e1d241f8917d0f1e241c4c5404980c205141f082ac801b020c00680491641022e7e18b4c8113370c34b8bf281070bcc0448083017637d4045899b164e2f145d182e900020f4498b408b9bea02240418049132a3ca45ce4089810602246fa80bb00562a14593899b174617bc00080ed164e0ba450c933d262e07dc36a86d70796046c3b087291be611ac04a8c4f0b66093420385328113020c01580bb1bea3fec1748e97011607dc0444083814202ec56f804915b200ac5188a9b1bea2b142f493590b06084c27a86010f1a1d8408d87870e4600044e3848915b618a4111835f26f2020c07a817f03e2082c8c7824d00b209cc0758d7e81eb0f2c21684691c4a15e2068d20b085a359a05dc00101a20d0c05d8acf158a005c9068ad91c822b6a05dc017017603d45d78b21230a265207ac0d1002e2e7205dc0d1068603d4586920d173e0ce453583650176280a07ac34300020f4407a8bdf262e07ec17489d881eb262c546920d132d03ce173938b148503be00b8bae81d745f43c286db0f1a1d842f184072192037629a85330c422f92006c305009203745a7896b11520034556863301221edc64087870f1e03a439b8749066607045ab40838a0600c413182f70106043c75240e78dd61d040cf81c700d60c3a06ec30500920dbc2f4800d0c021e943c28791210e1bd406984c907322652058c0cb03320562050c0a12292028461d86190bba186c33990a5053a01440738139026602c460c8bf901ba3052073cc3b0c360a7405086190bba30a460b81e117e204d460880dd831e3b2a058c0a1027202c206dc2a31a6d02c60968c068143028406d80b10c3216fc8ee818081b7036c00085370ed9036e05886190b7e01ca058c6190bba176c2df80a1000202c429b80db0eda0f2c2138435095e30cc61b8bf908860ec472e8ecd150645f43ba87870c9e1d4437b9249082d036e29b80b1000218642ee85df0b7e0ffc85683bf095e30bc72e83d11a9102c629b8c38814314dc5f3404f86fa2c3a00ac1a50f290006000804f1f3e0052009c4c900250006000804f20220052000c0db014202c40008b711706039c531858501b9039e0008abd06c2000400a90f301da43dc4bc40b1802a013c1a08015002e02c206ec3fb043502c600080b101ba039c55e8b71167603b40e1810b0435039e906801481bb02c40508015241a00540008abd16e243148848a628163028400080150162483455e40b1802a00042ed920d12f243d4056836914c5013e00a804f1a0e013c05880db0142086c2ea801504662cf42c08824816302c400a801701421754412821a8163013c00a80b1002e08cc0508581160d02c602780b101b60054050858104662dcc10980e71a3e25ea058d00f0029013e0008b05009e2cec06d80a1157a02c40bd40af8ee2185c3d480ae81630ba41b78001002a176c0fd8dd50da6298c0e1909d12f102962ea85851a09013e06d80a100022c14027800116e22af400a80a512f243140768a63059244245c140a5a3ee0052027c0d10029000600a80dd04ce17ac027838306ca0004278858b014a442455c80db014246e42c083f71d0e1e5c3359117092e05ec31d81a505c62e9c0ed40a5800205ec06d8fbf0141000600a80a501ba0004027817b01de25ec00a80b901621d74075836b05420cfc3068b071f7a49b2075c001009e03bc4bd80dd01621ea400a91091af62e12058c213044237d45b9404f809e02c40008212809f005400b80a101e605ec3ae804f1d3603ac13d40f3802a) (q (ReplayFast.packedGroup 6 0x70c0b6409d81de0272025c0ef0095015e0778056820f03bc083421581de153a002c0ef0009082e0778290841303bc3ac409581de0252103c0ef09fd07b60778a5883d703bc83941e381de3b320f0c0ef1ba5077e077897083b703bc8ba41d981de2e6a0ebc0ef163d07560778ad683a303bc49241c781de24ea0e0c0ef134d06fe0778ab2837303bc55141b581de2b320d9c0ef16d106b60778bac835303bc599419f81de2efa0cdc0ef1629065e0778a72832703bc52d419181de2a420c6c0ef149506260778a7c830703bc50a417381de28e20b8c0ef129d05be07789ce82d303bc4f8416781de27820b0c0ef132505460778a0a811303bc4c4405b815e03bc6fa8bad0426016c0778b331cc200a4044821301de00a46fa8bad20e62ccc00182c9001900ee1ee803a829f1164006410f85e2043a0a5c98d01da2e5209bc8b501da103a044d2c11e820ddc00180888233211400040f9880a477447a40e3895e0032066c29906a2061204ec0e3013a03345b140e380062b945dc809d16c6003405789a11bea2ea407687cb257a43c2067c4530fa207b43d481470e6e3dcc1fa409d95ca02744d080cf175203b40718a8b07062ad40b640cf81c62a2c001800d013a17641c18ab5026e1dc406740e3813a26842ec8003001a2ee407c80e3156103e604e89a107062ee4001800d2142235c5968ab50bda059c0a381192719027604e80f8819f1bbc067413f823e0842071c9a10386038c3da86d681c7000c00689a101da2ea40e1890102c242845dc85ed01c6114c2588bcf0ace127209bcdd31bea2ad40008bb9098e114c24e84e108261d1c47a8731220a0252095d3ab001903e61478bb8813b24041b5836f06c62cb41788e19258e0d540068147013a39145dc81ed2326162439f873d0dea1e641c680bb1ba606ec131865101f22fb204ec0bb0139035e2ec8796819f462c50f40cd815e2684001800d214237d45d49021019e098459685ef1516287c572817925760ba406686ce819f11345e78dd301561dbc84a81471e822cb42f7866b0ad60f4c57240cda1be421c6e980031bea00348508ba90c4611346a085891d3218ea04ed21d1515019e7778090802300441e5832d0d4e019c88c81fb019e027409f80cc819f06540678e6c813b07ec28380010796446465a83ff1ef63dfc04e84351ade01ec03c915b0022019c06b8e6d033614546f6879508e6156c21e83b91ef9035e0fd9119196a0ffc7bd8f7f00f6456c08e8ded186a193c0c48445019b167c7c2409d83f6000488c8cb507fe3dec7bf807b00f2456c00883ef07d60274736811d1bda0334067c199032e064c7c08f771db2023c967832b23fa0712066c19d22c230d421a8d6e813b44641ff915b03f63dec1e58195090a121c241819d1f021c0c8b0812b019a0bac06780d7031a14546f68ed9082e0274239922302e630fc6d0412b8baa06cc0f782e909de16aa008c00107960cb43a2870d0d4e019c0fd801102d204dc095859f0c1a048420484111bda3e14736807b088a033c21980fd027e052c24284e4829706c492081911db20d7c0b881ce827f0a9c158824a826f07ec033801102d2141c05c8f7f0682182409b90a908664a8209bd1190b4a15a411f813f04720eec00f900f07d1004600881fb1dfa000488c8c9707fe3c0478181271cb2019c28385a51df6167c78482a7088a15840a5854100f614942498471033e053c173816f1dfd004603385070b3e16942b0852507fe00041e5832d01de1c340fd91190812104403d8011026e04842498f851ed607147368471088a0a9c2a08539033e05441738f7702df23e443a8230802300448518ecd1f2905a677e860d1e05019e0fd8f831f2e019c09b8f0680cf07ec0008f97223232ec03c80671f060ffc7c88001084e10d47c98d77076204c40938df11ce630d4067819b02de194c3648169090e0ba42778182833f14e42a0810e831f40b481484991dcd060e1e8844b0b71054e0cf815315e2063c55489e700462d3c451820f1f7e29440c18b52831f063c0a9901115e1054e55489e7033e2d3c44f924b0daa1b3c36c875502361d8436d81a900462f640a941a98baa063c1198f2316a5054e2f781fb044621dc871824d04960a9c2c883730192054a0d2c0030019067e00b818f81de2d52050c0a105b905ee050827e82cb02841f6415f814214120aec0a11101056e050915482a30284192414f8142353a0a2c0a1037d014e050805281bf028406f4143814242da09fc0a1270504f60508292823f02840f1410f8142173a07ec0a10c3d03ee2b7840281ef12ec00640f581960562079c0a126f103be00192b3001903ae05090988133176404c40c585d20dbc36940bb81424272057c0a1212d00360509097001902a6111817481070f44000403581424992006c083001a2a6c01a894711ae2b3a006c00d002e020c56c8f9f20222b1456d8acf1c820002041c035001a005c041899501522c8472e82348153005c0e18f9f173a03bc045c0ed0215020e01a800d01063e7c8088001015a022c2c080a9015e17b405d89811a9229ac0198ba081770f441948a8d132d02be5c9815d131502a618c8a0c81171ba41ec8a028107176404186d90c2e020c36886ef0d9e1b6c84380350b02161404582e906de17bc6168dfb1c8e430c1c483871026111c0d182b10196) (ReplayFast.packedGroup 6 0x3bba029ce3f015e018404e801900261604013938d00820d841ab82e70baa185c36c82ff009602640ef4019804e43641b0825d19be49441ac85cd0b8e0be400c80a3018e069c0d7870500a63372063d26121b20e4a00cc019012a009c2f5925105f249842c480411262436405180e90b8e0b9c2e681f102ba0c0406886cf09924a02030c0c7004e337c030416d9fbe02520adc04b033603f407b844d1b5a056c181416785d217bc3834165a036044480e415b831a07dc0b34157925e015420d92aa82ab007448240938126003201dd11b007504e663081111c41015e02b81d0826706d40cb81f702a104b603a80e2825305bc0208173037e04a404e8e3902e2070c8c586f30e924bdc0ea4129808205cc0df82cf010217540fc812917b2025445e8251211504a62ea80812161048e08084ca823301040b98171038602043b880cd8dde0332000c40b00010446203800080f301e4000407b80f60002082c49508c5003625a800c820712dc00641018842003206dc15700190346211800c81871074006409b897a003203ac4b90019014630e8c1c800f01a4003403f819200fa020c0410b120144013926080830104722808118f601d4335404180a238e40b8808109ea008402081bf260201d46008d26810301d426f8081004205cc2c2809d0186156404a85eb013601d43a287430e6e421c311858921a64a6c00684131bea35040da40c3810200840b98585013a026c06880f2810302040df80c302e601d40e1923f0e921bcc066d18b02dd030e0df809b00ea020411a81b9004e337a04dc0130b0601440b940879c720272040c171010202742c280bb02e5020671c817080eb13340ea40518026008403081bf013a39142c080bb18b605c201cc1c70386064a00dd119021e01d408092750036167c2d290a52292007c028808108fe44640878075020249d400d859f0b4a4524852801f010208f401c86730002005c043809b019a34d4091813301b644947e08f27201a3e9c6cc8e9303a6015406183ef07d6087c0ca810503dd036e05c80db02060b3c28983d116bd040e543893507a23e2a06dc091059e29ba066c3f3232a0fcc18988971ee1026e000809b07e63e347e6900d01b636d204dca1b136e026c5034087a232043c03a810124ea006c2cf85a52292429400f8081002e429400f823d0ce600048a49119010e26cc5008a0f01370f442894087a29249d401181031f1a3e642968f5e810308f43398001002e01dc3068135024a12440408043010e008c8b2822304862c2c58c83d11fed021e021808722ca0fcc04d4087802e021c594828f1fde0dac1d28b5e810f021c5378b1103f244b4147408799420f441a64081847a000400b80430102021c50d8699140d021e000916507e63fe46cf903b054e34da040c02313662804507826f07a214b4813407f804626cc50783391389006e08080030b12021c0408101021e000c3f880752232005c30786150b8a04b423d801b000245240388fdd044626cc5008a0f019a2712038c0551f2d006e00d801d87e6000200dc10124ea41aa001c10f020201c403f860f0b8e006c03a90a5003a044400185a721220a1c1914111a5d6169a03fd27502724294688807e8203437409c920c80e301c403a89b7002e286c2c285d5104a008a038c023003601d40879119002e42948a4805100e204e45ee86a9020220948318f968203005c5af8b2906de0402043c7010045006e05c8139214a006c09a835f20160e8203ac111010e01d409c80b8810f0444040803506c20444087801700ee4374307861524ea37742e385c3025a02ec0018165086e05540f380012292079414d8545010e04648df9074810f008c043839b06a20f5483b411987e641aa088c5a50221021e4ab891b128a021c4c6410f9b02043c8524111a29219cc3d0410f8bf215741a08613024a05f408882c3021d04461a085f90c26049400f823b05e20cda080cb29150e2d7c1838ae0819b0f440db40ab92b6247c111899c80bf3cbc3068f4a80b7040400040279c7e02ec001805b06c2009c010826701560274020806120aa47d4929901304d6482c7e883051c22044488a842f0926078c02f40ab8002000c006805b06d600840558013117a025427580cd0232028c0f885110eae1ca48e641198042024404481b503860e24377832d02a103361b583d1012202240e183890dda421c6bd40ab86d6158c055405b804e0dac010835104ba004c0c58003001a38fc0308c01013a160402d844d1ac60002055c003001a008400980611c7e027472285810ede1c94722809d239a016e0488f25011100ae144821100ba0332013c1ab004202ec0e7402180520d94015802100b6009c575871501fa10a405588f50ac20462055c02b004e2bac0f8809d00261604086402786ca056a010d27306ca0b8c0158027004210d4620405ba4e6124a014d1490615004e0148e3f002500a601481c100b606cc0c880130386084c2ec816d01d208140f08ec1033d004e0d281ad002602ac0c880290436084a055c1a9092a076c22685d700b606cc05581c1062e0ea479240ab835212540ed82130156051c1ba805b025206ca0d4c5d700b606cc0d4836f0bde1c4a009c1ad045e078400981ad0382016c0d981c303d6042c0cf41eb83d6084a117c0610322084c71c821b80b606cc0e081eb01df)))) (q (q (ReplayFast.packedGroup 6 0x2b0a01ecb131f7e2a5a014c005046600a400880911616031c0198095006900a6008809103864d8c37786d11586492c5004011800a0d0c0028011007a02746fa8a010052024c01185f305d2005c507807f010613ac1d382a10b72051422680f6807b00140088df50126027401e8a07002e026c5028339136100f6002801101d601f400b803c80fb00a42fa8011012603ac04e87210e561cb436c92bb12421334028c01d256d00a60148011012603ac04e8df50b3227544ee8913039a133400e88eb194500f606b809c80530014008827d13ad006e0098a0e8023001400b8011012603ac04e8df5005203ec01e801b0796429c37c8f7b244637b4079801d133a2f7c5d2401b800a00a4049801b019900f6002809d1bea07dc07f88b5007a3f0c13e8a44807b02746fa81368053024c6fa80eb041a243c78a871500521f8c2028027013603ca008c09301d602746fa838303f60144008820d121e3c541b2802905c61f8c70f8ce90c0a3fdc01e807d0085004604e81fb00a200447bc4051800a024c05c808300a2040c09a812f0ce6049477e8ded1ade347473641038796033620180cc81f7024c0c34051841a4c841d382a1039601440a140f981060c22079c09d1bea052a06bd0c11946020c48f40bf93621614502405180a202fa068c01b000903367bd8f79022232d2063c5eb0bda008a050c5ed0141027604e8d0700090276002809d1bea031c00b8ac6818f001404e801715a22b84538801d099a4e5c95b40a1899a055204ec0050686483404e80a11c92020c06380d1099a0332068c58507f5033651a85ed02a9031e4e28023041e28ba050c0050686027404180f70c4a10cc264902c813b00146fa8ac306864834564809b145a083c4e1409b874e0a840dd836b17ed025626480f68127483400240418082063a047c23f047a02f40188116811718847fe40638aba0012024cce71eee09247fa404199da0444020403b993e001408880a100bd00e686e80048033247c4f589db21362722009c0170009002648a81fb12d5001604580390076001400c81bf0bb2064c0a9917100920254201816909a6189400e81f7001241bc7c780130a320ae404e4061811e024a002c005009300e400c83e100c238e402440058072006403183e10136160c00984f502fe45c471c86250992025415c809d0416001416781c3071a34ac379409d8072006401d9171063603ec25f9037068a044c2cf80fd0262049c0a4834704324aba04dc019031217b4269803922e238e404a81c725ee1d1c398805280c702bc01c8019007645c402484c9012a17ac09485d901ae1dc4396874500a648fc0b04039818e02742ea803b0072022c0318153032616140664063811602bc03181610136071a031c08b00721324063809d00c64bdc9ca8c988137026c01c84c9018e02742ea85850ede4354759872f03fe3082031c5d50312161469340398072006471f814f097e018c0f04039803238fc04d814f097e02742ea80391d82126c0c44039813a006425f80af029e00ec71f809b093600e204dc0af013503363b787311931031e057808b013a026c0568189003a025406381e1040e0432063c18911ea104c7f88100813702742ea803b023206fa044ccef2056044481a4087897e053c031c1010302015e080804a80a700748f2404b829e04b201dcdf5003100860418fa8803302bc00c8021010e300401d8053042a0cf40258057011206d40b880f303aa018c07b4089807605e2029c019010e00ec19e8053013600641af8088813700ec8d081b481130064010803b229a056a029c05303a9021e04381b500760fec0ea4087810e0064010803b011207dc04d8132811302bc00c8021010e300401d876f0ee21dec40290d50f521da410a8d531cb60d7c10482e704c2096c00985fb02d9021e0a8818308960064600803b0e3a3d341b3805680cf175c22585ed0c75006600c809100ce00ec0a9844b0b1d019e00c809100ce00640488c010076077c3cc872924ae054a00cc0af0031019e04180868033300401d80190112031c066803b00cd033610a803902160622033c06701a1031e0b881730ee2070c0664089803230040cb808900761dc437781c32316054204dc3fb0311020604d81c8807700ec04e8581002616140458197010602bc0c4844b01020984083408b80420062040c09d0b0a02bc045403b8076004c2c180af018e008407981970312071c07b84cd0102085469792570ace2a02063c0af0076004c2c18019032e0624045c1c70072022c0404061820213d407b8521087602bc631403b892638e4030803b01f204e408180c70f8a1222063c081012a07b400e820b018e03b413082c903ad04e60808d67020243a2081c4c90c4a41a2063c18902c2054c033c0ed01dd014e8a681d6808340dc77484992065009e09c8e1e803338fc030809d0032004c2c08027015e010402985cd2716051c081809d0b02175430b868f00ce07646eb815280a7018400c80531c7e02bc04e80130b02031c081c08901a30fec0b040c7813a004c020806702a6004c2c085d50c2e1a3c02081c31a4e13142658103028e226c0ec4067813a16042ea84cd1a4e38f404840539c7e02bc030809d0032004c2c08053028e17543cc87490f2e437c03380c712720222063c061013a0064009858100a6051c2ea879721be) (ReplayFast.packedGroup 6 0x65406586d1267a080c365400f89d60dbc0088387001e00562c0809880230ba42f785d90dde1bc435186df1c8e120448d400f92460b2c1c74009800a00240aa81fb12b6449c1a440058126004c00280230112100c8ad818f002200ec2cf85a5003e10cc8e5892b086a009c00781c5005e4c4411d8e6322a6013414f8049005601ec03c80311ade00547c040318492022a015c62119e1003e0448023000a063c01d801f086624ac013843523960f2c2d2859f080600441e18031001e021467a8c4b0b2634da007c00f1ffa13440154031a2ca398c230402ba00236442c991531065003e01183050192003c32186450c961c6c8b0863918ce011416c80432622362200fc011004600140c785a5019a007c018802b0b3e100c01380332062044408740338b4a008c06692d90063205c260402b803e008c0028011019a063c2d2859f0806021467a82a71a6e312c046802719e2188496c80e2804f008c72a8030803f008c0028011019a063c2d28403003e009c0158cf11caa436c018c6a123fe060a015c011000a008c0c7859f0b4a00bc2018023019a07149888047003e009c04282690c421334071829725b1009e08882491ff1007e67482491fed001600280228023004c01980890076008c78a820d0e2a10148a4818f0022047409085a5004e00f4028801f00b20bc41b091230062007c01188df00560dac02040518112008c0a8820d007604fc8e488df06d6427c020c16f051e052a019c0890076141c48787150066041410680f7006900ce28380230e2a05440c785a5041a04fc02c803182a20bc43dd815e80570834011815106d2027c0158be28023008c38a8151264245240c785a5121e0834018813b0066047c09f80410662489404f8010808308ec988809f02e500ce01182c3260a2122018c02302fa05440ae80bf1091008e04980230112023c0928121023a00ec2018013008601040198051025600c2028cc61004e38a41228247017216940b840338082024c0118089011e4b3c090811d024a00ec20180130c4a00cc0c280310992389a020c0510082008c0448121023a04aa028c0930046022401d8125002602740c0804f02ee03b44e2805f25d90106044862500464b3c090811d024a024c2018185006710ac21a8040804702bc044803b0026024c0a181810326008c0488053005202dc3e780e51309008e0198fc3012a02a40114033818e065c041846f0e421cac843872d0dea0144019894480a33f1426680510251065e4a4811911ae2b420c9c181013603fc54c893d192a042a07fc0f901fe064658c8c9b020d060604e801901063b0c23785810e561bd436c8181106a2f6c99e82e703e201540a38e9f13bd06064e2805f1035050e04980e9028600c404e804f02ee03b44e288d7024d05de48d8921123e02862fa801d01063272027cf75137900c602180310136013c041816502ee028454c4177810603b419689570e5e00742f691c482cb2a7c076895c8063088c01184cd006204a446b894a80630d240184143847e08f40b9801f11b103fe4c68fc312b5038e0b28ce6811300e407f85c501a2100c0448433084e060481f84c901c5043e81b903b0c424072018c09101da050a016c031005a007c8db82630af503f6014898480bb0d8402e8715121e1f8c132817701f90046008879e8033004400c400980220022002c10f0009055e0088156831f36040024003800600120c6c01105b502d600880b4810b0214002418b846600120c4d1a90009002e008800a830f00442b84183857600120bfc01125d505ce00890a882e34494002416f802234820b6c011125d05a6416800482c300441ca415b8022214a0aac3410009054e307800482a317e400241498bee00120a3c01113a105160088b60828700444b6413980222d9209bc01113d504d600887fe82670044456409180220242097c011115104b6008896a825300445574127802226fa08cc0111559045e00889ee822b00445af411380222bda085c0111525041e0088af4820700444f641018c1a001207fc613000903ee0088a2881e7004452a40eb802226b206fc01114ad035e7688a9c817f00140ee805d110a04542fc80de8173146c78a40b78052260a04ec0291231026e0148954812b00440a9405f80224c8c4df405b81062662029c0291285005e00b8910807b001402d860d00be0b440888f2c807712440024017800a403c0088005002e12fc01d89bf155e2ab41078035145100ee002803b099a17b400b84bf03864bdc90087450e8e1d0c1b887370e62421c3e8803d0b16272c570807d006a44ea01ec589097e084c07e803d029e0404006834f0af900f62f6907f00a60a1464c403b800a004400b84bf02a6271456881c300fa00d451740338022054c0698a98805300a401980110122070c46b92f717ee1d0c3a6836b210e1bd43e8858913aa004400280910386462c51f801724c200f458740338022001401480910076349400b8a050bda070c76084cd017e16040198a088077004400280290122070c2fc8341002e40446c08613099a48fc3a686f523160e241b582f1073a2f8c19a9311024a048404a9089007629b490c8964812b001400b8cdf09b629b473f820d1e0900a601480b7000901fe0028017140900a60088091038600a45008a6900fb3acc8cb4029940200a45cc85810dd2)) (q (ReplayFast.packedGroup 6 0x16c561401b812a024400bc08323050056002803900761aa40c480030bde162400a8119028a025404882e9099a112c26f87450d461594412401586de00441478ad080230dbc031814905d2169c16583870de21b7c861821709f900160018001000a2b8450d811501c20d22002c0030002162400280111396040c00b80151441005e40e8044802300142c48001000600442c080170266011409c4017800616240008005002216040038873008a084a008c5d50bde0004008836f000e21b43cb886f0c821e8c84386db054e032c223819902d6039c89f85951f8a3a6c12190c3061e0bbc08440118baa000417a8128800b00040018005002204a406f858502f10046000836f000e28d42c2822b03f209e437786ed04a21d448438d9704261ae4287400786de0004174924b03f60d2436780c51e1e111c36d8199054e032c07388f90b2900164e58103136e161404c40038002000c59481890072041c54e803b16322c3c1fd8c9b22be02ec4ad4003800216240018063007200ec05785a701360b2c0418005044a460c4ab4005828e042c05a80fe80072a7c4ee8113112a02bc4ae81c300fa3efc5238045165d0006009858b0002009c00189df1656084c0028b130106001c8b94005897e084c59581fb006a457c08640038002009c2c4800313b626f40088339008626aa001c0270b12005c2c48525004e000c002803700ee007c2d28568802f08349908044800b14942018004800f03b4057895e800b004c002800703e2009c000858b0b12006c4ef40058026001c01380010b16005c002401b8086015200bc00703e2009c00080550b12010a003c0070a4a162c0008003004e4524442801f0026083400b8b2b003638fc05c401b998a020c58984bf1cfa04f421d401780260046990820d0b120112003c0270002162c0688525000e32dc120823d047e00740f480bd05662c72005c029130d001e658852d196d000e0138002800b249c595400380260004001803b097e00d41068070800716242928dc508060004057809b000610cc01a8004800714942018013000e000c041837d00de4bca001c5890222000c0324007a0ba14b47e340058b12169c0c6817f056e39541ea4001800a00042c582130b12004c08c815b060a049c003804501f5001e611801d0129001600080050026001c4e489c50b0a133461687a90ea2379c1e58083138605a400b40078bd6458c115847d04461bc456886df0ebe007406e40058002162c2c48005060a084c009886b008a28ca002c0010b1616240028507060a084c3fa80451351001627582230a0e0004182858b0bd61624002801d0a661d843d68fc4800b21841098045145d00062c885930bd61764174800509d6001c005836f006201ac1118000801700140058a37000e141c182858b0b12045c07581350089002e008801f000a0ba42c585890892002c04884bf012a11e423b845301d20f2c030937709d6141c1828f330a2205b402281168023004400d822300d6001c00284eb05d217642c885930bd60dbc000c0331c8e010401e86ef0d461204000401b800e00142c885930062004600282e90022024404a808309d6304a008c525012a0074201803b20d5002e2258094800f00bc002c58b0b12001413380070026051400583050a4a08340b6813704460682005c26705d20c14292801f041a05b409b82fd04461b5408d824d1b6201dc165802d047a15a2003c36f000a0ba42ec85910b2617ac0088529044e002c723801b21aa1dcc7f2933d03fa00949da83870dde1a1c24081a301b2080c7ae81b1000e19f4337844f08ae053433380f1012e490a012c0050bd6164c2c88011003643547f281fd00d614a4113800b1c8e0ba42ec877301b24cf416980251196068c24081b0804b06541018024803717ac2c98591000a14a40058e4706de0ba42ec86f10f560e241c38c2d03320b4c3b7827105fa1b3c31d848101b206c2005c36f0bb2002a008c36f05d21764861800b8dba1b7c36886f11fca0e1c1388770800b0ba4182858b0b22164c29285890036088c023836f069229ec0ba81670dba1b7c07481bb03321b443788fe5070e07c40f982cb05aa00fc00980110b1200141b085a7052a034412b800b02c2330a008c2cb151220fc0ce86b10cf603448ec802d047a330c65e83510021011e0098305025e05140798045a4aa0d8412e80430b92172c2e1921502f5010e1c7926124aa09740c385cb21cd006e00d8013026d006e021801a807b0e2401e838680870dbc2c885930bd6004c40880331c8e1334020c8cb007a4ed2000c0950bd60dbc01784eb05d217642c585910b2600c40358223044e00cc72380011e1e4ed41c38201098a068c37786d10d460bfc06a80071426113c22b8057140100062c880950bd60dbc0178593006201ac11180331c8e00f446581a302b2032417483890dde1b4417f85d909d61a8c06a80c50de21c3c100852d044e001c1d78000807b065407a40338c7e1b7c3d886f10c4e0e240588386806313ac174836f0bd6059c188825303321b7437086df0da21d84378924b0a660e1c03680f4805f13ac053400582820012005c00b000900ae0de8004804f055400240238262001200fc10100090046059824906b5003e275836f05d217bc10081ff03ea17640f8840f001e4ed461682530cea1f0446587a90452) (q (ReplayFast.packedGroup 5 0x84055895b05d2000494140218176006200fc5310b6611aa00dc00700520044007801b0da24aec0138007002600a464d8b18803700040098011001e1ea46fd80271632001c64d8028802f00640078011002e004c00d802713b5006e0098137000237ec3d486d1257602ec48f4019800e003c00880af00360274009891f01da009c00c401b801e004c00f80f30036009c522401f800e02bc013800f002602dc0088001003e0b3c083812d1aa6366c07686d70b661ca4235401f804e004c0078011003e0874083401f800e004400780af004e00040fb8013016e2c5c1be80ef12b500760098027020d005e003807f001f001c0078017015e027200bc007001e024400d80af004e026a007c027002200740768017001e02bc00086e90b0a1604494895f006a03dc0678956803b004407c8017800e004400085eb001e13ac28380270ff6020c05689991356277c05d8913009e08843ae853104aa028c12e8f1500ba382a007c5070022020c0db80a10002005c04a89b3162e003405d80ed001d005e196875d10ed004600889c5000e00444e18013002e2722008c01d0022004c5708039004e000c00f401d8026007200dc0010446006a00ec01d0a4a00440008027153a035c00dc36f0035007e008801d153a058c0cb802b1465006e6fd87d50f5616d43724011804e001c00885070006007400f801b1bf61ea43d587b10ea21c8c3af86f510ee2b2404192490426001c564801d045a034c040894a8037141c0018007152e020c0038a9719ee2a62008c5070006007c00e801b0022029451a401b803a083c5178a2700363f1200fc01f0316008c00382130b0200845164023800e00940f880390046062c10985810baa00743b889990dde020c7568052804b062c2dd401f8316084c0fc8e9a803b004c08c801f031604a40008025024e04640c5812909d6007439387611bd2009c0854025800e020c048401f800e04641098091010649243ab8729003b001c04890c10129006e35a8876802b17bc1a482e9162e3f947878719018a066422382a70d9e43540658069033a1dbc2c385650c76019c22881b080232a7c1b78128801b0dbc99e81750d9e1b4484386db0dde37ec6168e47070e0e240008447054e068c065823701ce0d4c2ca4007801a001c0098e75097e00d4013803b02ae08347cb400d802a004403a801b001a021c06180c08037036c26d4011800e171401d8152800f007c25f8013006a39d4008814f000e11da00ac12300950046106801f004e18940ab84c91f29001e0398427009500160fd8007162d000e00185ef0b12001401c818900761aa400a801b06de004410985811de6) (ReplayFast.packedGroup 3 0x2602bc0038011001e176400080b7000a009c48f895b0006058c0048014800b009c0038001016e0044076800f213606440084001801e002c003800101fa0044013800d01f200140b2400d800e000407e801112422774076800c8017001c0c58011002e002c2c086e90139005e007818b0022020c00b89990022248c98b82e9004e277a00bc08306523efc013800512bd003e01380030e020252000c0190176004c003801d002e004400d8091001e04b407692bb0daa1b5c3b08729000e024400082230be6007a00ec01b001e007200dc013004e006c008800f0a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33632 : (runProg 6 (evenMask 217) (s33632,get4 s33632 0) p33632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h52 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4142 u84 84) u100 100),(R Z7696 u28 28),(R u1 Z4 1)⟩,⟨Z884,(R (R Z5148 u84 84) u107 107),Z884,Z884⟩,⟨(R (R Z1814 u100 100) u103 103),Z6138,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7105 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4322 u100 100),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨Z2202,Z6758,Z2202,Z2202⟩,⟨Z3447,(R Z7225 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z491 u90 90),Z4688,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5446 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2550 121),Z6855,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,Z7404,Z3644,Z3644⟩⟩,⟨⟨Z695,Z5013,Z695,Z695⟩,⟨(R Z1604 u127 127),(R Z5681 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2777 62),Z6964,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3840,(R Z7528 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4182 u84 84),(R (R Z7737 u28 28) u44 44),(R u65 Z23 65)⟩,⟨Z924,(R Z5183 u84 84),Z924,Z924⟩,⟨(R u102 Z1905 102),(R Z6433 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3231 63),(R Z7130 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4434 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1132 7),(R Z5323 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6784,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7255 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z579 76),(R Z4916 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨(R Z2611 u118 118),Z6887,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3707,(R Z7434 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),Z5045,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),Z5764,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2911 120),(R Z6995 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3878,(R Z7578 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4230,(R (R (R Z7764 u28 28) u44 44) u52 52),(R u1 Z39 1)⟩,⟨Z969,(R Z5213 u107 107),Z969,Z969⟩,⟨(R u7 Z1993 7),Z6715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,Z7155,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),(R Z4494 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2393 126),(R Z6808 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R (R Z7288 u44 44) u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4940 u90 90) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),(R Z5608 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2648,(R Z6907 u28 28),Z2648,Z2648⟩,⟨Z3756,Z7461,Z3756,Z3756⟩⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2953 121),(R Z7036 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4058 u90 90),Z7604,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4280 u90 90) u107 107),(R Z7812 u44 44),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),(R Z5252 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2128 121),(R Z6738 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,Z7194,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R Z4591 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1217 120),(R Z5403 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6835 u44 44),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3577,Z7324,Z3577,Z3577⟩⟩,⟨⟨Z654,Z4964,Z654,Z654⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5639,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6939,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3789,(R Z7499 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z845 65),(R Z5100 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1755 102),Z6002,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z3018,Z7070,Z3018,Z3018⟩,⟨Z4099,(R Z7630 u52 52),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4152 u84 84),(R Z7710 u52 52),(R u1 Z11 1)⟩,⟨Z909,(R Z5153 u84 84),Z909,Z909⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6158,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z3106,Z7109,Z3106,Z3106⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨(R Z2210 u44 44),Z6763,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3454,Z7231,Z3454,Z3454⟩⟩,⟨⟨(R Z515 u12 12),Z4704,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1355,(R Z5452 u100 100),Z1355,Z1355⟩,⟨Z2567,Z6866,Z2567,Z2567⟩,⟨Z3651,Z7410,Z3651,Z3651⟩⟩,⟨⟨Z701,Z5019,Z701,Z701⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5693 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩,⟨Z3860,(R Z7537 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4195,(R Z7742 u28 28),(R u65 Z27 65)⟩,⟨Z935,(R Z5195 u90 90),Z935,Z935⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6554 u28 28) u44 44),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7135 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4448,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,(R Z6789 u44 44),Z2332,Z2332⟩,⟨Z3510,(R Z7263 u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z584 76),Z4922,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨Z2626,(R Z6891 u28 28),Z2626,Z2626⟩,⟨Z3713,(R Z7442 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5057 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨(R u57 Z2935 57),Z7002,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3882,(R Z7586 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4246,(R (R Z7768 u28 28) u52 52),(R u1 Z43 1)⟩,⟨Z982,Z5218,Z982,Z982⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨Z3355,Z7162,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R Z4508 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R Z5377 u90 90),Z1177,Z1177⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6812,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩,⟨⟨(R Z620 u29 29),(R Z4946 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1476 93),Z5613,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2657,(R Z6915 u52 52),Z2657,Z2657⟩,⟨Z3762,Z7468,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5082 u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,Z5833,Z1706,Z1706⟩,⟨(R u121 Z2961 121),Z7044,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4071,Z7611,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4291 u90 90),(R Z7827 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5268 u107 107),Z1077,Z1077⟩,⟨(R (R Z2157 u44 44) u46 46),Z6745,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3415,Z7202,Z3415,Z3415⟩⟩,⟨⟨Z440,(R Z4606 u107 107),Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5410 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2507,(R Z6840 u28 28),Z2507,Z2507⟩,⟨Z3611,(R Z7355 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4983,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5648,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2725,Z6946,Z2725,Z2725⟩,⟨Z3806,(R Z7508 u44 44),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z853 65),(R Z5119 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),(R Z6022 u52 52),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3022 57),(R Z7078 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4107,(R (R Z7650 u28 28) u52 52),Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4165 u84 84),(R Z7719 u44 44),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6310 u28 28),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R Z3119 u128 128),(R Z7116 u52 52),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z5308,Z1116,Z1116⟩,⟨(R u76 Z2284 76),Z6768,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4905 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1363 u28 28),Z5468,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2584 u52 52),(R (R Z6879 u44 44) u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3656,Z7416,Z3656,Z3656⟩⟩,⟨⟨Z705,(R Z5025 u107 107),Z705,Z705⟩,⟨Z1635,(R Z5703 u100 100),Z1635,Z1635⟩,⟨(R u63 Z2842 63),(R Z6982 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3864,(R Z7550 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4205 u100 100),(R Z7747 u28 28),(R u65 Z31 65)⟩,⟨Z943,(R Z5200 u90 90),Z943,Z943⟩,⟨(R u102 Z1959 102),(R Z6622 u52 52),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3321,(R Z7143 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),Z4462,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5348 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2344 u125 125),Z6793,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3519,(R Z7270 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z588 76),(R Z4928 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨(R Z2635 u52 52),Z6895,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3719,(R Z7447 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z745 71),(R Z5063 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5791 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2941 57),(R Z7012 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,(R Z7591 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4263 u90 90),(R Z7780 u52 52),(R u65 Z63 65)⟩,⟨Z1023,(R Z5238 u107 107),Z1023,Z1023⟩,⟨(R u57 Z2093 57),Z6725,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3373,(R Z7172 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),Z4566,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1194,(R (R Z5384 u90 90) u107 107),Z1194,Z1194⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6817,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3564,(R Z7303 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z631 93),Z4953,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1487 93),(R Z5620 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2662,(R Z6922 u28 28),Z2662,Z2662⟩,⟨Z3776,(R Z7483 u44 44),Z3776,Z3776⟩⟩,⟨⟨Z811,(R Z5089 u84 84),Z811,Z811⟩,⟨Z1726,Z5864,Z1726,Z1726⟩,⟨Z2965,Z7052,Z2965,Z2965⟩,⟨Z4082,(R Z7616 u52 52),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4295 u90 90),(R Z7837 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,Z5273,Z1089,Z1089⟩,⟨Z2164,Z6749,Z2164,Z2164⟩,⟨Z3425,(R Z7211 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z462 u12 12),Z4631,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5434 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2518 57),(R Z6845 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,Z7370,Z3616,Z3616⟩⟩,⟨⟨Z681,Z4989,Z681,Z681⟩,⟨(R u63 Z1562 63),(R Z5667 u100 100),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2741 u61 61),Z6950,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3818,Z7515,Z3818,Z3818⟩⟩,⟨⟨Z864,(R Z5125 u84 84),Z864,Z864⟩,⟨Z1771,(R Z6062 u28 28),Z1771,Z1771⟩,⟨(R u57 Z3032 57),(R Z7093 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4124 u84 84),(R Z7669 u44 44),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4170 u84 84),(R Z7730 u52 52),(R u65 Z19 65)⟩,⟨Z918,(R Z5170 u84 84),Z918,Z918⟩,⟨(R Z1895 u38 38),(R Z6386 u44 44),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z3205 126),Z7122,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z268,Z4363,Z268,Z268⟩,⟨(R Z1126 u118 118),(R (R Z5318 u90 90) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2310,Z6780,Z2310,Z2310⟩,⟨Z3488,(R Z7250 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z573 76),(R Z4911 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5475 u107 107),Z1369,Z1369⟩,⟨Z2590,(R Z6883 u52 52),Z2590,Z2590⟩,⟨Z3665,(R Z7424 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z714 7),Z5032,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,(R Z5757 u107 107),Z1643,Z1643⟩,⟨(R u120 Z2855 120),(R Z6988 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3874,(R Z7563 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z35,(R Z4219 u107 107),(R (R Z7752 u28 28) u52 52),Z35⟩,⟨(R Z964 u84 84),(R Z5206 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1968 102),(R Z6690 u44 44),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3326,(R Z7150 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4478 u100 100) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z5355 u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2380 126),(R Z6802 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z7275,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z592 76),Z4933,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1392,(R Z5592 u100 100),Z1392,Z1392⟩,⟨Z2643,Z6900,Z2643,Z2643⟩,⟨Z3737,(R Z7452 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z751 71),(R Z5069 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5805 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7025 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3967,(R Z7596 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u90 90),(R Z7794 u52 52),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),Z5243,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),Z6731,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,Z7188,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z402 1),Z4574,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u56 56),(R Z5391 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6829 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3570,(R Z7310 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u93 Z644 93),Z4958,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5627,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u120 Z2693 120),Z6932,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3783,Z7490,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z827 1),(R Z5094 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1737 u38 38),Z5970,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7061,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4089,Z7622,Z4089,Z4089⟩⟩⟩,⟨⟨⟨Z157,(R Z4305 u90 90),(R Z7852 u52 52),Z157⟩,⟨(R Z1098 u30 30),(R Z5280 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,Z6753,Z2185,Z2185⟩,⟨Z3441,Z7219,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z477 76),Z4674,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5439,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2542 121),Z6849,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7399,Z3632,Z3632⟩⟩,⟨⟨Z686,(R Z4997 u100 100),Z686,Z686⟩,⟨(R u93 Z1581 93),(R (R Z5674 u100 100) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6958,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3830,(R Z7523 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z877,(R (R Z5132 u84 84) u100 100),Z877,Z877⟩,⟨Z1788,(R Z6086 u44 44),Z1788,Z1788⟩,⟨(R u121 Z3048 121),Z7099,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4131 u84 84),(R Z7690 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4144 u84 84) u100 100),Z7698,(R u1 Z5 1)⟩,⟨Z887,(R Z5149 u84 84),Z887,Z887⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6142,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7106,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z194,(R Z4324 u100 100),Z194,Z194⟩,⟨Z1104,Z5288,Z1104,Z1104⟩,⟨Z2204,(R Z6760 u44 44),Z2204,Z2204⟩,⟨Z3449,Z7226,Z3449,Z3449⟩⟩,⟨⟨Z493,Z4695,Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5448 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R Z7407 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z696,Z5015,Z696,Z696⟩,⟨Z1606,(R Z5682 u100 100),Z1606,Z1606⟩,⟨(R u62 Z2781 62),Z6965,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R (R Z7529 u28 28) u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4183 u84 84),(R Z7738 u28 28),(R u65 Z24 65)⟩,⟨Z926,(R Z5185 u84 84),Z926,Z926⟩,⟨Z1914,Z6438,Z1914,Z1914⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7131 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4436 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1135 7),(R Z5325 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6785,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R Z7256 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z580 76),(R Z4917 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1376,Z5483,Z1376,Z1376⟩,⟨(R Z2612 u118 118),Z6888,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3708,Z7436,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),Z5047,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u128 128),Z5766,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6997 u28 28) u44 44),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3879,Z7580,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R (R Z7765 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z971,Z5214,Z971,Z971⟩,⟨(R u7 Z1995 7),Z6716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7156 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4495 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6809,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3533,(R Z7289 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z597 76),(R Z4942 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),Z5609,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2649,Z6909,Z2649,Z2649⟩,⟨Z3758,Z7462,Z3758,Z3758⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z5078 u84 84) u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1701 65),Z5824,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),Z7040,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4059 u90 90),Z7606,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z87,(R Z4282 u90 90),(R (R Z7813 u44 44) u52 52),Z87⟩,⟨(R u93 Z1067 93),(R Z5253 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2131 u107 107),Z6741,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3390,Z7195,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4599 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1223 120),(R Z5404 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R Z6837 u52 52),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩,⟨⟨Z657,(R Z4979 u100 100),Z657,Z657⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5641,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2719,Z6940,Z2719,Z2719⟩,⟨Z3801,Z7501,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5115 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1756 102),Z6006,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7072 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4102,(R Z7633 u28 28),Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4154 u84 84) u107 107),Z7711,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1841 u40 40) u52 52),Z6202,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z3107,Z7110,Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z5301,Z1110,Z1110⟩,⟨(R Z2212 u44 44),Z6764,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3455,(R Z7236 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R Z517 u12 12),Z4714,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,(R Z5464 u107 107),Z1358,Z1358⟩,⟨Z2579,(R Z6867 u52 52),Z2579,Z2579⟩,⟨Z3652,Z7412,Z3652,Z3652⟩⟩,⟨⟨Z702,(R Z5021 u107 107),Z702,Z702⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5694 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u63 Z2836 63),Z6976,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3861,(R Z7542 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4201,(R (R Z7744 u28 28) u44 44),(R u65 Z28 65)⟩,⟨Z938,(R (R Z5196 u90 90) u100 100),Z938,Z938⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6562 u28 28) u52 52),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3317,(R Z7136 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z308 7),Z4450,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5344 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,Z6790,Z2334,Z2334⟩,⟨Z3512,Z7265,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z585 76),Z4924,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,Z5495,Z1384,Z1384⟩,⟨Z2630,Z6892,Z2630,Z2630⟩,⟨Z3715,(R Z7444 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z739 71),(R Z5058 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2936 57),(R Z7005 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3883,(R Z7588 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R Z7772 u44 44),(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5220,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z6721 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,(R Z7167 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),(R Z4554 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5378 u90 90),Z1182,Z1182⟩,⟨(R u48 Z2406 48),(R Z6814 u44 44),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3547,(R Z7297 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z621,(R Z4947 u90 90),Z621,Z621⟩,⟨(R u93 Z1478 93),Z5615,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2658,Z6916,Z2658,Z2658⟩,⟨Z3763,(R Z7470 u44 44),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5083 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u121 Z2962 121),Z7045,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4074 u100 100),Z7612,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4292 u90 90),(R (R Z7828 u44 44) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5269,Z1079,Z1079⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6746 u52 52),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3417,Z7204,Z3417,Z3417⟩⟩,⟨⟨Z446,(R Z4614 u107 107),Z446,Z446⟩,⟨(R u57 Z1245 57),(R Z5413 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7356 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4985,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5663 u100 100) u107 107),Z1553,Z1553⟩,⟨Z2731,Z6947,Z2731,Z2731⟩,⟨Z3808,(R Z7512 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z854 65),(R Z5121 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,Z6030,Z1767,Z1767⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7081,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨Z4114,Z7653,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4166 u84 84),(R Z7727 u44 44),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z5161 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,⟨(R Z3120 u128 128),(R Z7118 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4351,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5314 u90 90),Z1119,Z1119⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6769 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3470,(R Z7244 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z525 76),(R Z4906 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1364 u28 28),Z5469,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2585,(R Z6880 u44 44),Z2585,Z2585⟩,⟨Z3658,(R Z7419 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z707 7),(R Z5027 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5753 u107 107),Z1637,Z1637⟩,⟨(R u63 Z2843 63),Z6983,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3866,(R Z7555 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4207 u100 100),(R Z7748 u28 28),(R u65 Z32 65)⟩,⟨Z954,(R Z5202 u90 90),Z954,Z954⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6638 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),Z4463,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5350 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2345 u125 125),Z6795,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3521,Z7271,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z589 76),Z4929,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨(R Z2637 u52 52),(R Z6897 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,(R (R Z7449 u28 28) u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5064 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R Z5794 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2945 57),(R Z7014 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3899,(R (R Z7593 u28 28) u44 44),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4264 u90 90),(R Z7785 u52 52),(R u65 Z64 65)⟩,⟨(R Z1044 u29 29),Z5239,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),Z6728,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7174,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z395 1),Z4567,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1196,(R (R Z5385 u90 90) u107 107),Z1196,Z1196⟩,⟨(R u63 Z2413 63),Z6818,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3566,(R Z7305 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z635 93),(R Z4954 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1490 93),(R Z5621 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2663,Z6925,Z2663,Z2663⟩,⟨Z3778,(R (R Z7484 u44 44) u52 52),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5090 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,Z5954,Z1732,Z1732⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4083,Z7617,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4296 u90 90),(R (R Z7838 u44 44) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,Z5275,Z1092,Z1092⟩,⟨Z2177,Z6750,Z2177,Z2177⟩,⟨Z3427,(R Z7213 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z467 76),Z4635,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z5435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R Z7379 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z683,(R Z4992 u100 100),Z683,Z683⟩,⟨(R u63 Z1572 63),(R Z5668 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2744 u61 61),Z6953,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3823,(R Z7518 u44 44),Z3823,Z3823⟩⟩,⟨⟨Z866,(R (R Z5128 u84 84) u100 100),Z866,Z866⟩,⟨Z1773,Z6066,Z1773,Z1773⟩,⟨(R u57 Z3033 57),Z7095,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R Z7683 u44 44) u52 52),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4171 u84 84),(R Z7733 u28 28),(R u65 Z20 65)⟩,⟨Z919,(R Z5178 u84 84),Z919,Z919⟩,⟨Z1897,(R Z6410 u28 28),Z1897,Z1897⟩,⟨(R u126 Z3206 126),(R Z7126 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4422 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1127 u118 118),(R Z5319 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2313,Z6781,Z2313,Z2313⟩,⟨Z3498,(R Z7251 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4912 u84 84) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z5476 u107 107),Z1372,Z1372⟩,⟨Z2602,Z6884,Z2602,Z2602⟩,⟨Z3666,Z7427,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),Z5034,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z5759 u107 107),Z1644,Z1644⟩,⟨(R u120 Z2858 120),Z6989,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3875,(R Z7564 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4220 u107 107),(R Z7753 u28 28),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z5209,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6694 u44 44) u52 52),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3327,Z7151,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4480 u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6804 u52 52),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3527,(R Z7276 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z593 76),Z4935,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1393,(R Z5593 u100 100),Z1393,Z1393⟩,⟨Z2645,Z6902,Z2645,Z2645⟩,⟨Z3738,Z7454,Z3738,Z3738⟩⟩,⟨⟨Z758,(R Z5071 u84 84),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5807 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2949 121),(R Z7031 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4050 u84 84),Z7598,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4275 u90 90),(R Z7796 u52 52),(R u65 Z68 65)⟩,⟨Z1056,Z5245,Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z6733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),Z4575,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u56 56),(R Z5392 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6830,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩,⟨⟨Z647,Z4960,Z647,Z647⟩,⟨(R (R u93 Z1498 93) u125 125),Z5628,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2694,Z6933,Z2694,Z2694⟩,⟨Z3784,(R Z7491 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z828 1),(R Z5096 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1743 102),Z5978,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7062,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4090,(R Z7627 u44 44),Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z160,(R Z4306 u90 90),Z160,Z160⟩,⟨Z1099,(R Z5281 u107 107),Z1099,Z1099⟩,⟨Z2186,(R Z6754 u28 28),Z2186,Z2186⟩,⟨Z3443,Z7220,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z479 76),Z4675,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1296,Z5441,Z1296,Z1296⟩,⟨(R u121 Z2544 121),(R Z6852 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,Z7400,Z3633,Z3633⟩⟩,⟨⟨Z687,(R Z4998 u100 100),Z687,Z687⟩,⟨(R u93 Z1582 93),(R (R Z5675 u100 100) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6960,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3833,(R Z7524 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z879,(R (R Z5133 u84 84) u100 100),Z879,Z879⟩,⟨Z1790,Z6118,Z1790,Z1790⟩,⟨(R u121 Z3059 121),Z7100,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4132 u84 84),(R (R Z7693 u28 28) u44 44),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4150 u84 84),Z7706,(R u1 Z6 1)⟩,⟨Z889,(R Z5151 u84 84),Z889,Z889⟩,⟨(R (R Z1817 u103 103) u107 107),Z6146,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7107,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨Z2207,Z6761,Z2207,Z2207⟩,⟨Z3451,(R Z7228 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z509,Z4702,Z509,Z509⟩,⟨Z1341,(R Z5449 u100 100),Z1341,Z1341⟩,⟨Z2556,Z6863,Z2556,Z2556⟩,⟨Z3647,Z7408,Z3647,Z3647⟩⟩,⟨⟨Z699,Z5016,Z699,Z699⟩,⟨Z1614,(R Z5683 u100 100),Z1614,Z1614⟩,⟨(R u62 Z2790 62),(R Z6969 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7530 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4190 u90 90),(R (R Z7739 u28 28) u52 52),(R u65 Z25 65)⟩,⟨Z928,(R Z5188 u84 84),Z928,Z928⟩,⟨(R Z1923 u103 103),Z6502,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7133 u28 28) u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z4439,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1137 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),Z6786,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,Z7257,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z581 76),(R Z4919 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,Z5484,Z1378,Z1378⟩,⟨Z2613,Z6889,Z2613,Z2613⟩,⟨Z3710,Z7437,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z725 7),Z5049,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z5774,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R (R Z6999 u28 28) u52 52),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3880,Z7581,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R (R Z7766 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z973,Z5216,Z973,Z973⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7157,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R Z4498 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5374 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3534,(R Z7290 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4943 u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5611,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2652,Z6910,Z2652,Z2652⟩,⟨Z3759,(R Z7466 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u48 Z778 48),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1703 65),Z5826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),Z7041,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4062,(R Z7608 u44 44),Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z88,(R Z4283 u90 90),(R Z7814 u44 44),Z88⟩,⟨Z1072,(R Z5254 u100 100),Z1072,Z1072⟩,⟨Z2136,Z6742,Z2136,Z2136⟩,⟨Z3412,(R Z7198 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R Z4602 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5406 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64),Z6838,(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64)⟩,⟨Z3609,Z7345,Z3609,Z3609⟩⟩,⟨⟨Z663,Z4981,Z663,Z663⟩,⟨(R u126 Z1541 126),Z5643,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2720,(R Z6942 u44 44),Z2720,Z2720⟩,⟨Z3803,(R Z7502 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z849 65),(R Z5117 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),(R Z6013 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4103,(R Z7644 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4158 u84 84),(R Z7714 u44 44),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5157 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6206,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3117,Z7112,Z3117,Z3117⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4339,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,Z5303,Z1113,Z1113⟩,⟨(R Z2213 u44 44),Z6765,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3456,(R Z7238 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z518 u12 12),Z4715,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1361,Z5465,Z1361,Z1361⟩,⟨(R Z2581 u52 52),Z6868,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3653,(R Z7413 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z703,(R Z5023 u107 107),Z703,Z703⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5696 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2839 63),Z6979,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3862,(R Z7548 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4202,(R Z7745 u28 28),(R u65 Z29 65)⟩,⟨Z940,(R Z5198 u90 90),Z940,Z940⟩,⟨(R u102 Z1955 102),Z6602,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),Z4452,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5346 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R Z6791 u52 52),Z2336,Z2336⟩,⟨Z3515,Z7266,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z586 76),(R Z4925 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1385,Z5497,Z1385,Z1385⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,⟨Z3716,(R Z7445 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z740 71),(R Z5060 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5784,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z7007 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3884,(R Z7589 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4254 u90 90),(R Z7774 u52 52),(R u1 Z45 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5235 u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z6723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R (R Z7168 u44 44) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z387,(R Z4555 u107 107),Z387,Z387⟩,⟨Z1187,(R Z5380 u90 90),Z1187,Z1187⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6815,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3550,Z7299,Z3550,Z3550⟩⟩,⟨⟨(R Z625 u29 29),(R Z4948 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1479 93),(R Z5617 u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2660,Z6918,Z2660,Z2660⟩,⟨Z3764,Z7471,Z3764,Z3764⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5084 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1714,Z5855,Z1714,Z1714⟩,⟨(R u121 Z2963 121),Z7047,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4076 u100 100),(R Z7614 u44 44),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4293 u90 90),(R Z7829 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨(R Z2161 u46 46),Z6747,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3422,(R Z7205 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z459,(R Z4615 u107 107),Z459,Z459⟩,⟨(R u57 Z1250 57),(R Z5431 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2512 57),(R Z6842 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R (R Z7360 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4986,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1558,(R Z5664 u100 100),Z1558,Z1558⟩,⟨Z2735,Z6948,Z2735,Z2735⟩,⟨Z3809,Z7513,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z856 65),(R Z5122 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,Z6034,Z1768,Z1768⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7085 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨Z4115,(R Z7658 u52 52),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4167 u84 84),(R (R Z7728 u44 44) u52 52),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z6334 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3123 u128 128),Z7120,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨(R Z1124 u118 118),(R (R Z5315 u90 90) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2295,Z6773,Z2295,Z2295⟩,⟨Z3471,(R Z7246 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z531,(R Z4908 u84 84),Z531,Z531⟩,⟨(R Z1365 u28 28),Z5471,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2586 u52 52),(R Z6881 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3661,Z7420,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),Z5030,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5755 u107 107),Z1638,Z1638⟩,⟨(R Z2848 u56 56),Z6984,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7561 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4214,(R (R Z7750 u28 28) u44 44),(R u65 Z33 65)⟩,⟨Z958,(R Z5203 u90 90),Z958,Z958⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6646 u52 52),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z324 71),(R Z4474 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5353 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2346 u125 125),(R Z6796 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3522,Z7272,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z590 76),Z4931,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1390,(R Z5588 u100 100),Z1390,Z1390⟩,⟨(R Z2638 u52 52),Z6898,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3733,(R Z7450 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z748 71),(R Z5065 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R Z5802 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2946 57),(R Z7018 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3903 u84 84),(R Z7594 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4266 u90 90) u100 100),(R Z7791 u44 44),(R u65 Z65 65)⟩,⟨Z1046,Z5241,Z1046,Z1046⟩,⟨(R u57 Z2097 57),(R Z6729 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,Z7180,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z396 1),Z4570,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1199,(R (R Z5386 u90 90) u107 107),Z1199,Z1199⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z6819 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3568,Z7307,Z3568,Z3568⟩⟩,⟨⟨(R u93 Z637 93),Z4956,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5623 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2664,(R Z6928 u44 44),Z2664,Z2664⟩,⟨Z3780,(R Z7486 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R Z5092 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u38 38),Z5958,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4086 u107 107),(R Z7619 u44 44),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4298 u90 90),(R (R Z7849 u44 44) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R Z5277 u107 107),Z1095,Z1095⟩,⟨Z2180,Z6751,Z2180,Z2180⟩,⟨Z3428,Z7216,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z470 76),Z4642,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2538 121),(R Z6847 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,(R Z7392 u44 44),Z3619,Z3619⟩⟩,⟨⟨Z684,(R (R Z4993 u100 100) u107 107),Z684,Z684⟩,⟨(R Z1574 u29 29),(R Z5670 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2745 u61 61),(R Z6955 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3824,(R Z7520 u52 52),Z3824,Z3824⟩⟩,⟨⟨Z873,(R (R (R Z5129 u84 84) u100 100) u107 107),Z873,Z873⟩,⟨Z1779,Z6074,Z1779,Z1779⟩,⟨(R u57 Z3034 57),Z7096,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7688 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u84 84),(R Z7734 u28 28),(R u65 Z21 65)⟩,⟨Z921,(R Z5179 u84 84),Z921,Z921⟩,⟨(R u102 Z1902 102),Z6418,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z3209 126),Z7127,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4431,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1128 u118 118),(R Z5321 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6782,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R (R Z7253 u28 28) u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z576 76),(R Z4913 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1373,(R Z5477 u107 107),Z1373,Z1373⟩,⟨(R Z2607 u118 118),Z6885,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3668,(R Z7430 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),Z5042,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5762,Z1649,Z1649⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6990 u52 52),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3876,(R Z7568 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4223,(R (R Z7757 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5210 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,Z7152,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R Z4490 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2384 126),Z6806,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,Z7280,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z594 76),(R Z4937 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),(R Z5594 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2646,Z6903,Z2646,Z2646⟩,⟨Z3739,(R Z7457 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z5073 u84 84) u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u65 Z1695 65),(R Z5809 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2951 121),(R (R Z7032 u44 44) u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4051 u84 84),(R Z7601 u44 44),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4278 u90 90) u107 107),(R Z7801 u52 52),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),(R Z5248 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2119 121),Z6735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z7191,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u56 56),(R Z5393 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6831,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3574,Z7314,Z3574,Z3574⟩⟩,⟨⟨Z652,Z4961,Z652,Z652⟩,⟨(R (R u93 Z1499 93) u125 125),Z5630,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u120 Z2697 120),Z6935,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3786,Z7494,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),(R Z5990 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7064 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4091,(R (R Z7628 u44 44) u52 52),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4307 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1101 u30 30),(R Z5283 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2187,Z6756,Z2187,Z2187⟩,⟨Z3445,(R Z7223 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z481 76),Z4686,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5444 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),Z6853,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7401 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z690,(R Z5000 u100 100),Z690,Z690⟩,⟨(R u93 Z1590 93),(R (R Z5676 u100 100) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3835,(R Z7525 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z881,(R (R Z5134 u84 84) u100 100),Z881,Z881⟩,⟨Z1791,(R Z6130 u28 28),Z1791,Z1791⟩,⟨(R (R Z3069 u107 107) u127 127),Z7101,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4139 u84 84),(R Z7694 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4151 u84 84),(R Z7708 u44 44),(R u1 Z7 1)⟩,⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨Z1822,(R Z6154 u44 44),Z1822,Z1822⟩,⟨Z3105,(R Z7108 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4331,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5298,Z1107,Z1107⟩,⟨Z2209,(R Z6762 u52 52),Z2209,Z2209⟩,⟨Z3452,Z7230,Z3452,Z3452⟩⟩,⟨⟨(R Z514 u12 12),Z4703,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1352,(R Z5450 u100 100),Z1352,Z1352⟩,⟨Z2560,(R Z6865 u44 44),Z2560,Z2560⟩,⟨Z3649,(R Z7409 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z700,Z5017,Z700,Z700⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5685 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6970,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3859,Z7531,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4191 u90 90),(R Z7741 u28 28),(R u65 Z26 65)⟩,⟨Z932,(R Z5193 u90 90),Z932,Z932⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6542 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7134 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4447,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1139 7),(R Z5342 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3509,Z7258,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z582 76),(R Z4921 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1379,Z5486,Z1379,Z1379⟩,⟨Z2625,Z6890,Z2625,Z2625⟩,⟨Z3712,(R Z7440 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z733 71),Z5052,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),Z5775,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7000 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3881,(R Z7584 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R Z7767 u28 28),(R u1 Z42 1)⟩,⟨Z976,Z5217,Z976,Z976⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7161 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R Z4506 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5376 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2402 48),Z6811,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3545,(R Z7292 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z599,(R Z4944 u90 90),Z599,Z599⟩,⟨(R u93 Z1475 93),Z5612,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2656,(R Z6913 u44 44),Z2656,Z2656⟩,⟨Z3760,Z7467,Z3760,Z3760⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5080 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z5830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4063,(R Z7610 u52 52),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4290 u90 90),(R Z7817 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5256 u100 100),Z1076,Z1076⟩,⟨Z2145,(R Z6744 u44 44),Z2145,Z2145⟩,⟨Z3413,(R Z7200 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R Z4603 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5408 u90 90),Z1235,Z1235⟩,⟨(R (R u48 (R (R (R Z2480 u40 40) u44 44) u46 46) 48) u64 64),(R Z6839 u28 28),(R (R u48 (R (R (R Z2480 u40 40) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2480 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨Z3610,(R Z7354 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4982 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z5645,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2722,(R Z6944 u52 52),Z2722,Z2722⟩,⟨Z3805,Z7506,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5118 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z6014 u44 44),Z1758,Z1758⟩,⟨(R u57 Z3021 57),Z7076,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4106,(R Z7649 u28 28),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4159 u84 84),(R Z7716 u52 52),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5159 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6222,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R Z3118 u128 128),Z7115,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4347,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R Z2214 u44 44),Z6766,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3458,Z7240,Z3458,Z3458⟩⟩,⟨⟨Z519,(R Z4904 u84 84),Z519,Z519⟩,⟨(R Z1362 u28 28),Z5467,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2582 u52 52),(R Z6878 u44 44),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3654,Z7415,Z3654,Z3654⟩⟩,⟨⟨Z704,(R Z5024 u107 107),Z704,Z704⟩,⟨Z1633,(R Z5700 u100 100),Z1633,Z1633⟩,⟨(R u63 Z2840 63),(R Z6980 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3863,Z7549,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4203,(R (R Z7746 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z942,(R (R Z5199 u90 90) u107 107),Z942,Z942⟩,⟨(R u102 Z1957 102),(R Z6614 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z315 7),Z4455,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5347 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2342 u125 125),Z6792,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3517,(R Z7268 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z587 76),Z4927,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1386,Z5499,Z1386,Z1386⟩,⟨(R Z2634 u52 52),Z6894,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3718,(R Z7446 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5061 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R Z5790 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2940 57),Z7009,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,(R Z7590 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4262 u90 90),(R Z7778 u44 44),(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5237,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2091 57),Z6724,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,(R Z7170 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),Z4559,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R (R Z5382 u90 90) u107 107),Z1193,Z1193⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6816 u52 52),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3563,Z7300,Z3563,Z3563⟩⟩,⟨⟨(R u93 Z628 93),(R Z4950 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1481 93),(R Z5619 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2661,Z6920,Z2661,Z2661⟩,⟨Z3775,(R Z7472 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5086 u84 84) u90 90),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1720,Z5858,Z1720,Z1720⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7051 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨Z4081,Z7615,Z4081,Z4081⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4294 u90 90),(R Z7830 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5272,Z1088,Z1088⟩,⟨(R (R Z2162 u44 44) u46 46),Z6748,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3424,Z7206,Z3424,Z3424⟩⟩,⟨⟨(R Z461 u12 12),Z4627,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1251 57),Z5433,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2516 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,(R Z7366 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z679,Z4987,Z679,Z679⟩,⟨(R u63 Z1560 63),(R Z5666 u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2740 u61 61),(R Z6949 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3811,Z7514,Z3811,Z3811⟩⟩,⟨⟨Z859,(R Z5123 u84 84),Z859,Z859⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7087,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4123 u84 84),(R Z7665 u52 52),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u84 84),(R Z7729 u44 44),(R u1 Z18 1)⟩,⟨Z917,(R Z5168 u84 84),Z917,Z917⟩,⟨(R Z1894 u38 38),(R Z6362 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7121,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z261,Z4362,Z261,Z261⟩,⟨(R Z1125 u118 118),(R Z5317 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2306,Z6779,Z2306,Z2306⟩,⟨Z3472,(R Z7249 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4909 u84 84) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1366 u28 28),(R Z5473 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2589,Z6882,Z2589,Z2589⟩,⟨Z3663,(R Z7421 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),Z5031,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5756 u107 107),Z1640,Z1640⟩,⟨(R u120 Z2852 120),Z6985,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3873,(R (R Z7562 u44 44) u52 52),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4215,(R Z7751 u28 28),(R u65 Z34 65)⟩,⟨Z961,(R Z5204 u90 90),Z961,Z961⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6658 u44 44),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3324,(R Z7148 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z325 71),(R Z4475 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2347 u125 125),Z6799,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,(R Z7274 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z591 76),Z4932,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1391,(R (R Z5589 u100 100) u107 107),Z1391,Z1391⟩,⟨Z2642,(R Z6899 u52 52),Z2642,Z2642⟩,⟨Z3735,(R (R Z7451 u28 28) u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z5803 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2947 57),(R Z7020 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3939 u107 107),(R (R Z7595 u28 28) u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4267 u90 90) u100 100),(R (R Z7792 u44 44) u52 52),(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),Z5242,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2100 57),Z6730,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7181,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),Z4571,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R (R Z5388 u90 90) u107 107),Z1203,Z1203⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6822,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3569,Z7309,Z3569,Z3569⟩⟩,⟨⟨(R u93 Z641 93),(R Z4957 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5626,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,⟨Z3782,(R Z7488 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5093 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1735 u38 38),Z5962,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7060,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4087 u107 107),(R Z7621 u52 52),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u90 90),(R (R Z7851 u44 44) u52 52),Z141⟩,⟨(R Z1097 u30 30),(R Z5279 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2183,Z6752,Z2183,Z2183⟩,⟨Z3430,(R Z7217 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z473,Z4643,Z473,Z473⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5438,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2541 121),Z6848,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7398,Z3620,Z3620⟩⟩,⟨⟨Z685,(R Z4996 u100 100),Z685,Z685⟩,⟨(R u93 Z1580 93),(R (R Z5672 u100 100) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2761,(R Z6957 u52 52),Z2761,Z2761⟩,⟨Z3825,(R Z7522 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z875,(R (R Z5130 u84 84) u100 100),Z875,Z875⟩,⟨Z1787,Z6078,Z1787,Z1787⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4130 u84 84),(R Z7689 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4176 u84 84),(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨Z922,(R Z5181 u84 84),Z922,Z922⟩,⟨(R u102 Z1903 102),Z6422,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7129 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z290,(R Z4433 u107 107),Z290,Z290⟩,⟨Z1129,(R Z5322 u90 90),Z1129,Z1129⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z577 76),(R Z4915 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1374,(R Z5479 u107 107),Z1374,Z1374⟩,⟨(R Z2608 u118 118),Z6886,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3670,(R Z7432 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),Z5043,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),Z5763,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u104 Z2910 104) 120),(R Z6994 u28 28),(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3877,Z7577,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4229,(R (R Z7763 u28 28) u44 44),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),Z5212,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z6714,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3339,(R Z7154 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4492 u100 100),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u71 Z1169 71),(R (R Z5359 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6807,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3530,(R Z7287 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z595 76),(R Z4939 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1427,(R Z5596 u100 100),Z1427,Z1427⟩,⟨Z2647,Z6904,Z2647,Z2647⟩,⟨Z3741,(R Z7459 u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u48 Z768 48),(R (R Z5075 u84 84) u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1698 65),(R Z5812 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2952 121),(R Z7034 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4055,(R Z7603 u52 52),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4279 u90 90) u107 107),(R Z7806 u52 52),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R (R Z5249 u100 100) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2126 121),Z6737,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z7192 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R Z5395 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),Z6832,(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z653,Z4962,Z653,Z653⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5638,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u120 Z2703 120),(R Z6936 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3787,(R Z7497 u44 44),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z843 65),(R Z5098 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z5994,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7069,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4098,(R Z7629 u44 44),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4319,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1102 u30 30),Z5286,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2188,Z6757,Z2188,Z2188⟩,⟨Z3446,Z7224,Z3446,Z3446⟩⟩,⟨⟨Z484,Z4687,Z484,Z484⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5445 u100 100) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),(R Z6854 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7402,Z3642,Z3642⟩⟩,⟨⟨Z692,(R Z5012 u107 107),Z692,Z692⟩,⟨(R u93 Z1591 93),(R (R Z5678 u100 100) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6963,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3837,(R (R Z7527 u28 28) u44 44),Z3837,Z3837⟩⟩,⟨⟨Z882,(R (R Z5136 u84 84) u100 100),Z882,Z882⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6134,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3071,Z7104,Z3071,Z3071⟩,⟨(R Z4140 u84 84),(R (R Z7695 u28 28) u52 52),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33632 ok33632)
