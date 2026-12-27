import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 87046201075363972919820304) (lf 9150395794262824747036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620231119024) (lf 1053965465221333064) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856929895) (lf 8781397857995132813332) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9740205143286557491204) (lf 98965106819124) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 7084369473998944649260) (lf 11879637129) (lf 11879637129)) (node (lf 5436448837) (lf 5682227753418909384712) (lf 5436448837) (lf 5436448837)) (node (lf 2105533) (lf 747682203089240090) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 117655261069319) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 98961147363380) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 8781415865796572561416) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 104465954029606) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 9150404799263056248856) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 8486511180285328752694) (lf 101717107957911) (lf 101717107957911)) (node (lf 55531981545509) (lf 104463000141836) (lf 55531981545509) (lf 55531981545509)) (lf 3162443))) (node (node (node (lf 1204357) (lf 864774695634010123) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8486367050803601473564) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1053959967663112268) (lf 1613893) (lf 1613893)) (node (lf 1076488969238724782) (lf 8191246162823429537812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 80999653353768227677749252) (lf 1008906381149601846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 94563100852268) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 855765302187819016) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 936838887815544864) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 126452897808486) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8486466143189543338036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1654938) (lf 7453367386077380771848) (lf 1654938) (lf 1654938)) (node (lf 3162411) (lf 936849888971980842) (lf 3162411) (lf 3162411))) (node (node (lf 10404098780955983101962) (lf 1008889885857775640) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639157) (lf 1008911876090298432) (lf 12416639157) (lf 12416639157)) (node (lf 61029808365607) (lf 891813890684928012) (lf 61029808365607) (lf 61029808365607)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 810733698323546123) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 85769423781916) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 8412724221582542372950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 7674584207470803320854) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 9060319304) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 8634040091381441675308) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 7305586267904576503816) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195149) (lf 114361557975072) (lf 3195149) (lf 3195149))) (node (node (lf 10537345173) (lf 8412417942723020161048) (lf 10537345173) (lf 10537345173)) (node (lf 12282405043) (lf 9150639001836842729524) (lf 12282405043) (lf 12282405043)) (node (lf 123710025162959) (lf 828743704692031500) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 7305793455477668479024) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 8486529178191163850776) (lf 103914386186389) (lf 103914386186389)) (node (lf 21072592922) (lf 8634040102376557953088) (lf 21072592922) (lf 21072592922)) (node (lf 127008828350631) (lf 6493929535256949604372) (lf 127008828350631) (lf 127008828350631)) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 819749693805658123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 8634112140179386712092) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477224663142154248) (lf 9150612004428334268512) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16712130743) (lf 891813891356016662) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 117653516156939) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 7084369478396991160372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1613973) (lf 882780298318970888) (lf 1613973) (lf 1613973)) (node (lf 3162391) (lf 828755800930730020) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 9150359763266782461976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 100063074910262) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181475939) (lf 7674521151578461880332) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 8264916049926136627228) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 1116998268758130752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407546245347) (lf 8781343814799604269076) (lf 131407546245347) (lf 131407546245347)) (lf 3506547)))) (node (node (node (node (lf 548869) (lf 9060286475) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 7896026204447548293148) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 1053967664244621384) (lf 5033730115) (lf 5033730115)) (node (lf 62129856897071) (lf 7674638249566820237332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 684626317392527492) (lf 1008905281906409524) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368201) (lf 8264961094718503436332) (lf 1368201) (lf 1368201)) (node (lf 12248998395249496195084) (lf 6493884492663606050824) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 25636552814) (lf 891797393312579610) (lf 25636552814) (lf 25636552814))) (node (node (lf 1204243) (lf 1117010363385823243) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1035926877187407924) (lf 16040452263) (lf 16040452263)) (node (lf 1761433) (lf 7305703361494888349704) (lf 1761433) (lf 1761433)) (node (lf 3326241) (lf 936849888703545382) (lf 3326241) (lf 3326241))) (node (node (lf 1261021641035644936) (lf 8412580072309605793816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391821))) (node (node (node (lf 1335431) (lf 83567984181259) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 85767007830044) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 1035951066443415628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856716849) (lf 6125012669280108625942) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 100063074762763) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1035922479140896812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7674512142180183867400) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 936839987327189024) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 128652189499498) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 8412724202890844700724) (lf 12953460909) (lf 12953460909)) (node (lf 630813) (lf 7674737322161552801800) (lf 630813) (lf 630813)) (node (lf 3309867) (lf 1071961176328224810) (lf 3309867) (lf 3309867))) (node (node (lf 10671579283) (lf 83570400526360) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 105560633049152) (lf 106115288719513) (lf 106115288719513)) (node (lf 13208400242012121219142) (lf 891817189219811340) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 85767007469579) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 8634040082585348653084) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 8634103164865969160278) (lf 127008023044291) (lf 127008023044291)) (node (lf 991351) (lf 7674593214670058078230) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 117656804573256) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 8486511174787770613804) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901283135817486237712) (lf 8781325793804024987656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326221) (lf 111063425695776) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 9150287705672744402968) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 8781541988576371720240) (lf 3522871) (lf 3522871))) (node (node (lf 103364630364308) (lf 8634112137980363456536) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953559213) (lf 8486511185782886891584) (lf 12953559213) (lf 12953559213)) (node (lf 135805189808295) (lf 7674521155976508391444) (lf 135805189808295) (lf 135805189808295)) (lf 3539307))) (node (node (node (lf 319495) (lf 94567060308012) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 9150638988642703196188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 1053965465624068192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117028512710705334) (lf 1071957876451164182) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214731789) (lf 128649974611975) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 8412535051706494795828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 6493992579054663139336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 7305703376888051138596) (lf 3293463) (lf 3293463))) (node (node (lf 100615582834835) (lf 810731500911099928) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163571364) (lf 1026920777310109750) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6913024035) (lf 6125012663782550487052) (lf 6913024035) (lf 6913024035)) (node (lf 3342661) (lf 1071967774337515594) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 774704905331245084) (lf 14966841503) (lf 14966841503)) (node (lf 21475368992) (lf 126450682921032) (lf 21475368992) (lf 21475368992)) (node (lf 131407411962027) (lf 792714901499150356) (lf 131407411962027) (lf 131407411962027)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 9060614155) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 8633895967397272535068) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 126451354222664) (lf 6644359235) (lf 6644359235)) (node (lf 61030076833839) (lf 909828289731313684) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 352267) (lf 1116991672695062580) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 819749697698054188) (lf 12416491657) (lf 12416491657)) (node (lf 6376005711) (lf 5534689829625983565832) (lf 6376005711) (lf 6376005711)) (node (lf 17249018049) (lf 7674611231267590848538) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570207763) (lf 1053965465221333003) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 963869282075770932) (lf 62125695688749) (lf 62125695688749)) (node (lf 2040033) (lf 891813890416492552) (lf 2040033) (lf 2040033)) (node (lf 3260709) (lf 1071961176059789350) (lf 3260709) (lf 3260709))) (node (node (lf 10268893333) (lf 9150449835259330035736) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322647) (lf 8634112154473037873206) (lf 135802505322647) (lf 135802505322647)) (node (lf 125909316706469) (lf 855775198061051916) (lf 125909316706469) (lf 125909316706469)) (lf 3244369))) (node (node (node (lf 1597579) (lf 1026904286984699928) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 1035913683047874588) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1053967664244621388) (lf 1630279) (lf 1630279)) (node (lf 202317723467824) (lf 792716001010778134) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 774698310208405636) (lf 105558217064455) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204361715875) (lf 963864884029259820) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 675614713043927048) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 936842186350477344) (lf 3383707) (lf 3383707))) (node (node (lf 10182728842672787832836) (lf 136347495825419) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864788446912544912) (lf 9150593965840568942644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510338127) (lf 8781587002582412951560) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 882806693846089776) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 8634040080386325397528) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288703129) (lf 1026926274868248640) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007335) (lf 7674728317161321299980) (lf 15504007335) (lf 15504007335)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 1053928081825431559) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 8486511165991677591580) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575865442438) (lf 1035945569556414550) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 974951) (lf 855777397755428886) (lf 974951) (lf 974951))) (node (node (lf 1302667) (lf 125353386082376) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 1026915280557473836) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751184) (lf 7231817306008113594376) (lf 123159329751184) (lf 123159329751184)) (node (lf 3260687) (lf 936856480001851424) (lf 3260687) (lf 3260687))) (node (node (lf 6641530511650192507012) (lf 774702703623634968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347856932) (lf 8633941017687197483062) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510223393) (lf 675616912067182604) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 114361961480272) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 9150638986443679940632) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8486529200181396406336) (lf 12684992669) (lf 12684992669)) (node (lf 2040037) (lf 6125012668180596998164) (lf 2040037) (lf 2040037)) (lf 3408241))) (node (node (node (lf 1368199) (lf 94567329038380) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 810742495758942252) (lf 15503515811) (lf 15503515811)) (node (lf 15772246211) (lf 1053967664647323748) (lf 15772246211) (lf 15772246211)) (node (lf 25233924214) (lf 936853186164686870) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473609) (lf 7516815371) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 864790089602433076) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419007622332438) (lf 828753600028393480) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490073) (lf 936853187104210980) (lf 3490073) (lf 3490073))) (node (node (lf 118209782210711) (lf 8486313005409049673752) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 1116992771199696950) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15369789603) (lf 855768600991186956) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 936856487383924804) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 810733699665920028) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389105) (lf 1008923970718318664) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071986469458493610) (lf 936830091722489876) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 774702701744422923) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 864776895462899740) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 136347495825480) (lf 13624729795) (lf 13624729795)) (node (lf 131407411994831) (lf 936853186030469140) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1400971) (lf 100064618414134) (lf 1400971) (lf 1400971)) (node (lf 1515697) (lf 8412580083304722071596) (lf 1515697) (lf 1515697)) (node (lf 7449731147) (lf 6124985639985762959368) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 1117015860944044043) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672337) (lf 1053941275965358132) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966939803) (lf 1071957875511640072) (lf 14966939803) (lf 14966939803)) (node (lf 3227943) (lf 828759099868315690) (lf 3227943) (lf 3227943))) (node (node (lf 12416393365) (lf 1053925882802536472) (lf 12416393365) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 9150639002936354357302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307497435301) (lf 828759097855049740) (lf 130307497435301) (lf 130307497435301)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 1116976279532273688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 1008892084881031196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630151028807) (lf 1117019159478976588) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 936831191234117654) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 105560632983559) (lf 385041) (lf 385041)) (node (lf 1053936882281627786) (lf 94565516804140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 6493929528659879837704) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260681) (lf 12752191520) (lf 3260681) (lf 3260681))) (node (node (lf 10537312403) (lf 702645109585575960) (lf 10537312403) (lf 10537312403)) (node (lf 450611) (lf 8634112153373526245428) (lf 450611) (lf 450611)) (node (lf 12913153249393488019486) (lf 6051198665889813790732) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375413) (lf 1071957878195994672) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 8486511163792654336024) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 1116998268757835840) (lf 12953526425) (lf 12953526425)) (node (lf 16577781959) (lf 5682272796012252938260) (lf 16577781959) (lf 16577781959)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1117010363386036310) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 7305703369191469744150) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 9060614216) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 9150620983040286703660) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097808) (lf 747672307484590088) (lf 15034097808) (lf 15034097808)) (node (lf 3195157) (lf 1071967769371164704) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 8412490000317058220056) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447603) (lf 1008906378532159542) (lf 103916265447603) (lf 103916265447603)) (node (lf 17248821457) (lf 6493929530858903093260) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 936856486981271620) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 7084324429206577840156) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 8634112159970596012096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630363545429098570) (lf 855768601528057876) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 98960878764039) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 8486313016404165951532) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 1117019159479058534) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105593) (lf 8781532967083465801750) (lf 2105593) (lf 2105593))) (node (node (lf 5436219409) (lf 136348770959436) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8486367063997741006900) (lf 7449468967) (lf 7449468967)) (node (lf 14967038103) (lf 6494019600652427411464) (lf 14967038103) (lf 14967038103)) (node (lf 3277083) (lf 8781541981979301953572) (lf 3277083) (lf 3277083))) (node (node (lf 7896026205551489900678) (lf 819738699897421848) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1396180759362289702) (lf 8634040096878999814198) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15772442819) (lf 738667307118886924) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 7674737355146901635140) (lf 3408201) (lf 3408201))) (node (node (lf 53330676293657) (lf 8412526031313100505116) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118384) (lf 117655261069384) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726061) (lf 7674584206371291693076) (lf 15906726061) (lf 15906726061)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 7084369465202851627036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027620096901296) (lf 123152819290184) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584211051) (lf 828755799856988180) (lf 7584211051) (lf 7584211051))) (node (node (lf 9740205143287027277830) (lf 98961147199499) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450151) (lf 819749695013699628) (lf 1450151) (lf 1450151)) (node (lf 44535388872717) (lf 630578716770140168) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941693) (lf 765696601867157530) (lf 1941693) (lf 1941693))) (node (node (lf 14026940553) (lf 117656804786262) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 963869282075738164) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553853078) (lf 828759097586614280) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 864774696171208728) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 8634085132875273601078) (lf 105015777091751) (lf 105015777091751)) (node (lf 195719848542276) (lf 891789696731185164) (lf 195719848542276) (lf 195719848542276)) (lf 3195211))) (node (node (node (lf 1335429) (lf 83571943997464) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8633941003393546321948) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 117655261069388) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407344681134) (lf 7674755343157132083220) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 81000833945388945089052676) (lf 1008906378532012043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154485291) (lf 963864884029227052) (lf 3154485291) (lf 3154485291)) (node (lf 14027448519) (lf 7231790284410349322248) (lf 14027448519) (lf 14027448519)) (node (lf 3318163) (lf 101166210138144) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 8634040095779488186420) (lf 11879702701) (lf 11879702701)) (node (lf 14899822746) (lf 7674728314962298044424) (lf 14899822746) (lf 14899822746)) (node (lf 3195179) (lf 999900283755282474) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 1026904284635693080) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107974297) (lf 1026926274868215872) (lf 101717107974297) (lf 101717107974297)) (node (lf 56631493189671) (lf 909828289194442764) (lf 56631493189671) (lf 56631493189671)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 810733704162213916) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 1116978477548535836) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 8486511197877514797142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859763) (lf 828753600967917590) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 5100863499) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 963864885774172204) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 7453160220494521352200) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244301) (lf 122058139484192) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190661) (lf 8486204919017992585240) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170915) (lf 1116991671688364084) (lf 12148170915) (lf 12148170915)) (node (lf 14967038159) (lf 855765302456254476) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 7674728336952530599984) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 8634103130781108699160) (lf 103914386186381) (lf 103914386186381)) (node (lf 21072527386) (lf 963875880890449984) (lf 21072527386) (lf 21072527386)) (node (lf 135805726941383) (lf 828744804740546580) (lf 135805726941383) (lf 135805726941383)) (lf 3391851))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1035913683719208988) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477224663142137864) (lf 8634112177562782056544) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577781975) (lf 909828289865531414) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574581133446) (lf 123154362794060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 819754093060210740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1605780) (lf 891787497707929608) (lf 1605780) (lf 1605780)) (node (lf 3211543) (lf 7305676355290286866468) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 6715425574329711493144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 1116992771199664182) (lf 103916265447573) (lf 103916265447573)) (node (lf 6778806339) (lf 8781325796003048243212) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 999907981276201030) (lf 3178821) (lf 3178821))) (node (node (lf 14966579355) (lf 8412490002516081475612) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 117653516157000) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407546245323) (lf 738671705165398036) (lf 131407546245323) (lf 131407546245323)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 117656804573195) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 8264961085922410414108) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 125351842578504) (lf 5570601027) (lf 5570601027)) (node (lf 7584211023) (lf 104465953882132) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 1026919680415924276) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 8412535047308448284716) (lf 12416589989) (lf 12416589989)) (node (lf 1695823) (lf 7231754255613330292744) (lf 1695823) (lf 1695823)) (node (lf 25636552798) (lf 936833390257373210) (lf 25636552798) (lf 25636552798))) (node (node (lf 1543675923) (lf 1026943869403299936) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 1053941275965325364) (lf 16040583343) (lf 16040583343)) (node (lf 16711950551) (lf 7674638242969750470664) (lf 16711950551) (lf 16711950551)) (node (lf 3178789) (lf 999900283486847014) (lf 3178789) (lf 3178789))) (node (node (lf 1261025489527685128) (lf 8486367048604578218008) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848296484) (lf 7305649320498383061004) (lf 195719848296484) (lf 195719848296484)) (lf 3457357))) (node (node (node (lf 1597575) (lf 963853892201398296) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 963856087936204828) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 1053965465221333068) (lf 15369543875) (lf 15369543875)) (node (lf 202317723713616) (lf 828747003898052630) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 95118293049477) (lf 1116992772206690358) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 1053936877918814252) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 8191020976244990836744) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 1071947978161569824) (lf 3482023) (lf 3482023))) (node (node (lf 29138736029715) (lf 1117021358502264843) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 8486511179185817124916) (lf 11879686289) (lf 11879686289)) (node (lf 191321466306588) (lf 8191246156226359771144) (lf 191321466306588) (lf 191321466306588)) (node (lf 3375405) (lf 7674728333653995716650) (lf 3375405) (lf 3375405))) (node (node (lf 711654513434574986) (lf 1116976278525280280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416639129) (lf 1116998268757803072) (lf 12416639129) (lf 12416639129)) (node (lf 13208400242012121219110) (lf 936853185493598220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687))) (node (node (node (lf 4630814725) (lf 963856091224653852) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 963856089681149980) (lf 11611185285) (lf 11611185285)) (node (lf 963883583311200390) (lf 1026938370301657174) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147495) (lf 8781397859094644441110) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 123154362794056) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 8634085127377715462188) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298487312) (lf 693629111553441800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162383) (lf 114361960628256) (lf 3162383) (lf 3162383))) (node (node (lf 10537312389) (lf 6641602569237720039448) (lf 10537312389) (lf 10537312389)) (node (lf 819754100241744018) (lf 8265006136212335362102) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510338129) (lf 7674512144379207122956) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 107764891713604) (lf 3359035) (lf 3359035))) (node (node (lf 103364630364300) (lf 1035911484695953432) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559197) (lf 8634085138372831739968) (lf 12953559197) (lf 12953559197)) (node (lf 9076870067985174806694) (lf 8191029990041315360788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391))) (node (node (node (lf 581639) (lf 963864887317676076) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 1116978477548830748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328513094792527882) (lf 9150639026026098540640) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 882809990636142614) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 128649974611979) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 819754095744565300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65426780905495) (lf 828752500516749320) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326231) (lf 882806693040783396) (lf 3326231) (lf 3326231))) (node (node (lf 118207768879251) (lf 7896017195049270280216) (lf 118207768879251) (lf 118207768879251)) (node (lf 846777897163571348) (lf 1035927976699068470) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 999913478834339920) (lf 3162439) (lf 3162439))) (node (node (lf 35736342749209) (lf 9150359765465805717532) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 128649974612040) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 101165002129428) (lf 131407411765419) (lf 131407411765419)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 136348502523915) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 819740901605031964) (lf 6644097059) (lf 6644097059)) (node (lf 13356277955) (lf 1117019159478976584) (lf 13356277955) (lf 13356277955)) (node (lf 7449960495) (lf 936849887495585812) (lf 7449960495) (lf 7449960495))) (node (node (lf 614411) (lf 1116991671687872523) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 864785691287486508) (lf 1515685) (lf 1515685)) (node (lf 7449747535) (lf 5682263782215928414216) (lf 7449747535) (lf 7449747535)) (node (lf 17248821441) (lf 7305703371390492999706) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 123154362925152) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 1008905279020564532) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843353) (lf 909828288926007304) (lf 1843353) (lf 1843353)) (node (lf 3309861) (lf 7674728331454972461094) (lf 3309861) (lf 3309861))) (node (node (lf 10268893321) (lf 83567984574488) (lf 10268893321) (lf 10268893321)) (node (lf 7010591510958326464662) (lf 1035927977370370102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676933) (lf 7453232280287582666764) (lf 15906676933) (lf 15906676933)) (lf 3260753))) (node (node (node (lf 1335443) (lf 1035911486239457304) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 1053928081825792028) (lf 55528357404677) (lf 55528357404677)) (node (lf 47833655337027) (lf 125351842578508) (lf 47833655337027) (lf 47833655337027)) (node (lf 974947) (lf 101165136347158) (lf 974947) (lf 974947))) (node (node (lf 774704907479523466) (lf 105558217064459) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 783720904639398026) (lf 1008900880974053420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 6051207670890045292552) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 1071950177184858144) (lf 3178761) (lf 3178761))) (node (node (lf 10182836931262867980292) (lf 136348770959472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 8634103146174271488052) (lf 1466419) (lf 1466419)) (node (lf 6510338079) (lf 5534689831825006821388) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 891813893100847152) (lf 3211569) (lf 3211569))) (node (node (lf 2214830107) (lf 963853890657894424) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184565) (lf 1035933474257207360) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577847527) (lf 7674737324360576057356) (lf 16577847527) (lf 16577847527)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 85771236016156) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 8634085118581622439964) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 9150621006130030886998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974935) (lf 7305676347593705472022) (lf 974935) (lf 974935))) (node (node (lf 1433739) (lf 125353654517832) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 9150611975841031946284) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027440272) (lf 7305604282303086018568) (lf 14027440272) (lf 14027440272)) (node (lf 3293455) (lf 999906875724562464) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 774702703892070424) (lf 1237015) (lf 1237015)) (node (lf 169328347856916) (lf 864791191529979958) (lf 169328347856916) (lf 169328347856916)) (node (lf 1585320401457250336) (lf 6051207673089068548108) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 130854635896942) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 1116976278525575192) (lf 2214846491) (lf 2214846491)) (node (lf 864795044384964764) (lf 8634103152771341254720) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16644882660) (lf 6272586620770541846548) (lf 16644882660) (lf 16644882660)) (lf 3441009))) (node (node (node (lf 1630343) (lf 1116987274648551468) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 810742496027377708) (lf 12282355879) (lf 12282355879)) (node (lf 1053955576127045770) (lf 9150639028225121796196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3080313) (lf 7305793441184017317910) (lf 3080313) (lf 3080313))) (node (node (lf 5435957257) (lf 136347495530503) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248573974) (lf 7231871349203642138632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162395) (lf 1071961175925571620) (lf 3162395) (lf 3162395))) (node (node (lf 6715326495144419672198) (lf 8633886957998994522136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 936857586895552582) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 810733699934355484) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 1026938369496236104) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062978719843958954) (lf 6493992585651732906004) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731499300257799) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 7896071240443822080028) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 1008923970718318668) (lf 15235342531) (lf 15235342531)) (node (lf 131407411994799) (lf 7305793440084505690132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1663115) (lf 100064618446902) (lf 1663115) (lf 1663115)) (node (lf 1450121) (lf 8486367059599694495788) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 6272559592575707807752) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 936853186433122330) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1117015862219309152) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 98963563315252) (lf 62126769446929) (lf 62126769446929)) (node (lf 1818826) (lf 882809989696618504) (lf 1818826) (lf 1818826)) (node (lf 3260711) (lf 7305703380186586021930) (lf 3260711) (lf 3260711))) (node (node (lf 12416393353) (lf 83570400493592) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651826838) (lf 1116992771199991862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1062975421309026468) (lf 7305703363693911605260) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490135))) (node (node (node (lf 872488965) (lf 1116976278524854283) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1026906483658948636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 128650377510988) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 6272631657866327261206) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 105560632983563) (lf 647185) (lf 647185)) (node (lf 1053937981793255562) (lf 1116987273641558060) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434569) (lf 828744803935240200) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293449) (lf 107764488110112) (lf 3293449) (lf 3293449))) (node (node (lf 12147925139) (lf 702645109854011416) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 1035926877858742324) (lf 3691405347) (lf 3691405347)) (node (lf 15101321431) (lf 6124985642184786214924) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 891817191635730480) (lf 3391797) (lf 3391797))) (node (node (lf 2214830101) (lf 8634085116382599184408) (lf 2214830101) (lf 2214830101)) (node (lf 16711688377) (lf 8265105220901695832128) (lf 16711688377) (lf 16711688377)) (node (lf 15503777959) (lf 6051207677487115059220) (lf 15503777959) (lf 15503777959)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 810742494416699399) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8634103132980131954716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 8486529217773582450784) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 7674638250666331865110) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 136348502523976) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1053936878321745964) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 792708304429383688) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 1071971067906097184) (lf 3227925) (lf 3227925))) (node (node (lf 47830836387863) (lf 8486276976612030644248) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740181) (lf 1026920777310076982) (lf 101716973740181) (lf 101716973740181)) (node (lf 140752589668560) (lf 828744804203675660) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440961) (lf 999906881764573252) (lf 3440961) (lf 3440961))) (node (node (lf 6375596059) (lf 774704902646890524) (lf 6375596059) (lf 6375596059)) (node (lf 105565935550638) (lf 1035933474928508992) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098538) (lf 7305604288900155785236) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 98965106786356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 8633886968994110799916) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 1117021358502314090) (lf 5167996997) (lf 5167996997)) (node (lf 17249018041) (lf 7674737329858134196246) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940489) (lf 1008923973335646294) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8633941016587685855284) (lf 11879702699) (lf 11879702699)) (node (lf 16577650887) (lf 7231889363602151653384) (lf 16577650887) (lf 16577650887)) (node (lf 3293467) (lf 828755801064947750) (lf 3293467) (lf 3293467))) (node (node (lf 7896026205551422750854) (lf 819738700165857304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396180759362289686) (lf 963870383332311094) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15772442787) (lf 747674506507845644) (lf 15772442787) (lf 15772442787)) (node (lf 3424585) (lf 8191246189211708604484) (lf 3424585) (lf 3424585))) (node (node (lf 87045020344130017658339344) (lf 8486313007608072929308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595545776) (lf 1117010363385823304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 828753600833699860) (lf 15906676909) (lf 15906676909)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 83571943604235) (lf 155653) (lf 155653)) (node (lf 87046201075363972785569808) (lf 819740898920677404) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1597507) (lf 1117015860944044104) (lf 1597507) (lf 1597507)) (node (lf 7584211047) (lf 828759098391920660) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731907717) (lf 1008905281637974068) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 819749695282135084) (lf 12416508041) (lf 12416508041)) (node (lf 5436448781) (lf 6051162634893771505672) (lf 5436448781) (lf 5436448781)) (node (lf 17181802684) (lf 101165404782618) (lf 17181802684) (lf 17181802684))) (node (node (lf 14027202705) (lf 117655261069323) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 1008905279020531764) (lf 16040452267) (lf 16040452267)) (node (lf 1843415) (lf 855780695350837256) (lf 1843415) (lf 1843415)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 18143619751945) (lf 864774696439644184) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 1008906379606097974) (lf 105015777091735) (lf 105015777091735)) (node (lf 195719848542244) (lf 936825693675978764) (lf 195719848542244) (lf 195719848542244)) (lf 3244363))) (node (node (node (lf 1597573) (lf 83572212432920) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 864776897878818844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1117010363385823308) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407076245678) (lf 8191291198819703324692) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 1053942377691824182) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7181017131) (lf 1008900880974020652) (lf 7181017131) (lf 7181017131)) (node (lf 14966989007) (lf 7305577260705321746440) (lf 14966989007) (lf 14966989007)) (node (lf 3326211) (lf 104464745021472) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 1117019159478976523) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 963869283820683316) (lf 106114751783085) (lf 106114751783085)) (node (lf 794701) (lf 8191237149027105013768) (lf 794701) (lf 794701)) (node (lf 3244331) (lf 1071957877793341482) (lf 3244331) (lf 3244331))) (node (node (lf 10671595675) (lf 1035911484024651800) (lf 10671595675) (lf 10671595675)) (node (lf 136901614297269) (lf 1035933474257174592) (lf 136901614297269) (lf 136901614297269)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231)) (lf 3244383))) (node (node (node (lf 2483134469) (lf 819740903148535836) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8412679153700431380508) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 9150593984532266614870) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16510632114) (lf 855775198732140566) (lf 16510632114) (lf 16510632114))) (node (node (lf 81605370723245044590002182) (lf 9328754760) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 9150548925446248644652) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 7674521149379438624776) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260685) (lf 130854232637472) (lf 3260685) (lf 3260685))) (node (node (lf 10268876933) (lf 8633778871607937433624) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 864791188845625398) (lf 12148170899) (lf 12148170899)) (node (lf 14967038111) (lf 7231790286609372577804) (lf 14967038111) (lf 14967038111)) (node (lf 3408183) (lf 8191237171017337569328) (lf 3408183) (lf 3408183))) (node (node (lf 103914386137229) (lf 1026904285441196056) (lf 103914386137229) (lf 103914386137229)) (node (lf 172626681348122) (lf 9150548936441364922432) (lf 172626681348122) (lf 172626681348122)) (node (lf 135805726941351) (lf 7305586274501646270484) (lf 135805726941351) (lf 135805726941351)) (lf 3441003))) (node (node (node (lf 73735) (lf 94562832187399) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 9150620974244193681436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1035951067114553440) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 936849887629803542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 123151745384459) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 819754093328646196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 936823494652723208) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 7674611236765148987428) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279848181766) (lf 7084360455804573614104) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 963870381587398710) (lf 101716973625493) (lf 101716973625493)) (node (lf 6778806307) (lf 693631310576697356) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 1071965575314260038) (lf 3195205) (lf 3195205))) (node (node (lf 12819095703) (lf 8486276978811053899804) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 123151745384520) (lf 1581121) (lf 1581121)) (node (lf 130307900137643) (lf 747678904554356756) (lf 130307900137643) (lf 130307900137643)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 123154362793995) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 8412535038512355262492) (lf 6644080675) (lf 6644080675)) (node (lf 5033746499) (lf 1117018059967332424) (lf 5033746499) (lf 5033746499)) (node (lf 7584210991) (lf 882806691967041556) (lf 7584210991) (lf 7584210991))) (node (node (lf 106507) (lf 1053941275965161479) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 8486322023603420708908) (lf 11879620745) (lf 11879620745)) (node (lf 5436465227) (lf 7305541231908302716936) (lf 5436465227) (lf 5436465227)) (node (lf 25636487262) (lf 828752501724708890) (lf 25636487262) (lf 25636487262))) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 98963563282484) (lf 1450033) (lf 1450033)) (node (lf 15101255833) (lf 104465953783816) (lf 15101255833) (lf 15101255833)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527668744) (lf 8633941001194523066392) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642742935) (lf 1026920778115612726) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789637) (lf 7674584201973245181964) (lf 15369789637) (lf 15369789637)) (lf 3178833))) (node (node (node (lf 1204363) (lf 1008889888475185176) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 1008892084880998428) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543813) (lf 123152819290188) (lf 15369543813) (lf 15369543813)) (node (lf 202317723713584) (lf 855768601662275606) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 6346382602072256233604) (lf 1116992771199516683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 94565516771372) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 8781316786604770230280) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 891806189405683744) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 1117021359777448042) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 8634085131775761973300) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7674755355251759988778) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 963875879145537600) (lf 16711622839) (lf 16711622839)) (node (lf 16040911075) (lf 999903580276899852) (lf 16040911075) (lf 16040911075)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 1008892087766876188) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 9150548916650155622428) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 9150611998930776129622) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147479) (lf 6494019608349008805910) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 123151745351691) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 1008900882047959084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 828747002958528520) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211535) (lf 130854635290656) (lf 3211535) (lf 3211535))) (node (node (lf 12147990677) (lf 6715389545532692463640) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8412580088802280210486) (lf 1482805) (lf 1482805)) (node (lf 6510338081) (lf 8191020978444014092300) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 108864403341382) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 9150620972045170425880) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 1008911877164236864) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 8781325800401094754324) (lf 1892581) (lf 1892581)) (lf 3309935))) (node (node (node (lf 1122439) (lf 963864884028997643) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 6715425585324827770924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 1117015860944175200) (lf 13893198019) (lf 13893198019)) (node (lf 25233924214) (lf 891817189890899990) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 128652189450316) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 7231862342004387381256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408153) (lf 891813892295540772) (lf 3408153) (lf 3408153))) (node (node (lf 100615985504407) (lf 8264952076524132401176) (lf 100615985504407) (lf 100615985504407)) (node (lf 828761849185206420) (lf 1053942375476985910) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15772459235) (lf 6493947545257412608012) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 1071971072872398928) (lf 3211591) (lf 3211591))) (node (node (lf 18143888220177) (lf 6715425576528734748700) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691421881) (lf 7516815432) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071986469458690250) (lf 104463537012756) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 702645113813434392) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 128650377510984) (lf 13624713411) (lf 13624713411)) (node (lf 7449927727) (lf 1071957876316946452) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155211) (lf 1116991672963498036) (lf 1155211) (lf 1155211)) (node (lf 1351817) (lf 864785691555921964) (lf 1351817) (lf 1351817)) (node (lf 5302214727) (lf 666607513789169672) (lf 5302214727) (lf 5302214727)) (node (lf 141303889002688) (lf 891813891624452122) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3422740499) (lf 123152819290123) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605713) (lf 1026919677798481972) (lf 35737416605713) (lf 35737416605713)) (node (lf 2039961) (lf 936849886690279432) (lf 2039961) (lf 2039961)) (node (lf 3162407) (lf 8191237165519779430438) (lf 3162407) (lf 3162407))) (node (node (lf 12416393367) (lf 1008889885857742872) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 9150620988537844842550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906676901) (lf 828755799320117260) (lf 15906676901) (lf 15906676901)) (lf 3342673))) (node (node (node (lf 1597587) (lf 83571944325144) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 85769423749148) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 1117018059967332428) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 104463671230486) (lf 974899) (lf 974899))) (node (node (lf 774704907278172292) (lf 963875882433953856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 1026915279751970860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 6124994647185017716744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211529) (lf 101166881308704) (lf 3211529) (lf 3211529))) (node (node (lf 10268876947) (lf 6346382606463792283672) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 1026919678603984948) (lf 3691421747) (lf 3691421747)) (node (lf 6376054863) (lf 5682263784414951669772) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 936849889374634032) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 9150548914451132366872) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1053947873035124800) (lf 12416622745) (lf 12416622745)) (node (lf 16040911047) (lf 8781541968785162420236) (lf 16040911047) (lf 16040911047)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 1008892085954936860) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 1053959968065929302) (lf 44535120453701) (lf 44535120453701)) (node (lf 974903) (lf 8781415873493153955862) (lf 974903) (lf 974903))) (node (node (lf 1695883) (lf 126452897726536) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 8634112148975479734316) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751184) (lf 7674539163777948139528) (lf 123159329751184) (lf 123159329751184)) (node (lf 3326223) (lf 1071964470836232224) (lf 3326223) (lf 3326223))) (node (node (lf 30238247673875) (lf 7895981166252251250712) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 9150449851752004452406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321425) (lf 6124994649384040972300) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 6641602571436743295004) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 1026926275673751616) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925227) (lf 6493947549655459119124) (lf 1925227) (lf 1925227)) (lf 3457393))) (node (node (node (lf 1122313) (lf 1116987273641295883) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 8264952087519248678956) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 1117018059967430756) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018103) (lf 7674728322658879438870) (lf 17249018103) (lf 17249018103))) (node (node (lf 3288604689) (lf 136348502523980) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8265006135112823734324) (lf 3154468903) (lf 3154468903)) (node (lf 14967038151) (lf 7305658325498614562824) (lf 14967038151) (lf 14967038151)) (node (lf 3195163) (lf 7674728330355460833316) (lf 3195163) (lf 3195163))) (node (node (lf 7895918115861830975622) (lf 810731503327019032) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 8412679167994082541622) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504007363) (lf 7674539165976971395084) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 936859785918808138) (lf 3342663) (lf 3342663))) (node (node (lf 35736342700049) (lf 7896017197248293535772) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557171377) (lf 1035945568885194824) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071985919098699946) (lf 828752501322055700) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 810731504870522904) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1026938369496236108) (lf 15235375299) (lf 15235375299)) (node (lf 131407344877774) (lf 7674728321559367811092) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1155085) (lf 100060658843659) (lf 1155085) (lf 1155085)) (node (lf 1515657) (lf 864785693971841068) (lf 1515657) (lf 1515657)) (node (lf 7449731143) (lf 6493920521460625080328) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 101166075904032) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 1116991671688069172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1818778) (lf 891817188951375880) (lf 1818778) (lf 1818778)) (node (lf 3309863) (lf 891813892698193962) (lf 3309863) (lf 3309863))) (node (node (lf 828746454143238280) (lf 1116976278525247512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 105558217130048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455)) (lf 3178845))) (node (node (node (lf 1409359877) (lf 1116976279800709144) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608644) (lf 1035913683047907356) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630687883331) (lf 1117021358502264908) (lf 56630687883331) (lf 56630687883331)) (node (lf 1666396739890462770) (lf 6493992586751244533782) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647179) (lf 1116998268757737483) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 8412679162496524402732) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 855766401699463176) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326217) (lf 108863999754272) (lf 3326217) (lf 3326217))) (node (node (lf 86321931657349) (lf 7895909108658213191704) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691405331) (lf 9150620987438333214772) (lf 3691405331) (lf 3691405331)) (node (lf 15101321423) (lf 6272559594774731063308) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 936853187909517360) (lf 3424565) (lf 3424565))) (node (node (lf 2214830093) (lf 1008889886931681304) (lf 2214830093) (lf 2214830093)) (node (lf 9150449853405433594008) (lf 8412679173491640680512) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 131407143526599) (lf 6124994653782087483412) (lf 131407143526599) (lf 131407143526599)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1026906484464451612) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154308) (lf 8634103170363527299168) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16712130791) (lf 104465953898518) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 136348770959432) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 9150638997438796218412) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 101164196823048) (lf 5839151123) (lf 5839151123)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 47832447000599) (lf 8633850929201975492632) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996995749) (lf 1035927976699035702) (lf 103915996995749) (lf 103915996995749)) (node (lf 1859683) (lf 855766401967898636) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 1071964475802632260) (lf 3473729) (lf 3473729))) (node (node (lf 6375596055) (lf 774704902915325980) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550622) (lf 9150620994035402981440) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630363545428901930) (lf 7674539170375017906196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 98965375221812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368229) (lf 810742498443296812) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039993) (lf 8191246163922941165590) (lf 2039993) (lf 2039993))) (node (node (lf 11879456909) (lf 1008923970718318603) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 864790092018352180) (lf 12819243183) (lf 12819243183)) (node (lf 14430036119) (lf 7305676339897124077576) (lf 14430036119) (lf 14430036119)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235))) (node (node (lf 1253401) (lf 8633895965198249279512) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 9150548930943806783542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8634112179769926238370) (lf 765688905285763084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 8781587035567761784900) (lf 3457353) (lf 3457353))) (node (node (lf 87046200935750735069642768) (lf 8633886960198017777692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231151800) (lf 1026943867054456904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307833233580) (lf 7305658332095684329492) (lf 130307833233580) (lf 130307833233580)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 85770966892555) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 819740899189112860) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1035953265466703944) (lf 4765294659) (lf 4765294659)) (node (lf 62129856897103) (lf 7305703368091958116372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268844169) (lf 1008905279020367883) (lf 10268844169) (lf 10268844169)) (node (lf 1515687) (lf 7896026213243641315372) (lf 1515687) (lf 1515687)) (node (lf 5167947789) (lf 6272523563778688778248) (lf 5167947789) (lf 5167947789)) (node (lf 210014640652382) (lf 104463939665946) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 936845489248239752) (lf 1117010364392734806) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819226791) (lf 1026919677798449204) (lf 12819226791) (lf 12819226791)) (node (lf 2040023) (lf 7231916385199915925512) (lf 2040023) (lf 2040023)) (node (lf 3293473) (lf 909828290939273254) (lf 3293473) (lf 3293473))) (node (node (lf 1261025489527685140) (lf 7896071238244798824472) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802505339063) (lf 9150593966940080570422) (lf 135802505339063) (lf 135802505339063)) (node (lf 1603336999258325028) (lf 1071933684510359564) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342667))) (node (node (node (lf 1204359) (lf 83571944030232) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 55530236715013) (lf 1026943867054456908) (lf 55530236715013) (lf 55530236715013)) (node (lf 1076488969238724782) (lf 8781587009179482718228) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017453136398098442) (lf 100064618741814) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7181033515) (lf 1026915279751938092) (lf 7181033515) (lf 7181033515)) (node (lf 16040730831) (lf 7453151213295266594824) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 891803990382395424) (lf 3350935) (lf 3350935))) (node (node (lf 801725406134829203) (lf 1117019160754192486) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12953460911) (lf 9150548929844295155764) (lf 12953460911) (lf 12953460911)) (node (lf 794653) (lf 8781532959386884407304) (lf 794653) (lf 794653)) (node (lf 3260715) (lf 999903582290165802) (lf 3260715) (lf 3260715))) (node (node (lf 10537361555) (lf 1053925882802569240) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 1053947873035092032) (lf 12953526455) (lf 12953526455)) (node (lf 65427854647335) (lf 1071957875780075532) (lf 65427854647335) (lf 65427854647335)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 85770967253020) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 8486466129995403804700) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 8486529212276024311894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 117653516124167) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 8412724198492798189612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553310987325458780586000) (lf 8191029983444245594120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293453) (lf 108864402407456) (lf 3293453) (lf 3293453))) (node (node (lf 12147957909) (lf 702645112269930520) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 864791189114060854) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926440472734) (lf 7305577262904345001996) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 7674737344151785357360) (lf 3424567) (lf 3424567))) (node (node (lf 86321998758028) (lf 9150611964845915668504) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953559221) (lf 8412724209487914467392) (lf 12953559221) (lf 12953559221)) (node (lf 131407143297191) (lf 7453160227091591118868) (lf 131407143297191) (lf 131407143297191)) (lf 3457387))) (node (node (node (lf 188423) (lf 94567328710700) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 1053928082228723740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 9150621011627589025888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577650871) (lf 999900282413105174) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140957193) (lf 126450682920971) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 8264961099116549947444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 47834326425623) (lf 6272631650169745866760) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 810731500642664472) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 1008906378532192310) (lf 103915996881045) (lf 103915996881045)) (node (lf 7181492323) (lf 6051225687487578062860) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 936859785516154954) (lf 3227973) (lf 3227973))) (node (node (lf 14966579351) (lf 8633850931400998748188) (lf 14966579351) (lf 14966579351)) (node (lf 21475369008) (lf 125351037075528) (lf 21475369008) (lf 21475369008)) (node (lf 131407411962059) (lf 765693303332274196) (lf 131407411962059) (lf 131407411962059)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 126452897726475) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8486322014807327686684) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 1053968763756265544) (lf 5570617411) (lf 5570617411)) (node (lf 7449960551) (lf 891813891221798932) (lf 7449960551) (lf 7449960551))) (node (node (lf 221195) (lf 1053941275965161483) (lf 221195) (lf 221195)) (node (lf 1450149) (lf 8633895976193365557292) (lf 1450149) (lf 1450149)) (node (lf 5436465223) (lf 7674476113383164837896) (lf 5436465223) (lf 5436465223)) (node (lf 17249018081) (lf 828753601236353050) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422724115) (lf 1035951066443415563) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622125) (lf 1116991671688036404) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868569) (lf 882806691161735176) (lf 16711868569) (lf 16711868569)) (node (lf 3227941) (lf 936853187238428710) (lf 3227941) (lf 3227941))) (node (node (lf 101715094462613) (lf 864774698855563288) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 9150611981338590085174) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789605) (lf 828753600296828940) (lf 15369789605) (lf 15369789605)) (lf 3211601))) (node (node (node (lf 1335435) (lf 1008889885857349643) (lf 1335435) (lf 1335435)) (node (lf 29140078338053) (lf 1026906483658915868) (lf 29140078338053) (lf 29140078338053)) (node (lf 125357547602052) (lf 1117015860944044108) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657386792661942320) (lf 747680004065984534) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 702640716170477700) (lf 105562176553024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 1116987273641525292) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 5682272789415183171592) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 909820588183601184) (lf 3547567) (lf 3547567))) (node (node (lf 83417800140907063963435012) (lf 136347495825415) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460881) (lf 1008905280094470196) (lf 12953460881) (lf 12953460881)) (node (lf 6510338135) (lf 8191291192222633558024) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 104465954111536) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 8486466127796380549144) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 1008911876090331200) (lf 12953526453) (lf 12953526453)) (node (lf 15504007367) (lf 1071961174314958860) (lf 15504007367) (lf 15504007367)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1026906486276390940) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 8412724189696705167388) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 8634112172065223917654) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147447) (lf 828755799991205910) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 123154631229512) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097870) (lf 855768600722751496) (lf 15034097870) (lf 15034097870)) (node (lf 3244303) (lf 891820483057057824) (lf 3244303) (lf 3244303))) (node (node (lf 12147925125) (lf 7084324427007554584600) (lf 12147925125) (lf 12147925125)) (node (lf 29140480991253) (lf 8486367065097252634678) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 111063426596938) (lf 3440955) (lf 3440955))) (node (node (lf 103364630315148) (lf 1053925883205468184) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058205) (lf 9150593972437638709312) (lf 12685058205) (lf 12685058205)) (node (lf 2040039) (lf 6051225691885624573972) (lf 2040039) (lf 2040039)) (lf 3375473))) (node (node (node (lf 1237127) (lf 1008900880973791243) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 7084360466799689891884) (lf 12282290339) (lf 12282290339)) (node (lf 15772278987) (lf 9150621013826612281444) (lf 15772278987) (lf 15772278987)) (node (lf 25233924214) (lf 909831588400414742) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731785) (lf 9060614220) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 864790089333997620) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672278) (lf 7674584199774221926408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424537) (lf 936849888569327652) (lf 3424537) (lf 3424537))) (node (node (lf 118209782145171) (lf 8412526029114077249560) (lf 118209782145171) (lf 118209782145171)) (node (lf 846776247694688404) (lf 100063074943030) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15369789635) (lf 828747003226963980) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 891820491110137924) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 7084360458003596869660) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421873) (lf 136347495530568) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071986469458690218) (lf 891794094777696276) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 774702707851493400) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 864776895194464284) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1117021358502264904) (lf 15235326147) (lf 15235326147)) (node (lf 110620845065368920025317422) (lf 891817189756682260) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 864791188308672523) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 7896071249239915102252) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 6051198663690790535176) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 909828290133966874) (lf 3162371) (lf 3162371))) (node (node (lf 5570224147) (lf 1117015861950873696) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 1035926877187440692) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354475983000) (lf 999900281473581064) (lf 136354475983000) (lf 136354475983000)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559))) (node (node (lf 10268876937) (lf 1035911484024619032) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925142) (lf 1053942375879884854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369543845) (lf 7305676342096147333132) (lf 15369543845) (lf 15369543845)) (lf 3162451))) (node (node (node (lf 1597603) (lf 83570400100363) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1116978477548503068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834058006599) (lf 1053968763756265548) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 891795194289324054) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 1008911876090232843) (lf 253969) (lf 253969)) (node (lf 1053937981860438154) (lf 1035922479140929580) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1712209) (lf 6272568599774962565128) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 891809487940616224) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 6641530511643681980440) (lf 99516339626131) (lf 99516339626131)) (node (lf 434227) (lf 9150611980239078457396) (lf 434227) (lf 434227)) (node (lf 6376054815) (lf 666609712812425228) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 999900284157935664) (lf 3309873) (lf 3309873))) (node (node (lf 1946378261) (lf 8412724187497681911832) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 105560633081920) (lf 16711622837) (lf 16711622837)) (node (lf 16040911015) (lf 8191291194421656813580) (lf 16040911015) (lf 16040911015)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 9150639020528540401750) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 828759098526138390) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 128651921014856) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 1035922479812231212) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159329751184) (lf 738665108095631368) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178773) (lf 936857579513495584) (lf 3178773) (lf 3178773))) (node (node (lf 47830433718291) (lf 8264916047727113371672) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347742228) (lf 100060658991158) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821471) (lf 6272568601973985820684) (lf 17248821471) (lf 17248821471)) (node (lf 3375425) (lf 909834889216999492) (lf 3375425) (lf 3375425))) (node (node (lf 6375612447) (lf 6715389547731715719196) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 9150611986836148224064) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076604459) (lf 828747003763834900) (lf 61030076604459) (lf 61030076604459)) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 1116987274916986924) (lf 40133852209157) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 8412526040109193527340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 9150639029324633423974) (lf 5436448843) (lf 5436448843)) (node (lf 2040055) (lf 8191237156723686408214) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 136347495530507) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 8412580087702768582708) (lf 7449468971) (lf 7449468971)) (node (lf 16577716439) (lf 7674593206973476683784) (lf 16577716439) (lf 16577716439)) (node (lf 3244315) (lf 7674737337554715590692) (lf 3244315) (lf 3244315))) (node (node (lf 7896026202252887867526) (lf 9150395792063801491480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 8486466144289054965814) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (node (lf 3375433) (lf 1071971073275052112) (lf 3375433) (lf 3375433))) (node (node (lf 53328528744465) (lf 8264952078723155656732) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197695665) (lf 1053959967663112264) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726117) (lf 7305649324896429572116) (lf 15906726117) (lf 15906726117)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 810731499300257803) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 8412580074508629049372) (lf 15235080355) (lf 15235080355)) (node (lf 1017924579749298371) (lf 1035945568885194828) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 131407344877742) (lf 7674737328758622568468) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42334217805837) (lf 963870384875814966) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 9150449846254446313516) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 828743704423596040) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 104464610787360) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1117018059967332363) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8412679166894570913844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14899822746) (lf 936853185225162760) (lf 14899822746) (lf 14899822746)) (node (lf 3326247) (lf 909828291207708714) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 963853888912982040) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 963875879145504832) (lf 106115288719541) (lf 106115288719541)) (node (lf 61029808365639) (lf 882806691430170636) (lf 61029808365639) (lf 61029808365639)) (lf 3277149))) (node (node (node (lf 2483101701) (lf 810733698323546119) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 1053928081825824796) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 136347495825484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 828752501456273430) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 1116998270033264704) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 8486466138791496826924) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 7231799291609604079624) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178765) (lf 111063023042592) (lf 3178765) (lf 3178765))) (node (node (lf 99516339658901) (lf 8264843990133075312664) (lf 99516339658901) (lf 99516339658901)) (node (lf 417827) (lf 1053941276368257076) (lf 417827) (lf 417827)) (node (lf 15101321375) (lf 6493920523659648335884) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 1071961176730878000) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 9150593950447406153752) (lf 86322065875085) (lf 86322065875085)) (node (lf 21072592938) (lf 8486466149786613104704) (lf 21072592938) (lf 21072592938)) (node (lf 131407143526567) (lf 6272568606372032331796) (lf 131407143526567) (lf 131407143526567)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 819749693805658119) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 9150611967044938924060) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477220814650114056) (lf 1026943867859796064) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712130775) (lf 882806692101259286) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695903) (lf 117656804573260) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 1116987273641852972) (lf 130303739076749) (lf 130303739076749)) (node (lf 1522263958621798418) (lf 104462731706376) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3293461) (lf 7674593222366639472676) (lf 3293461) (lf 3293461))) (node (node (lf 47832446984211) (lf 774702706307989528) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995733) (lf 1053942375476953142) (lf 103915996995733) (lf 103915996995733)) (node (lf 6913040483) (lf 7305586270103599759372) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 909835988728627270) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 7895981168451274506268) (lf 10671579287) (lf 10671579287)) (node (lf 105565935485086) (lf 9150639008433912496192) (lf 105565935485086) (lf 105565935485086)) (node (lf 1630361895557480490) (lf 8191048004439824875540) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 98961147199495) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 9150395803058917769260) (lf 12416589991) (lf 12416589991)) (node (lf 5167996941) (lf 5534653800828964536328) (lf 5167996941) (lf 5167996941)) (node (lf 2105581) (lf 738675003700281370) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 1035945571368353878) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 9150449850652492824628) (lf 16040468655) (lf 16040468655)) (node (lf 16577650839) (lf 7674611221371986198536) (lf 16577650839) (lf 16577650839)) (node (lf 3178785) (lf 855780697364103206) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 819738702581776408) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091763) (lf 8412724203990356328502) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876069) (lf 101164465258508) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 8781587036667273412678) (lf 3490121) (lf 3490121))) (node (node (lf 87046201075363972919820312) (lf 810733702350274588) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1153027620231151792) (lf 1035951066443415624) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1957999) (lf 7674593213570546450452) (lf 1957999) (lf 1957999)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p36177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc397c7d70e5d422602a80aea01b03c48065049809a03ec05750118b2e10ba37cc0952091114e03984528803422437c43f988021a041fc47878eaa1e1a379c7f30de53f0680882a51f811b1e17880eb20220b0436350d7811a03ac162804501414356085817f02c1434e04b81e3218d02260368088a1a305a40934f9b81323e6a7d0c0531f41402e1828626818b0314314900aa19f12bc2e550cd858a03ac807426780d2099a368c6d10189432e15e90c9809a03ec81950c7820a431625280e2a18740dc05250c1864e038a36ec7cb0db942fe31484c88fb31dac35946a380ca024c35190b287d71f643b0875f07d542c603890b0a117422c101503ba076031285dc2f520211dbe082876ea07b1db43c1c7f50f051dbe04c82fb01c51b3e062903d02c51b2e06286cb0d9e1fcc3f186b30ede42ec21f50bd88b6131a85dc00900fd42e61b983e2a16f00ec05250b3891a019420690b2a16b0194859c459088142c62dd84508dab1b5406250af818a1b2c3f986b300fd42b6032818302c53ea62a78fa8a1571adc3c850a98d960312805d00b0641404e80982668fbb0534271471d8fee1f7431e46c781421b1c38e50a380ca428a853c6b70e694296077808380ca020a851c03f00f542860c180ef05e2409284fc065201141162a784cca04b019482287a90e3a099400a80072049411603286bb0dd2411281dd03b04d5427617e90788def1b9437b502980360314814869a8e531ea4394509b80de079c27c81748ecf1f8c3b35099842a0b9a84bc11b20dd1dd63aa8774a06f40dc06246cd8d9a03127d4c0c5099a3ea43655073807a019407781af00fa41cc0975095a10a0faa849d06b03f5424635b86c2a11f0bf41ef508d8ffa1d363fb874ca1171b9438150898f961c9a843c7950eaa1b2282dc7290d8f1ea436342db812a03f416d905aa10b1fa43ad508387e20f6a3f4c7eb0fd11b4e36980c49fc70cdc1a94fbf85260baa390c7211f7e0c723a5c3e71fc61d2a840c279072941fe7fb8350a0fb194c297868aa0f70cdc1a8507983c20f8a83bc7410ec21fc47c5507586720f02839c6d90fea1ad27fac33707823fd43a55071894e038a52cc0fb14b141be03781e5070a05ca832c33720c91c8e15480c520521c8a836c7f30e411c663f18718a0d71c0c35bc7e30d6d4036034900ca0d3060c0fd506780ce031481e8166a0cb0d4410f83c0a0c71fec3a5506181be0f8a82fcff70cdd1cce3918733063d403601e807a8d831fd436047f9a01a0c7a058c09501611ac635887f90d1541767c787b0a0b7015c056504b812201a4107904b0552416638b90578fea1c8a81dd03b0e3102c607f80b0a0ab01a4825505383a606c406280a3206f1b2c3f986be95af03ac162831e94b3025402680ac8e2b27944fd823114b11a9e3018ad68d471dd406286a70da91a6638a871d0d321a8c3598773206d414636780c4a06f40dc03f504f8fc61dba826c71d0f521dca825c20f04cd412615e80b0a08f10342748446a08b01ec0028160a087028418e90418d821cce3fa8732a07f026c25080e2a07340e406246e58fc61b9281ec6e520771f8c36750398da23edc0b047378d461cda81bc009088140d602b9033812a02c2370c7f30dc140c6033803f01de060c804c07b018a4024359502f8f961be27e0cfc1063902be04a80aea043408438a502d83b20582815c7f30e291bd63fa86f48ed71fcc3b550298fea1b32813c6ff03f91a7606286cd0d3a1bd40d046e78dce1f2c38d502582c201ec811c6e120431fcc359501f83f604bc80ec70120371fd436c50198d461c7280bc7fd0f871fdc3e1501581ee07ea809c71d018a1a8c3695011841e0992807c31d201b0314805c73120131fcc3655007851e100a7ecc0cb1f2303341f147d5900218b4355c6ab0fa91d261288fc487bb19247c843db87ba03741ed46af8d5e1d2210fcfd90e95087610e821f0c894016218855d0b95400e7f090019fea1fe27ffc64b0cd93ff6324868a9fab3f543a54ffb866e3fe633883531fef1f9c39dc7f70e751aa63f486a90eb60f9a7fac6b10fca19c27f9c30d07cd3fc61a0836a9fdf13840e34fed83d20f7c7f5c0e10a8d3fa609483529fcf19243384fe59f5e00e27f1c6b10ead3f8632a868a9fbf07e41f44fdd87d20dec7edc7570e871fec3a1473d8e7a0fa4354875a9fb31fec39c4fd7866a0d4a7bfc60508763dfa3efc15d06f51bc63ef863c8d5b1ab43784fd58ff61f927e9c6a90e8e0dea3ccc7fb0f313f467e686449f9f1fac39e4fcd806600d42be4fcb86060aca7e4c42900361d8c3f9869689b31a1c31587f90ff61f3a267c4cf019e13627e3c65506f10b4e10a82d305653f161d78fc3878e0da27e0c7151f7f1fcc3984fbd87921a127ddc073089a198c2254fb98ee23ede3e586e69f6b11347d9c5af0b7219127d8c0d501b600e27d7c217043219127d6c0730952112a7d5c4b301c51e863f987a09f531fcc3c64fa785fe18927d2c4a31f4701cc209844c9f4301b40818088848f096412380389f3f0f443424f9d87961a127cdc305056d3e6610d82b29f2f19bc2c28f958fce1ece3fb87b29f2719242e585ff1f2319bc34487e51f1f1fec3fc4f8d8c9a19c27c5c64f0ce13e2618b86309f0f0ce41df4f8584360c0413b42c7862e0b1a7c1c4bf098630ba7c0c43b08b9) (ReplayFast.packedGroup 6 0x1ad2367c0670d9d471e02f8038a38b15d48e1c6650c89470606780cd0c4546fe177820b057e0aa28dec629064146ee27e91b983be04840bd51b789ea46d62578450a33312a48cc51b386820f3c1b551b183c20c0c1ec51af85ba03f481951ad9f9e1d6a794c2a50c063ca28d5c4b31f4d46a62af8584a34f0ca420151a5827e0daa8d1c24906d146863488684a33f04740d5519d8c061a22492c30505a5239e47391930a2224928cdc0ff09a9466620c844c8f8b160c3d787c4a32f1d041a851958c86166a8c9cfe70fce46463a6917aa31f09541b7518d87620dc28c5c6670a0546261e3825106e1461e19a837aa30b0f1c342518386820db28c0c74f1f9e3f8a8bfc52d0a39177630185dca2fb15b42f6517b811e02441e1517986060f7a8bbc7e70ce145d60a584e2921f15c42b7803891cf239c4875085a10a0fa28b9c14d06dd45c618b82c8a2df1cbc3a8516d866e0f128b5c2150569177e04980910bbd239e29288e6a2d31fa43e245df8ac2177a83cc30320f1459e0348773209e4064828801104cd459604984990f01458e209844aa2c303fc8afc059015d4576360876c9b3b03cc07380f11b39456e22091598fb201fa3edc06709d21f6c7dc8166a2af15cc2f651558082115c22091538fb201f22a1c5430a3545460ef81210355453e06780cd21da15cc311514d824a06aa8a5c4f902f54526076804709060292886c5f722191cce15f820b0e65451e02c9032a28b07a42a350dd8af643722e1c5bd0b86191282dc1b120b5450e20d8644a2830f3c1b44d138536344a89fc195213544f627e8176a0430824851902104c944ee1a08368a27312443c0513780de0794071513580aa40ca1fac3f50d0944ce01d845b090601f4898d091014544be0f38172a25b0fc41ec512b803a02ba813c6e1204d439e17a820f012201a4828871921cd44a62af8588a24f039c01d807aa24b0bdc828512381c21342890c2fd03d2431a88fc1e91f55413610582a9209a08ea88ec6250c46446e2b985f2a233101c21f5117823605ea870c1e500de438288ac175006a112a889c1fd01461b043805111896643b2887c391071619127d5c30b1f5544362b685f2a217028409791098db61b0a835d06b03f9416e161905aa20f028c882c52503f9440e19b83bea203120c05150ff836a04c287ec4a3089543ee39d875907cd43e625184d0a1ef033406583dea1eb13d422550f3806e10ba878c781204d43be019825aa1db0c2c31246f782c61bdc0d050eb89f205e2874c41308a5439e132837307b143967d7825aa1c71adc03f50df89623e8a86ac1ad0261433680690c3807a437a85ec40b0b0542ee2fc82e285cb046c0b942e185ca1a0c170473385de1ccc154479b8066048c1b5825a8c7b1e6c31e50b787ca0f6285ac6b700f542b601e9031a1be01ea390c2c105de024481880070e410b9e2fc82e6a0b7011410580a120b60aa2854d02300f542863af83e8882f105c322507383b61e0216fc05705be40ca816c07b204640b2829c30b07c141363878724a09703ac02282c52061410e8218174a08f060c8165045a1be4032821c66707290e6e38c826487270e4c320839aa07709ac82684409f8301a47e0472185de1c82818c08d20851b1e04686c6a02702348664ff5811a430a7dac06920251fee034903a8fef193c7fa47f581d2414a3f9c0731f691a8e24a86a28d3301ac34c47eb83aa40c23f1c0f321791f8624890448fb7125c82347d7821a41ca3e6c1d521a91f2e0ea90ac8f8f075485047c1891e42d23dfc08d216d1ef617a904a80ff019403f407b80ca01ea040c065010101f6032807c84cb01a413240a5811a0292154c0910551068604781a0888701ac221444180d61102050c08d014111a60498468887f01ac21f444780d6111a222c06b088909a6034826884db01a4136426b80d209aa0b3c06702cd058e033816282cb019c0b2416180ce0582233c09308cd028e04680a2814f0234053446b812611aa378c7eb0de11ed63f587bc8ef71fac3bd47478fd61d1a377c7eb0ddd1ebe3f587b48f131fdc3c4472d8fee1cb234fc7e30d3d1c3e3f1870e8db71f8c36d44df8fe6137a3c0c7f321511a5e3f986968ec31fcc3c0475f8ec21d7a3a9c7610ea51d063b087408f371ebc3cd477f8f5e1dfa3dbc7d70f8d1eae3eb87be8f171f5c3c5477d8fae1df23d4c7d70f6d1e5e3fd87968f4f1fec3e047558eaa1eaa3cac7550f291da63aa87688f3f1ea43e647138f521c4a352c7cb0d491e763e587a68e0b1f2c382469b8fea1a6a3b2c7f50ec91c363fa870c8c7b1f8431e47978fb618f2295c79d0a551a963cf852a89bf1e5c26f401b8d4a006a350c6a100351a7e34f801a8d371a6c00d46978d2e006a849c0ef00ca424a858c069217540b608980672059425e25190b09f9702647e542d381320b4a05ac095016911ce04d847284ef01c413b42bb81320aea159c09905650ad604c82b4856f026415b4f9981323e6215cc09905711136039844c82e701bc0b9417980de05e20bdc06f02f502b604a80ac81670254059417780de05da0bac06f02e906ae04b81aa889f01cc227445180e61142225c0730895063e0c790969f5b10647d64f8580e23e12870c30b20e11c8639082a8a1bf1ad436cc7f50db204c2849d09300f543762bc8038a1b71a5434250d98596)) (q (ReplayFast.packedGroup 6 0x3bc9408f131cea08240c190a3100a1acc14c902b1e860bc43f5843904cd1fd604787f49d2713849408ed08c0f0664303807325023b5a729c07300de018c7498d5f1cb21b1c7294e9381de060c3e3902d1d25181e07788a701b60324039807100de135c78b8e7b0412060c41c90a3100a20d433986b305321fb48158f470d560bc43f582670c0e18aa77bd2d311de4b8422b829300e64a0477b52e190d2138447792e125023bd2970c29325a521a647780db019201cc43484d11c3d21a696988ef0056007422b92811c3a21a421752df852637e296ec0711bfe0bc4078820900de372406b8df125121f1c85183730d663864815905304ce1694713486980e237fc2bf85971bf200fc1048869057a08ec387870d0e6a1ad414c8e0901e20bc418e807b03f237c2434c0c9003a40cc6a58869058a4b6e14c8e0890d3149443452d983aa3a02969c8ef01b6032496984d11c254b5e27092d59cbe060c75d52d389c201cc477928125a33d84967c4571eb144ae0e280aca21303248954e89837244226b9cd731d1206d46c14d73837206bc6b952cd914e145a965ce7303063b3a964c5930d094b1e039806f1c6e06046f752c58c921a1a961c4e50a8d4b062e98299052616746838ced257f082493d48ef898612f447752bd881a119a95dc1d923f14ae61b183cb02820ef295bc73b06a1487e2af85829997487c3394c819902325463e81b1192532066408c83036a332a640c1b9035e320295ac2310b154ace2c9842ea563036c06b8546a213028c8848130a55f1b3c405850910094ab69528d10a5231cf47f1515b8032001c8ad48a7914e4a4428a929d10454a66039929908b2116c70d529980e601b4652845519453d8e037806d2531229e037867d0cee01c4453839906664a4406d80d70a0e151c7b188cb119241f43fe874d07824aae0cf851c9ec73d8c03684591a2d229e33e9291114e4aac22c845b00e601bc7308f550302138470752aba522232c46084c111b14aa621784e2914f141c453889925562322453c5070cfa4a4495484c31206229c955c15d0cfa01bc0368cbaa553228447d806f00da057465d52a782b2055481452a588b2116c7aa52a38d661dac21f52a1a2ba028a94fc5fb0d094a7641684c3106945562039154a32f465c8d452938c0a1362948c0db01ae4a4494952998dce4a6464f806f00da4a6e0bf8cbaa53301bc373929780da3372373c6e7030606146e146e79bd60604719426d84da1b9c0b35295998a05fc65452938cfa4a047b54f6380e63d8a948c5070a8d4a3e1f3928d8ebe200a945c8cb104607e44575289830606146e4528780e601bc0368e611a22060c75e52859066208c21d882aa32b17ec12a919506d14a0e037806d1cca34540c18ec0a503036c93fc0c909ad49f635c877108b210fc004807ca4f70bc47da46998d32099a7eec1d91fb949e6092811f039149de0ef927589fa064c0ba5273841249c617c8266a4df131c936d0e30f21013602680fb01111d9e246847508ce10a43b38784a4d73ec4226526989621132933c0cf019a189a392c10d036a0682105c04505ee082c161869f0e4a0aa2932c2f301d64142931c06703ba1b4a930c41d0c89497e0df919e8def076408981af02fe1bda92ec42d00b6166a92dc1f924b3421433952578382467a3d3c7a70e7149560cf83c0a4a71f9c3d98582a4a3199c3224fbd8d263ef2927c63906a949362b08582a49710942c152498d0644d60e59135039124962b6910d124a17b2923c6030f8b15843e285d8a48b0d1409d836ea48718042b385d8a483016405a511b8136026488d523f9eba346422b8f64a47b33c478184571e0948ee3d787d2a47315842c29197a32e1ee291bc095013217ec12a82e8a46b0924170523384920dc26cac2c51b2948c625f862aa45f0f8c1fd522d8a5a48ae04d80970a3d48a620690289d1b35bc1618e8ca44f3e3c34452258bfe17d2911c6250be948862ff86889baf37ac6eb81b11a81487e3f3873b1fc548762c2921b8f521cfa90cc335025a0d4a83bc33520ee0d5290bc095012e073290ac3cb240d484e6f181b11a7148463f3873b20f5379e1528d6b813235ac90881b1036a379a908cd6b012a026469e81af1af91f7e32d87de8b5b16b4322520f8d5618aa741c2a5078a176c6e9c7b70ea135ae04a8099012e35ac74181b91ba537b62b085849ae337b46b8520d81a200b40bd850902e5480e327920c9bdb480c6f681b51b013f4e7e987fe9ae335c4743520d86f619c435787f0a417026c04b8520a4130f2c0e55207812a025c0e55205837206bc6ba51a78de21ffa6ecc3c9234d35c66ec81b91ae1480e0d781b11a8513b6319863709d9480611082230c8947fe05883d1015d47f624a840d088e40f423551fb80d2082434b51f982261b3a8fbc093092e1e028fac0eb01ea320a8f9c0fd05a240ca8f8c1e1035547be3288688a3db12c422851eb8946134a167c2fb059e47a610a82b2887b044c0ec80670d9a4144833869b0e3210f413651e780a202228f2c6051831478e2c591e19f2a19ba8efc47908ea35128eec62d23b71aac3f651d9a10a3e2a8a9d153087d006e3c3801aa2b3123c22c91590889475e17882f31c01475601d91d388f2028a8e8d0b50d8542a68548162a39f026418180e2a39b03c403d51cb8216044c69a51c98d36) (q (ReplayFast.packedGroup 6 0x33ea105c81d0532082a40ec48f01f218be485820f05ea0244037806d004e00740a884e10d0a32fc0e092b919a20dcc21e420b80da1384683401b817a155c109818d01b201c40368063004e00740148cf71a2a066433e84e11a46006c342836302a206b41e892b9038a0acc1b98c8f19fe011c14c86c71a15006e262818d00da084c05e8d1509c2348c20385050cfa06640378cc500e233dc06d80c900c600ac00e862f029a0d940578cef191e012c104808d003634b428c847319aa17542f185e5022634c41058cfe803702342038063092a11f441388df08ce055c00d462f80da009c00e81510c5e207428c81bf1a5a11f4647481d81b603240158521249217e4239462f91ea332c44044ed8bd60aea262c18d00da01cc688867d017a34ac29d84c5120e08463248210898b01b40c6807300de33041098d11033202f4695867d0a7613b406c80d702ba1314455862f0ddf0f7c68e462f80da01cc1d38d10831b02f4039806f031a116c22b85050a2614441178e7b1dae060c276c8391056131632682118cda1ac43f2418d817a144c05e8213098a1554039818d09c24a947ac418d842602f426285550aae1bbc0c685050a22138441588390c9a084434283631ff62072108c8390c9a2014077807300e201bc2768f791cea3c4c21d843709ce19b43f687e50d56084497282f905e218bc41a44ed8c9a116433687e70fca1ecc3cc84ed0b0620c42ca80d90192007401485fb0bee209c41a9033102e0ad425f8db11e560b0c77a46ef80e613842a945879d82116475e45539d9e116476844c5898a138476944c580e613142708f7a898b03bc0c6807100de1414289851109c220ac40288391cee3d6c78a843b086e1934273866d0fca084497282f105323d120c6c4e100e601bc0c684592595063626285551cee060c76940bd8426154c0378587017a243421d88fb031a116422b86ef0a124b5c41646ef80de13840cc882d2502131673a81831da106362a988a7122e02f4486864b0cda1fbc3568587101a084c2628199105a06343778455086a229c03692e100964a04697806d25023bda377c8a7122e2434325866d0fca3e3c96985a50d0d13162c3821300da4a0468a84550b4d02f610984e10aa6084c2c38e2501b6032403680bd1a1e115437740bd8aa6084c2c38e25114e245c406806f00da066441680bd25a632fc9408d23091e244c26286730fde1ab40c681d50b9a4b02485c3630d0902f645382130332145c039806f0cc6140c2a9882d0b0e389448b86730fde1ab40c685cd122e244c33987ed0d56036c06484d7080e1154406806d1216109c1498631017a33ba712c4e108ae116406d80c900e601bc26b92d11cea066441681831d25161e82982130b0e154c06d80c900e638940cc92a5259b135c9684e25905a036c06484d71c4a01cc0378e7b03063b5a829c553114301cc03680db0192135c4898d29097e238a2c3c4e10427154c03982130b0e387c4508e2591c6388625f89129143084c039806d194a161c70f806f1b8a37bc0c188858a26181e41384bf1069161e03982131c4210462aa928086ef108427142138426154c1bb928108b201bc6e48e13082220b40c18df088234b7c1dc829925ba38221bbc21308b201bc28283770aaa384c33e8df101de4a2428980711bfe01bc6e4882b100a20e421d84e709d610dc33687e504224b9417c83dc86ef3894117c0db0192134a114d0230f95084e10982290a16229a114c55300da32ac109850909ca13dc282806d00e232640378c91193e035c031880d105a245c9408ca9091e161c208860706ea1b4c656873720320ddc21a8299193a0a4c64b8229041209941b99053194108a6406806307ca0e9c1d7831d11422214114822f254d24762cb8c9686ef20341bb890c8c0f01b407b8c94882301bc0368c9103aa32521bbc06d193e161c0388c9900de3244031837506ee32b419985ac842701b46558607259a01b40388c9900de324464f8c9503aa15546549299091e115407b867d082210ec27384eb0426161c9728093011e329c28c8c928b0f01b40388c9905e20a6464e421380da327c33e8071193208241098211192e1ec43f285970b0e19b448e52e583aa3ed2108c21304221e5a208c06d00e232640378c9100c6202c483840f86ea0f721bbd051209e111c00b8411081e419c1bb92e286eb169417c9051209e111c00b8411081e419c1bb837525c719b43cb87e48c0f144c03692b11955154e06d80c900da152447786070aa6134465447ad8ee2413c7db9051001e058a2a9c5490c0e23bc2a9806d00e615249408d288aa71eb447786070aa64b860369281052633ba3d6c8ef0c0e036c064806d0ddf135c68a45a789c2343a2a9c607114e23bc2d385530f5a1bbc0c687e900da19cc41c819919b94b4e038806d09c233ca2d3c0db0192181c26885a6a05b19cc231877f8efe1fba2d3c06d11de34bc68a88a709c2066469184070096169c77bc0bd100f0a6468540bd80de01b466281d500e233dc10480f5017a04522d3c06d011a023c4028c8f19aa07c40df8806822b0bc403186cd0da649ec34d90190b4e168c08a811704ca1e5c95387e50cda20e205ec07100da33dc178806f198a018c05e8439092a099c69687170d36044c434c51919a9181e477807100de4b4c43484e103323bdc30384571d26) (ReplayFast.packedGroup 6 0x333205ec115003602f403680730a5a036406b822f0ab61a4c3774213990a084a05ec01b0a5a0d8c00d8885022a0fb405e86850ab221ac274867a90d701bc0368cbf10171154662467b8a0a221408a801b07da02f434286930cf6241c45a86490ce21fb4355880a903b01b494c8ca89017240c405801b0936075c08a80631932237c0cc84bf105618ac0fa83748c5f476c315436381b6032433f84d30ab502f606c806f00da018c01480bd197e32440cc83631c3a19f41498c85035a071495c8cb305320acc63f8373009632e43638cb6817b0a4c274852d0d02156c24d81d7019200748ff867d0c5e0a6406c806d005232746748c890332321428682b3017918be340868300da03d4178818d087a328c6458ced03322074022862e887b035c0368063004e101c28683d1079a38740d58c9718fa324c104804b011a10f495391f88a1b141443543ed822a2214039807100da33d46798455045e33da08ac0db019201cc038811511f6116c1f684d31e2d0fb647d8041022a006c06b807300de14346908dff0a92156470480ef03ae0fb47078e610d0a386c70e83cd24ae084c6fe8e950362368270ec027003a144c0a84e1b80de01cc73080ef035a37f21f6c55901b2035c039806f1c3637143428e1d07da385a70ec2991c0e1f1c1b983d91c2d386e33e80d9004e007401481990d0a0d8c642815104260a640d681c125720acc1b98e529c1303640398063004e00740148def1d7a066433e868506c632140a88213053206b495c8d831d6e0acc1b986c71d5937fe06d927f1a43143447d845b022a221400d852d00e601bc7b08e1f033219f414982991e8e37fc28b8d210a06166c33185d29bff01bc0398e7b01b2035c76b855b0f8e1a4c1b983e11ee537f60c18cefa0d601ea286c8fb08b604542868cef00e608bc70f450d91f6116c2864df98d6601ea677c67d033223ec22d81150036036c064829909a619fc296807300de018c73d8f471dae156c0ee81830a2e201441684e50a623342656c2c5014923ee08a888500e623ec6568ece99a716742e94cad80e63d5433e8f791c3606640378e73030620e414c88351e82248631483dc91f7221408a807300de39cc7678183096e3d5470d819908ba19f4375c77d10721fb4339440f8a721d54375411588b2115c442801b01b60324037840f11f6045441584e912410456442845708b2036c064806f022a24862698e74822b01e420789210cfa116422b801b0936221403881dd09d2202c1498299045e3c4c77a8f430412045247dc88508ae116447d819912431164286c88501b6032403984d325a1103e22c8457110a036c064807311f6103c0cc850d259923ee06d80c909a63872207c01b09ca116422b849b110a01c403788fb1eb239d4789867d03ba1414749806301de060c402840f1071045608a843524f523ee06d80c919f12216270888519de006c06d80c900de01b4490817d0a2614242688cad1922325447d8ca8995b01c403784591b9237fc66992da924333bc33e84e10036221424d80db019201c40378063124232b422c84d31b9237fc0ee84e91016241c41589030ce601e43f68375241d32b6490806d09c2221400d806f192213a464cc8df01b6032403684d3120612fc6544921803a00ac21785930b2e33bc33e806d09c2221400d852d01b60364064807300de141428184d10cc6199c6fe83bd07ea18946fc8ca9193a32b464c8629124137e624d807100de11646e48dff1bf2382471381dd041203c4712c2f10b4a203c7da4dfd803614b4039806f00560074281864109c210bc2cb80d7004e0dbc1e781ab0a393266038806d193216946564db180de01b40eb81dd1961045617880f100c63344828817d00ee413c08a8447002a098483343f587ee0fd2442ccef003601cc11784e11c3e22142a78dee910b01cc0368ca51b6212440378dc5005600746f78183085e22142cb880d0fd637da6e1c20904c936c603880731bfa0bc414c8e069a570a947c34d258c0a16a2690c07300de18fc2814cff8c0a47ba67dc77f08b933be677801b00e601bc2708e0f1b8613a46f5806f1b8601b464f80db0192060c0ce882b19f3141426b4cef80e601b42708ce7993e383c22c8e1299ab19042814cd38936018c0ee84e91016334607882f10f021b3c359800500f5321e1498045192d23ee2a784e911f53216013801d079a0f440a84913841e3ed2485c23106ae220690d858a8b4f0bd482a44c585423e1a1cdc1ab19a5084e064801d2255063606c806d00520af4159818d190a0afc643420b8c9e417c7eb418d85820b1467340bd858633e200dc22f031a084c03684c5003634bc22a84e11a49006e10980bd031a13142ab801b08aa144c03692d30b4e123c1058003000e2204270806f00da018c013801d197e3384342867d03aa03dc1b1881d02a20bd495c905106e60e6a440c003091e0324037806d003a138465f8ce10cfa075407b92c10bf616548198ced008a322a105c06f00da082c2708cbf19c2075407b867d091e01b4031888119f6024417a87810d7e242c96080db019201b4015801d0bf61654819847319da322c69082c308f20292485c5f72581220606c806d0052220415a85f70bca4b040498d20910317ec16c92c1011a322a105c6850cfa082c40ec0d900da009c00e802906c6054427083d10566)))) (q (q (ReplayFast.packedGroup 6 0x19f4371817f10722014210810b017a018c282867b250a10cc275866d0fce1ecc03d85cd0d6620c434b85650b051bae27290a88dbf097c33e86e3003604cc38884210dbe1bac23146df803602f412f81330e2208bc36f471180da06041178ce48c0f400434341338dc6006c099817f0c0d07de02181f6826702f422c86e30036042c12f806d0e26320c33e829919b603e4036807119b20bc4064802b003a10bc81980af0afe165c15e81ad19ae0124104823b0e161c44387902b0dba1cd41328133063a0dcc1a683e507791f3638b82668e2702f400d810b04be010c015801d085e15fc046845900e201b466c85970532335c66d820905e20b1411d870b205647ec21a82668dc7144c00d80bd04be1b8c3e6871311de388405e801b04be1b8c3e6882d0e271c4c0368ce5100e01b46968495012601c467b817d02160bc440684e509d234bc28992b08f9b1b8c0be801b021602f409480c900e201b400e87130a2620ac67b8ce503aa1f34685881d05e203d46479033015e0f440e485191a5e126c27492ae905720ac416c8ef11c520ae25e8e20903b010c0858ce503aa06e409886d70dc21bcc40781a110d234ba406c1d501ea1b3a3e6c29904bd1b8e37187138a264a02377c08d0126364a374c2f30f011b8e05e801b007a097c0be85130dbe03bc371807b007a042c40646e38526042c37180ef08b2036c06b8d8d21461acc370880f0f964b0c6db46e381de00f403d81b90ddd1b7e22b8459007a042c039807100c6154c75486df1b0a023407382931d42082437190a30866472236fc6df05263a8236fc0711d5200f436f46e38412023407390a30d661b8481591fb02c610d405f826684bf006c0948f6304bd19ee28285131055097e371806d0dd2345405e848f003601bc65d810b0252036406b8063033a337440281d501ee23bc33d86e50f9a058c68683730866097c3688705216e080a12fc80500da01bc65d810b00e233c403182f104be340c34f8049051e33aa33dc06d00de32ec0ea80270e0607f40d681af0cf63432374c0db01921344282806d00de1b8c65d80bd003604a40ce882b09d2155468b46e38dc603bc0788eb501b603242698073017a116496886e301ce369400d806f1cca042c0388f09007a0a3c77786df84120324015801d085e40cc374857f057a1b7c389823a8dc7006c01e807b045e01b400d812900de067440286b30dc21ad405e8459007a01c40318ec11cca3c243e681d50216058c21984370dc61a6a407c1dd09d2058a371c25f0f011b6608586d90dc5203635a901b0dd3032400e90d5015d12e616280a08737006c168c12909c502f6039839b1d7a02f414c8eb68333032400e9032817b006c039839b017a035c01384b9035a0b4400d80bd0736066425cc07300de38dc0858129258e01c48668ea68737006c05e803d00e601c4037818507361ba425c880d017e07547308e471cf63964477900d0d661ad433e902b203604c400a810f04ca480c48b85131071203605e801b030a00f4039807100de203478b8e7b1e8e042c822480d817a006c0c280ef007a23bc67744b98dd202f4077801b007a01cc037880d11de0a6425c8e60901b1ba41cd80bd003601bc0398e7b0216061407790ac8ddf042c0c290c28dd3006c0d680270dd206e4039910923e236a2374c1ad00e6032400e80af1ae512e60ea8dfc887b1b04050441183aa03bc6fe439b87360754037807303ae104473e439b81b6032426880bd00360614077803d07360fb685a87028737152405e801b030a03bc06b8073004e07f40d6819905a306ac6b942138ab21a120ccc1ad221102f6039806d003602f46718213033208bc69441998a9201b4039806f19820754085817f02c61b9438180c9003a03dc0cc421380da01cc0378cc1003602f467181d5021605fc0b186e50e064a0469480f711de07f40d681b9191a03dc036807300de33040ea810b02fe058c37487371f6e01c467a80c900c60074056821319fa0e6c16884c30976342440682f10da1084e07b806d00e601bc66081d5021605fc0b186e50e0601c467a80d7004e024417a86cf0972084c0fe439b8192007405682bd00e201cc0368cf505a2342417880f5063d0d8e0dc836286eb0244107869a86c703a40514115808643fa05ec06d00e6006c0378cc1017a05fc67140bd86c602f400d81290a2220e4326837702290d8e28980bc842706bc1cd41f78372444a0ccc1fd035a06e40578c8c817b006c05e807300da344406c80d707560ee41f08d1c822b19b43bf845e817b1394036807300de330428b88a7250234a4671817f0a9e20b200dc0db019202f42688115110a01cc036801b1a22343c22a8d148037221408a80bd003601cc0368213033234a42a788a08333221408a881d033219f400d852d00e601bc05e85170a06198c1b1821309ca36c4038806d093621ac0fb84550a9e33cc69385a5121907de038806d00c633dc69885a5121a20cc491880f03ee0dd21b1c0db01b21892109c07300da06366708ce508aa338a05ec115110a006c039806d07da02f43778ce300da3384036818d0532336a0c6c06d00de22d465884e9192a06646d8855909360bc41b186850526084c0c691f508790d8e2968362916b11540368ce48ddf02f408a9296817b0454442807300da02f46888d0f08aa08bc68a467ba3e2) (ReplayFast.packedGroup 6 0x90c2cd52af80364a66460852511954a5e25591fea50b13042618b00a503159c30085daa1ab4354271527f8a4a2c6293ec525163549de1c98668a4e3033c8a3526f8ae20892932c4c31f11495e18b83e6a4a719343278b72a493107c01c5237826240740fe521d8a4a30fa907c525187947fe20a8472a3f719247fc51f98c064b128fac141039d3fa631d8fe8a3c304cc7b651cda51e1a228dec7ed097e483a8d2d1dd1fcd4656302862a8c5f18bc7f34fe99fd2138a7bfc4bf1efd4626118917d8c92456a6c6cd8d06ad456e7f38f970fce18e495b515982e6140a895d12b14a5444e8999112a29714945f551338a4e44ae2928a3ea22730ac2948a52a213149c53451018a4e2a92671c12d03de338a87fc2bf1cb543560a08516a19b19942bb8644a187108477b50b5884a3bda856c05d085d42a65e790958a4e289a83fca5f0a5230d2837c1f91291417e2b38eb6a0ab198c322505388420b42822d21d06ad408659890178a4e2802801d0032023290c2928a56a00714a42938c2ea00303d495f4ff79f1647643f2854d1f1e3f827bdcf7b0a4a149c51d4fab9f322ebe5d7852914393e66292852714313dee6138529149d181e33286069ef33de4589852913ed3de62928f638a4e27ca7adcb150a5227e27a2c05f1e2f016c2714f158c1e3964789d01723dd1aa6354866e9def47849264ef59cb2405c769c60f0ca21a1a768c33525c53b3e29786869d6f10ec33887ed1d5b1eac2d44ea78abe192c7cb4e958ace183c6594e93a51e33ca73ec665073137fe6ff8f8a9cef08c472dc33506a139662b3860f0bb1394e00d88989c93127c3fc4e47861a0b8a71bc0ff015d389e7ca8fe69c4b10742be4e21894211ca70ec419095211ca70dd0a11005382612682e29bff0cd483f4dfd8cba172a6dbc1f303de26da6d8c6630b9532b61e48cac9b27335c1ee4d8d9fee19ca389c09b007205443894c7f98fe287a6b0c0df07c134be0f989449a5b07bc8ec4c8b99161d3a694c3a7072534961e491a09a43006c46d48af803622ba681c30319fb07841ef4cf78d1e1a1267ad0950ce133ce32a8688843f087c8814cef9fce3f548814ced99b233ae64587fe99d318141ee4ce38e7a3f5a670c7d10c55320e1948c8299b3194430286869823180c3078c1098cb180c3078c6499af180c48b4cb5865a0baa659c43b0b5132c6301850c995b0ca41754ca38cf6305264cc60307b932563248653164d323e3db88010d11323612b859a99171fa47f34c89803621ea642c32907f1320e12682ea98ff07c44c449258036211a180c21b06020aea491d0751243423434449178c1e2cea486c3050c45240e079926e91f7195480148ef80be4042471c1e722951e6e08d879a8d8f01a4363418b81ea062a0fbc0e903ed22d63288d24914303cc93e476788121d9a443c08d24c9221607c91bc910703cc8ac47db83ba1f6a390c0eb0e411a8e07986a28c3f025430f4115821a0452435c04519590dd6034837490d31a0c492484b81da4402419c0ed22651f8607b87e08faf06143eb44b9891a12e2418c3cf23490d8e0218362905b048493b482b875e46223dfc0e70f7d20762fb917c902f0c0c1694813879a48da408c3011f31201e02b825a900b11cc389c41509c51a662d286988e23023c048916c856b033406782b5006e11ca387c4af09ea458a165c23105951bae04780910dd6224c37ccfe70fce1d341e146eb8dd6144444346eb8a4a220a371c63123b619ca36fc4ad060a17ac3104699a2b61a6234dd1a90b0a158461b467b8c0a180c607461f80da03ec7d5461d83c6467a303c645082e168e2bb80388a1b192430344eb882643f225cc40908ea119a1cdc5b524d1097e090906e845f0f348ca4199807a4732099c61d01c2187a05ec053011100ae325855f24a619ba014c5a524e1006e037806d026602f4014801b196201bc06d80c908b2134471c401b805204cc12f80bd003606640c280ef08b200f403780db019201c4015801d09a20e6c724842f0afe165c14c8e411cb6082485186b50d821c340c5823b0df235820ccc06d026601bc0149281105633120c5c1b9097100a61178133017a00ac00e839b256601bc099806d09d6331412f80bd0cfa006c2898299197203e40388cb505e2123c06b8027052632cc10485a30d0a00a40c58fbd07a20f340d583bd196232bc2828373035e074c3fd843b1095062e09984eb017a01bc0368cc504be19f400d8513053232e40388cb5052632cc10485a30d0a00a402480f9091e018c0cc8c7f058a21cc40b818b0a190b5e361870f047500a606c806f00da00a4048808d196e31fc16b82b28b4703e4247806d00de01c465a8557198e36c42d1859d24f6204c49088108b4701b40378071196a036c06c86251c4a33220c5c2f1087610cc326927b04ce19b438b87e50fde1a6c3cc86ad0222062c0eb84ee89d702f4099806f04be006c09484590cfa38e494480ef0a2604cc05e806f08b2097c41c84eb0532396a275c805026601bc05e845900e2392400d803d04be018c178900d0d660a4c8158e4104124084133864f086a168c33686970fce0444087871c873701bc435845708b239d2099c39b0dc6097c00d8421026619f436f817f107240b412f867d0dc6006c36f817f03aa042c01e80ef09d61bac28b44eb8dbe03bc00d803d04be)) (q (ReplayFast.packedGroup 6 0x29444fb857322ae0ebc8d1913b06e20ccc3208345141601541bc803904ba10642e553ab8c064eaa9f4c22704924fba91fca551fce295c2e783bb0ba229445278a2d0abe18149f4830d053618b43e887d30f661ed42c188b5084210c422b8455247e34542538fa6a7d33f9c52b85d1149e1a441dd93e927e24fb29f9c74120f54fc64f0823113ee0f1c20153efa0f627da9f6c5cf14a24fae52a905d99fe41748d453e986520f247f38a5727cf0eec9f2c69108054f8e1d483f8a7c30e7c7f853df873e44ea9d5c5610f521edc9d58584a7bb418c1e053db80be4d929ecc22705d53f4e32a8fd31fc142fe07c90bea15f019485750c5820601b40f490c4a7af1254206843ea7ab04340e981a0a7a70adc15982230bd94f462aa8f36921b17ac48653cf830a060c6e053cb8ada17ba9e1d3c30eb1237e3268ffa914f229c9e588dea79b19ac28b53cb99d6232a46fc8df11954f263298fd320f9137608584dd09dd4f1e7a985a51e994f162f58472a7871d349df53c1866a4e529dfc3370781237e29288dea77b152c31553bb8bfe14329dcc19f20e9229e465801b1a42229c29788c8a76f0f2c0d548cb8036232a8edd1db0cdd4ed6321863f07314ece19b8796a7631cec19b8fe90f2d4ebe67885a51a21472602091c8a73b1f9c210939ca393472403f53ad86720de29d5d2f7044e0a8417153a98bd612cc1a390cd20154e9e90082ba99070f24641418b8086062a450c48f114122161798884a74b05fc9d2533f879e4cfa953c6930ab5187e0f4861e90d703ac435503980ce4a9a7eec06720713f060e98fdc854f0a9c7e047ad80ce1eb2744c0431d114e960ea9362a747116c020807ca7431c6c35c807b000e099a8a9c183114211647db87cb002e00148a952bb811e4aea9cfc04f01114e763d9858aa3470f348d1539b879a1a129ccc2270b154e5e19b9395825a3fe29c9ca11272314a45b64cb5815232d29c7c0dd01be188a9c6c5ef1022172a9c5c097012a071a9c4c169073132e60c2817f19710e762b8824304de0d1c112427f84fe0e721cbc6430c7e0e5a9c3c57104864e161378224a7071bd435a53258c924c922e2c5c50c894e061e581cea6ff07a41ef4e678a3614842a181e301c509662168e66826f096409b537d8682471294dc53b0a391b9e3738cdd2536327a3d3c7a70bb5407680e8130a6f70afc1f353798856138a78cc2bf22053b8634081ce9b2b3c646ca8ee0a6cb026c9b25377879e04fc0e75375a69649429b9c4a50a8d4dc60d3851ca6df04a46c642fb85f60bfc2f7536d85f60aca9b5c2a5077d4b9e06592e6a6d3077c0ba484b808e212a9b3c1df024205ca9b2c41500714d8e0858162a6c30c0c15d5353a6a629fa9afc399072a07940ba532f8ada4cba39ec73d06a14c963299324826f0f3c09b5187a5721482313c30b0c4d068e0d181c8a08719548c34f47868249427a1d0430725342e6858f4308ae3d1a2c3c58719b94d6e0d3935b26bb4b34290535b8a36147423981a71f614d660d2851c910700fc4414137848e4d3c09b53578cca4d2c3224137826e0daa9aac413269d4d4e1528b40a6a304dc01c534f86860d1401c4e67879e10ac733534b868e4d2a998c07101b24cc29a6c3810c894cbe99785eea6970d2401c4f37894a1342668c06919a1399e0a693469a2f3c2c68b8f371cce1f1c76153498d1642341e15347a48a0dbc1a18038a68b05341b853438cce4d061a48644a67f04fc1b8533d92420f0a7c0c4bf1f01462e0d2852082e305c48c5533b8e8e1ffa99cc66126694cde08f864496fb19245be533586920e52999d1fd1ee548469088fe6a65f15b42fc85f3095a0934997533180de035c1ef8392a65f0f4417185cd1f4d41162fc8fbc9ceb08c48224e738ffa1ecc926488191020d4265fce75197e1164739532d96a226340ae8bc0a65715849255329a37207228adc23122b54c9e07f9146a64b19446295323819a032c1f0532181120a7a481c47512054c7e209844ea63b15842ec51858d2617f48c24cb38c0232ca98dd08709954c6656f8231168533863d98ce096fb194c32a8b7ca62f0ecc1fe5315a51a1a22989ce1b19e51ac629686b0a623149458a530f8a4a30d2986c6630c8a168e2ba85a2a617433401c4ceb99d641f2861d0c309c54c263d78fcf0b130d5c1a881290c72162427150d9866a4362983c241049e00e27e2cf97044e3f12378c3350caa1bc2982c57520a94c0e84384c6a6031d8435f4f959f2a19ca97fc0f90c520bcc3fc4ed18c9e3b427cacf951bd9489e91387ce874b0e9497c4e938c063a4a97ec6d10f3a14e2947c317251d4bbe11892eea5f7067c0e452f9829a0daa2c4c4210b11436611890d8991f323c97bc5610bb51a9e30786a6a47308c491c43eb87d618c297ac3171f124ba697483e6a35b3f7c8d683528ddb1cec37652f3829a073a978c52517cd4bbe19a9196a5db17f434252eb819e151a974c6ab0eb94b9e06f84d0a5cb0ec441852e38c064692970c52f19b14b7e3018cf2a5bb19445fa52db862e18b218ac315061e1b4296bc67f08054b4e30186550d0d4b463fe868ca59b12ac23952cba32a476c7ff52c78c0618aa8e1c56b23854b1618b86a8a1b343641a852c38ace183c2ed52c1866a193c1bc527b8b4a49ea95cc4ab0a8d4ade00d8822a56705d41c952b18ae2) (q (ReplayFast.packedGroup 6 0x1a4c2888a2b0ab61c3c6528ca9091e01ac04683e50a92075410087010dfe1c2436087810f2a054c65384cb0146029c0228311192e0a3c64e4ca7813a4e0465484bf128d054e1f280e903aa080438086f502a632a438781570dce321c23c8ca70a3206846494c878e021b0464380a294571a4c2ad852d013a4e041088a368823144c28285550822074c0eb8dbf26d2377a208c0e9001606f404e93810a261044515803b07ca152410090e30e0528ae2aa8505195613ac5158ca509d232443ced3690a39104625b80e90016144c04e93810a0a06f421085491b824da42888555082236fc3ce8c91195613a48168a4c8f3b10449b48dbb127a060c6e5849b0f3936ee21b8dba88234da42758ca51b8a00ec2084dc18aaa14726dfc1d703aa372a6ddd369007603a41f2927b00ca0f9428d84a1082a38548eb88ef1b8236ec80994191b7d1e769b4806501d202341f294171b96146c29c84a11c2a1e748eb86d11b820bbc6dfc2f31b7e17ac6e65417807603a493d53cf8b2e50129d4d2011f95429e853831ca4f7060c1f68202a3af0414269508b881a1254220501d807601f2744c0cb01be134a70ac4a123fd3846232851a9c07060c9448de188b237126eac1ab0e0f00843834c939bb6377422c8c929b8f0ccc1e04c9b8566326a6dec1e3035536e60f381789aef4f3c65c8c9c9aeb017c01c842b280935b61c6838907f1002e0299417019604042828513001650440ba83a7069200d41fc83910c8a163421748858b225012005c29d0015031617980c486eb0bd41ba46078216181a383c035085d1b1e2178037006a3782005c693282e040c289805301f613849c085110a0a156c3878101019603342a4840307f20f1c6e3800b0e0e1b1c1f18349024d1c1e1f28d5b03aa506c8e5820321161c0c38386db0e6e35b46ba8d3f1a9622146a74d75835e36e26b6cd751ada22146bb4db9929224dc09880491bfd002ea0b810107f2032c06690b90015181e0ea817f0372010c80e8202801702340299417020603ec08086930ab61c3c28284e10a26371c20183c9078e1a0c1fc938100da181c08480150d8e380c6de8811042a002c6dc810d1c55002e005808d1ba9380e38985209bc30d2c20b4dbd80a601b46de4dd583aa042c0898dd51bba37846e78493058a4bfa6dec0cf0a42384440246c781960334063805300da0f8c290841526ca4d2c13793a9073218fc6de460780a6505c08180fb02021a4c2ad870f0a0a13842898dc707f2033c06580cd018e01b429084150d8e0f8c9a5812726ca181c13793a90c4e179c6dec29504491b1ea0b810301f60404349850509c2014c2ad870f0a26371c290808d08060f241fc938101960334063806d0d8e3f2c4088221040e0f8c8668e151cae38ac7308e691cca390c0e9848f24f536e66e48dc51b8236e46e68dbd091e475c0e98e029c2b02340ea8e891c0a384c7078e151bf6475c2478e038b4a3ed2363c415011a0f8c9a581270c0e4d9413786c700ce07547448e051c06384c7078e150582123c97f46c7811a1b1c6e48dc51b8236e46df8dcd00d6123c0e982c125fd1b1e0dc80431cae393c3638e429c2317bc321857b024e1c4a6e3c69308060f241fc9381019603341f28549035614640198035021204941f182b3085e0dcc8e1910d24ce507c0468dc700ce07547448e051c06384c7088e150582123497f508b83aa422a744c17f1d11371e6e381b91cae398c7278e690bae1c826e3cdc91b8e37046df8dcd08f218a41608ab89d133a240dc8939128e24f47bf8942a83f356ca0ec1d52836422e8458160a83705fc6a0541981220bbc15f900ea82f144c05e47698ed21b22a0ac3d10bf233daa09ca51128607e4510536982424da2a08c17902ee032ca07c0210111114e254841908a54f2e00980191f69261e4c381f903e624f24c3c98703e2286a3e6c5f727950df6033806906f90dd61ba87cca81b0b84a05c04d053d1a1e372869f09b64d8a298c60b0a621a1aa04c11b02ed501e0a3837089931234264540580be096aa01c52d0a354fae0a691b2a47f192c3078686a4771474290841d2599469e8d3868a8f4714e40d086f50f45456e25f842513ef18ac91d8582874b0d041d2484da2b6213452b8a5514a233fc400923f0ba2293a426d15b14a2213452a89f70bee294c51c8fe70fce1fb43e186ab143b490c23b919493ef287442693eb149e295433589f6a2b7287442693eb22b550063e193ff854a4bda9fec6031dee4c7423a862aa2b729542e789f70b9a293a4fbca570c923f9c3f28f8f13ee27842fc919d14a527de52b8fe70fce1d34324915b13ee4f7c50593fba0ea4fe610893f7833e45fa9f5c2270b2a293c9f58a510b9e295c32491e31472109451653f58542440a9f8c3d707f14fbe25f919499f733ec33653df878e4f7a91fc6050abe1ea43d586ab0b0622d431584551459213650e923f0fca3e3c42685cf14a233fc52a4fc5897e28e2426c84d149e295c1ee8a550c0a1734528484d943a295c324923f0fca3e3c4268fc50d114fb6238851a9f8b295c3248a5513c2456c4fb8fc5247e1f9c3a685ff0c0618145298a510ae617bc9f4c2a1077d3f1631c83331f89213650e8a5514ae192491f87e50e863e3c3f687e70e9a1cec42688cb07920ca49f48cad05c60a849d58a53055e0f7467f91030bfe) (ReplayFast.packedGroup 6 0x126c274880f19a23edc69f86b9214651eaa3fc419073551f60c18d36a8f70a3c69c5479851e34faa3bd023010551d60f28d37030634caa39c0f128e34c5463e504783ca078469b90471a6551be1c18d42a8db34dc0c1946b9a66077ca34c1e70a39519e6a3859d08a1519624e849f0932351c6a68cc51a91518e2748444a8c3060ca2fc28518f9514e0789452a8bb0bcca295047a08e34d2a2dd457213d51660f2817aa8af00fc13d5455891a10242345453850634fa142c2851a81514669f826d85323502008c00f002209b2a27cd4f093a127c6a3944d89ea3532a25c1230c8951268418d42a16f05f40c181731a6524f617782bf216e24f2a19c4e509d250ca7d4c4911f51511e2f58520a25b44b46a0427b9a8209ec69c54458baa0aea148c2911a71510e00a8266a8831674312543f80da0404071543d88b215546a5543b835a06aaa1cc48f091a124c6a38d491a9e16d4229476f85e20bd469f876f1a7950de25385550a8d471e20b91c6a86b079c0ba51df85e2123c03580f9019e12cc2568d4d1a92024c69b81d70a9e1e04828878d209e477c22a8d45033602f28efc48f098e4f5c8ef84e9017a064c699543382f634ca862c49b218a3532a18c0f300fd50be69f82971a810c7e15f831e87130e246a0438387063502489c091122550b669e91b11a6950ae0e881d703aa353469984a50aaa13e42a34df984d61fec81580031bf150a6a129422a84f0064014419b83363502a12c0f905f2116434c50c5892a123c6a48d4b01364312a11cc7d05230a446a0541f9a7e0bcc07c84590d3234eca0f942184f63502a0fcd3f08b218a424780f91a7200fc03f86bd0f2a42fc29284cca8330a1c6a0541783ca43ae87593c3832a35029d1cd3703a634d40ca9366a62b0a746a05181a3024efa2d6c5b30b5941a61e880a9039d38f60a0919e9baf40cc0e343ed87da375a27dc4fb0c89356607790689aa7354c16182bf1ab1354e6a982c11c794c4e1e98684a5ab4b546874e23a626388c23e8d4aa627120c23a8d48a4db03cc93684c88e6703d439944c988ea132296ec1d9205e068293dc6cf0f5a48de00b843e9bfb15cc6fe5229a416038a911c103273d484e5b285291411476e0f79312a3af194c96e513b83f24a426b5c9930a4a2652438cb570a522812429c095012e071c42988711ad53f567c58fd51f0d320e2fd8c82a1e70f3c0a692169be70b0c1608df2a1c744742f84e7f9d72060c72e4de38302382a6e7d2131b9d35e66bc8e7f036a378a853c495245135ce0da8d7a8dff35cc37f509381a603441ef509181aa034c04d8099244524a60d881fc90e321c41528928a05b00dc01a834a9c8f0f1c9224e038c9a3bda6f7c5211b7b36f428d4de58132026c8864c8d8bf610b46464de185d203f40574ddf879a09241714ddba62a0fa26e8d3c307d11efe84887be9b9b46a42d5822704ba0a7a6e5c2750ba537262e585d29b8b042c0ee81629b7f03fc25084d29b7703e418e4d6f85e2099a3ecc48f098d02063ec80808ec71dac3b14d6981e64e8a667c9770462271a062c0f90189333619b82a5078933262fc85730bdd331e7c383e70542391a65bc561196e19ba662c4f51f59330e99b803899731cec2108fe8996f1f9c3f28caf9dee32ae21093b08c3b148430e851a9953008c8794ca781e2428a1aac2d106a9329625f8630993b12cc2559156992f019464b4c9b953633fc54e4c9780ce01ac6604c938d06072a49ed0a72145132e08581d5246d0fb649e83ed09953246294886a990f047428e4a2b874244ea49ec1b9099524760dc81af1ad11a6624e86988e4b0c1415d47018946114231dc63b09e11bfe37f8d468c0f181c69d46ff9bde06c46ed46079ba206c46f244cb9afe06bc6b743ed836a3a121c3d1db0c610b5e02282c505ae21aa1b2c3c706ca100a005c4e100150a8e1858622840300cc0a841bd8226058a0a9d33702a1045608981a0814f4804159400b814e0454074800b037a15241f2860702a6144c28283870aaa1c3c10093691b720a8c6668385199d0806074809d07ca15246628cc10dce123c10081d3197a32bc1f88097020e32e428c8cc308f20d8c3648795098e132c00d8629223e3322100c04301d2080438086f50d82028c23c8cc30a321c946574387814e0454074800b037a010c2a483e50c0e054c349855b07da331c37381d704021c0437a86c101424f54657851b057a12848eb8cb9058232f465b9079070e4ea21f6c5050a261e72151c1d304021c0437a93d4822b03a400581bd013a4e0405380430a920f9430381530a26141434982050e061c0436d86c10262045405181090546156c1f684119d1205d21f6ccaf0356078465e42a38aaa426c6628caf08f2146466141538a920f9407480a7008606f40c283ed0409029e074800b0a2614140de84110a2228ac05386930ab61c3c0a981d303aa324c9b48de11b91054e01d86930ab61c3c07483e50a92080438086f502a6380c9b4909b192604240d0415387ca424a053c0e9001606f4282851308221a4c2888a2b0ab602749c083e50a9232a40a98c9103aa029c100893d0dce321c25f8a4a82a732a43878ca5091e01ac074808d07ca4da484d8c930066008401a81d304021c0437f86c10f02054c0508045123a10ba0a9c2ed057a0a8c64d40a781d2002c0de85130822))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc01a801103ba353425790f4802302e425181670b3a350c17e801106e616c60cd83e285fb0bf41818d3f1a7a51cc48944a3a8e205ac699947d0176030424581670b3a05ac69980b9021200d422584e502c63edc9d08d3b0b8e51946a74285804e00b48908d4282cf00d4226816b1a6602e40848021019e122c25784a9094635346a48d4b03ba024ca3b81670d9e05f4044947d18f9059e01a84e5089d00460b58d330172042401a8011091612bc25484a31a9a35246a581dd012651dc83384e5089e00442578d4d02d634cc24581dd0946352ca3b80b90952352404980670da640642ce85bb04d634ea008d471002234fc01a844b09ca11340b58d33021213d46a681dd02ce3edca3e94730b3a05ac69980b9274234ec2d885c7024a353c69a849f257500460088d4b006a112c013802d03360a1408287ad289d004601a844b289a51dc01a844d0b3a112c272816b1a6602e408481dd0922419c04780111a6a34ec09285b0a17301fc0038264850b14040b58d330172042401a8027005a066c071943f01ca31f469b818303aa3f740478d35024a1fca0b5c28502d641c66a786278616350a0b5c28502d634fc280c2fd1a8505ae0b58d3b050a0a461838d4282d751cc313828501c2048469a808f006a14046a6849f02d631f43b78d4720e251cc148476fa8e61694148d2bf052105ae3138069024234d404780b920a2413c3699019033605ac6a385a500521fec00c800706e6111c80484e502fa05e20b5c28501c2066c0b5852389fa44520b5c03502d6112a280c0350a02124c24e8d4b0a46351a280d4730c4e048469a808f01720a140708035033614046a385a50ff60dcc87545018a02112a313c1210b871dbc69a42859a6e189c6a385c31a9e00d4142849f092635346a585238a0243f2142c1211a6a074c29186271a8e00d414290718b3a1132142c2851a76048469a808f017200b4013819b0a46038c07290b91a85189e2e18d4f005a009c0cd852301c603946a182851a76048469a808f0172169424e8d3703a642e22e1c5230c4a066c0918d430c4e41c46a4859d0b864b746a350718bce41c432246278a46350c09180350c4e16742e18d4725ba11cc6a452dd805a009c0cd852301c603946a182851a76048469a80b9092a4b746a6876f011e1fec1b99416a5bb023c0ed90b9a1721fea838c39107c5148e09090711a8e12bc2548522a0e34e8c6a582851a764b748388d3d091601a40908d35011e02e4084941f1a9e12cc2568d4d1a92076c20686d10daa40bc3c381a10a52119aa0fc20f0916048469a80b9004200a42d2871f12261dd40ed941f1a9a10342558d48a7474b748388d3d0916033c6a182851a76048469a80b9005a128c87084a51a8e353c6a685a503b6244a96ed31518fa03bc69b50719a8641c46a08385274541c624582851a7601a40908d35011e02e401086d320a21b5480c904f0f0e41c46a792dd095212846a38d4b0b4a509ca0fc0cf0f8231f40c98088a5bb048469a808f0172122c1428d3b00d21b543c3907100660aec6a4848b011e02e403486d50f0e175440e848b006a00842358409085e3512838c48b006612c42568d471a92103483845c9804e00b40cd80e528ee038c2538d4a850b0e2414245c18512507463e4285824600cc13b82851a8e16c62e085c90c890a16091803304ee16fc6a781211a6a02e496e828518fa514c2d881db1a9a12946a5941d8506507a838d44508d516c62df828518fa353c24e806b011e16c483852dda8be00b4013819b01c60394091803304ee16fc6a7849d00d6048469a808f017216c43b79071a8ae40223b7c1d31a6d16c60cd817d02f2198c2d8864481730bb43b78d4f006602e483885b704ed472e0b094611a6d41c6a3780b88edf517405c45c588b251c22dfc5bf0b890cb627291631a8d02e669d82f11a7e066c01682ed0172350c01380e305ea34f40198fcb065a45e205cc0271a761dbc6a582f51a7a0bc469f8d4305f2353c05c82ed021200cc0cd84b31a9a0f8c1ef82bb06e60d2469b83e507e217a42a7864507225074699476f85f2353c0cd84a70edd3ea60eb8fa8a08f16d48db47ad85fe41c20e8c7ad087d066ea38819b28f2352ca3b946b1a8e506469d80df08b635147d191630e1e16d427284fd1a9a353c699947b28da0be495d92dc833751e46a5819b091a35242488d4d28d633146a3419ba39631f40cd91cb18fa51e46a59477208e51d4a0c8d3b03a2032c8f38d39257e50baa40c025011151d604792dd9a6a07846a151cb9a6e51e46a594771a8607940f094751a6634d48e580830d7206cc96e547781e651c2823d4710b3a51ac6a381d101be411c2269199082635246a280932901411ea0c8d3b04c6350ca3a9477208d520602090aea8d75204a35548588aa4462a40d48109d235340f48d42a9070a74a0d5481a8f2352c69b848f01ee454ca38547b893652046a35479a8e2506469d806903a2350c0f281e103d251d469b8d331a6a472c6a680ef011e51ec6a3948128f23edc3e58d4109ca0a642758d3f1a8a0bc40209008a8f3350c0f48d4d28ea078469b80ef28f6351ca408d35011e506469d806903a21ae48518d3928f21b42a40c49f092e353ca3f8d48a8f3506469d82f128f151ee6a181e11a6a023c69b80ef03d235340f28d33239651d4a0c8d3b03a2) (ReplayFast.packedGroup 6 0x31f4251943d09a1128e1148d4b28a2506469d82f1262a31f4a398699001d0e0e1148d4b0706003e0078d4e87075144a0c8d3b1a6608a46a582f128e6066c24e87ad09ca13a46a6855526e508a62189451283234ec178931518fa51cc0cd9425045211642478d4f070634f404c830501c601bc69990c5101201943c09051215e1b2c3598719000e020c0ae82648707506469d931518fa5144a128d4f086208a46a1830b070643146999137012e170a1c1d4191a76083c048848f262a31f422c945105e251cc032801103361e0482886cb0d661c64272808304ca05f40ae81751a650bfe177831e85231164a18428b896e116c711926d081250c430086b30ec211a2142d0b71a6d09b617990508453351c69d826d1a7208a46a7942528e109b6178806b28ee122c008819b2852353c25684b31a923534049840d0b8a0654369878120a24064359904f087e50cc1b990b9284508a617884ad1a9212cc6a685c5012651dc24591df18fa00fc857819583ae34da03fc0e500fd05ae2b6859a801f09b469f8d4102d60a1c69d8293020631f469c803f05e2033469b9473094e00440cd867d050a08a46a3828b001e167403f86210ba61acc2ea856d20da06548df8d331a7a1fac36f80931a9108a62da8fa3073618842e9841b0bee166a007c67d05e251cc008819b0516167421d86210ba615b40ca8d3303061fac851800f045106560ca817502e613fc9a6428b84120bc4a3980110336099c81586b32146060c85b8d33070a350a142c01128f6353405c913f1a6505ae25384d282cf104c1cd40c38bf20baa05dc1d723ed02e669b8c7d030602ec06080c302ce01c405c8d3b1a7e35046a1908306e640920b3c16b0336059c17f90c682d70044017801f0062026c6a484951a8e16d493540b98c4e066c03880b91a75059e69f8d431a6e31f40b38d3b0336189c1c183e282cf189c0cd80b98f8e0dcc1f18d42802300446a3828b1a6a02e424d84950a02353205cc28b1a6a05ac69980b90212009c016819b02ce353414285bf0522353c27684b301c6128c6a590d3020634dc69f8c7d03062032251c5bf02ce35341488d4f09da128c14280111a8e05ac69980b9021234dc0ea91530d9e520c63e42918022351c1488d3b0b4a059c6a685bf09460a140b58d330172431417e45bfa0e20a2c69a81671a9a14646a48285052234ec0088d470b4a47f46a185d7060634f2142c1671a9a16fca3b94731a960a1469f45bf82d634cc86288ef02d634cc2df815d06e6350c0088d4700ce02e482886b70b820a4469d828b1a6a05ac6998067017200cc4898fb51a7a08247e591b11a720b3c15e83e5201e34fa2e0c43b010651c22dfc1671a9a16fc2e08d4f09da12cca2080b905221fec69d45c1852234ec0088d470172169447787fa8b7f059c6a6828b1a6a17241488d3b02d634cc03380b920a21c642df8d4f060a42c469e45bf8022351c05c85a504d50a4614881671a9a0a2c69a812502d634cc05c81090066128c2e0876f1a9e16fc276827706e64314833476f8ede0a2463e8011283a351a2e0c76f0022351c3ed85c11a9d1f6e0b58d330fb6056c0ae81671a9a128c03380b9021213b43688fb723951f6ea2f80111a8e05ac699876f02ce353425180b9021200cc47787db218b075469b48ef82ce353414585c91a691f6e0338fdd0daa427c1b98775001209dc2ce87c08edf059c6a684a3051634d40b58d33017200d4013802d0336352c2528d3701c607540818c7d030614646a48093213e010401f8d4511de34e22e4c0930a0314646a444a3804e00b40cd80e528ee038c2528d4a82cf059c14bd4191a75059e2518d3f0022351c14b8d4f0b4a14040cd85c902ce0dcc3b745c98022351c14b8d4f0b4a05ac69981dd09d202e417e4297894634fc17f84ed052e34da276c0330122024c69e84ed1a910a5e2518d3f05fe17240b58d3303ba00446a384e901720424367818328360a5c63e44a3894651c23d6c5a505f9128ea39816b1a6607740088d4709d202e401982fd0b4a353c2518091012634f46a485b1860a13b2251c16b1a6602e40ee80111a8e13a4084947d0d9d0bf68b393cb088d0a2e17e828b1a9e05ac69981d9011e00446a380b90212009c016819b05fe172425180e3287e041463e8d371a96060c2478d411fba0dcca2444a38516353c0b58d3303b2023c0088d4700ce02e424584ad0966129c36a8d491a9a352c3ba840d09d2171421f42fd8946350c1b982fd0b61128e69f82fd283234ec0088d4702d634cc6a184a3218a31f43e38d36894734fc6a194730516353c0b58d3303b2023c0088d4701720424013802d0336419c27284e91a9a447ca1b9315020d0bf6838828ba83234ec0b58d3303b200446a380b90b4a127414582fd1a850a2e0cd84a3051651cc69f876fa25a350a145c0111a8e1274a0c8d3b0b4a05ac69981d9011e019c05c86d30daa40643ba87ad051634fc3b7802918fa0064003844702ba4022145c16b1a66506469d8d410022351c24e81d90172023c03386d32032169414592731a711eb60088d47093a05ac69981d90172023ca0c8d3b0b4a1fea251c0111a8e1274a0c8d3b0b4a05ac69981d9011e02e41b987fb02cf00446a3816b1a660424013802d03360394a3b80e31a9612942508d4d0fb63522008c167002216ec69d401182d6)) (q (ReplayFast.packedGroup 6 0x352e27c8db88afb189c2be8fcd00460542440c3371101352634883c7262d351e03993549a8b02746a98e3b058a39326a1c09d058236526a0d143089534fe73992d29a7b180c97b4d3b83ca0c1c1ec4d39892e119a69bc291091e4a8a69ac1cb00aa0722699c093214d3346152928098fb176c6e983be969717e469249f786824df4985493d921e09542004913879a09549a348ef80aa38da376c12d030e1bb47eb47fba286113a3f5d3bb0b951f6e5a58525168d1f2e25f86e287d712fc1f547c78a7e4d623d6c19724451e1e1da933e8edf1ecc39d924f0b091cc61e3918c87470f1c9ef805b27c1050e1a083a302860db237ec1ef24b11b4e1e881c88d9f0f348c746cba5d218b2362c3cd049228aa35dc3c706824f7c1cf908107f5189e01a802502a117264df85c78a4a26aa2e2c69307960ff22e1c2f3209517062b9856d0ba516fe04682ef05821fe227fc55f13ed13b617a89128963192486144a7833e1484251c4651e29110e300862a880317ec2cd43f18bfe1f321c4c3cf22e50cb630192308437086c190cfe70fce1d349fd431f81ea1fe214bc40103410a2e19c828582ba480a13dd17f0421086e3328fe70fce1ecc2e68b7f04362a248c48ae704530f3c320822884db10849cc421b8c8e19942e68b7f16b209b47cf865d170a086c34a426d8bf22e0c85a8b66843719941e885cd16fe3f9c3f6826d04362e0a136d2e3061a4eaa10dc66516b23f9c3f686ab0fce1d3410d85ff0c5612fc5b3421b87a2198c332865d0c823324150851702824b9410d8ae684cf4ca40ce4229829a0dbc11384e30842162a10dd2fb22d9066e321863f0729065607a826c820f0f2c1ff4009892203b423c81a10dfa40bc3c386c508ce002405140c181ee44e205cc3c727c1006602c9364802304cc31284ad0be5003e14b8d41001e0bc414c8d3e801f004498a821b0452041c00c8d491a6e02e46a3800f1a6631f40cd8d3b01821acc370902b1f5a4664272859d28861f2a00cc00f1a664c5424c84970031030669b819b1a76003c699931518fa060c10d8229020e030400880b91a8e039403d8195000a35147d284eb0b3a13949d08fb70f95066e13d800f1a664c5463e8183043634fc060822901ca03340cd82671a7a24f46a142678182004405c8d470b763e1210dc0c128923502060c01106e6030469d821b0922353405c8d4709ea50e210dc00f1a6608a498a8c7d1a96041469b87c71a7d03061b980b91a8e03040078d330452039498a8c7d284234e410d8d4b1a6e060c85186b30dc205942729096843702e46a38491092635346a785c7236d02e60078d33262a123c24e849b1a9600666a780b91a9900460078d33262a31f4a3e800f1a6643146a180191a76004411480e5262a516c63e401184520044048808f1a7a34d410d8203a3e241a47e54019a62a31f40078d3328fa003c699822901ca4c5463e801907ca099c35c87051a6e07546ac85270405099e11480e5262a31f403d82850006099a142c00f218a34ca133c2851a7e003c699822901ca033c98a8c7d00ca1e04828900919a21acc38c800709ca020c133843b28cd0a166a1800f1a6608a4072931518fa34dc0ea90251a820dcc1f882850122023ca164285801e34cc1148d3703aa04146a580e5019e4c5463e80650f02402435980050082020c3678d4508b20cb20cad31518fa010411480e5262a31f4008819b050a01ea0b0c1612046428a007c229001e0cbc00cc22921ee350a007c28b096234fc1c48d3b05e20a2c27281950d661dac815831f0642003c133801908850c8698a810704510c7e0ca86b31a7e0e2469d82f10516139498a8c7d08b2352c00784f9063e35320cacd3f071234ec14584e5032a13e46a6419585e2126c0ca822901ca4c5463e806505fa003c6a5845906410e26008819b27860e240b943218d96000c148431f89361dac11480e5262a31f40328447002606543c0428b8022066c27642298452351c190828b095e129a145c2291a8e5144a0c8d3b06420a2c6998d430336076469a809700e607746a6911f1a9e13fc6a58629239e34f417894730b821aec39b831f1a820a4c69c428b8b7e13fc6a584a30452351c0399451283234ec178931518fa00440cd817b06e61704359902b216209941358d3d000e167404c845321d2038c6a48d45060a0a2c6a745c18b7e13fc6a582291a8e4c5463e850122c635122dfc3210452351c2df8d3303ba51322dfc229096313f46a343218b7e34f41148d4700e6066c19091cf1a850c8698a8c7d00ca5144a3994191a760bc41148d47095235242578d4d23ee1cc427f8d4b0962353c314832107ca16fc69e819b22f2350a2dfc4ff1a96128c1148d4728a2506469d82f1262a31f4a3980650336024448990510b3a1adc2808d45082649a42268d4f01c203141f290e71a851406020845b286113fe11491eb1a8d128e1148d4700e6066ca328d4f0946353424884971a963524313903e894751946a78229208e351a1c1c5b523d908a6008819b045203041c184a309ca13b69e18174894f06546a642298452352c253942b1a6d129ea0c8d3b0452352c007945105e24c5463e94730022066c1c184a309ca05ec0ba837302fa37e2007c5a5001d128e253849b09463532253c2291a965144a0c8d3b05e251cc3d6800e894708a46a584a5262a) (q (ReplayFast.packedGroup 6 0x1f3c3d88a372152290c42a88590e2610b452f90f514ca19942e585ff246229aa389c3d1079a4d2c8208712a55b0abc2bd9384a547418c7c793bf033e49fe28e852d24d7194c34550a987a242a401a84151bdd42a61e88a6907a210841e68a010376293432990a914ca17342178a5f004237bc232924714d542a63078689094f1ff43a684a7277d4256043829ea0830abc1124ad790d6410456b506fa4020b82810d34b007215ec928472381ea1c8a3f9c0ed0fe5405e2928a3c8def0ce47c591d924061f9c3a686f720e93e6604a82e09c770a846644ce38c36455a5d7c23f049600e23f9c479091a3fd20ddc50507920f4428383cd0fe6199c67181bb1f9a3e640ddc3c9079a0f4428387f30cce338c71d81bb175d38ee1e483cd07a2141c3f9866719c638de1908ae68377408419b81bb1fc64a4439c81b327b906ee0dd81b71ba1338e71b8b3114ae2f3c5c38ce30a1226fa71bd017212a13942938e3b1c6d40861908a0a8fe71fcc9354e37940238dc50a4f9987920f447cc47f384f61fcc296821107a2067c28383c9079a14248549021277e37443a78fcf1fc606ec8378a568fe7146c1e891510a061064254819f0fe60ccc93586730fce49b63a683c0a4d7141c934c3d120052956292852914a93cbe7a88f2f0c523d4a7e8d14d1fa206aa927c6830b3605ac91d4c8b99164efa924c2110ce214b43f392218a3a1d349dc4e37867238dc7f0508da0ea42347f051f79c163ae40bf8e5ca3eb1c1c27151df8e0e37ba50cd397143147768af82e093fb27f45e58a5303de26ea184cf8504ee0c243e651cb86fe0f6a14bd3bf07ce0fa40e98296a36306bc1f4519b83c245328c7c4f9231b454428e51738c824e9a8b3c12328b1454e2848fad089612bc28d4caf8ac232ba8a7c135028a00e2494c1d31251450e0f49436a27f126ca314ecf8ca63b3a6acc1d51ab142fe24990bea273076c0d04b4180662d0265ac3cb1969445624a92bca20311d4a2a50e7891e521269dc38d1a75434e0cb939e910b0864442501d81ce4072866c4a12335431e256890ca07706bc9ea4fe587524fc2697c49325fd33d63268eb6968300849ad479b80421e6a59fc34721992cce20984e2881f103c9b14b2d80b63f92494c0e9125106f60ec81bc9647016420a842e87e70fbc1f9868496330be481d4b0ba55a3d823fdc63f0c861fea57dc14b0272168a4fec9fd03e207e451149fd9a5e26324b9ce1d0a35223e25b8630911b0f2c3ea407780ee49fc596407780ee431a31bc3390fbd13be32983e7251a1a2a19fd1dd0cdd08de259862283eb04a497d407780ee056e296821080ef2cfc44680770d1e1a4c5a08afb02b60c5c189831b0a3a3f9c0cf87e70fe21d343af83dd04220f041e183e90c160cfc0eb872282b701dc3478b410c921a4c57d8cf5163201dc3478b410c921a4c57d8b3f0a92223444790e707ce25cc3ad875703ea07ac3f48f8f1f1a1a24345860b0c1a4bf20abc45521a501e60f783e880ef14445a08649220225cc0ad8b3f111a223c11b8fe70fce1fb43f287b30f121df435587990c6218ac305860d13fa2ccc58c850516162c8c212924b23c6118c31b85630aca01dc03c815709de14dc809851b167311942444a7b84ea34a24fec51116822cfc0ad92cb0b9a2ce211bcb3f0a222d040ad86490ce21fb43558a7b02b644044b98511046e2c642948f9f13f908de5a086490ce21fb43559139167e2d0432486710fda1aac2fd8b330c56182c318831b06260af458c87e50f321df43f387b3111a223c2828b0b222a2c8c212924b0b1610cc23186370aca01dc0ab823709de1c2c29b8780a2732cfc53dcf8914f544b630286511aa5056e8968b3e82af056c0ab9028a25b2c2c25f8b18a22b2d0458585fb16662c642128cfaa203439c58c50f58abe492a875d3ad21d31ef47c350e78a4a144c596508583de42147c650d38abe16a2863c511168138262fd83c906523822862c64b005610847ff87e727621f9279cc231232d3c967928da705823ce2804d00918f2183c63d50098c06181463b4e7f9cfe3432131cec51cd2060c68c416581ce00ec03d86b30dc21dac046806503ba126c40784e92012005c0b28263088d324638b86c11922435a81dc49d0b4a40ea861c1d7042142e6733846f01c642de2a2935899c3180c670924c9aaf17cc2f683050c49354e913862a89ff181427f472381221c8a6a2cd451aa6355a85ad02d22851bb60ae86eca15f1444853caa50a4a2a82851cea31c86060c67850a1853e425e1838276a10707841f0508187b642021bac20f06e942060ae8e5ca0e344044ed50678a222a921d2c3cf0749409633c8684a04743240ce416b8bee05aa6e6c55f0ffa1ffc3d987b51b990a5e1a783c1021a440c1e08297237d1da602384290ed2028a3b7c2310edd162611887b30e761622807c55d0c6648842f74fcd9fce08443f8854d214138de7e987fd10061cec3a6875f1c6e3f8a71dc52d0a9a14740cf8dd09c6f0fa437b83c09a9f13e49b44d4d861607a46a683e28fab0cbc201468d8faa1a326a6c30b03d2353471b83cb039e047428c8e3b1a9e025c888914f0b6a16b41a38fa5829613849244e4d879647d271dce3b0bfe388a71dc5cf222138de185937e9c470f746904df9891e454a6e9c1d503f9353e0f4830b223e025c6a6d20907bd) (ReplayFast.packedGroup 6 0x1fbc3a186ad108a226c40a801b00e60ebc423801b0252018c94384e1101223248ae87df02ba101c19e833b030e06240f691c881af483446540718d26100a036d2af06ca3484282851301ae01cc038806d00364adc64488c91b6222641d3829f1c47089c9084db19f1a236e3f288d78e86036619a87de81af01cc34980d901ae0f1c05c83af245d0d9669092af11ae089c0398693004e007446d851306ca054246dc01b025201cc0a6820519120e9c83b889891af04a4039807100da0a7c1d383af003622641058c8891ab051c28b42058d2607fe1e5840282b3056490140b7840a02dc0ff48d188ae3b5a457c09f0599227e30092da80e701cc00d88d5113e006c46d864b0ce21f947c7801b19fe23623e2c5fb1f3d01ce039889f1a4108a6124838880e7006c11488c911b201cc03887c50bfe180c6d8857311ad08a611487c58cd6388a114c8af0036167446c87c511a219ac44d8f8d0fce1ecc03980710c06235c2b98f930cca23041de85290452211a3e2c5cd11a911de23b87c49b9b4dec7c3433f8c96180419f489b8036394a413c5fb198d20564138529102921164228529113524960eb81fc915f37344578d2122d210846fe92130fba051c49286fd256d484e4578c891b9a348400d91bb1196484c9459258a42737f40a0920d8a4e24928ddcdfd0252006c28288df119145a64578dfd22d2144c270814111963aec0f98924a2d337f495b84e122bb01bc03692d49ca7144c94c4dfd80de01b40ce86e7256d373699885d11ca601b432a801b11b223446fe8cf310021aac316830d0b9e373446a4dfd80e601c42ff86050c0623546fe88d6914f15cc2e5489f8a22141c45347318c9a193c44f43b1877229541d885150a26400c1dc8a55076214241e38ff10e62193432792128e631cc41dc8a550762144c11391499ef619b49ce84e29b9309f46e443058bda17cc18280a6a2170c0c8b943b1878e051c1d88ff10a12408e0e481cf2372408a883c339066e2b9a2ecc5d90c55373e1528c5c9acf359c6e74d799af206d40d88df09af3003c0d78d849acf35e40dc81af1acd031624980c4a10f421c6d280f91b31421e07580ed1e69362615f8d8883a349ec00981d0a0e71274222501f891a11e42639087014910f621e876ca01b124c31484cc9fff15b46718d569eff19bc3f387c3067e0afc2ed447b8f661f0c926847b24853a1e2b687129c6b1494294884c9c5f42144ba4e2d983233bc58642f5879a0f4414b8cef13fd0aa6024904c841f083c17a82a89c5340ec9c1807a9be737cc0e981d91c5d37ce96c8e289bc717e42bd82af0bdd34ee69d81d903aa3a1a69dce2d03a638d2661c555099d2f9e6f18d0c94ab0f3491942df85be073a517ca551482149c6164955895a4f12471d0e722ba452236bc08f20e51a8607386988bb311d42ec451f9ffe45a494042db80da013c66141a98352151428e42cf97ce14a4517427992be256c4aa8f7f12a506662bc84710be902ce23780b2825f37cc00740b38a7a147a040ce13069a020405991511d32043413c83cd078e0b3c1b991830332369402181b50d4204bc36b902b1ea2205c69d82db1e411a867608185052a345216dd0b11e110b3e13c83c707b63d4213cce13010202cc8a88e9900de0d347f8837106d648341a288e31e6a0b6c16782791b4a3c847848043036a083c03486a1080a4c1a350c10d011e1a8436e812f1ea205f40f2817291c70dc41248ff106d60d140598f5103ca05cc0be864106e2384c04091511d3204341a68199275236947908043036a03ac160910a8faf164421743d988e6146a059ce131cca042c1a68ec102fe075405987d71b4902ce47183c7079a06648c180b3019a032c1ec40b391c60f3404080b28333020402b81990159238e7098e651d8202041a6837111c6369402b8199049202b2471c1d502fe042c3ebc043037203a409786db0d861c0c883419981023b0470980fb1a2a061401e80fd1e6a03941a681991cca454474c810d035e074c097901f0dba0f9435c8f51201a34ec7844199819a032c0728ec11c2603ec68a803d030a238c1e3834d03321f5c74c8cfd1ea1238e0ea8e1302160d347f8836b229a3a640d7901f07ca0f661ec8f50833303ec7608e13021634540c2803d01fa3cd407280cf019603341a682d31e42024417788e31d3206bc09786dd0d720662471c065035600d447186b300f5238e0ea86e10f024e94272843708963d8203dc03d01de061403d4081879e0dac1a28371042e46cc0d68e13069a3b0495e8d15007a03bc0c2807b0d6a406c097810b021a399474c806f2372238c2728f6b0a3646ec9ed8f611eb2126c22b8080a57b0f3c95dc29506e14a8e04882ef20a149a608284d6810344640208080a07b445481e93d6a15307bc6ed4e1b874246ca3e7ce1b19fd1c4e1268400852f0a5c27183d1079a28040dd8a4d02523f8c9518738852f0f341e883c924d2144c4a490a90baa280419b8a270376293495187390eae3f8c1a88713142a1f7c3a2874d052d1c4e1e881bb149a290c2108a370f621ddc85487cf2576299433286450e260d246f7471387a206ec5268a43084228dc3d8877721521f3c95d8a6504ea215442c841526ae008438952bb9f0229aa3e7c56d0ae6297c87a8a648e2706ec93483d11f5a10541e6851314020cdc39c8351044e)))) (q (q (ReplayFast.packedGroup 6 0x2836506852716fd31765bf852516d1296e62e852714b54f6e506852916d14f566348b850c262b3204ec19f013a482218fc3dd063e0842309c2a51fa90c7e3098f8b0fe21d7c1ee849f23b20f9c0eb831ea79705fc8ec53c995ea149457853c5823650d29e1c0cf0661015e02b805b039d15ae215856aa777307c2948a46a75714a44d253a38a5228c29d0c51321a94e761508e08a7331a4c7ce4a2b84a228aa9c6c3a727130ca410253858bf63ef29c1c253048600e29bece111cb14dee1ea83928ad715ac21688c0a6eb14fc2ad53738a5227c29a1c56d26850ea61d483d702da0e4a9a6d41303de07cc4dc5017a02e4d329b2c42d11553d1e123856f1e8d4d6e4fd8529162d4d5e2948bb29e333f9c3f8875f0fce1d349088f1907cd4d369a68a50a6ab480417153518a4a26929a7c525183d4d362948c28a02f149c80b534b8a3a12ac30e457d8afa054a9a3c3cb034a4cc669a9329a066482298bd3d30be137562718dd50a394c561c28398a5d7032c975530d80b2073a985c04f09c54c1e0dd82e8870b0d041c2817502360daa96ec14f25b94bfe2a381e30a414bee73281831a294bde09e819c9c2314b470852c1a5822f1a974d31116514b960f480e2873f0e7c9f5527da4fa2cba96ec13b007123d619783f88287199413a83ab25b2050c47a52d986924e2287dd0fb20f5388629e851b254e11b42378e20824f069c09352d5827200e2969cf4521c94b062928bb0a57b4d049af4143849e050a447c649040a0c3433682110fda14b4355888f254d4ade5f585291465452e8a58c0080e30ee403852af93b614a455044cb82fe132a955c4710bd94a7643887e49b8f057419c8dc70fbd3f4e3fb8b631fa640fa438cf8f20c621c47f0522182ba4f227e9c3390a2614144ce8bfb0fbe05746e3c74524423f4a438c52d1b8d1fde43887f706422d845718fe7231243141ee87e715062d742ff86030e9a2d7c71d91028fef2d6c58393f90fed4a660cf86d290e30c8443852218a5a48826e3d2ab20e921c64388dc70c9e05341e792918cda1f9c3a6928ba5f641d28a7c1cd2183138c59185209b8f2d846e382110a5a43040a69381229e4a9a6e3cfe70fe21d7c3f3874d168a05341e783e7062e0724541819f1b8e08a2943c329281632b2941c693020d49ee9b8834aa4d30ebc52a525d8542403a921c7bd258113b619c864907ba3e2c8ec87e70fca1fc447d81d70e9a1d0c3af849f1f0e0de41f380f509d948e671d8f868c33186430d80e28fdf1fbc8ab42b9a4020ae2919c52917dd43162af90c4a45f149c4ca52298c6e3e1c55182a517ed1bb60f886eca41b483451a43b1828e0ec2909c3e722060c34150940c945b1444514ca290a52149c5f24a29945a14945144cb399663012195c3230656038a906c52917d9473e5f78529146d472650b91c78a522e728dec1cf00b246ba8ddd14709c5393e6ad8e3f0586393a8b4c33724713d5e8b48da39b4611e423a8d9e9b473d5c2418da2a2d336947b3847d1eb145761778efaa29f36fc28d51218842447e7f48ed0a1bb08c444050c196b214945ab50b98a223e9283bcb9d0a4a2e82601cbed0a4a300a0b0c16117fd40fe5f7852518094086582852516013f061e884e31646073a7d2d2f117f93e367ca80769ccf04040444e53a6d2072270dc29504cd37f69b381c89b63053470d4d75809a073a690c1e10391226619788989967149c51b401b80364082596c01b16592ebe00d8bae9913006c8a74afb80362bea4fbc01b217124f600d8fa49227006c489490f803624f22d1c01b0b45241e00d930c91eb006c4fb48d9803640fa00cc01b0031232e00d91c69193006c9ed48c180364d5a455c01b121d226e00d92289133006c8604891803635d243dc01b1ccd21ce00d936490ab006c9ba4137803604da423c01b269d096600d8258908b006c9a5483980364c1a41ac01b239d208e00d911e902b006c89042478036091a071c01b01c500e600d80388f771f0c3dd48098b9e265a3dcd3f30f711fbe7d685ca8e6307bc09692908d5b3a242ad46a1867241d49018fc107d2044c0d981a10de614aa338c57327190fc6216925d09c502d605a924106cb0154271433d816a490402b816a85bf198c28b41ed8fa24b6a0c4c01b27da00e20b0c52517d1036e00d90dc81af0a841f840c98bf21a12056c0f102c101ce00d814926a101b68de866c80c7046c0ba4027a89605d200dd2af0a22006a00ec5671965006e03980270796032403186930d0a007400d814d05be0dc200dc01d00c6348400d91bb10f5007603983af1912006c1d38899066a3484327806d004e0f2c03186930d0a00740564063804e348403983cb00da007403183af074e0fd400d8c891132193c19a80ad9ff204a48d781ce80c73484036889b061a018c41a8823253a1b8a031c01b00da036c93488cb11b24a0c26088c0804f009c28280d6804f018c056801d004e226c0a88dfc815b226c40a80ad00e60e9c398801b00c6226400d884727823222056c01d004e226c0318151019201b40398329015a20e44398855112204b40c4800e80c701b403983c7075e018c147837080c701cc0368063051e4f7a037c2f90d41018e44d801d00e60ebc064806d065202b40378063107221cc42a8907115605746ad8189813e23d20c3c4070851018e39886710fca) (q (ReplayFast.packedGroup 6 0x5240a784e296eb19ac06c85d296e7298409689c896d337fc2108581223d26c6524812d13612d065c68b89171600745ba4abda49a4cac5b7815716d525064a08db718fe2f1a527cbd117aa00745de41578c02055c2214a1f81f240324e1c0ef1bf109b61e3826c84b309643ee4989806a2d02343c38b22cd045e08b86868f4701ac69945bf81d616fa0edc1db0f45244e22c8d36921f204c48947978c9e4f0234cc30d1a8503060eb80c08013076c00443b185f21a621d1c5f9265d0526409890e803b195c00e4137826e05221a7cb650a4a2dca06cc5cd0cd63f4c06c83a307620d3c3cb8b8d16ea19345b4860300d91e5e11480d90cd63f4c1d183b1069e19cc3cb89890fce1d34695498992b2236c55e47978cd63f4c1a786730f2e262446d8bbc8f2f37fc113864f0cd619cc3f8875f0fca1d0c3f3874d077a4eb412e9212869f19cc3f3873b0f661f942b0924d1bda4cac7e08421069e3fa43cb864d16c90ec666583a38cd63f4c1d182290ce61f943a18ae912de18dc58f43a38ce61f9c3d980d9265608a41d880d98b9a08a403b86730fca1d0c1d18c49171603644e143a384520e8c3358fd3143e01dc33987e50e8646248be834f246a293c4ae8a8f0c6e2b0291ad32d24062d428c2c4230ac6160a527c3d1025219cc3f6877d0fce1d34945897d172e2db421284bf08c6061492c4a1f80ee19cc3f3873b0f66082c1a98b8b0c72492c5b64941943e25040fc8a4ea24312fc7c4508595d24cac5724fc18ce61f9c39d87b30ac244849264e81999601da1d8cc99163509b61d793f3076109668798258845309b411483b5079a0924a034e038a5228426b9c9a70a522512114c26d04520ca493483af079a053c6b9830125ae377a634c6630c86512c42349bb85d60ba419182ba845309b411486c504924d14634859d137535ce8d18249053e01340449235019a45ca634c26d0d8a08a412493450747173433583a31fa508a613685cd0d8a092414382290cc616742828377029a0e243218fc10a3614b427a87ea95a300dc429c61d08e6037c8cf934a845309b42e686c5050e214c3358fd304520e8a429c6410c86214c1ee85ff0b961c3c4b943a38c9249241d149bb8a0a0dda4cfc41509c211cc966888f81be3752429c35b09c509b62e6826c8f3710ac42347878a52267a1d1d3db0f0e14a41d18b468f0f28245088a07084a380a1d1c52912f642145b24385a85a2a521bbca0b09da3eaa136c26d06ee223c0a38853028509b61bb83b106ee223c1c285131d022b4433687e70fe21ecc3a6875f074650bc3c3826d0fb90e8e29385291ae50e16284837798d219941a0827507420e641bb83c727be1e6c1a08665074209d41ca839903ca0f1c1c283a327250dde63483410cca0e8413a83950732079444789bb070a05d495e83cf005a192433687e70f660ddc5ea89c50dfa2972634cc69279a19ac8c2851698d34f341d7888f0c92141433687e70e9a31a42928527285e1f749a28421044e478c61953cd911e192433787e70f662b449e6814d09c610849269249172d4f36324866f0fce1d34a1793cd16a61bf44bf53cda842507a634cacd18d234ac5c25345879e4d12447c88f279a0ec41d0866504ea0d041ca909302854f3644783410cca0e8413a8395073207949e683c727be0e8c1c2879b2725512e22485caa79b0d0433283a104ea0e644dd936904f526ee1a08665074209d41ca839903ca423c87b83df1376034c5bf5393a416241a5bfc3410cca0e8413a839902de471441c49bb8742460c9cf829e911f16744dd888f0762326428986490cda1f947c7944b170641f45bc488fa79a192433687e516fe0ebc4478c9910e24e4a5bfc6490cda1fc43af8c9906422dfa9e6c9bb2799512e2768bcb20fa2f024ddc50513752dfea258a8e941b351c48349bb8a12198c4dd9445079e43cc0a6807306e215d422481c926ce140c296827d0fd526ee905866b075e1a544dd83cf25d926ee33987e70e9a1ecc2ce89bb141a41541bbc55d0aea15dc2c192dd06ed283650684ed16fd513e127805d06e1513696e883906e126ee1ad89bb09c5512e92b8b50a8931ff48ce463b82ba18ec3ef54458642282a895c61320ea47640d989df0c6e24d24ddc4210ce61f9c3d98a0b1ef63eac9269133225634b44dd538f82821b4a8acd38f046e4562a21c6031d9d51064db8527128150fe1e583b904cd50f63a187dea68f032c9a354398cfe1a0417153f9a7f22e12a1bcb97054a2a4248bc91700ed50ce29489a8a863149c4de542f9426299c69589e89d070f2419480709d0319343278b7a9ae72e143508bcc923b159c74146078c0e24746b98e80a757192c9d553eda7da282a0f0d19b03c24f768cf836a80e70524127824100e505261e7914106e205244234073879e01cc423836a94174f74505542d9a562ed2a15d2eb0a35282e5038525141550a630783dca75719343278b7692874eac4a15427941e14a45b55425885600e2811c3b92045508e8fc8e110bb950862948d2d1351507e5db8529144950765488b531e322baa568cc71171a184c568541b81fa0f8c941541996de14a45095417963614a44ff540d88560d0c96e53f98a4a2dba9f9c251280d408e1e585090282408a9eec52727b94fb66ff8f78a7c3146c29086450a8a45329eec52916cd2dfe54c8d2b17a5) (ReplayFast.packedGroup 6 0x19ac2e9493f8986309a480c64f0cda1f9c39d87b3249a2da428287f7265625a492d8b1291af14147d548a58c9e19b43fb88a515e23f045d848a58fda1aac3f387b326560cb45ea489f8152038a31dc179237250240658dd68c2714945b6451fa49a317218fc96d04bb14944b441a3927e149449d415f926e14a44b440d98a3e03649d5866d0fda1aac3d5866b02be068c5a28b5d16be1fdc35083bd04ba2a0c44f8b6084bb093412e8b608347057c06c93ab0cda1fb43d58613063e068c5a4801d16a5068e0af8613063e03649d5866d0fda1eac33586ab03460ef431d88a511ae0074a0e48d7950e227c5bd48a58ace4eac126825d13622dea31dd3ab0cda1fb435587ab0fce1ecc31d47998f66421231dd3ab157a2d0218fc61302be147c06c93ab0cda1fb4355877d16a22de418f863b151e2e5c36ec60525b518ee45284f308422e5c7c08b6c863f4eac18f866c8c27057c06c8b91275619b43f686ab17260cb45b544f38bf6093420084e3256215bc0a592d48347147c06c93ab0cda1fb43d587e70f66053435084e30842068c18f924d16810c7e3f387b3178e2e2a0d1cb89249a2e420afc0d902be068c9d5866d063e1f943a187e70e9a184c9148950863f4eac33687e50e861f9c3a692291331068e0af851f01b24eac33687e503460c7c36e84f311ae19b43f687ab087600743f287990e8618ec4c748d78fce1f0c54b8cd117851b7633687e70f66053435084e3084249345e88b731779068e0d186dd0ace057c06c89b1275619b43f686ab0fce1d3446b860100da4b6c55848d79a562b0a36ec1a302be147c06c93ab0cda1b7433687ed0d561f94480896b11ae272c4ad8f89097e26924b5c7ed0d562cec53c8f89097e2c5a480c7ed0d562afc6288f89097e307a36ec7e50e861f9c3d9814d0d42138c210924d0db9068e0af851f01b24eac33687e50e861f9c3a6866b11b60ef403b820b025227243f686ab0ba64de422789010876145c0d1815d12ba269c89089ce834739840d1894582f236e434086ac92032b0462a91211841236e0a683cf25151a86128825882bf147c06c93ab0cda1fb43d5866b02be1a845d38ba511b60ef43fb8ba9049a097246dc24904b21fda350c15f0a3e03649d5866d07a21fc43af87e70e9a1fdc126882689e7240457c415f8cd603649d5866d0a3e057c18f86a1077a1f943cc87ed0f56236c4a2801d0876263c0ae84f30a5a146c9ac93711f5a05d4730494592d62f0a480c98b11ae2efa350c7ed0f561f9c3d9814d0492138c12c8421249a293a18fd3ab0cda1f943cc8743131a2f0463f8bd882bf19ac06c93ab0cda1f9c3d987ed0f561aac3f287430f32147c0af8945077a0af439d88db12021a8419a8e5b06fa089c12e8837063d240646d866b01b24eac33687e70f661fb43d586ab0fca1d0c3cc851f02be25141de93ab0cda1f943a18637057a25ac4808905063d25ae2b3866d0fda1aac3d58601088609742d4806d044e093422a91e31839236e06c815f11b632644e548db92d6036433593ab0cda1f9c3d987ed0f561aac3f287430f32147c0af8945077a236c59d8b17275619b43f387b326560f443f287430fda1aac25f8631061a1b744e0c24d0bf613c24b5c0d902be32646284945829a092427182590842493436e8945003a10ec31d89c4928b312c60e860124611b764e08637188d13c617182eb1f0a502a0afc51f07a206b406c93ab0cda1f943a187ed0d561df43f3874d0e761ecc3358945077a01dc72d8fd7025201244e4896b0876068c0ae815f0262269c4e786dd097e1ae43188ca708c1068e3f287990fce1cec2788fe9263e39840bb81a302f125ae15e8c55184248c487a8609209a3e1a4a2c7e50e861fb43be80d9029a09242718259084227240158c3118923e0463846a192ea00744b5451f81b2147c4a286a092fb14a45a34945a75619b43f687ab272214a45ab8b6516d60074a0c46a18a3e03645048a0f142228142b389b08a3f19ac28b86a10a3e03649d5866d128a2dd48e380d9275619b43f687ab0a52507c5d9801d17592516350851f01b24eac33687e70e9a25f469589da8d4319ac28b8a330a9225143508ba6946728cc51f89450a4a294a4bec94501b24eac4be8a2114362dce2b38b7292fb147c4a280d9275619b467a866d12fa1fb267ac7e70e9a34ac4f2494581b24eac33687e50f321d0c4e48945178231fc4c6494581b24eac33687e5128a1524350c0d9275619b43f8875f0fce1d3429486a09393313c31b89c8928b1e643a1894514c2292463fc43b0c752f1e87a8b6c96eb1f9c3f287430e9a44aa5b9c60f1d6d26c63078cf492fb25f435587ab0c02007496d89de92fb19b43f3874d285d250ea09934d26ad147e3358bc7077a2dd412680d9275619b43f687ab12fa147ca13825d15d6284c9cb897e8a3f19b43f287430fce1cec28f894313624864a1949b1949618dc4a3494395fa27fc69689748a3f093433687e50fda1eac12e89b12776235c4a1425d8ace147c300833f054216ac18682e104ba502a4d8caf912e234b44fd497da75619b43f687ab00ee26c45af8a1117222e5c4be8b7908764e5431c88b49363082c09489b116e6138c2108c7f1a66273c3cb8a669a671fb43be8f81256d31fe4d38797147d2f1e5ba824d0292243e215842d09c2243a0a4c3cd248a))) (q (ReplayFast.packedGroup 6 0x166a028c1e104da02e4146805101123f641fc48c59f06271450241e183c2141c9058fc301720f1c1b8804f03c20a2414d85d318d20fe418583e30196065c0444137813602547ab88c4817304dc05c83af0b7709249a2413781720ebc09b80b9078e0ebc97c83430b7602e41d781e1078e1f745c48543078e0ebc90580b90fba26940f0850706862e249a286430c8237242e98b610c362dea5b0c3af05460fe2502cb8718da31ac69f8c608b77482c2dd497d97ce39722ddc0b9075e07841e387dd289e10bc20a8327065e21ea05cc0b90a0a07822a2c5bb053d02e60f085070a8a0f1c51585d327be02e40f08b7f013618722bbcb61140a2d5a2a2c5450a0e07822a2cbb3051e15dc2a29199174d15161d78bb30aee0784197832724160f1c14785d306e23f0c4be814f0c82190c423841f08da463c07185450a0515de90583af03c20f1c5c984490aee41541a2834328992e4e5d9828f078e0ebc267837109c217345c94bb3875e07845d98bc6979726c41fc4bc7878e0dc412083c706d60d14321864106e2138c46493e097670ebc5d9834306c20a7c5e3909707f12f1e5d983af029e482c42381e1099e17342248fd309c226da5d9c13b029e482c0f08749120e174a5a8c6630b46172a4d2d44f1a8d25ce4db8a288fab13d44b94009821a00222d7c5af09f51aee35d87d508ae116c7b946bb9ee2346c22c8f6e87f7116c22c8f40876715cc82a43a583d21ab20f0c6bb0a22078435d869107660f1c1d287dd268a04dc6548b890a360a3c4d283fa8d7707841e383af0d7608142e2814d27d642740e4499b98322fbc2608c0483c30ebc0f049939336264c26089948fab347422a8d1e83c309b41e381e1149e0cbc3ea8b510a2d2dee8f48b7a9713513c04d8415139116de2db829e937b2e244de84bf13412e46238841e92773eb449d4b699f5a47b440e4a0589822d620f0c1e11722482c1e38371029e3f0c1a189c90faa2da414f8327140a2ecc3499375176b11b40714bb397222e9e7238dee940b28140f04b6983c20f1c349828308052a1e5b48cf0901732fc543880a972307841e38b90972726dc7e94b918d26401a405c80b1981078613681e10a2d2e2e6088ca29393211c4e44b89897a130c4d44b7ba5ae17ca5bcc5f919592dd63fb899c96e705ac439910c927747b42fa47cb928e25243e5893a96d33c1422c8f0896bf00442f74b5d9f5a16d440e45f18bde17c404d80da96a30f1c1d993e49347268c7604b419dba363c1618efa96173e442694acba45e24e2560c5b91a812af62fe8212951f341c22a8d08950f116c22b8e7a94a742841fd4a4fa3ce02240a783708fab1a4c3ea4a3396fa286e3018d52941f274c62c8adf173605747274a058d260f1c2aa840307fa0a3c7e1919b0a3926de58589b7259e34522ebcf6d1ece175c7904a03841232446b746bb84da145a0f0c5111a9209b41d986bb078e07844d2851c93fb12fc2618b669397190c20f45778c8615d42bb89c9a5ba0daa4e2c4bd187d27062678f6c936f4a9422a8d0e9363038483049a583d2451407083e29347116c75d497d8b2e50347e1490fa21231aa35dc66106824f7c34883b3078e1aec1eb827d262908be487822e90ab22ac42a496b885a45d248bd1c9122e14a450d8e95144125764d2801d1835245e5d68b9d1d2a2eca46dc6490c063dfa46bc51f082a1482409c52b0ec2119a3ccce591c223b4a1a7c64d20bd09569df91b11fc5036612a80d906422db419080d90a4a2e0a06cc25501b1091e113917c81b30c8406c834f1416482c0a0898926f2147c0cf82470f32322c57347998a4a322c572434f86420364505850902820d3c32684e308423bdc62e46cf91ce3ed2309c099012a0ba212cd14d27b9095628980d88293204c12a81490d9e4de42168846848f091c12c451fa6ba147209bc7dd21e610ac09b4385829604e4455433f8b9a270206cc0d9070a0cfc3098505170513c64be8a02867f13c41c28a0b01b214141c2833f0fba108435086730fce1ecc28f433f89e20cfc1c287db0ce61fb435587991f9a2b9a3ccc79911ae3c6454448d7a4b625e4932894c8f3350dc677433f867e13c628280d8867f03640dd83850ce61fb4355866b077a1e6412685fb0b9a13c418693f9067e18c45ae8b81097a2daa3ccc38518ba19cc3f3873b0f66493421084e302521fdc7f18798870b03642828385122e235c4fe91d891af193c33687e70e9a236c4ae8917070a193c33687f10ebe1f9c3a6873b01b201dc46b8e5a9227101c489495d8c9e19b43f3874d12ba053494c907492bb03640dd83850c9e19b43f3873b00ee3f5c094864f2521245e1c280d90a0a2f2c2928bb491af14146e68acb1fbe2572452c4c315650e164528229070a036428289a2914b0e1445285cd0c9e19b43f28f8f0fce326439d891712d614a47eb8a41025a26a21c2c38501b2235c2828c991fee4f5248bc91719e526962618442870b036428288d70c9e19b43f3874d114a173432783850a4a2f34632806d1741235e33580d9114a17ec7cf85050d29229646b88a4934750a480b48d791ae50a4276498d8c3a138a4b5d42914c5235e32780d911ae141496048d78cda1f9c3d980d9249a10843ee88d6920314147bd48a581b22294480896b1346141429289b692d7036445289010a0a496c64c8c5e92b7) (q (ReplayFast.packedGroup 6 0x20412882d306ce093c1ae85bb09c610bc20b86770ba516ee02880d9079e173c80142d380e60f340408251049e09041b3868305a61516271842f0e0e21cc2bc85ba85a70944127824106ce1a0c2b984e30e0e21cc2f98ce305a508e670b8e1908b23282040c073079e02042e882390a8a0db41a284e302f637ba2a2c073079e08e45688073079e0d7c04085cf0472174433b86451c4a187211cc073079a02042e783cf0d0608e42a2836d0c860d0c1a28b8901ba06ac3a4454580e6014434183cf010217442e7823907b628a40a78147099e151401b8ca9089e1aec04480cb25d6467c28e45458276053c1b5909117690dae06d85e1013217c211cc5070103014403983cf010219d20bdd297111e2012040c23906da0d141a186430c82014403983cd0d060c14040836b0ba63eb4341867109c6145c43980530b6e0cc40bd819c86d717340b58309174e2e2402982fb053d02060398683079a08e41b686430c820c141a2834300a20f3c1b58b8901ba133c271850910e605cc02980810a890dc65358529187d0dae03986830b9a01441e684cf04720db41a183450c8619041828fd301030f6c271850910e6014c1b58e7f137a02021b5c50917a108e60288073079e19d446a807306be0ecc2e9822f89c205aa09fccdd179a3aea058c3db06d501ce11c851118aa08bc97c881d045e04fc05890f300e5099e3118266827f04fc70d933e816308bc632881d0b9e1734321864100a208bc4158a5506e20a546e485ff068a05dc0128fd3039e1b9c05889b7082a146c296821112c2274c4c883170d1920ae0a6822e903b141411c457581c2358211cc22f047231a2133c09907b624b443b8f29126508f66338525187108e61178c65103a099c1178239189217440a6867914aa4bb211cc5cf0aea20c413e9344800f08e4003823c903b009401a8031006e099c2bc8c270bda20ac2fc82b301ba03840c485470a0e099c2bc8c270bda17e44158811045e20742e98831804a00d401885cb16a219044188516984f309c1174267845e099c634d20700e5099e117826718cb104c3ee4a0584a205aa2ddcd5701c22e22133c22f0b76099c2e785e9045e28148a392f2940b1f7411745e9819a033c31245e18266036c2f485e101a628124bed0c9039d099e117897d267e0a5409f850904cd25f611785bb12fa31561178c498d42174a618ce6f23fa39b24bec0510d2a30c41178517099e1a840a6934509ca3f4c6fe86850bfa17542ce83db052a25f44de93331ee930c6117809b00e6309e20a87dc983b0f744df494f9bc20b8a117c22f0a26253a5e3c0d9201233cc5ca499b9f06266a5d3c16b0bee21cc182494f845e253c28a900295972dec6f7846d1009253e1178147280e09441138649229113b64af894f129a33a42764a4f83e207bc5e741f3937e07cc4c843698bf219d21b0cc670a5e314a13bcb9b04b3057462c422f845e293c02680cd020209648d182490c8202e212cc22f04b20a541b44259845e4aec1178a4f019a01449918641014e031c0428847068a0d0c065825904ee14441b08acb16e6173406c91c106d52b2e28e85570d0a2e9c2fe49c98a522522117d20b045d106e09980d906d740247a9422f86d609dc288822f1fa601442888a550a0a502411783db0836036473f89d1138e274c2b0860322b626aa20dca55178e468a1b5c41b06e20dac2718241049e0d14565441b84ee13840a7813b0a22014420d825102d61734455859b06d219fc423861d083227242aa8e8904b214724e4c0d9183a27244ce4c1d936e46dc2ad441b84ee1414270813b0a223f4c60e83611072309c55e89b7083619142dc8668984f04ec60e8b7b1071307613b85111fa613840a78369108e2f1c30e84190bfa306e10989b6979b115c75e4277a41609dc52a91a306864b741248641183601441a2822f09c22f3428381770a8a133c4db84190c392f3628b8fd30ba611245d949c981b226dc6098bab146e2d8c60b860f23b519d606c900284ef09dc120824f139200d433a84e3159721cc6f7467584ee09445e68acb05be174c33a92ec85bf197416f4acb84ee0d84120824f083a272213bc369179a0dc40a7805101b209dc5278acb0ba2400a565c0cb229a470456580cb0ba6141c3a44acb984e0a24634427786d22f341a19245289a01441ed80d904ee17342e884cf0266145c804918f1596266c7a84acb87b6098c4de8f7684ef0dc40288c1d04ee15161ed8e7f159509de1b8836909c20d0c618829f0a8a174c13b8507019a038426b8451136d15162a28bb29863014427084cf136e30c42e9850708a203849e14c3189c226dc2248c278b9e145a60ed18f2811306e527804d0202033405c49a3934633725f3c4e112e52f365e68241049e27245bdc03516f52f665ea84bf17610cc606e80cb06612f469b3912f0a392f361b48371178f0d0c5dacba725b92ece26789b6974f11c430e4b9398d614bc62b4b8985662d7a5bdc4711bdd2d8625485f49467252429489aa940b15e42f88fb10c4920ae2bc85f48e93461c28e441d8c8a107430e45439466274a1e3c46f0a850ebe61c852914c909b685b8bb510f507868898a2f25c6400a028c3af00a102e617082eb0bf24e9a028c0b900a20a549ef405180a202e41e3920b0e92094441586410c860d0c16d8197009e0224215832f25ae) (ReplayFast.packedGroup 6 0xe8400341db8672480a0c6d431128d05664ab85271269052608981da818b293c06281f914ad03164c88a4f144d01e60c6855308b62342003c073076a0edc028823904a2031406c800718f6274c5f08b9b0caa17348048cf31bb61ff440181ef0e9a1d7c5358d2b079e209c56f400784721a841a682390afe01441ed825100e60edc06280d9068a04cc8048ef3076a052415e80070e1640ac2fd815900f233fc3fe874d05320a1c79f8ddf1e220c4c1508f871b85056606c8b55175619541ae414981b205640a48cff10061d7c1f3831706b10d162e6823882b303645ef8b55068a180c32a8920829303645e3928f15b101e606c8bc7251a273403c8a64818b08e40288073076e0ed42e68149018a31e44e98be1173619440ac81ef06bd0d9e2b6822516e505661f48ddb0eb217fc3a684c50f990316028807304721734324866f0fce1d340a483db140a15b42fb8277053210841da80c507ba17fc3e682a10d423e1c4bf86fd1425031633787e50e861fb43be8ba917b62d4c45c898f11760f7419c815906f2169422e80c51e7505260288073076e0d9c1ed82390b9a28142b685f704ee0a741438299076a0da435084e102920d6418b92f507ce3bfc6828f3b0eba03cc22c86ab07624b6a1accad913d618141ac436997562f743028cff10021aac9188bb886cf0d9c02880730472173450283b50d420da21b7c0d707b90da6324866f0fe21d7c3f28f8f09c2052492b84ed19fe1bf44f2436780a201cc1db82390b9a28143508de50ada0d9c1338faa86bf1a84535435d9aa612fc5dc435b837e42221acccff0f9e20040f786ab25b625821a2c0d917be2d546958a9e86871f1c071423980e60edc11c85d284ef466486f85ec84931fec49d423980e60a741ac835b04ee09241e7835d06de19041a180730472141402883b701b2190c7e99217050e073c0558d470b9617fc0e4819f16fa1a243fe874d06bd0d0e11c827706b609241e7835d06de17e49cd8345068601cc90b829905d602ac2ab818886bf0f0483a863917362e3c8ad8b7086bb053413b435b86b208e413b83cf00e60edc1498287029a485c1b786410c8614141ad81cf00b2451c6a391c10b950d6e1e781c9033e1904199835d0bfe2df4344926d0ff90d663ee827786b609dc1af42d3830a32f213bc05100e60a4c1ad83b706ee08e42828fd3050e0a642ce83b50baa138c3838ca902ee0f342ff85ad0b66186c1ac836907b64904053854304ee2df43448d530ffe12fc3a38b7105a626aa1e6c5730a0a0f6c1ae864106de1a0c1e685ef24820acc06e81ab1ae229344a48dc714290d762b9835d0b950dde1ad84e300e6014406c85730472141465483770d060d641e685ad0bde0acc06e815b1ba90dde039805101b215cc149828706de19041ae8f9286d317e41758b231bdd0d762b985b51f5a458c3f785f501c20da21adc073047201441db83b506b61414270940907b63f4c1ae80d91f661aec25b837704ee2df450d838994d214a461e435d8ae619142dc8fd307b613841ae86ba84ef09dc4e943779cd632f422b8e6c86d7274430189d286d317e4053423980e60edc11c85d283e707cc4a4423980e60a7403983b5076e014411c8359079e145c1d9867484e305ec8ef4239899e01cc143829305320edc0288695076a49141388369029a1f741c484210c82190c8e585171fa63e7c2fc87d501b213946fe859d0b96140c11c91590a5a072428c82ed118a0ddc68f8ef11e1e3cf47ba8e711ee603d40ea803f0412042c3d1436984e201cc1db80510d2a0da4342427180e60a4c267828700a20edc1da82710a2e3f4c922814d0fba43cc1c483330c82190c8e5836b0d2a1a142fe841b261a28322a1ce451a8a1ef4728441b8baa13946fe859d0b9608e42ff85e318620ddc0bf85c718390dde66f8ecb1d3e220c763436b8ce61f9c3a6925503910ad6296850c84e316741bb9002810315ec1b5407380e6094413880810a22174a039c0810a2209c402883db00e60ad420d4367885a1e6a15ac271010217042e99091085a10ac42382678c8a1414334407384e2014403983cd0d06138c0a7813b056a099c2e988ab0b350ad61388a050ba509c62e782710b9a3f4a138c073079e09c415a836706db09441afc35f23be138a1afc17b09c5099e06c80d301aa099a15ac07304e20f3c15a835f079e13841b683451bdd0d7e2e6899e856b01cc1e7898d0102141403980510b9e09c406c83cd07b60f3c7d6851306be138c282941114b203641ed814f244602248e082b502023cbc507435f8a0a1aec25b835f1cfe0fae9b38d4b0a390d7e2a189d086bb3a248cf8dc084e317340398683079a09c4271835d04820d7c38388c886bf15cc67191e90be50d7603982710d06138c040850500a2173c7e985130ae60f6c1e683cf06da19041a18345060a05dc92088731f5a014c33885b7061a0cc48a686e71ae21f2a138c0730d060f34040835f06ce0144289814f06ba0f6c1388ca91e9509c604080730d06144c1b3814f079a0d7c1ae82710ae6089402885cf1fa60f3c2dd83eb0bc31924336929d27b50fae61a8a5f18ea2b4c5eb89c703de0c5c1f545bb884a0f6c90086470b7216ec7a6845524922aec5dc92f5187d16ee5038b7112f61bf45a3435d8ae616b42f7881105664db4066932085a718dc612408180e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc216842b108a470c13383a724a2093c14f90c904f7393428b4267874e1914928827b06520a0c13383a90a2d09ee1d3827b16f2412414f838f07f109ee1d3824f053e099c0658fe50179099e3a4915103560e4c01983d5171102ce00585f70b9a379434986851f7a4e642b6824f04ce0bec1f7832f1a52454428e80b30a7e038a133c56d001617dc2e683a727e20fe41ea8b89006606ac13d400b800e0c84133800b01b20f2c2bc93850bf616dc9fc920b0802235c339819f0fce1d348b682a105c60c3437189fd0aed15e6003832104ce002c2bc85b701b20f2c33987e70e761d347f181290392067c2dc852516da333454245b99706333454445798642099c005800701b216e42bc85448b732bac2bccccb025213c2133c00b0bee001c19082670af23e7c33586950b6e19cc3f3874d273a440a2bcd3f90b6e19cc2bc83cb0fb63c647e68a888af31f9c3f6873b0e9a1aac83d8fe3025207240cf916d05421f342ff862d0c560afc2bc45b795ca14945734579950a12fc5414267801619ac0b5842d085615b46f2857907a20e8401c85cd24f2099a2bcc007064205ac00585f72732507421085cd0ce61f947c787ed0efa15e428285b71e3233fc54645b7968e2d3c5a28f81169115e63f8875f15c2495c5364545993201da278d34709c64e048a380cd283510062008385870a138a1e3cfd9228d0d3e08082ea867f12fc9428b04867b189c42941a990e22e12005c1a900164e14a2242f599d22c5a005c2f5145e0bd400581a907ca001c19e8fe70fda1aac19f8a3f109a32c430193bc867f1f947c787e70f861cec3358f791416078488985271cb6508c15f8ab2867b06a41f28e3485eb001c17a833d16362dbc52087970a2626a219ec2f50c9219b43f3874d001614a4a1742f58b9a0bd2184c077147e2db490c89a685eb001c00585051fce1fb4355830905ea10842718129067a2e2c240862a867b1924003806d0c0601dc1058e02861314147f387e51f1e1fb435587e70f861cec184833d17162d5c580862d1cb64abc15f942286130c2451f433d9fce1f947c787ed0d561f9c3e1873b067a2dac55b8b1725c643fca11433d8c024a041a7862d16222ac45b282bf1bfd0c2603b8b6d2432144c4d342f59fce1fb4355877d0fce1f0c32482b58a520ad495b8a1d14610ad603684bf0c061174530843b1491002ea2285050b9a002c33586690bee15b4322827701ba029c5af4277a29a1d22005c66b035205ac2e686690bee15b4182846f08ca19143498685085a09dc19e82b50f9a3e1490093a9014e144c5d3936d019a0bb44a280bd266e04942698c971a76147429693ab0cda1fb4355877d0fce1e243a681a900164feca0c400b8a1a0bd4184800b0c0a28f2184c6051461002e21083e5097e18c422e8489093a002c8098ea085eb32046b386ff0c0e367410485a5093a1b3a15ac5cd0cd619a42fb856d060a11bc32285ff0c4a03748a682b50a3906ce3df9126835306cc17a81bb0cd6001c06c816b0bee15b46f28c8d0856253c1e382af0a1200e41de81a9067d0bd606c816b0ada06cc33580070bee37942e686690ce619143f383330e9a13c40199337024a0c2417a874901ba4fa45af42f58a3a330c1ed851301660ef42ab853f0d0a0cac14f9049017a0b841f685e905423cbc17a44f1869637bc1578de308de17a47d391dc876b3d347a884591a190cfe195833e836717341da83330ce61f940d98871283106ce33987f10ebe1f947c787ed0d561f9c3a680d909e2326c1f483bf07820a840d987cd13ba17fc1fd44f18ce61fc43af832124ae13c2014c209192200a220ec62b25b62292207ca7d13d22a4490c895e87f748c495792db23910ed606c85f70cd6001c1e990db01b215b4335826687430abc1d14395815202ac1b6c61906bd08e6349868484530774207414f8152072a0a1d0b120b2083a039c5730fdd001e0a1850700e6050c3318051000e0e841a08275072a08a4849807306820e8413a8e7d02de053c483422980e6050c003834107421b1411491b323062dfc1d9885910ee379c496414380e6014411c836d000e0d043328275072a424c0a183411cfa19941ca81e526d21d221b6c513000e01cc3328341047209d41ca8e7d03ca17349af835980c647d209dcd0b07f62a3a039c239027636c40394291818e0222128cc350a4a3182120c4bf127d051e31f835906d104ee11c807304a219841a0813b083a01cc3308341230609f41cc864522a248ea09dc239048201cc905814716f604ec41c83b484a30db42e9814f027608e40398251052228ac429842b0af10db611c8073230609041b6424f84de09cc5c44241847201cc36282911fe2460c3418241049e15122bcc683249e166c04b88aa8aa72e4401c454389863f12276c5792551107620e8852898b13842cd441ba5124a521e6cd771bd2336c0c08e30876f26f44c942298452094400383a1076e28ac34183cd0b36460c1a091410ade214a1e6c22904a2001c1d084e123050ede1148007052309441d09183028e09441d08de5076900fe01f8290876b460c09d814f01b60d048a0805116f64b74137822505620da47a1839303ce46321bbc27306d333f49bf851c86bf17c404c80db255600e21aed09501c50d6618583030bdd08a6003834112b6199411485730c890d162598d568473) (ReplayFast.packedGroup 6 0x26a45b79219148118b64e78a6724322e5a311c007282d103e324941722ee1cec2c4840e8c3b10943fb461b811202f4985426d806209b225ac509096910062fb84008c0f1a4c9ba45e3827224f208bc067022d176600390e48a7f03dc7d444b58a2a4e821d2c67f074906269158188880303847ff43d999520d2a1a1d2151c420d0a138c33d04e2150a1d5d07919250e8630185d88293127c0a44367a4364ad215ac9d50a5229ca155d02d24c109de2e6800a826f26dc09b4225a41623020b6c53f24a1051e439851a8017001c0a382b502da0894335800b0a2e2624905896b115619cc3f3873b24a207fc19984e302520d4c311927c82db19ac05982b5044a1a543e2920b044a0ad40a3800b02824de44c4896b0a3e00e442281a507b2038415b85e2828f19ac112800b06de145c005866b056a0eac11280b306de192433787ed0d561f9c3a6816b085a379421588450d2a1f142b685f7049e001c3228147072605a40b6819306ce1d2414f82a1033e0c3413b86e322da4f2419f861a84ef19bc3f3874d22da49f2112c0b300160e8415a8513044a17ec1e8861d08021414324866f0fca3e3c3f387c30e9a4c7c216842b108a04cc0038989253e1f1c46b8039033e09bc93782a1055645e413b829905d602a407182130aae12d42328607284645b403b46078c9219bc3f387c30c0e39646458b3a8c3b00bc04a89ba844b0e840038505044a138c094861d0c473264740461d8c9219bc3f28f8f0fce1f0c30e87991d01187662888df1675089632483a1000e10ac216800b056a19bc3f3874d1312482c28f88ab007221140cf826f044a0a8415b80e123fe146c296850d0c0e1a9c6668cd68c0f33bc03b45c781da407a2dcc13d26190e860b58de5056a10b421585b90f8a0e8401c855726e116ee29e846f0a3516e615a856d02d617dc2dc803302722e240d380cd228e071a2dcc56d02d617dc005824f1bca10ac216884506ce0a84324866f0fca3e3c3f3874d078615e69fb8ffc883b2c4429489f486df37940b5934303fd0ad615a836f0b750ad615a80070a0a1924059836f0ce61f9c3e187e51f1e1fb43d58579122e10749be923e883b107451e4579986e33a461d42b58a0a19241b786730fce1f0c3f686ab0f561df42948579056a1204965862b0c0629822bcca67241a292c74a8a62883b1fc43af87e70e9a1cec12a8b1687f74efc4fd436f8b72002c2b68de502d610ac216884524a21924059866f0fca3e3c210800707f6187401c8a2f083a0dbc5f18be525c22fa21b7c56d24a219bc20e87e70e9a37941b78c8921a215e40cf93be883b19bc3f6877d0a4a14a4323862d1f0229421fdc6490cde1fb4355877d0b8e0fec5178fab202e3e04302841c8b73002c2b68de502d610ac216884524a21924059866f0fe21d7c3f28f8f0fce1d3439d8421000e144c1b785b90c0e188c3238cff17d1191e33787e51f1e33fc9d1462384aa28d2303cb0d19fe2c222dcc98315de4e5c50b436f8b7219bc3f8875f0fca3e3c3f6877d0fce1d3439d836f0c0e188c67f8b1704aa28f2311cb1b04aa2902303c607143226121b7c5b90cde1fb43be87e70e9a188c323852906de27ea323cf810c8e0dbe19b836e8c8f38bc4ff46238c0e188c7c0898b272e2882311ca25272e263a2dcc66f0fca3e3c31185b919fe2fd22dcc5b90c5b12fc29492cb148d188e5258b25272e26ca30ec26f20810fee33787ed0d5618741fd8bed15421b745f443fb8cde1fb4355920d07f618149d1461d97522e745d2860507f5186e5398b1b0dba2c5a303cafd15e23e0457c45c78c9219bc3f686ab0b8e2a8c5fc8bf50dba2e7a2e3c6490cde1fb435586070b8e308c55886dd183d171e2e385292242292a303cbc3177e4fbc5d645c793be14a455845b999fe307a2bccf6316250dbe1b783be8a7f0e2c2814277860245cc15d80331e8507fe216842b10a9066e13b8644816707fc194866b033614fc0ff80b300160cbc193898912d640cc726851712d6482c2bc43d98a1205049bc83d88a7f066c0ff800b242a0e9c19783270b8a0f5c71080e283c30f2c998419b816607fc186866b03c202cc30380070a8607fc0cd83ef0b71066e059800b0a7e1a4c0ff819b11ae45442e34607816607fc289830d0cd607821ecc54707b1171e141839283370ff4341859b0506066a2ddca2f1932444a2a1c33d09c507fe2e681fe871f00e4224850283ff02cc0058543079607fc2fd82e305d60a8418083a7053e01340a081c9033e1be20ffc5430cd6002c1c781ff0cfe482c2dd859b0ade138c86a814b027221522ddc5bb0b8d178e137926e8b8f10b421588450b1a494428b45bb879605040e790c904cd07fe29f81ff0a8515e613688548a8702cc2bc80070b7619cc3f686ab1ef228bc8898a290c06192431583b7272e150a2ddc5bb02b6146a2ddc0070af202cc19e84e30d264a5c70a855a8b731a4c964457981660f9428985090c9219b43f687e50f561aac7c78a2f222628a471a860312ba307c7678c288aef065c4be453f874e002a1c7c3a70409099e1d3829f1ada0672059c00b0ada05ac2158de5085a211492880b30bee19ac8e183a704ce14fc9a3824f071e1d2419783f3034e451c7268f428a7f15b42158de5085a21149288e09055e00e409c81a721a2145a1c7c66b001617dc6f2816b0ada)) (q (ReplayFast.packedGroup 6 0x46c36746fd9ce6467237cd22725b51b7634185ee80df337c6c08ea51d8e01bc7664145933631b44e28c18826b04d40a28c89175e2114956423f847e4ab20b4cc25087630e2093c169024d1b3e13a8e7c83330acc0cc46c580b6096a356ce7d02364d7a353ccd700ed1a363b181868ceb0abc224464d8bfe17e40394647828241a2316c0991f3117d6019834704de4d7a180c2e306020a7a2f6c73b0e9a06a22dbc40910250d161a285ec8af7001c0ad4449a6e206221bcc76726390bd619481f484bf112401c41f587960ee420141a99fc607d49df415b84be0af417a868d02b614940d4837916d906a612f82f5057a3f9c3f387ed0d56056c0d485250e7615fc3fb8675098618ac2ff83790bf22dac8ab92111fc6089c0948b7909e32c8c27142f5856a097c7f3815b03521f947c7852515ca326403b82f507ba23ec83e85730bfe14b458890551bc649ea0d4c25f057a06a458d8b6f06f33f9c3f287430fce1d343248cb70b6d06a6292815b82b63f9c3f287430fce1d3412f82bd06f206a42788b67193216da278c15b04be0de40d484f11fce1f943a187e70e9a0af42bd8b830b6f431492191028af73f9c3f686ab0fce1e243d9864907ca0ad40d6857f0bf21fdc212924b097e48c48f1855d070e17fc306904b167217b20d4cfe703521f921bcc15b04be0af45978c99165e2b9c7f387e50e861f9c3a6864906720de2278cfe70fda1aac3f387c30c924ff212fc15b04be15ec8c48fe70fca1494278457b9fce1f9443885b689e321c4542425f9fce1f9471b918910e22a220adc4f106520ad4941815b07f5063e0c7825f039113c62bf84f10bfa4e6415a44f1856a485434984f1065e0c9c0f0857b0b76038a2bdc1e30d5913c615a921525060fec0f483e3019a0c0c18581e10a3213c40cc81a70bea052c2bd803887f726c434992a70d5a2c2a1bccf8719d21ef41bc42b58afe001c1238f79056a0fec5788ae513e6144c31691d887f73de415a8ae50c9e09c411391e31f2e10842b0807704e241147a284e30a260fea30ec4e300b60fee8778150859732a4a0242b58a520ad2123c24704e10ad613882271fce1f9c3d9858b084a45f44f84271800e0ad413b82cb04e22ec458a8a3b07f63f9a165c00704ee0ad41658529148a193433787e51f1e1f9c3a689f90af315e49df43fb8fce1fc439d874d0ebe0952168c2a10c390b2e15a827712010ad60038271056a0b2c7f387e70fe23de47d5873b0e9a1d7c12a8fcd14710b2e15a827105a23f9c3f8875f0fce1d3439d87e50c92191c1fd82550a260b2a323ca3f195e27ca168c51304e20ad416883fb1fce1fc43af87e70e9a1cec12a82ca87f72bc4665812d0a262612168cfe70fca3e3c3f387b30c9227cc16885f907f632ac2c142d18c8e27ca165c6fd12d10ad600382cb056a1a9c8c4917d0a5208b416886c50c923bda362d11310a214143248cef24b2292410883dd0d52075c29a82f70e451a9e13882b5059614a4511868d8c9232da165c2b500ee3de4258851306790ad616582b5081f0b44207461d8bfe33222c0c5731181103e2fc86730fce1f943d98f8f0b060fee92e8cee85a310841688cca85970ad420782bd0a52210441f8fe724b21f9c3f687f104220f743a686ab0ebe14b424f81d70bfe0f9c28e80f505e634bc0cf87f9232a0fec71d83c2856b0b2c13b82b522fa462486285250a52278438a85bb16f619942b982750a0a112c7c942b5881e192429482b5258a27fa207c2710596103c2fc85291f5627bc8628a210cca09d42828fe70fda472403986ab283e17fc918440f84e214a44f7918913b10b2e13880d9081e001c7bc8a0b0c9e17548c4866f0fce1f943a68743275a4314874409f813e0b2a207c40f0d1a09c48be80d90c923f9c30e87e70fca17e43d9874d1f1e16042c186a18c724fa4807468d881e001c1908ae4881f103c00386490a5209c434680d90ae6462413b87f70cde1f943f686ab10e214a413880d92832275c91885f90bfe17bc1508cee8d1b0c844f64581884216049d846759fce1fb435587ab0abe00ac8ca8455116919c611a80f5099518767f387e70e764624289861c8c5b07bc4b44623800e3de2138c27104ee3dec311827107ca3f9c3f3874d1c6a28bc33883c9065218b464c91330bf24fd4171462d865209c45178fe70fca0f9413b866b1932444c5bc862d209221c41dc829f1b96282a338c7b30cea149c33889dc8ceb1ecc55986718ede414c95a4647a3122772316c649109a4e5c4d04623800e09c47bc441d897e492c184c66504ea17fc802845c84e3144c1384285874e09d453d9335286909c6207828527be09d433282770a0a0e9c335827116f615cc2dd844b06121fac14f852d065e134c953440f84ee256a184c665241609c45bd8b3f0b82230416d805309c50a1628982770bc209dc20e8285208a103c28287f70c9219bc31187e70e76001c64c83088c4719bc3f287430fda1aac3f387b30a520cb49258d731422292431c87de850b09dc8c485050c9219bc3f387b30e76187414287f68c3b254c542921913b90a16294924b126a275c14289de883b001c282841d04ee1fdc30e896905162b92303c32f064e038c26986068c3b192433787e70f6614a4925893713da0a1631c8284881f001c20790450c46192433687e70f661cec316924d0c3a) (q (ReplayFast.packedGroup 6 0x1f9c3f28c0b161a32bc60a440ba3ca304a1d0c46d08162fcc2e88bf917f60e846748bf489db1e9c7f144df849a09da205c3a117ea475c2768bf9066e157c67f87cf225a1ff440185510f661cec38e83ef0b063f8c088840b0902137c2954587a4b233bc8c483dd04221aa407a81d705ee181472444ed87422fd45cf84ed17f633a45fc44ed866e0e845fa8bf9232e08c4551858709d918fe118907b0e7e1ea48d4458787422fd48eb944908f62f8a0f6c58903d913b65a58bf688db001c58143a1874217fc23683dd17f511b65f185250a222fc21d0c5cf17f6001c58183a1154617348c48bf28823089c13b43a1874217e42e685cf17f60e843fb80738cca09d403943a18b9e2fec1d084110b9a2fca208cf9517ed0e862e78bfb17ee089c13b8bf30ac219247f387e70fda3bdc3e186ab17f20e845f1440195c608c45414291803e0a421f7c75f0e821d4c12a4257961e43ec5d5424584ae091401c439797f630145d5852f09dd09fe31f864304fe0e5a1efc2f11b850f5e8be8f8c83cb079403143d395f6138a1bbc57b01b10d6610a800704b50d0e886840123d10cc61dc8dd8864708c489440eb81d64a8a159c48d08ea1f8a147c0f921961fe2142c6e10ed613a424d9237101d09e6020807d1ad203bc754426f930e26b20e2c2ad05d1066e0669122830337c467281811c710596228844f019e520205cc2cd089d02b628b85cf015a003c05c85170c36032c87b87628173003c0568517017219842fa837303360714270826f029604e401c935f13961bfc2a9846d0726133c0998369228a26dc191851d1716345c0df8f0d1a323d94734826302ca369a0e2c6610bea138c0e283d11ca60e4c9da8d2126823fb4847851b11920a7a0e2c7bf0389066e00780ad0336145a137c6610bea1b140e2c29f0662423c3b1419b8cc21bfc1c9839923363fb428e40b988a2038406f83df0ec502b60cd800f04e609d428b8289050609f40e280ad07a2133c330826f029604e401c837106ee0da405c8345037e04cc46b89b717163d4a056c3d1099e394c33c80c906e204cc37380ad076e2e2c7b641c584fa0a0c14484cf04ea09e4313844f038909e61b886ff145202b62678ce706e6161c37383b71a2a3cd47778e65021607540564249959a149455c41c5a15a25ca0cdc2750ba609f4141828904e609bc00782b3099e066c12485fd02660dc413c84e1136e19e48578b8b0d0a0714792427986e204cc271867911ae1a140e181c704f24da4373424984e609bc15982750492154c1bb8707049e1a0c27081cf228e0064a15419b84ea174c00783d3033617f4812419b899e09cc13782b304ea174c330827d05060a2412486ff033602d406f862504f22f9c3734279899e0edc13c8f350d323692007c28500424e1400785cd001619241d3822704a60a3c2c785950b2e08149f884e30ff604a433687e70e760d5c6c98076850b0a14010400f874e0084142834300420e9c1429385001d0a162e885168333333c4b0408584e2400a010c1990536066414283a7082219942fa84ed0d2637647e5827507ae008473e83a7040a186c1a48085108a054456540218d260e9c102804d1bb219942fa827507ca0dcc9b4817500c6009c1f680210ae6096c2718521084211941ac8b411b2a3a3409790b10e2e1bd481d82a51afe1c8475a435993d2278c92389e683330a141d384110cca17d427686931bb23f2c13a83d707aa0664403832f07de22643a48359276a210455e855a908312cc8674359850a0f5c1ac4807874e1a4c6ec86650bea09d42018205053e089c12d88070042016c0ba93b70dce0fb44a49211126d10460cc85d286b30d640ba428589da1a4c1d381990ba6199413a828514f64cd4208855a907f3c1424d8f0a89db145c0ccc511074e1a4441f84ed1f3a06646ec85fc83330e9c33085f50b9e17e47e58249033113b633085cf107e0f5c27683d70cc2066a41fc3a7107e1bfc1c9483f874e0a0c1fc4839825241a2418cd791d1635e49028ddc905717ec2b882450b350aee28485fb049a4a1c139826f1c1209341b782ba904f2ebc170481d97fa10ec62d427984f22542303c2950b350dc68da84530a35003e2e685d10a26003c2a1900911ae067c303852914d22994500837113d5181e58e8c39157630f41b8c3371239003e2e883710a2602d42e6856d0bee2da42dd83f10c0e4fc43fd84e30842003c51b8a65149a290c30292311f021dec3e9400f8a522fbc58e8c39157630944d5843b025a003a3fdc15100c600cc3fd400f89c6003c7038597058a37da409c5f7273120168ca854b19b11fee127937b17111eee3dd85da8fdf199c2fb856d06de4d0c182847127051f6e1618f1a870b4d941c2458d8b1a0e123e5caf703f225ba1bbc6ff072e0ddc9da47bf8cc2141c2fa87bd84b6501478b47a388de4c5a356c6650d590d162fc8471068a11223cdc52703411e662b0860322b51d262b9861901c62d842e542cd8c4e2cca04ec73f0e721cbc83182cd013a4efa276cfd10e91066e0cd8749233e06ac01084ec83330f2c2fa81990aa6052c9864797a64a1a2a3b7c3450a3508fe1a3823e8ec74ce49594723a41e31aa0ccc449268e46d42a384b30aa603840cc842e8e17487463643438d260814446832706851bfe9b494690e91154e271814b0272036c2a946cf8692) (ReplayFast.packedGroup 6 0x129e1b18dfa8917041477e82f3020633c407f8d8f0076023475180e509d61c3c27e8f0b2146127c0eb909e88c733c47848a8708b63e8c78143fd9d4633c4851818505ca37ea1d7c2a5071b180c1df8c7d0ea618cc401919c86c3180c9de91f882af1964300856128923c543448a1b0f661ffc40085830f6a1aac0ab876686bb183c25391ee85ef17b43fe42e38bf20f4417590bb015619d2169c561191e18d463e423da0ca4efc113874d05c61d647f9423986ba08e483d90650e721d0439d819f1f1e1d641fe836118cd08e61c6823917ba0bdc11e8ad9062e31e211ec23917ba0ebc88187530e9a1d641fe8c67071a0fa407a874f1f9e3f8c0248129044e06b41e881c9099608f428281a5034e144c8bc8175139a35d416943af844e0e3415082bf047a2b621c6c23917ba0f9c3af838c847b0d3417b83d1075e08f43a981a8847b0bdc1e88803071a0c3485d90090d1208f4282932485ef0d3417b438d900608e45ee83e70eb21d341c643fd84722f74401907d18a63f7c28489cc875f2cf439c8f8f20c60e369df819f047a0d8694d917f0f2d0bde11c8bdd167a299439883ef139a200c28487970a260d8211cc2f7071a17ec1e483af047229921d7c2f7071a17ec9cc823c871b0bdc1c6904504790e366378c77071a2e5480486550d121ff43a687c3263a11949dc852085ef0ebc17b835c87ab1d1c3ef42f785ee0f546298c6f071a2e5419a823d15b2144c4e68e77287a1ce21eac50504790bde11e8ad9102631dc28983d50e9e0bda1eac38d172a273419a87470a0a1f7c629438d847a144c11e83af073e0e321d8c3a71bb10e3649380308473149c11c8c6686bb001c59e42f7866e4daa15dc77b08c50ac60b5828d8b9a04ca141c00700ed0a060da810d011e01ac24e82f30d39099e204847d1a724c0405142378a4a25b2100caf5165e0c5c53a41d9963a1494598402380460802041c091224901be194806f079615da037c1d907720cbc0378083136e0ca48a38e4c80df0ee4197806f0107129404185c509a9020e90a881480df020c03783b905363372041c06f0772020c14d8d1103b348540ec415b8c3e3532041c06f02b60ee41978327046e04f4041829b1a1904f614d8d190b4a0a0c678408383d20c9c19783b902b6020c11b840d00de05f40d683e521161dc43b987052032099c140901503aa0a6c09e8cba850334547b68281051a3c249398eee84cf05f41b98267202a34547b6828116323c22133c373017e0754135829b19760e346784237846e093e41180951a9908de8d584b307960ff411b867f2236186488e81e3241234d48f941d987720ca419784af04ce226209ec4f903b1020e037815b0772344a037c15b077205f40d6832f064e0f9403a82b100de093c04186b90e0a04f40fd81d305763a5c7a78097226e208c2578f6909f23d7c1d881d9071a3c1a15dc17d07720ac412780830d721c141f281ad027a02dc3598761205601bc19482bb0a4a445215dc54900ea0ee427c81d906e6151c2578f4d071a0e449d48f0521623c7209ec3b902b63afc0be83b90562093c04186b50d8206b409e91d505760bdc2598899012a35fa17bc3b91d890aee0d6817d07720ac412780830d6a1b0409e91d505763af46bf84af012a226215dc3b907620a0c75141d9a22e50fa09ec3b91d8101be03a83b906520cbc0ce813d00de03bc07380f320663612037c3b900ea0674158815b02fa06b419780830d6a1b0403782bb03b2025c0df889910460d742578ebf05ee475476042f79b060ec41418d7a83b30aec037817d01061ad436086b302b606b419483270916324c6a6861105ee07641ea42f79d1647546b241d986ba01940ec916505ee4f4c75891d51af918461dc8ebe89170ee403a819d027a0ca41979032857705f404186b90e0a0ee40d683e503f635640e98e2b02fa020c35c8705035a0f946ac806f0d6a1b041dc8075033a0ac40ad832f012e06fc44c8823095e398c15d8d631abe0ec41418d54857700ec05184791cc901be0be80830d721c1435a86c1077201d40ce82b102b606b4197832707ca226c25784b3057634ec0df806f1ab2357473791d51ce10f5671c91d51aa101be03a828300dd0aee1dc832705620cbc44d84b3095e122c0be80830d721c1435a86c10d661d843b58075033a01940ad81ad07ca07ec15d81bf06ba3b247638ecb1b024594206908b08f21844234435d9db2361c01d91d31db50aee1dc832f00ea067409e832926510ac603a83b906520cbc133c1e303ce4bdc994424f81de03cc760415b87960ca4197809b095622640f19330826b2e6c0ad8b8c824f001c6f28135024e003a09ac24f074e0aea093c24f1d0e320c02c823f1bca50941a48035049e320c194824d1bca04d4093904904cd093e37f85f70ada37941d385cd049e0f541d48243068e4e1c158835d0bee0d1c9c3856d05621c5c3d1435d91320d7238bd0c70edd0f561d385cd0bee15b45c483d505f60fe237fc0071bca003c6f287ee888b44642228f5d0b4a3c0a016c0070a2600b4018c505001d00b62898007003e00b401892151bca0544954446d83d220d2207c40f08da30641ee85ff0dfe30543e68007054238b237fc5cd1821103e2368c19000e103a10fc21f1fc51b1619a91ac88db1444601440f961a11b46059189081e2ab2236c6490cde)))) (q (q (ReplayFast.packedGroup 6 0x3ec678806b00f63c2424880bb01ca1e443c6904f001a030400186d7002605f48518e8f087e13949b4400d81fa3bf406782f305de3c344868efa80033c2c000800d1e0e106405f8d8f01fa01fa05fcf0b000200347838419017e33c4080807f9dfa0bcc177807f1e1902fe05f80bb01ca3a8c0b38dfb030a06e4835901c82cf02fc03d8f09092202ec07280cf02ce1acc35e87a10f2a07ea0b3c0750176032c1c1901c801b01ec78484910176032c00687910f1e1adc3c186c102ce3bf407e81011b1e3a8c678847906c640746fd838382fa428c27e806282cf01ec78482f305de3c3477d81671b1e11e44358edd042a12e4781805f0706129c7514383819e031c2098039089a3eec2de933682cf03ec6788f0d00f63c240b385011e05003605d807b1e120394263847908ea363c78180fd1dfa0bcc00640019e1600046c780fb01fa3bf41c18cf100ca3a8c03d8f09092202ec072878d00061b5c0be90a31d1e13f49b4400380ca1e443c686b70182000c03e4383817601ec7848a1f1e1a16d42f4400180f63c24785849101760394067808d0002390c03381dd0f021b543c6875503f7131c2418f030a7213948b1400180023a8a006c1671e190006046807b1e123c2c24880bb019a07ec27283830ec203040328001001a33c40808efd1f5a3c1c23c85c708d20af416282c10baa3b748b58efa870702ec03d8f0901ca033c3c684c70906458c78141fb9e16075c046807b1e12124407292fd017613f4463410581d63c1a05dc1fb00f63c2406780bb02ce0e0c2da8f0309fa13d423191991c863c2c08080fb1e0e368c37780671dfa363c75181050d7e1d84060910105de17548058efa817707ec03d8f0901ca033c786839b1e1610147818fa30826458c2ce85af09ca13f4721806703ba02ec23f8efd01fa363c75190a30a9e12bc0dc9027274911fe06580cd018e11fc6c78059108a0f8c780447f80f63c24786862905e63c2c0ee80670926039404692630f3e3c0430b85d5221616fc77d40bb80f63c2424980e5020203ec77e8d8f1d460bcc0469037017510161cd8f0b00f63c2424980e508b633c408080fb1dfa363c7518629090604142a7931a873701ec784849303f6039406780cb0e1e331427a8f031e0e112c22d809308ea00d4678810101f649d47518efd1b1e390c08282f300ce075481b41fb80f63c240728a871e0a040407d806b091e115477e8d8f1d463c0c04680bb0d7e1b040228f0d05e61b3406081d303aa3c2c081ce8f1c86064c6a7404582023bf4035807b1e12123c75180fb1b1e02ec35f876120da014c0fd8045222a3c1a022c1011dfa3a8c07d8d8f1e020c3c77d804502050c3e2f5910b0b5a499a022c045011a01ec78482ef0fea0304111ce8f0a323c2a0fdc07b1e12033c23c8f07036710544aa8473085e3bec2ea8597237e3b7205dc053020a11e47838415017612ba082c86b02070a5476e40bb885e062c2cb8edc80ff255477d407b81fe040c6c78cf100fe449c03f807b1e1a040c75180ff1b1e039406780cd0d661d8405d822309d637ec6618f0b0932138478185b50736466431084051e0e175423e849708d103ae0d8849c817701fc03d8f0d1d4603fc6c780e5044613ac6fd80eb020a3c1c05d90471e15041607280ff1b1e3a8c03d8f0d00fe088c2758dfb28fe03aa05dcea300f63c3411180e501fe363c0818cf100fe13ac6fd86b90e0a1acc03280cb017604140fd81ad0362467c7474105820a3bf403f810319e203fc6c7830f08fe06ca275c6b90e0a1ad436081b9220a0d8a111c1d703aa3c2c7808e4309f2450a075cf050d661b8403f807b1e1a040c678806501fe363c0828efd019603ac24a883f1e0e088c27284f91c8606f424ec5191d1d088e8a18f0081d71acc3b586b701d63c0477d822309ca450c78582851c8606440314223887e4f5c20289551e0d01fe0818cf100ca03fc6c7803b1d46041477e80cb018e05f4851818507fa37ec031811b09ca13f427c8f05107e3c2c0eb849d00fe1acc35b876b01d6446421f8f011df63c0c202910f0446017401c449d820633c475190a3019605f40c28dfb00c613f424cc4e1247901ee0818cf101fe363c01d8ea301ca01ec2918f0b093248f424e807d09ab05f4851818509f24f146fd449d89323c1424e85231e16041477e82f3020633c403280ff1b1e023475180e50d6613543c081d31d1d12662918f0b00f63c0c0828efd05e6040c678806501fe363c01d8ea309ea13ac7d68f07093211f43fa8e8f09aa449a291c07b020a3bf417985ff020633c403280ff1b1e00ec0468ea301ca032c24f81d7110e413c35b8445247a427c275c103019e032c0be8523214511166788ea3203a05f485181851bf6018c27284fd088a3c1226ac6b50d821acc03d8f03020a3bf4179810319e2019407f8d8f0076023475180e509aa1e0478081d51c860484275847d091513ae05181ad23e1135624c848b8a323c1a03dc48b1e0a12740828efd05e6040c678806501fe363c01d808d1d46039406584d509d6221c35b909f00f605f4851857780c637ea275cea301fe041408181d703a607547858f011d1e390c8dc8d4f221e06448a8937720d2221414f44d59d4613540eb81d51e1613e472144d589163c1424e81051dfa040c678806501fe363c75188870d6e01ec257c4e11bf5) (ReplayFast.packedGroup 6 0x4e942574087800a3c2c06784e509d2458c782403f89064c0c425400d80f63c240028f0b0922000407280cb1d46153c0068f01004f048c0eb8687071613940b9853902fa1d5438481fc801b01ec78480051e163a8c2a780fb01ca390c8518dd30e061adc0604005800202ec03d80051d46011401f8f03014233c401382790d661bcc0068e8f0146029c6c78ea3001a3a3c0d78dfb00aa000408f803f1e06028401380bf017601ec67882790d661d840438f09018e12e47838419108e454c0a8400d807e3c0c05d807b0142009c67882790d661d8478485190019029e01f8f03017601ec050802719e209e435987611d463c24075800c8143021c7518001019603ec6c780a10362453474740a1807e3c0c03d8f0901f6363c0438001000a3a8c022884b0d7e1bcc78086872336390c08a8e8e810f00fc78180bb00f63c240d6808701423a3c0d6803f1e0600040028ea3008a02ec03d8cf1004e09e435986f301473c0434381a10226390a050c1ad007e3c0c00080051d46011432080bb00f63c2407280cd014233c4013806504f220cc35b8d8f01fa02a477e80a70a323bec783848d254502860d6803f1e0602ec03d8f09010f040407d8efd1b1e120c42586c90f2a42fc786815b1e0100fe00080051d46011403d8f0901ca00fc678810101f63bf46c7808d0e1e3c14035848f024a021c2708dfb0086041405086bf0f023c041798d4d1e19021e751803f19e203ec6c78125000a000405d8f010d0e390c0518087127104960dc84ae808b075478086871c8500fe75181671c86075403a802700ca000403d8f0901ca1c3c782848f007e03f477e80450d6e4a8c77d82210366024c0478f071d1e049400c41b3800201d4751870f1e0a00fc07e8efd00ca059c72181d500f63c2424780e5004e011435b92a31df608840658f01032a3c348859447024a497c1014167800a00043438f00804f001400086430c82032c0be8027214504160008641019a0af41608104801b12e4783400582ce001427a8f04800b003478180fb1b1e011c03d8f0909061394873876d0f061b04002416789ca0034781807b1e1233c427a8f050082244a006c07b1e120034247870f1e0904160538efa818333c4022c0bb21490036272807b1e1213d427c8e43008a33c40068ea2808b028c78280bb01ca040477e8ea303aa0744179804481473a8c0bf84ae801b13d40d98f04800b03ec6c780a31d450006000800d1e0a03046c7810502ce3c0c03d8f090906101c05d82811d1e1464783903d09ca0012140c07b1e12120c75180bb01ca06c43b44167820a3a8c0808efd0182363c046807b1e120034782848f00d60004072830f08f23c1c28c8e8f09c2074c6fd903b050240bc78686d102ce4572187c10502023bf40608d8f00f63c240068f0501760c3c76e886b0d921e5485f8045808a3c32187c1050182363c0068f0500020c3c002cea300f63c2424780bb01ca4bac2a484c70f1e1bd43c186c1014644541b180051e0e37ec28c80eb032e4f147478df303410c3e02984f7082e1f5c322421589ca439a082c001018200347828ea3007f363c678807b1e12123c05d80e5007e01fc3818791020a131c494847903f7122c747410580f6154478440a381ca028c88a81048183000405d80fb19e23a8c03f90a500f63c24000800d1e0a03ec6788ea30366123c05d80e5019e1af43ca80c1099a15248a28f008367139427c89c31c85030600080fd1dfa01ec78486291e1a3c042d69110817f03f477e80fb19e201ec7848f05091e02ec072804122aa01f42ce86bd0d6e1e5405f86291e1a444478040bf80f63c2475180fd1dfa123c03580bb01ca132478385191d1e023c0e9819525463c04786830f1df501fe75184d519e1003600080cf09ea2b048da4001800201ec7848f0b0007153c75140019e16000478280031b1e3a8c006808d00d601ec78484910176039406781d700fe030482886cd0f1a00fc82b84c719e211e424181011e0e3c0c77e8053036501fe006807b1e12124403f8cf102023bf41778efb017e1e3c3c186c103f63c1c206847908cd07ee03d8f0902ce21ac76e82150b61059e2418955082a3c0a05fc0bb00f63c2407284c708f202fc783407f80f63c2424880bb01ca00fc3c88485098d00fe03a80bb00f63c24065904f0d6e40740be90a3030a37ec03184e521ce004e2708f02801b3c340068efd020233c4751806b017601ec78480130c1a1f843c886150176032c82786b720e644fc80e84e51c8605f40c28576802733c475181d7011a01ec78484910176039406580c120a21acc827901d030a37ec2708444801b0234035807b1e1202ec17986290a7e3a8a001c0011e0a01ac78580bb00f63c2407e8efd1d46000c7838093001a3c3417986290a7d003678380fb19e201ec7848f0b0176004c0068f02802712440208902801b3c1c75181d701fa3bf407d8cf100f63c240098efb05de0034351401380b23c1c07d8cf100f63c24009803f05aa165c1ac403f99e200fc76e401380f63c24359876b001a42ca001cea303ae03f477e806b00f63c2424880bb01ca000c50f8f0d017e3bec17792a30026413c03f40bf92aa1b7c2d99260802703f477e806b01ca033c00984070d9a3c0c82b8059036501fe05d807b1e1203f477e8a1f1e1a03ec67887c1001b16742f440039d46)) (q (ReplayFast.packedGroup 6 0xbcc314828e80eb025407b8075002a3c1c206849500d6024c002800101c60bb436686d521e21e0c3ba8467088201ec260813d051e3bf205dc00100a6004c0cf915f0da640ca001c0131bf606e400140a780024f42020c001014e129402084d0814f005478380a31e0a12542068f030082029c3c786b5017611040358093000a3c2413c80f7099233c406086cd01cf074c0ea81028183167417686091e1a12cc31240419e06005478380a31e0a12540098dfb000a15242aa8f0901ee11d402084c719e21e3c3c986c10e0a0d8c6c79049009a06b40c98dd31c8502ee00a8f0701463c1424a876d209e1e4405385490aaa3c2407b8475098d029e00a8f070002029c79b8f08814f1e0c25c407f81463c1400a8f07002637ec27284f927ae01fc72140a380261c3c27140a18bd63e6a03fcfb92749005600a801309c5005e14d8efc802b004c6fd80151b1e01fc00181b91d45005602c8001015e451c59187c5002a3c24250855909a10056000914700b202bc20a8b230afe004c6fd80a119e200f40d680171f5a3c1415e809b000a1164079807d0d6a406c386813102120054122823b1db902860009147017a2c8c28985150b9a093403f800b028a3c22032c1ad22bd000e78480ed002637ec021800500ca33c40018f0723a24752001c06519e2028c78480131bf6010c00280031f5a2a1c050406581463c2407680131bf6001400080bd1d46064c72180651e0a123c0538f070176010c26540bb81363c242a78f0b0956146474780bb017f12f4260840e8177019c0098dfb008600043fa82ed25ca3c02053c1d508f215440fb406581463a8c00080bd0326390c0ea8f09002637ec002870f00ca3c2c7d6854f1e0e11e40fb40a39e12004c6fd8043000a3c0c419884b19e21b0c82786db0262004c6fd810b021a390c7478193105a4da410a8f0480cb004c6fd8043000a13d427e8f0b1c861b6403240a1890a028a032c0131bf6001427284fd1b8a390a00bc0050a0a14246df80648007000c00b807f1e11005e0008017014e33c200bc0ed01763c1424780131bf6010c272800500fa1acc3b5843f002e02fc72184f91e163a8c0098dfb0372153c05040bf800a22847db81bd101e088a05dc4b700022a1c053c5090179000e6628f0b09523eb4000800319f23c22001c4e5002637ec002849109fa390c001822880ff128400084d280f70c2c78040419ad242ac1594027800e0542009c0130002009c8698cf100f6363c002807f1e12155478580411e0e125c204847d0176029c3c240bb88ce3c1a053c6b7224d010601380bf008101fe020800121a633c403f8491091a3c2c6628f0680f7000403d9088808300048698cf11e0a0104784848f00fe004a020c013004e3a8c2aa8f0b0002434c67880ef107e3c140028457008201f4359876b050a446472184e503220794780407f80f6009c2a4800500fe35a485587e280f7009c2a48005000206b405d8d8f037e3a8c74781d309c23c0c0538f0901ee07f438186b71ad201ea053c4e11e0602ec6c78ea3037e3a3c0e98027035a152400280010f5a33c402080ef03fa1c0c35b80a700f902860738005203a028435c8f0b0e0a249205dc0bb002502fe2828fac817702ec07680e71e121eb467840bb804e000405f8e4321a610840d68549000a000467888331e123a8c05d8dd2817f108401381ad0a920014000811b0322426c78590d319e220cc7848ea303ae07f405dc7030d6e4074053d1eb2479028e80e80e72261028607b8005203a1ad435c86c10e0a475449481fa810f00040ca8f0d10463c0203fc001090642246c74065876e3c2201fd0e7008e120c3464027807e3c24032803f1e121384781807f000a021c284819719e201046b486b50eca061c2148f050812009a043c03f1e121384781807f000a00044ca939f19e201046b486b30d6a1b843b2818708523c1400b84091e0e3eb466284e509fa3c2c29981631c8501fe000845b00f7434c678406589c21204781403f800200fc79b851a807f000425084d0800b0014751403b800e003c0bc400d9f421eb42714005800a390c0be817f001a37ea002c00519e205f401d803f1e12000405e8f0326d21394416829505363c140268edd1dfa363c16288e2807f00ec04b800519e205f400082952446013414d8edd1bf6363c77e808d01d206e486b8f010d7e20b46a790e11e0a3c2c41f8f0d00d6075c374403b800a33c40be8001281e426c28e400d800a33c40278001011100160be8075030a428c6fd811b000a003427e913d02ea1ab406f8450801b01d403f851d00ea01fc41f80051e16075c0c28dfb2146046c077817d0002077c1ad8d8f28764da4272936703be3c1408d8075007600fc783806509c2003478193d708fa4a82032c4e50cce025c78280651f5e016c7a388cb0bb23c0c91e82bd087a446201fd36926ce199c0ef809702364984596803f00cb45040d5403f811a4da427281df00ca0004270800d1e0644643b6904f0d82414442582ed11b23c22013cfad1e0d00362708f03007601d491e845b09fa3eb478490fd1e0e189c0d68266800b01d403f90a3000a077c28e4005a14605f41fe838b1e010006002851d001a06b400080cb22990036751800d1b1e01ec78480051e16124400080bb01ca032c2a781d71e02009c721803f1e06021c29c87a50dca) (q (ReplayFast.packedGroup 6 0x6844c18ce9074e4a1c13a8996834309549df92991271040e018899d082200c4908899c806317440188691032e266407b895100a2020c19b81211e722022018c031000e020c2e881210b9e265c67f855f0ffa1ffc3788cb9020500c64c1803112a20c5c003808312a2260c87d823102cd00c64bc80070106209401883ad034206ec0d7c511015906860cb89990bf233dc6b54197832e14446b54197881e32644ce403f88aa00fa0c9c5f90389053e1e8814e832301ec5a141878cc60e3a0b6c66702d902062b98080806b00d4565417987d23f6c31b4167824200c409e415f97560c5c55740318ba2057c0ad803082c7104483d4031a46623741a6851300622eac0b181291fc6460439c819f1f1e147494d852d24d60e820b1ca3712d6237420793790a0a21141d091c30ca608e42058cff239a1ff418b85ed052e2aba0afd03f02be137c2e68fe70fda1aac3f387c3081e2e2c286862b0a962ffc6008cd11549057e0ad815f024e1a541a6840f17561f14557831704ae0e5c113836e82bf32cc0938695069a17dc26f9312827b048409e8b6302b7388c13b413d96ae14942888b5882630f2c8d041219f4a14140988b5b02422e8c02888d325e22ff4289802082630dcc3fb90b9181904867d2840f02422a9c18b83e70d961d6c30287e9180e3f9c2e78c0c8243103c15e8121181a001c1ee8b070c1a180c9088cef0552332a090c1211812001c2e78b0706ba301a090d415059d04460168fd2816f2cbc059c11500fe044459880b70af62ca412680b2816f2cc408a81211656173405b8b288243167432581208223044403b807f1696045608a8077165e0446301813d1652044458941159ef204c4595815b00fe17e40af81150262173c595411596262c142128b2f067e01fc1e88b31022a1b8c319830d27b2478a0afc07f0bf23e7c34a807f16262c14212857f02622cac444865d02be02ac2b985f90c8a089459f834908e2462c1ca415f899e2cbc589833f00fe17e40988b2b15ce19546a985ff22ae0f6c5918f7082b71734594413d826217345954131965e2c1409888010d564fbc589413199fe2cba092c55f0c0a1ff43ff88010f661ed4355921f116a1154315407f80fe2cc42e88b05024a2cac594855f165e18148ad8b12824b01fc2e78b30820319bc3f387ed0e5a1aac06bc2c701ae4b6a03fc1251656192c53a8b2f1ef219bc67681010fce08043e1811f165214b413b8253048601fa08fc11f0af5049653a85cd16520494573857b0c9e2bd49628b2e824b29d42e68b290cd62cbc05b8af50c924b12090c66f0fca3e3c5978cff1655047e33580b796622cbc2bf83e506e6222408f8b2b1fce1f9c3d98b130a520e9c13a80010242160c2b282690e361c7c3828775024a00840be80b7099e0cfc76041259fce1f9c3d98b2f0b06158c58987ed0d5619242728b05067e48c467d860b088d048e2b986650c8a0d2459f84e30aa612d40a5825f004104862128b04823f2ca45988b2f023e2c4c24092ca823f00ac5984115960a389c92541118ac2456c582410f8a8a01ea084d36f09c5041633e8e128207487c3d88f8f19fd040630291a481fb144c31340f787920322079c22704e103ae003808281cf14944df40c1998626da041c31f0a2225dc041896f018225d2041c97501ce097404140e78cd6258c2bd80d90c9e19bc3f387e50e9a3e3c07583dd19fe17fc91c8970810725b4335881f10363f9c3f8875f01e62594073860b0c1a084492c83e703ae03d404181ad21e103ce016854481d725dc4a58fe70fce1ecc07580770ac237b446d897481d725dc07589650af625a4292802d12d903ae4a589770c924b144ba40e787ba25da060c15f12ce19cc3f686ab12d212fc13b863101ce2594060832d00ed039e18b824d1295030640982368147194430780a28177001c58740a78c1e01da051c5670f7616a2043c56f0b35020e7f387e70f861d343d983dd0bfe08442968271044e147428d819f08ca0f041e1863906660a842c28f5b0f9a470c03b8e5926b501fe2248cd100ed01f60f483e280f73f9c3f3874d00f60f7410885ff0a5a14740cf807d0d4e1f3415083c280fb173403dcb350ce61f9c3d9874d163601ec31c821127ee0f0203dd24b081d01d6301862e80cb015408e81bf02a1011615282d28083293421d8a36802f16442714015805e026400f809b04b617e42f94013a75e3462002d3671b721472001c2a5067231f2000cea3002a500c78580151e0e024c0098dfb000a028c782806b092a103400080171e12000c54380f71b1e039c026829b052a064c77e8edd1c8601240858f010c3e3c341798fdd101a40a432d84e7067608348d34017814e3c2a000cf0b00024f4400280131bf63c2c00b8cf1007a03bc03e86b30d6e01040518f050006363c02c80451c86075403281e91e01011678580410006363c02c809500fe0e840518f05002a3c1c24a840d000a004c6fd801719e200f4077807d0d661dac22086570d6e01ac049800103ce01940e980451d1e3c0409091b910460e4478684170b3e00e41038697021e044431e84dc80cb025400a8f07092a01ac04980010f020bb404380e31dfa12cc786808323e63bea00bc0410002029c0018d8f00ca029c0018d8f1e12010407380151e0e028c782849500d6024c05d8e8f03c601d42598f0d002e) (ReplayFast.packedGroup 6 0x7746f580671afe010c0048ec101da1fcc23c82ed014a1b0c3729363210647da004c3ed1bd63b047618d7f1d0a002475f40258022412400a802511de018428484e10a0a016c4d18fd280c3005402e4025802a009402ec509024900962828011002a1424824802500b63f4c4d1813f01fe43e2012d049012a1c1c654916100b2457c01c80cb2646104c0b986e7076a00c2008c025037600440e440258376004469a814d0272141c00a805d07b6009403085fb2416174c483902d0a3d01760dd805d00c219fc19483fe80c300440dd8d35029a04e403080af06520222057d20b0b45018627085072416036a012c01109c206ec69a814d0272141c00a85f9010248540578fd3004a022406d402589c200442fc81bb0a1234d401283f500c102be0a681390a0e06ec0088d35002a20ac01c834b260a036a044c0150376198c82a834b042e4d52030c5050022133c4db84f50a3901762708505037614240088d35004a05340948507002a017409280d91e963434030845b08ae3d447a6814f21f101860188bab180a2d8c3628b0e804b022407d81ca8023141c012814d037e04e40a580970a1200540088061015e198c2d1811d1cce41541a5821724024c1c2fd8fd30d8e043c3ea89b6823b02bc04b8025029604e42d18663029a06fc00a90550696085c83740af812e02bc06d410f8a0a133a06dc4f30ba502be270802480c3142400a8125004a06fc19482150a1200540928025037e0ca40dd907907fe19fc1498cac802300940df81bb0bf20324282869500220fdc7df4011804a04e404b814b01b606ec06485f9037e142400a93670d2a018417385f3260e17c4192851900220b7c7d7818680c306ec0648695002a41e46424035811203ec0e7402589c600d4215802500c201442838505002a174c28482df0d8d00d627185070a0a142400a8035085e093426785fb26ce06ec13b8171028a1724054c41b030100d6030832900a2138c21085070a0a067c05580351e8a10b417082a1015219cc3f3874d22da043a054c145044614941148c3480c300540dd80610a0e036428481250a0a4d9c0e7804d010b1b9c2e440618a0e14140dd805d8d2a032202ac14b0272019402a822080b7031415a894080ab42641754027800e0d2a00ac05d0526199c00a805b00aa017401392511f5e389413e839909f2146a013c05d0496016c8e2866700ba142402a81bb085e138c0308b2d240e009a030c05b238a005408e851e80bb142402e405fa6c250e202ec05d09c6016c02f91c500aa10bc02c81bb0a0a141c0e7808480bb015428385d304ea017c02a805b238a141428390ad00ba49442d68061009e0a7414886cf16a10186267806103ca0a6409b8afb145101863168afb0109017e02a85070ba5017602d80550a0e3ecc2e940558a0a06ec02a8507253e0e9c34a405580b649442b885fb002a06ec126805d085a138c02a89ba80bb016c928856f037617ec126861310aa14140b7850902e2141c00a929f00ba07cc34a405d8bf60934180405b8c8601743898507002a1f5402e8505002a016c1c0837f053a335429684cf0d7608440bd405b80ba14141a38643002a199c26785d304ea172c392805b00be138c1a380150c86199c2e982750b961c94284805d0a0a0d241a083330376054490381cb0bc6146425690b702da0cac1fc82e1044e0a544db819280bf142402e83490682005400f80250496209c14d806102960cf202dc05d0682190c00a91c106ca142405784e3039a019402d405d80ba0d1c1a488730c86199c9f0805f015201741a38349012a00e400a81ff0a0a104c21086430cce141c0a3826d0a5a09cc2e982370fd6051211bc5cb0bfe08dc2868250846f1fac114c70b044614946708c3c82f72fbc292822280bf06ec02e84e1039e0d1c1a488730c86199c9f0405d8692190c00a81bb191a141402e805f00b2141c26781cf02f609c46de814510624042111cc6b185e31b4602879918c1085614982e08327048401883d70325016e1c984f90a39005610a83470692016c00a809b08e200e20e6c667221e093c281419397562c3c60281f90e79005600a84e100b608541a383490bf2190c2f980990072107c27a851a80b7005402d80550bf206ec28286850a0e064a00ac21506920d1c32185f90cce06ec2828015006a4f8428384e30d0a3d1400c819396f21a5201ac01f037602ac7a29069032627da00ac21506920d1c32185f90376005430984e310e617cc156803520d221ea01ac215068e0d240dd85f9002a184c01a803882e301341a78088802b0854321800702e2379400a4171842a0d1c1a480390c8605c401a85f90376138c0e6887305aa17ca0b8c21506920d1c04b80390446078c5998170844708541a383490c8617e40dd81ab089214642f982d5039d088601c920702a1085692885070b8107ce1f9827e818b03140f9420d8c6e081e2f6874484070d9c73b4201843e020a0fec2eb07560b820fdc5d1188107de2928ab683d3001c59041e7859a112a0f2c299136d077e003807a83a3001c0c841c59cf2349c0c18ed4837b0a4c0b541b386a601da0d8c525016d06866f68076832f0f440644125800e0ef2081c3ad000e141c05640eb824a33fa018c40f01d600c44ce810302423f9c3f8875f0fce1d3439d8197133246244a885f916ea45f41138ccb0252))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee02a831482e7015495f417180aa40e20b7c0550d2d05b602a86cc829f01543c0413f80aa4142091c0550d3d047e02a87f8823b3d642cb8eee822730f41528aba81ff1b9c0ce80a481f7005428b40e785820b1477140db9b2a1a641618ee681a7096409a4081800e0202057c655124502962e489ab1392024604889910d2602bc4e987c5000e020c4b080a513a20cdc1d740af938e02944e885611356274c1b5915b006102964d580af138e17dc05240af9356001c04180a50bf22584048899101ce00b44c088710e7239da052c091132214a42928949273226fa048c09113a625840038083062e0f9c87d875703323e3c04cccff0b9a08e2048ca3313a6001c041883d00220f444da89ab0ca614944df809113a2024e17b919c81231f1c04185bb011a0a841568201011f20e4071408d832e17e41e8823d033e155c28e408b8bde205c93b4055a3260152040c01500410156040852700aa036c040c08b011e02441e18753100633fc47385cf0101022e040851112290206052805580aa1cac831917a80ab0154040887501f622f4046809122e224c2040c0550102022c28289088117015404080af011e024407d88bd0ca64d24296874d0eb21d4c40187510f6e024c289883b12620f9c6e385dd19fe0c34456892b11ce2cfc03340818132015607d851100aa02041d6808f0126024474b8f1f1a063d3a02ac0550102034c047808d01220f0c3a887530e5e200ca018fe1011645c445440d3811e225c83a87531006500c7f0408b811e024407f4081811614b402a808f000e034c040885d023a3742069c123116d020602a808100aa46443fe907d0225022e06980910116047c1d68f22823f02441ed8f26823b023c048886f10c607e49a488190ca6143c43640d380aa0204047809107861d343ac80d28227023c04883c30e9a1d643a8872f011a45c41f483e703f22414287811281a7153429283e911650286328933c8117147402a808d10220284681808b0572197c32e845311ce034c6d78d910b4a36a2069c055056e03340df91ba81171474069808b0a3a340c0468dac8117133c045851d00aa0204681811d0a9e02346c0411d811a36aa045c5e501161472089c81910420c5c41b40d38bca022e0e190248103023c0468091116e21bc48a83c322de45c201bc5f9034e02040d2803706da0d1202ac0d307a2022c2838515039606940d3811d0226146c238846f023e4bcc02a411f8a0e044c1e881cb034e0334834851b08e217e41e8814b0312020415782e916be197459640558bf20f4407181cf0296015404082fa822717e41e881cb034e146497f84b31bc6073c0a5835e81a7044c08f813f01a6023c048814f1d223a6c1818368829f130c26088c2827f433429041238a4a22ca08fc11301562454290808b011e024c04883c30ea21d4c3db88030bba33fc48888e708e215cc28e852d11823f8445141138cf2044a08ec11f011e024c0488911023a245208fc525011e024c04888f111d604762ee87c90ea60f0a089c1bf07a21f1434282d909e2133c04980911d5e3cb42a888e5122a12fc46640ff90c219549a440fb81f6144407f80a5814a215a07fc0ff01f6044c822892a8227001c4498113123e177c3e487530e21044e07f80fb0d261f1207fc87501fe24ac07d83cb0d26023404880071126044c39582c9061a08140fa83a7107622b419a85051212081c3ef4113811e418c66640ff90ea03ec04680911026247c003802d1126436445640af8e2202ba07dc099000e03ec07f80b71146441c38885070a2a1d3c47e83d5105d03fe07d86eb066e1494283851510522384910889c81f71454283808b001d03b628a800e81b7149442440d38a4a23c204cc099123102be0038892814b14a447b40998a4a23da013c0990a4a15fc335857b06ee029415a800907a24354210802b0bf2494c33787e70fe21ecc3a6875f0b16089c0138bc9198e2e02013c0990afe19ac2bd80a5056a002486a8ca90e0e3f4c929866f0fce1ecc925855d0436009c32240a5813201741bb85d5014a2a24552864f084a19bc01587e70fca1d343a190ea814b149404cc05d0af60ddc2ea8099150a2acc327866f0fce1f943a687430c9e2a547ea93ad20ea47640ed820f03a6044c393902f0f35026615a83770af6065c33586948113001c57940859bc6019e1e882e300af015c224406186560b8a02ec0610af646247f387ed0fca1aac7c7805d073e047c033880500f5019e030857b074e01748c4839f023e3f9c3f28f8f0fda1aac324857f2416149458b827500f60004298836100ee048c2109021250a08441c38cfb0a6614bc188831905f90186003806123124f22030c00723123f3405b405da312188a02dc29f043a294a029cfe3016d00fe04c809b01a60354871402582ce2c3a004c01500ba002400880150a0a142402d4009801200940088505145214146bf8015057a133c2728ec100a63af4471803e80a7014c4d1806121a5014e20990ac807f138475d4009804a004400a84e50a0a1424092805b1afe002475e80531bde016c09287071d7600fc76092e703360f8475c4053802a00442828509024a0fac27191f5195221cc464805304e20212004c505002a06ec27282bd09fa13d4004809b1c3a46648fa83b309c626941ec4009801243e4030d3231d71002675f8e331d86) (ReplayFast.packedGroup 6 0x4f40124031800e003a012c0250b9e0584018804b015e0154012800714e203e420781211a4a03b4577404b809600c62078cff0ffe1d1c0128507074218dc28a80308097103c05780250096044454981190a2241c208cc05502620092088c0ed02cd012e02a81111f3e012a088c0250d1e28a434081ec81db157c30291ef0f9e1b2c89687fd0ffe200407a819b0aa21ecc3da871f243e22d43ca84810fb102be07680af0c7e059a076c007081e1814057865115c61be40128aef0a0e21f407640af81f204842af80070ca20094207860525de21e428391ef20ba44b419c80af07421ff4119822b0e3a046426d87b3243e12040ca4055827a001c810805502ae1a0c01281110242103c33f929f0bee056c292815f15562a94285851302ce0e840a1803082bf04440908025081e17dc18b81671d2614448a5415b8d0619fc0888121253e103c2fb8beb15420c5c7498166822301540888b9d081e04440ad815f154107ce67f83ef100507b617b8cfe82bf07b40888605004a173c5f44111881e057c292815b004a173c0f981110c0a07b2088c111004907ce833802482bf149402a80250a222e820adc5f9027a452c09e815b02be2f94012840f0a0e0e84a218515100600c43af8fde82bf15fc09e8525119e0094207834d0a0e0e8428a803102862d641d680ac828705740a1415b80aa055e09e907682874b7c99d904280ab050c02a85f917d600942928511180101560288055160206c409ec5110049015601285cf027a03e40908055081e01440ab840120b9055e07c8121004a0cd479c90ae8287103c01283bb028603e4090414380aa01440a18ae302ae45a454141438286055e33f8dd882870ce4028815b02860ebc82e8a71046a055a0adc5cf0049050e19c83af155104f65f48525022314445ff40f98ba20092046c0f9054d015602a802500a2012c28385fb0cfe0bd4905802080ab0094028850700aa219c0764055804a173c28391d70ba2048402a840f0cf60144046905d046201dca009448811b00942e881210b9e014402a8c0f22d22c2202ac0250bee00b490585150205012e5168025804a0154003808d024219cc3f387b30222068403b924d009619cc3f387b30fda1aac3e1813d081d0446012808d024219cc3f3874d0e76091c08883d1035104f6926860306f24b1a088c02500aa02340908649231219cc3f387b30fca2aac06bd24d0ac232aa046c02500aa056c00380771932103a02ac025011a0484003805500ba40848be822701ae1a541388197214d035e3fb83a70242103c00386730fce408402e874d06e617546748161012709d4000814322050156012808d0fee00b401286730fe21d7c20780070126015457783dd0422495c1f385ff0a5a29c41868084817717e42dd8f9f0f8e01862ab806080ab009404681210ce61f9c8c480930e9a1cec05d805519de0f740d48573054217fc36e40bb87a219cc2f687e6812700940468007081e024c05d89f119d233bc1ee82d1146102ee00385291602091c0904093804a023433987f10242001c0498529017629c41f78a9281774624580409393b646244f8408f809a4e7c0e74055800e0484012886514e22aa4549864900a902360128007011a024c20786730fda1aac3f3872d02b609dc11380d7011d024e04683730afe059c012800709be29c2047c12715dd02360038025081e023404780930c9e4b12049c025000e023c13b8227049a37fc538408f8afe04f2046c025000e15fc09e808d0fce1cec0478277044e396c810408f8afe04f413b82271cb62bbc580881326e5023601280070afe3e2c09e40258176009409081111756103c0468aaf02be08c487d408da46628dc00883a10ca62fbc2928c0507a204445d5840f11ba02340498c16811b1f1c2dd808d05420ab4047821e804b15fc5f7834d0a4a3014289850500620e846e380248223473c81f81f3102604420f9c051161e1a4c60b81f304020ec45574201866e0ebc20741f3982e0144587840f07962d8c0f4c65501250796129827683bb03d40c040db9b2a036c6c48d9883b746dc2f141cd8bee181a0e5c527016d070e33987e70e7603cc83d406f80de07d2083c107241622620d7c00725d1034606880d50a8d067683d80b6827b04f4571400b801606bc623819d09be08e20d7c1af047219cc3f387b30386313c60f932b0741070e0e181cb135e06bc11c86730fce1cec0038b210afe002c2fc823f1fc604a40968a471f3e307c29284e318861c1c2ab851b00323b820e5d34f0a26310a0d7c5150386001c2bf88ff075a06ba0e1cb77269e307c62181c3177e001c59081cb0ffa1ffc401873b0e8e1d7c72d8fd70a52410c1f3867107d1072e0e18bbf000e2c840b987f10a223f9c11c417399e63f8424f83350ebe1d0435783e707d2396c7e380f503ae05ca005c1e90016311c55f823103862efc628831721f5002e005819d8a2206720e1c19d0a2207a411c800b188e15ec33987e7269e310c2c48abf074e3a0c3249389135e4e5c523400b8472001c0058b20833b4d3c621400b8ce61f9c39d907b044e002a0cdc6510c0a157c3d487ab23520f7c2d540878856021a0c4c3dd2186182c0c4419986660d52080c649062e0404971807680ab01542c3419580aa3f220c9c0552001062602a8194830f015497e411780aa045a0c0c0552051)) (q (ReplayFast.packedGroup 6 0x3ff41f380f5021a44e437d87290e6e46fc64c82fe820f024400380270ce61f9c03d87ed0efa1ecc0d6864919d200940838af115f201b40a1841c826b12fc18441078ce61f9c3d991850fe21d7c3f28f8f0f123ff41f383dd24b2326492b849f03ae216c53981430292162a048c0070ce61f9c3d98271044e0244069c1430b15024615a8271044e19cc3f3873b0f6615fc2c291a90c720d4458b866525a5023e179811e804f15fc0134037834e00dc01c408586e6009a03cc8d709c501969c2869307620ca494189b10d260ec419492831fb200949c483bb07ca1a4c1d8813f01b20f2c0038329250600440838091242a0214212808f031e411415e82a309a63ef495383a508da038c176830700ca334c03c4085984a2dc41068b1c80cb001c08384e1254e4e241dd83e50d260ec409f809100220f2c1949283031e019414981fc80f30f941e680a91b761cd438c8079010a169c7558e0102fe392a03cc3cb0c5204d40c8820d18b101961f2813f004a138c0e280650a42331409d880b00f2034c0c186291a45041e34982f481b341fc08380d9002205b206ccc4d0ca6001c59b833702c21a2c3fe874d01b20f020b0c52d000e2cdc9fb91810252138c28e851b16460582083c00704a20f940b7817b020d05be0b7825082e704a410f410797ae05cc59b8b8f066a1a4c052934703120d4c09484e3270238841e3810683132e3c19a87390e8614143ef8c4c82f70f940b9902302df05bc63a417397ae4e345eb939917ae00b42fe416fa08a31cc1e58007166e07a49c68b8e82db4c3c5698bd718c214146268653000e2cdc0b3812909c61c1c65480b3033e419408c82bf02c24d2402c852d028d059e8c08fe3033e1ce4358851c82c3067c9c081cf17ae0f3c1e88b3715a631d418b81198e964efa06cc73b1fc604a40cf80b3a182071a044ca4514124bbc4ef400b80162eb428885251775002e5e2808900162ef2044c6730fce1cec003816315e5002e3358089178a46243398a970fce001c579873b0afe2f148628fe3001604a45e18bad0c92009409f84b100da199413a864d178102c609980d9024a02c2042cd011d66060c72a407195aa33a456d406180e20a540304071810a0184113800727da0184013825300e20214003866b0b2e163c2e685050cd20462038c061004e165c28984cf0166142401380d900c200940388293136d02ce28484cf004e00941dc89b70b9a0dc2042c085096a009c2cb8060810b009c03085970109022e6f288910272069c0e44085804e02140458813099e15b40308007004a138c14980b28117009c042856d00c2001c3358025024a022c267859709c602ce09c8295136e01c427d82170695022e01380610b2e009c0308243004e141404280710cd6049405985f70ada37940308227000e00947a284e30c7604a409c82950bc6173413e9383183626dc33984b70fce1fb4155873b0d56022c1ab85ff0c560642059c4df004d021600380850a8a009c03080d90796089c6c68129242e4de44c49382810b001c03082270cd648440c8407196ba2da2030c277004f001c04280270a2602147f387f10ebe1f947c787e7027e009c2a482b5035a018403880b3042233cc24f816114e621fc1f483e721861a940bd41619fce1f943a187e70e7616248218fd712a605fc92c40b395ca1624542407180c202147f387e50e863e3c3f3874d0e761fc409f82b500220f4403881a915c901c603890431fae4f2c059407181060a2c5884061804a02147f387e70f664614038813f01b21754212924b0b1618e42b2822702c20ad401381970f8e16ec905806082c33f9c3f8875f0fce1d34324832102c216247fc823510be2534095925907ce0484091818882c329b40afc3e7057e0efa09fc0070cd6021401385131fce1f9c3a68071024a0f6c108852d0a0a0fac28d851d1cba3eb40cf8f4d09d24efc579408580e202141908b4c822f3d142ec4085822e01c40038085027e0cd47f391d90416480c3f287f102fe3e3c3a180b2827f045467591d9163e14243e54085822e001c0428513027e3c64041828b02c104fe53b8959066a0a2c37b91fa822f001c0428a8b1e322ba2042c5e1000e0f447f387e70e761d3404281a915d10216324807101b219bc3f287f11f1e1d7c1f3830d1fc20f7429685ff010902ce1058dff00920cd4327837d0ebe47641ee8211240605cc1f38fc7093e0bcc0eb85a104c203d409f81171da101c60388fe70fca15ec4388c5c80e301c40af80b30d2601440b383cb1c421f1c0838fd903c2067c8c081292376073a0b3c27105961872059c15f204602ca0afc0b31fce1f9c1e485ed00e102ce038857b04e2089c6ff93da80e315ec0288b3500e24c44059407180a215ec574864f004a2cd433687e50e861fb4355815f07962c5425f8631061a01c4041863702c3141458f415f80a215ec7ad415b899e3daa0abc9b70049054e215842d1089053e301807682930c4c18d8629029e05b435f878321ae11ac24440ed81da33ba0a1c425004904f632a8fe10fbe41d4344814906f504c625f802482431fc43af87e70e9a0fa41f38733077d04660a984e282233fec295812b02dd03e613882271ef645f47bc40ed8c920f7466592110d52183402482bf209902be62d805d15910156339877f08c1012e0b585f71bca021c2168580804b) (q (ReplayFast.packedGroup 6 0xae1e88055003f00ac02e86730fda1aac012801f000e009c03d8a7722422bda02ec01f0ce61f9c01387ed0d561d3439d8025199641ec02e812917b22f5454c805f016500ae33987f10ebe1f947c787e70e9a1cec00f8007004e2ec40158b1480ab0f44341802f04ee15b42e681e5048621a45c48b69019a40cc13b8243005e379402a85530a323fba01bc02f0ce600dc34183d1004209dc2b685cd03ca090c5c480dd01c2151c2244037805e00dc0108672806f007c33585f721b500863f28f8f0fce1d342bc8020805f00bc013801f000e00dc5ea805d00f500de33987ed0d56009400f8027006e2ec41968bd2806f3264003802701da01da017c9892416001c26f8277044e090c44881090ce61fb43558025000e01ec03b832d003e001c03d8af1020229ca010c027035d007e0138021003e00bc1e5803700ce317c33987e70e76001c0298129004e2b1c03f819d0e9a07240cf916d057e1b8c120802480cf00bc1e580270042001c01b86730fda1aac3f3874d0e7614946198ab5162a41ec7f18129011a072402fc631033e0afc8b6403780c2007c33987e51f1e1fb435587e70e76001c13b8127044e06740038163006d00be00f8061004e00bc0938f7a805f00bc00f86730fca3e3c3f686ab0042001c03f803780f60d8403b402f804219cc3f3801f0e9a1cec0138163066e3f8c52d802f0a4e06dc5638dcf078900be00f86730fca3e3c3f686ab07ca009c426836114b9007e03080070a26141400792150a0a144c03083a70042001c0078271000e00bc00f80c701aa0a4412d84d303ce165c09b402180c2019c113827100ce089c01b802109be01b402f403780ce089c01085f9007e08fc5bc8071196a02ac01b938e80e303cc033c0211d06137c33987e70e7600540038027033a41ec6758b1e8043137c00a8007004e008411380812422222a010c329000e18b4010405d8ce61f9c39d87f10ebe1f947c7874d005501560f28449048609da016ccff26b500ae09d907a804f00b42bf800700ba09c41e880112416009c0158021096a191c0a08ca90da616e401b805e8057482c02e8271000e0154016802b00ce149405d811480cf009401586730fce1ecc02a924b0c7218cc2ae802d047e017413885f90e9a0f442bf8ff90252138c383914f033e45b415082e9003217ca015c02d00ba09c41e8802b0156052c0e7402b8056138c09480250ce61f9c39d87b3000e0154925932b0c7206ca015c05d04e219cc3f387b300aa15fc210924d0056160c2ae80670a260504654842f0e0e2ccc2928c63028e199413a852d0fd5019e016866b01f619cc3f387b30842160c31c855d000e493403b802d00ba09c439d920b0afe19ac654842f0e0e104c1a981290f8e051c296853d20d2038c13985d30cca1faa02ec055044e19cc3f387b301a50156016857f00ba15ec33987e70f661cec02a839f00ce01d402f82270b1637b434d81a1084223b4332819900e1017e194862d01024f8c02f833080eb00bc02e802d00aa15ec2bf808100db32a425a406780ba00b42bd823f00aa00b402e85f9007e15ec1e4857f010212d49c786470b7200da02ec05d00ab09c411382b50ce61f9c3d9858b084216142ae8ea70afe3d1427180070ce61f9c39d8271044e03e402a80fd04490176339808500ba144c00385490c921f9c3d987e5035a019c4588af1130a45f411a822d027e044202ec06d0ce6021400385490fce1f0c3d9802d07a206b402e924d0c0601d4658931d092216da042c7e51f1e1f9c3e1802d07a215fc335800900da1a540648091010901c61e9864480db00b4047801100e22edc032806c811f19ac0e181d080e301c42ea81df1fce0cdc0909210810b308483e8c2a80e30f947f387f10ebe1f947c7857f0cd600b400482bd00e223a46108ffd07d20f9c1ee85370a6a03d404740719fce1f947c787e70e9a1ecc9268ded0842089c13887dd0af201ea036cc2319d630b2033c02d0bf219cc3f8875f0fca3e3c3f3874d0f663ff41f383dd0d4214b418685ff0b0a378c113806704e1017633987e70e9a1cec0d4807680ab41ec58b402d8ce61f9c3d987e50cd6001c02a81910c92035c02e806d00aa15ec56d802d0491015602a806d0af619cc3f3805d010a0e9c3a68373015e024c03840af8ce61f9c3e180918c0632c4708931c810b0154036857b00ba19cc3f385d5005a431404283a70e9a0dcc0468093159102362618024810b01b42bd86730fda1aac31585ff00ba18c4179802d0afe02140fb80ae810b01b42bd83a700ba19cc3f6877d06e60f9433282750ae600042e5826b0862009438c8735063a03c4230405580da15ec1d3800700ba19cc3f686ab06e60f946748a790cca09d4000808500ee15cc046862b0c6217fc30685cb04d610c438c80250e6a0c740788054811b001c016807f098229ca042c57b0ce61fb435587e70f860dcc1f292c71a7a0234971405d80da15ec33987e700ba16240428091000e00b40a740918ce61f9c2c481de810b01b4003857b0ce61f9c2c4805d0f8600b49ff807680db01b48c4810680db024454a8091000e29bc04286730fce1fb43be87b3153a43140a18a9b0c92160c012813500d90216048857f010a2a02048c091020d04fe2b190bd276502468be86730fe21d7c3f28f8f0fce1d34048813b835a49646658cef277e) (ReplayFast.packedGroup 6 0x1c01d852d00fa0e9c007805925063f64020819f23024234045407d80761444102800e8077144401d8299064e0cbc00780410b8a078c03e83e28077141414c832f0a220294349855b09a63a2406a829b006200ec4d88e7e81ff009c02a40f79eba02747b2407d8d2601bc90a83a7040a22642a0803080cb064409880d280b304a42888059001e144428293810796144c02681c926d203fa02cc12909c60164349855b00fa1a4c09485110ab603dc993806480fb385428d4059825201642714065a702003a02cc12902764e0402c80650d263e748d79033250603341d3807c8277144400741379b4a3cd41628eee825f39940bf8ec0822314940644037a64615d426b4027804e00da012c45f004903ce22e802481d710d401240e988660092073c4370049030621c80248177115401240b58976009204ec4570049026622c80248127116c01240918846009203fc427004901e621d802480ef03a482d404583f603ca020c06503c100fe2b681cc803b064401f801f003a17fc02080d2803b01140128027007e007c00e80d2808b00fc00f85f901a6149405b85130a0a02940788dc7004a03ac04580730279010600e8024807f034c0d880d30322009428284bf01e2194c01f804114360022020c96b0f8a0e8c1578557089100fe2fd8fbd0a0a03c43298191007e01042b68b7b191a144c0478107014a07bc0bc87cf0116160409e4041807e023c01385132152029201bc13b001200dc09e8f13258500de00485cd008a007a017c3390719007625f915b0c66354a007c01d0a52001c069811100fe001c017920b0082003c088402f803a14a400380d3022203844388739243201e200ec007007e007403b802f04ea00743328099008200dc329809d2416059c09484e3084215ac012801f0e0e12fc37e8def1aa600247d685ff114d003e289800e80ef010401b81110a26371c05240418a0a044200ec1110a0a04f404c8025003a04bc02088b50f56200467f4041812600941b8813d0aba159c00485f7008207342cd80bb05260302020c1110126026409e860506e20074012812f0122035c2b380090b7617dc2ae876f08e215a42bf80b50b2e01047d382991ec9010602089551b6a3d2416b8ef8808301dc0208d97057e366a020c0e70fb500760498099004a04f430286510a5200dc25f93ef09b21f4c296877b0f6a010400e855d001202ec2108f808177146c23885f72416138c2cd8c872705010609e80411169024e048813d003e02ec2948093000e00fc11881430f720c8a05dc0070122035c09e801f0c7e034a04cc0990a5202ba048c0250222174c0039385027a024429480af01a607cc0594091827a194404e80990c0a12fc6a9407f80fe02ca042c0d30c7e035a040c20300bd01ee036852501ad01de7718d8b05823ba2030c0d30462035a016c0c90a4a03ca004c061001217ec016807700f614140dd90da80ef01dc048802d010a194c040868b10060fbc141408189ca04dc141802d010a01dc048807f8e6201e628980a480ef018400485fb005a0f4400887c5010202ec4c486950a261f1c01280a502ea12fc03c852d0a3a067c0038077230204a46ba8213015101e600480610176020401284bf002201ec329929301b1002605d8081005a0184004800700ee149403f8513014a01ec329808502ce04a42718079084200940cf84bf277e37443a7818505750186040802d010a018418b83e70eba1aac05d8ca5004903662e6813c803f007c06c4113803e044a07fc01f01fd029600f80a48283007c0ec413f803e1c2a062c01f0189010600f8040827b007c11c413b803e4d4a09bc01f172504d600f9318825f007c0b44121803e051208ac01f2011044600f90028213007c47c4107803e2252080c01f123503f600f892e81f7007c45f40f9803e3162079c01f188903c600f8b2681db007c5e740e3803e2f82070c01f16e1035e00f8aba81a7007c58e40c9803e309205dc01f187902ce00f8bb8815f007c61f40ab803e30ba04fc01f11e5027600f8a428133007c5354093803e27aa048c01f14d1023e00f8afe8117007c5764085803e2f7a040c01f18f501fe00f8c6a80f7007c62b4075803e2d52038c01f15bd01b600f8ace80cf007c54f4061803e2b7202fc01f170d017600f8a2680af007c5624055803e29fa01fc01f140100de00f8a4c805f007c50a402d803e00bc01680650e4500be00f8add000e01dc01780d9046200dc01f907b0e7e1cbc5348c3d0a2602d4457809f014a150c19e830d025a0b2c097403f803e243a01bc01f0e46007c1e581ad000e01dc56e802f01b208c419b85490d2617b483d87450ffa1ce404e9063061a08140fa83a7014a04f45cc402f803e31ec01683cb000e01dc2f687fd013100b600f83888057007c56f860315b9009e0a781908043007c0a289c0803f018433987e70e76008400f800704e2089c01592d30cca41ec013402b8ce61f9c39d85cd02c6009e33987e51f1e007c003802d00f5008600f8271049a009c33987e51f1e1f9c3a680070af23d6a00fc673003e00ac28280208057007c008802f00c2009413b8de5268615b40ff8343270606f40e6850508322eca00fc02f004a001c01b802b003e137c13b856d0bee1734121808b16d206f40e68c1a803f007c0178037005617e401f8061047e065c05d855700ad)))) (q (q (ReplayFast.packedGroup 6 0x5602080210006007c01d80b300060044005865301c604c40a18ce109b200242ff80148077010400780210032007c008803b019203e40a1813119c200242fc8073012617fc96840418042003c28980a5093614b41e88003003201ac00f80410a361474232809b034a00ec05980e3028622049238227001211bc19580c321760ab404a40418a5a15240018011001614740cf80f91ba2046407a81eb0626061a010c019003e0084118907b0e761d6439c8f8f002201048329257033e012693f80f88083008400c801f0462000c4408143016500860018019003e00440338057004201b428980a5007700bc329806b01ce03a4013868b0d1214b429b82f30a3a067c8328dd1230208b411a80f5010100be27793f70231009e3fe88030e761d343af907b1fc6440c9df83e9045a012409582ef03a60772010c337069a41f43fe873b0a4a051200cc019000e007402a4019800e004407881410a2601e409e802700320082013c0d3003e050c0528003002203c41ed808b024a3d2c0ae870702ee3972010c2bd004d00562fc8072800701f40078003002a408c053400380061734007813f0242004486a84210006007c67080090bf20084591827a8043004428d8c9d25fd005690580150042004433f803105ea003a010c13f002a001c00880030b9a007c1d38021006200ec078802f016d00ee008803b005e044201dc06d046222040a180aa805f0234297867f001e01bc0ad40218022031c06a922d0202034426b808d1ed5005609083a70006199400884cf002a146c04e92ff193a12cc00493a70bad005600183a700421994008809b002a09d41d492d9005e4ae428e402f9c7a06ac2718b231c9900862e68003805e00ec03e80210082045409e80090ace0044080806d0062000c02f402f807601f4010804100120044905813f0a4a00c4089802f01c1029e0088516808300ec004813d008214b402cc4a30a35010601d8115027a00242b38ed30ffa1ffc3e187470bb60a84704801f0042029403e803b001204f4008802d241604fc01880590c6e0382010c07d0076045409983b9004100b6008802c807700ec2fb85d2807700ec2898041024e174a020c03b00820ca4811800e8083010401d83b917950106008803b07720fe48769145008241e428e403b802200ec28b409d81ba3faa049c3d10bd902160af8056810304ac0c040598c0211ec3e88443090211da00ac0310023141c00885050029006e7a5809d1e990056003801b0a0e005400f84cf02420b2c3de84e30432085c094805902860a4c7ac40598a0e006c00f805920aa04f200ac0150a0e1414090407f9a1a014c049809901be3d2c7d18f4c80a73ae46868e7f030a0b947054015821e001c28280c50a0e006c00f801500a604a4271842100fe149405b808100d9014e00d8507018a007c00a805302c6149403fc0e101a6080c06b40538036141c0298509014a482c062801f002a1084048814300fe138c070806102c2021409c814b1dde0f2c09e80a7120e0a1c3318e4106963b7c0aa920106ea3b92062c50700230044007401b8a0e006c2828121099e005427185090b2e029408380c5024a004407b804d053604dc760806d03f2019a083c5070036142405285050242133c00a805300220f2c0e4897d26ce02a207bce131a2a0614760403f9b4a3a640da8e12802704f4099811504fa03dc009401b8a0e13842828121099e014c09c814d007e005408381090b1e0a549c1801b205a13ea083c293007d031609280c51d8100fe283800f045e05342838505099e04842708129007e173408a91e0807f141c00880150242133c14e80090b9a04f42b382b1022a194401f8f7d1a623f8c04e8ead0e7d029e00a811b26ce0b940a880cb002244d2029c507001d00fe004808b00aa029c00140158a0e00540838127002a0e9c0838505051a173408a8020802b005401f814b001d00fe00a8107085a138a00ac107002a003c9c584e302a6199c2c68644802b005409c800e8037053c7ac4015820e199c00a80531bca15b41b785f7003607fc11383050a0a06f401f8419099e048408e814f9a2a02747b040538252141400480150a12029408380070cce05842678121241604fc29280ed00da014c15c81ff0e7e0a94795872f090e45c2083c0070a0e005400f810702521424052814f0a0a05840a1852502c701b448580b682c3034c055913b016505260a4806c829f007c33380150a0a053c1d384cf02423d6408b814300c23bba0a7c4e1020d052600f90dd016d041e2838505002a007c27180070842041c02a806d1102149403041078a0a001c0a0801f0462007c27184211101012e094814d2302064200cc0d3003a015400c804b036100660d881910ae6199432283330032146c290852d0a76067c07883c50262194c150922509b10066083801d00aa15cc332864506922cfc23885810262003c0a584e300324e0497a808e828f19942b985f707e20c1423888c080971d4c40181910096146c296853b192a1a2a025c75310061d44355878b0e9e1ebc083846508e216042828f4501e204c40258653003e1a240a185290b164bd431885c309110516069806106a104ee2388520812b025444f4109812a026c7ab810880fb144c01d40598abe035c73a80d2808317042f7403b8276010401d8205074e0fec94140418a22) (q (ReplayFast.packedGroup 6 0x7c04190dd28810076012801d0319009e00180110026173c98f84e10a2a384c707803101320a4464f402594ba43744ff401f8006174400880130b9e4c7c27084210016014428883e50046007c012808d1099009600185d1002613840058515002204147778031025a08c442740238006004c270800b00a214542888011016e0234012803126d200fc421401580061744001801500a2004400985cf263e108400585110046009c01589ff16762c940f880791d7900ae0158b8d14ba1bb4625402b8406242c0968a12804f02dc5c2820318bd0096001812f0209008e00180150cee014400880130b9e4c7c2708421001614441f2801f109a02347b081171dde1c5403c808913e9007e0e5812d1c26383c485808d103a011200ec12d0395005600185150016004400985cf263e138428883b70346005400e80790f0d00769a889b8802b387c6d981b91dad004e001800b00a2145428880110cfa19dc2e780130522013414d829502ca00541e48017015a0a24271861b0c4e008c911804f019623d416d8fcb0afa467c2ea85210bce036c00f8001001e0be400e40198032254a00fc01f00320eda00fc0bf02622b3200ecec11d32369477780771e4100665428a7315662ac437689dc802f174400140158006004c14d93e68027000c28884cf0006173c33e800b00a2145400880b902ad002e00186910cfa1454446861b0015003e7ae8f6d01763d92005c0030a22133c001800f0022002c33e85cf0cee01440ab90b5089d003e001851500224854018400b80060f2c8d080030b9e004433b867d0796138490b85150d22223401880bd001e46f4005400f8006004428a83cb09c2485c01885930cee014408b824b0d8d002e001869100b500262e78003800e00540058003001210ac7434009802e000c005800f032e482c00a856d07460abc2ab8c8d26e200e2001c00f002e000c00480e30166482c00940098012002c00e80150bf6003c1e8833700320e34150801f04790066007800b07a2005c00e8003002a17ec00880190a26067c9b480a51ba2460411e804b02fe06146818d751979007e0cf8019802e005400585fb0a3a155c7cf40138262144c052801500161f141e885fb0022084c2ab93710a3a0e149b483f10e26138401a80a88017001c00180130166004c00180670022002c00a801900120a9406c80790145006600980030a4a03b4294805d0a26038c00a81310022002c32980fb0bee15b41f88019028e04f43028d52803302940018011001601d431d81252101004e0078013002f048400b813d225a04fa00bc5cd0029004e0178015002e004c0b584210a26029400c85cd033e14742968337002204f43cb87fd0ffe200c39d874d0ef61d7c7f1835107d2021471480790049006600a8011277e37448c0874f0ea606143bd88030b9a009409e807919fe03e200bc013002a482c001801101fe005c0cf81a7070a006434181c1010e0fc401c801f0a2602949b480270dce04942e6839d027a045415080a0803f002419b807b075e04fa00cc017034a067c07f8019003e04a48c0401f89c6073c938801123fe151c28d4019a416005400b81a7070a006400980870b361a1400f81cf0aae451c28d80cf08e5009e00a8003053a0a2430d85cd21ee0e4c058401f802600549058017034e0e1426240198cfe144c00a920b002e069c1c280130032073c094801f005613840089369014a005400185cd056202c408a839d04c6009c3d6855a805704a400f80152416005c0d383850a26002400181250b9a0e7409e8059004f14640ed401f802a03fc00482a10b9a04f408a856709d9006600a81bf0b26138a00bc009002a1474290852d08ca173477a813c8027005400b842b26f204a41138013037a03fc1ab801f0e7e1aac06b8071005604c43154013852a004400a80170856004c9bc81c1004e1a1486a85590aae00640ab40278b2a0052009c5210276387414a8015085617340094017802a482c0018011004e138c00b8599005a00cc0d393710a3e071c8649035019a032c87b92eb1712144c0a380a5024a014a016c01524164e0a013d20b02724e0c00a401f802241ec87d90650e720c5c0cf8f8f0091005600380150022009c00790d50842007c2928148803f007c00880c901a601840164027802a007c0018011001e435421086950242065c09f8ce1001100667d6851a802b001c0138019002a003a00cc019005f015403292f50321005601380190022005406480d7015e0c5c0174015803e004400a80f9026a00b68329309033e1ffc93f4015803e050c00a813119c2002407987790eee1ecc3a685ed1f1e160c34186a0804f003c28980a507a2007400c801f002200b4064809f015e194c01781ed027a00ec2108091004e354c50d85ff00123324150817309c5009e05a8629004e1a2201dc01501261de43fe80f30c521a22016c01d00320f4415e8011005a03e407e802f0bda194c3ac87fd07d21a2434580f503d60bcc29a811e805b007c0a180150059006600780030032007c05980150286001c04780e3005b04c407980930ef1006600180b3003e001c04781430031008608590308033000c86e8066802b000c00a800f00421a540cb8009003204843298a1b027d006601680158a260104007802107a20064052803b002a004417b8796807700445be82f70d15) (ReplayFast.packedGroup 4 0x3b0407780191c2600f400e80211d3204348184021803a00447608019004634540778e13007a4da40108e648047000c004801f1ec201ac28880110032384c148804d052a0a6c6d285d105123bbc79a8ec10086040c000818b2822082450186c31cca03ac08581228033000c00c85cf003f46dc8cc851a80333d8403584e11eb2055c0268019273e0a5414d8da505123b0473280e51dde04dc79a8047000207541788a030182121c7fa401d9d82007468a817d030a4bec70984e10236055c84d84fd0f390076001817d003a04bc709804f1cce3cd40268da5273e03940088e6509c23d6402385cf05120a540b280011dde3d841048a0305e2324420380c102e2099200ec0030a0e000c0be8511052250442e881028033004403180cb273d005628a800280271444001400b80060eec009800b002a490400180150d220f248d082dd0805005600186911bb2000c00a8511099d0056001800b00a2145400a8019003a009c4af8a7d025a27a200ec0030a2a257c001800b00a214440088a9115862b3453e86ed13d1006600180150022002c02885150a220f9400e8e350031007600180150b9e004c210800b0a2a14441f285d1004e0564011812d109a278c4f2808d09fd005600180130842002c02885150a22004400a86610ba217d49e78027003a))) (q (ReplayFast.packedGroup 3 0x3c75a8ebb1afe3a7405e80290bd23b12010c015009a397c6ad8e571c7e02f401485e91cd1003e00c848f002200540b2804d02fe00847988d9f1c1a3bac01490d30bd2003a010c1d5002200540b284e1017a38146fa85e91fb24f1c0c9401f9cc23d5475e84e102fe383a00dc0690176398475e8da11e663bb40ea8483008e0bc41628ad7016a3fd2005c0150022002437384e1001600640ab8451136201fa005c01100121c0437384e10026002c00d401d802a133c1db80188037006c686400b801600da001c67d0005006600185150006002c004801f1ec21444008801d1d8200640d6826f00f2250a00cc0231a2a) (q (ReplayFast.packedGroup 1 0x147404b80ac800b000400380d1015900060088015000a004c00e80150016003400c8011001200540058165009a0a2414d82950002421c00d801f0042) (ReplayFast.packedGroup 0 0xc0098011002a005c0028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36177 : (runProg 6 (evenMask 217) (s36177,get4 s36177 0) p36177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h63 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,Z4950,Z782,Z782⟩,⟨(R Z1657 u80 80),(R Z5689 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2826,Z7106,Z2826,Z2826⟩⟩,⟨⟨(R Z165 u20 20),(R Z4270 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1002 84),Z5209,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1935 46),Z6715,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3203 126),(R Z7294 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4609 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5352 u100 100) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,Z6828,Z2233,Z2233⟩,⟨Z3470,(R (R Z7588 u28 28) u31 31),Z3470,Z3470⟩⟩,⟨⟨Z548,Z4811,Z548,Z548⟩,⟨Z1370,Z5489,Z1370,Z1370⟩,⟨Z2570,(R (R Z6937 u31 31) u80 80),Z2570,Z2570⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5721 u102 102),Z1712,Z1712⟩,⟨(R Z2874 u120 120),Z7155,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z268,Z4342,Z268,Z268⟩,⟨Z1023,(R (R Z5247 u100 100) u102 102),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z6739 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,(R Z7406 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4698 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5385,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6857,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3517,(R Z7647 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z621 u45 45),(R Z4852 u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1422 84),(R Z5591 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2626,(R Z6994 u28 28),Z2626,Z2626⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R (R Z5009 u102 102) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z5796,Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z7210,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4470 u100 100) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5281,Z1079,Z1079⟩,⟨Z2044,Z6757,Z2044,Z2044⟩,⟨Z3373,(R (R Z7448 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u106 Z479 106),Z4745,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1265 121),Z5413,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2432,(R Z6891 u28 28),Z2432,Z2432⟩,⟨Z3570,Z7705,Z3570,Z3570⟩⟩,⟨⟨Z684,Z4889,Z684,Z684⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z5621,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2655,Z7042,Z2655,Z2655⟩,Z3801⟩⟩,⟨⟨⟨Z87,Z4195,Z87,Z87⟩,⟨Z932,Z5047,Z932,Z932⟩,⟨(R (R Z1843 u44 44) u52 52),Z5841,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z3048 121),(R Z7250 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4519 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,Z5314,Z1123,Z1123⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6785 u80 80),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3422,(R Z7502 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z514,Z4782,Z514,Z514⟩,⟨Z1322,(R (R Z5451 u100 100) u120 120),Z1322,Z1322⟩,⟨(R u57 Z2512 57),Z6912,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7749 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),Z4930,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),(R Z5650 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2746,Z7067,Z2746,Z2746⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3927 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4957,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z5694 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2832,Z7123,Z2832,Z2832⟩⟩,⟨⟨(R Z189 u100 100),Z4288,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5215,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1947 u54 54),Z6720,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7300 u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4615,Z387,Z387⟩,⟨(R u71 Z1174 71),(R Z5358 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6832,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3475,(R Z7592 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4832,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6949 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4007 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R (R Z4991 u100 100) u102 102),Z869,Z869⟩,⟨(R Z1734 u42 42),(R Z5733 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2888,Z7175,Z2888,Z2888⟩⟩,⟨⟨Z287,(R Z4359 u120 120),Z287,Z287⟩,⟨Z1046,(R Z5253 u100 100),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6743,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,(R Z7418 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4712 u120 120),Z440,Z440⟩,⟨(R u84 Z1219 84),Z5397,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6864,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3524,(R Z7659 u31 31),Z3524,Z3524⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4856 u102 102) u120 120),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1426,(R (R Z5595 u100 100) u120 120),Z1426,Z1426⟩,⟨(R Z2634 u52 52),(R Z7002 u31 31),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4079 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z5025,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,Z5803,Z1805,Z1805⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7222,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4478 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5293,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2053,Z6763,Z2053,Z2053⟩,⟨Z3380,(R (R Z7455 u31 31) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z483,Z4749,Z483,Z483⟩,⟨(R u121 Z1277 121),Z5434,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,⟨Z3579,Z7717,Z3579,Z3579⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4894,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u126 Z1541 126),Z5633,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4210 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z5052,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R Z5847 u120 120),Z1894,Z1894⟩,⟨(R Z3069 u127 127),(R Z7256 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4537 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,Z5321,Z1127,Z1127⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,⟨Z3428,Z7515,Z3428,Z3428⟩⟩,⟨⟨Z522,(R Z4788 u102 102),Z522,Z522⟩,⟨(R Z1336 u122 122),(R Z5458 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2522 57),Z6919,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3641,(R Z7758 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z4934 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5658 u100 100) u102 102),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2758,(R Z7071 u80 80),Z2758,Z2758⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3963 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4962,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),(R (R Z5699 u100 100) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2838,(R Z7131 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4306,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5219 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1986 7),Z6731,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3303 126),Z7338,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4659,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1186,(R Z5364 u102 102),Z1186,Z1186⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6841 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3493,(R Z7604 u31 31),Z3493,Z3493⟩⟩,⟨⟨(R u108 Z576 108),Z4836,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1386,Z5499,Z1386,Z1386⟩,⟨Z2596,(R Z6962 u31 31),Z2596,Z2596⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z4997 u100 100),Z882,Z882⟩,⟨Z1765,(R Z5739 u102 102),Z1765,Z1765⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7191 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4425 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1062,(R Z5259 u102 102),Z1062,Z1062⟩,⟨(R u71 Z2022 71),(R Z6749 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z7429 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z462 u42 42),(R Z4723 u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1232 u120 120),Z5401,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u63 Z2409 63),Z6877,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3545,(R Z7689 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z654,Z4872,Z654,Z654⟩,⟨Z1432,(R Z5602 u102 102),Z1432,Z1432⟩,⟨(R u116 Z2643 116),Z7011,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4105,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z5037,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1816 u100 100),(R Z5808 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7229 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4490 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5300 u120 120),Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u102 102),Z6771,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3386,(R Z7463 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z487,(R Z4772 u100 100),Z487,Z487⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5439,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),(R Z6902 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R (R Z7736 u28 28) u31 31),Z3594,Z3594⟩⟩,⟨⟨Z705,Z4899,Z705,Z705⟩,⟨(R u126 Z1546 126),Z5638,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7055,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4244 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R Z5196 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u109 Z1914 109),(R Z5857 u120 120),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7260 u31 31),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4543 u102 102) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5341 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2213 u44 44),(R Z6808 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3437,(R Z7534 u31 31),Z3437,Z3437⟩⟩,⟨⟨Z538,Z4794,Z538,Z538⟩,⟨(R Z1340 u122 122),(R Z5462 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2542 121),(R Z6923 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7771 u31 31),Z3647,Z3647⟩⟩,⟨⟨Z771,(R Z4940 u100 100),Z771,Z771⟩,⟨Z1637,(R Z5673 u100 100),Z1637,Z1637⟩,⟨(R Z2769 u125 125),(R Z7077 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3983,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4980 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R (R Z5705 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2863,(R Z7140 u31 31),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5241,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1993 7),Z6735,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z7357 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),Z4667,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1198,(R Z5369 u102 102),Z1198,Z1198⟩,⟨(R u109 Z2336 109),(R Z6847 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3501,(R Z7633 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u108 Z588 108),(R Z4845 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1391,Z5504,Z1391,Z1391⟩,⟨Z2605,(R Z6982 u28 28),Z2605,Z2605⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4042,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z886 u20 20),(R Z5005 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1771,(R Z5745 u102 102),Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R Z7197 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4457 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1074 u93 93),(R (R Z5265 u102 102) u120 120),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2035,Z6753,Z2035,Z2035⟩,⟨Z3355,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z473 106),(R Z4739 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5408,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2423 u45 45),Z6887,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3563,(R Z7696 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z663,Z4884,Z663,Z663⟩,⟨(R u84 Z1437 84),(R Z5606 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2647 116),Z7037,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z5042,Z910,Z910⟩,⟨Z1825,(R Z5814 u120 120),Z1825,Z1825⟩,⟨(R u57 Z3033 57),Z7241,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4502 u100 100) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,Z5305,Z1112,Z1112⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6780 u80 80),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3413,(R Z7478 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z499,Z4778,Z499,Z499⟩,⟨Z1315,(R Z5447 u100 100),Z1315,Z1315⟩,⟨(R u108 Z2497 108),Z6906,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3615,(R Z7743 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),Z4924,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u93 93),Z5643,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7059 u31 31),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3832⟩⟩,⟨⟨⟨Z159,(R Z4265 u100 100),Z159,Z159⟩,⟨(R u84 Z997 84),Z5203,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R Z5866 u120 120),Z1928,Z1928⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7271,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4548 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5347,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2222 108),Z6818,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3446,Z7551,Z3446,Z3446⟩⟩,⟨⟨Z544,(R Z4801 u100 100),Z544,Z544⟩,⟨(R (R Z1363 u28 28) u31 31),Z5477,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2550 121),(R Z6932 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,Z7798,Z3653,Z3653⟩⟩,⟨⟨Z777,Z4946,Z777,Z777⟩,⟨(R Z1653 u80 80),(R (R Z5677 u100 100) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2807 126),Z7090,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,Z4953,Z783,Z783⟩,⟨(R Z1658 u80 80),(R (R Z5690 u100 100) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u63 Z2827 63),(R Z7108 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4271 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5210 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1937,(R Z6716 u80 80),Z1937,Z1937⟩,⟨(R u126 Z3208 126),(R Z7295 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4610 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5354 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2241 u105 105),(R Z6829 u28 28),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z551,(R Z4826 u100 100),Z551,Z551⟩,⟨Z1372,Z5490,Z1372,Z1372⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6939 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4002 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4987,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,(R (R Z5722 u102 102) u120 120),Z1715,Z1715⟩,⟨(R (R Z2875 u120 120) u127 127),Z7158,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z269,Z4343,Z269,Z269⟩,⟨(R u29 Z1025 29),(R Z5249 u100 100),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u71 Z2010 71),Z6740,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3326,(R (R Z7413 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5386,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6858,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3519,(R Z7649 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z626,(R Z4853 u102 102),Z626,Z626⟩,⟨Z1423,(R Z5592 u100 100),Z1423,Z1423⟩,⟨Z2629,(R Z6995 u28 28),Z2629,Z2629⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z5010 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1789,Z5797,Z1789,Z1789⟩,⟨(R u121 Z2962 121),(R Z7217 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4471 u100 100) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5282 u120 120),Z1082,Z1082⟩,⟨Z2047,Z6758,Z2047,Z2047⟩,⟨Z3375,(R (R Z7450 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z480,Z4746,Z480,Z480⟩,⟨(R u121 Z1270 121),(R Z5415 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u109 Z2438 109),(R Z6892 u31 31),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3572,Z7707,Z3572,Z3572⟩⟩,⟨⟨Z686,Z4890,Z686,Z686⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R Z5622 u120 120),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨Z2656,(R Z7043 u28 28),Z2656,Z2656⟩,Z3803⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨Z935,(R Z5048 u120 120),Z935,Z935⟩,⟨(R (R Z1844 u44 44) u52 52),Z5843,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3058 121),(R Z7251 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4526 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,(R Z5315 u100 100),Z1124,Z1124⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z6786 u80 80),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3424,Z7505,Z3424,Z3424⟩⟩,⟨⟨Z515,Z4784,Z515,Z515⟩,⟨Z1326,(R Z5452 u100 100),Z1326,Z1326⟩,⟨(R u57 Z2515 57),Z6916,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R Z7751 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z746 71),Z4931,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5654 u100 100) u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2748,(R Z7068 u80 80),Z2748,Z2748⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z4959,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R (R Z5695 u100 100) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2833 63),(R (R Z7128 u28 28) u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z194,Z4292,Z194,Z194⟩,⟨(R u84 Z1007 84),Z5216,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1977,Z6723,Z1977,Z1977⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7302 u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4650,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R Z5359 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2274 108),Z6834,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3488,(R Z7594 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4833,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6952,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,(R Z4993 u100 100),Z871,Z871⟩,⟨(R u106 Z1746 106),(R Z5734 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7178 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨Z1050,(R Z5254 u100 100),Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z6745,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z7422 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z443,Z4715,Z443,Z443⟩,⟨(R u84 Z1220 84),Z5398,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),Z6866,(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3527,Z7662,Z3527,Z3527⟩⟩,⟨⟨(R Z646 u93 93),(R Z4857 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1428 84),(R Z5596 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2635 u52 52),(R Z7004 u31 31),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4086,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5026 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1813 u100 100),(R Z5804 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z3020 57),Z7226,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4486 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5294,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2054,(R Z6764 u80 80),Z2054,Z2054⟩,⟨Z3382,(R (R Z7456 u31 31) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z484 106),Z4768,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1282 u93 93),Z5436,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2456 46),Z6896,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3589,(R (R Z7733 u28 28) u31 31),Z3589,Z3589⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4895 u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u126 Z1542 126),Z5634,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2665,Z7050,Z2665,Z2665⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4218,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R Z5054 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1897 u45 45),Z5848,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3071,(R Z7257 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4539 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R Z5324 u120 120),Z1128,Z1128⟩,⟨Z2209,(R Z6796 u28 28),Z2209,Z2209⟩,⟨Z3430,(R Z7523 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z523,Z4790,Z523,Z523⟩,⟨(R Z1337 u122 122),(R Z5459 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7760 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z764,Z4935,Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5659 u100 100) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R (R Z7072 u28 28) u80 80),Z2761,Z2761⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3967,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R Z4963 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),(R Z5700 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2840 63),(R Z7132 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4307,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5235 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1987 7),Z6732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3306 126),Z7346,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4662 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R Z5366 u102 102),Z1191,Z1191⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6842 u28 28),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3495,Z7607,Z3495,Z3495⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4838 u100 100) u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1388,(R Z5500 u120 120),Z1388,Z1388⟩,⟨(R u116 Z2598 116),Z6965,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z4998 u100 100),Z883,Z883⟩,⟨Z1767,(R (R Z5740 u102 102) u120 120),Z1767,Z1767⟩,⟨(R u57 Z2939 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4427 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1070 u93 93),(R Z5261 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),Z6750,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R Z7433 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z465 u42 42),(R Z4724 u120 120),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1235,Z5404,Z1235,Z1235⟩,⟨(R u63 Z2411 63),Z6884,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3546,(R Z7690 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u46 Z656 46),(R Z4873 u120 120),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1433,(R Z5603 u102 102),Z1433,Z1433⟩,⟨(R u116 Z2644 116),Z7017,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4112 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z5038,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1817,Z5809,Z1817,Z1817⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7231,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4492 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,Z5301,Z1107,Z1107⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6772,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3388,(R Z7465 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z4773 u102 102),Z493,Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5440 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6903,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3596,(R (R Z7740 u28 28) u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),(R Z4901 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u93 93),Z5639,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7056,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R Z5197 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1920 u102 102),Z5858,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7265,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4545 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2214 u44 44),Z6810,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3441,(R Z7538 u31 31),Z3441,Z3441⟩⟩,⟨⟨Z540,Z4795,Z540,Z540⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨(R u121 Z2544 121),Z6925,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,(R Z7777 u31 31),Z3649,Z3649⟩⟩,⟨⟨Z774,(R Z4941 u102 102),Z774,Z774⟩,⟨Z1641,(R Z5674 u100 100),Z1641,Z1641⟩,⟨(R Z2770 u125 125),Z7084,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3985,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R Z5718 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2864,Z7145,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4326 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5242,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1995 7),Z6736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R Z7365 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4668,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,(R (R Z5370 u102 102) u120 120),Z1202,Z1202⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6848 u31 31),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3503,Z7636,Z3503,Z3503⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4846 u100 100) u120 120),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1392,(R Z5506 u120 120),Z1392,Z1392⟩,⟨(R Z2611 u122 122),Z6985,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5006 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R (R Z5747 u102 102) u120 120),Z1773,Z1773⟩,⟨(R u57 Z2947 57),Z7203,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4459 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1075 u93 93),(R Z5266 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2036,(R Z6754 u28 28),Z2036,Z2036⟩,⟨Z3357,(R (R Z7445 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z476 106),(R Z4740 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1250 57),(R Z5409 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u109 Z2428 109),Z6888,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3564,(R Z7698 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z665 46),Z4885,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1438 84),Z5618,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2649 116),Z7039,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4189,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5043,Z915,Z915⟩,⟨Z1831,Z5838,Z1831,Z1831⟩,⟨(R u57 Z3034 57),Z7243,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4506 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5307 u120 120),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z6782 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,(R Z7482 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z500,Z4779,Z500,Z500⟩,⟨Z1317,(R Z5448 u100 100),Z1317,Z1317⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6907 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3616,(R Z7745 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z720 7),(R Z4925 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5644 u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7061,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4266 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),Z5204,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u46 Z1929 46),(R Z5869 u120 120),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u108 Z3116 108),Z7273,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4594,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5348,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2223 108),Z6821,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3447,(R Z7568 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z545,(R Z4802 u102 102),Z545,Z545⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5478 u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2551 121),(R Z6933 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3654,Z7800,Z3654,Z3654⟩⟩,⟨⟨Z779,Z4947,Z779,Z779⟩,⟨Z1654,(R Z5678 u100 100),Z1654,Z1654⟩,⟨(R u126 Z2816 126),(R Z7097 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,(R Z4954 u100 100),Z784,Z784⟩,⟨Z1659,(R Z5691 u100 100),Z1659,Z1659⟩,⟨(R u63 Z2830 63),(R Z7118 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u84 Z179 84),Z4286,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),(R Z5211 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u46 Z1939 46),Z6717,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4611 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5356 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6830 u31 31),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z557,(R Z4827 u102 102),Z557,Z557⟩,⟨Z1373,(R Z5491 u120 120),Z1373,Z1373⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6941 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4004 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z4988 u120 120),Z859,Z859⟩,⟨Z1724,(R Z5723 u102 102),Z1724,Z1724⟩,⟨(R (R Z2876 u120 120) u127 127),Z7164,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z270,Z4356,Z270,Z270⟩,⟨(R u29 Z1032 29),(R Z5251 u100 100),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2012 71),Z6741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3327,(R (R Z7414 u31 31) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),Z4703,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5387 u120 120),Z1210,Z1210⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6860,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3521,(R Z7651 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u109 Z629 109),(R Z4854 u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1424,(R Z5593 u100 100),Z1424,Z1424⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5023,Z897,Z897⟩,⟨Z1790,Z5800,Z1790,Z1790⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7218 u31 31),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4472 u100 100) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨Z2049,Z6759,Z2049,Z2049⟩,⟨Z3376,(R (R Z7452 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u106 Z481 106),Z4747,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1271 121),(R Z5431 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2440 109),Z6893,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3574,Z7709,Z3574,Z3574⟩⟩,⟨⟨Z695,(R Z4891 u120 120),Z695,Z695⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5623,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2657,Z7046,Z2657,Z2657⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4205 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z5049,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5844 u120 120),Z1871,Z1871⟩,⟨(R u121 Z3059 121),(R Z7252 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,(R Z4527 u102 102),Z334,Z334⟩,⟨Z1125,(R Z5316 u102 102),Z1125,Z1125⟩,⟨Z2189,(R Z6788 u80 80),Z2189,Z2189⟩,⟨Z3425,Z7507,Z3425,Z3425⟩⟩,⟨⟨Z518,Z4786,Z518,Z518⟩,⟨Z1328,(R Z5455 u102 102),Z1328,Z1328⟩,⟨(R u57 Z2516 57),(R Z6917 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,(R Z7753 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z748 71),Z4932,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5656 u100 100) u102 102),Z1606,Z1606⟩,⟨Z2755,(R Z7069 u80 80),Z2755,Z2755⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3947,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z821 1),Z4960,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1672 1),(R Z5696 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2834 63),(R Z7129 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4297,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z5217,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1981 7),Z6724,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7310 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4654,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5360 u100 100) u120 120),Z1182,Z1182⟩,⟨(R u108 Z2275 108),(R (R Z6839 u28 28) u31 31),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4834,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1384,(R Z5496 u120 120),Z1384,Z1384⟩,⟨(R u116 Z2589 116),Z6954,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R Z4995 u100 100),Z873,Z873⟩,⟨(R u106 Z1758 106),(R (R Z5735 u102 102) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7179 u31 31),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4363,Z294,Z294⟩,⟨Z1053,(R (R Z5255 u100 100) u120 120),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z6747,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R Z7427 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z452,Z4716,Z452,Z452⟩,⟨Z1222,Z5399,Z1222,Z1222⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,⟨Z3528,Z7673,Z3528,Z3528⟩⟩,⟨⟨Z652,Z4869,Z652,Z652⟩,⟨(R u84 Z1429 84),(R Z5599 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2640 116),(R Z7006 u31 31),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5027,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),Z5805,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3021 57),Z7227,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4487 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5295 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,(R Z6769 u28 28),Z2055,Z2055⟩,⟨Z3384,(R (R Z7460 u31 31) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u106 Z485 106),Z4769,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1288,Z5437,Z1288,Z1288⟩,⟨(R u46 Z2458 46),Z6898,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3591,(R (R Z7734 u28 28) u31 31),Z3591,Z3591⟩⟩,⟨⟨(R Z703 u110 110),Z4896,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1544 126),(R Z5635 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7052,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4219,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z5193,Z943,Z943⟩,⟨(R u109 Z1908 109),(R Z5850 u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7258 u31 31),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4540 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨(R Z2210 u44 44),Z6798,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3433,(R Z7524 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z525,Z4792,Z525,Z525⟩,⟨(R Z1338 u122 122),(R Z5460 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2538 121),Z6921,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,(R Z7762 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z769,Z4937,Z769,Z769⟩,⟨Z1633,(R (R (R Z5660 u100 100) u102 102) u120 120),Z1633,Z1633⟩,⟨(R Z2766 u125 125),(R (R Z7073 u31 31) u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3974,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5702 u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2843 63),(R Z7136 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4308,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5236 u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1990 7),(R Z6733 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7355 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4663 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1196,(R Z5367 u102 102),Z1196,Z1196⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6843 u28 28),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3498,Z7609,Z3498,Z3498⟩⟩,⟨⟨(R u108 Z582 108),(R Z4842 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1389,Z5501,Z1389,Z1389⟩,⟨(R u116 Z2599 116),(R Z6972 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4038 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,(R (R Z4999 u100 100) u120 120),Z884,Z884⟩,⟨Z1768,(R Z5741 u102 102),Z1768,Z1768⟩,⟨(R u57 Z2941 57),(R (R Z7193 u31 31) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4434,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1072,(R Z5262 u102 102),Z1072,Z1072⟩,⟨Z2024,Z6751,Z2024,Z2024⟩,⟨Z3352,(R (R Z7434 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z470 106),Z4734,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1239 57),(R Z5405 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2418 63),Z6885,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3547,(R Z7692 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z657,Z4874,Z657,Z657⟩,⟨(R u84 Z1434 84),(R Z5604 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2645 116),Z7021,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z5039 u120 120),Z908,Z908⟩,⟨Z1819,(R Z5811 u120 120),Z1819,Z1819⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7237,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4494 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z5303,Z1108,Z1108⟩,⟨(R (R Z2080 u102 102) u120 120),Z6774,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3390,(R Z7467 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z496,Z4775,Z496,Z496⟩,⟨(R (R Z1312 u28 28) u58 58),Z5441,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2485 108),Z6904,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3613,(R Z7741 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),Z4921,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5640 u120 120),Z1584,Z1584⟩,⟨Z2719,Z7057,Z2719,Z2719⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4247,Z141,Z141⟩,⟨(R u84 Z952 84),Z5201,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,(R Z5860 u120 120),Z1925,Z1925⟩,⟨(R u108 Z3103 108),Z7267,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4546 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5345,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2220 108),Z6811,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3443,Z7541,Z3443,Z3443⟩⟩,⟨⟨Z541,(R Z4796 u120 120),Z541,Z541⟩,⟨Z1355,Z5475,Z1355,Z1355⟩,⟨(R u121 Z2547 121),Z6927,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R Z7782 u31 31),Z3651,Z3651⟩⟩,⟨⟨Z775,Z4943,Z775,Z775⟩,⟨Z1643,(R Z5675 u100 100),Z1643,Z1643⟩,⟨(R Z2771 u125 125),(R Z7085 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5719 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7147,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R Z4327 u102 102),Z247,Z247⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5244 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1996 7),Z6737,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,(R (R Z7401 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z5371 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6849 u31 31),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3505,(R Z7645 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z593 u80 80),(R Z4847 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1393,(R (R Z5587 u100 100) u102 102),Z1393,Z1393⟩,⟨Z2613,Z6987,Z2613,Z2613⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z890 u20 20),(R Z5007 u102 102),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1779,(R Z5748 u102 102),Z1779,Z1779⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4463,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨Z2041,(R Z6755 u31 31),Z2041,Z2041⟩,⟨Z3359,(R (R Z7446 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z477,Z4742,Z477,Z477⟩,⟨(R u57 Z1251 57),Z5410,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u109 Z2429 109),Z6889,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3566,(R Z7700 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z667 46),(R Z4886 u120 120),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1443,Z5619,Z1443,Z1443⟩,⟨Z2651,Z7040,Z2651,Z2651⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5044 u120 120),Z917,Z917⟩,⟨(R (R Z1839 u44 44) u52 52),Z5839,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3046 121),(R (R Z7248 u28 28) u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4508 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,Z5308,Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z503,Z4780,Z503,Z503⟩,⟨Z1319,(R Z5449 u100 100),Z1319,Z1319⟩,⟨Z2507,(R Z6908 u31 31),Z2507,Z2507⟩,⟨Z3617,(R Z7747 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z723 7),(R Z4926 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5645,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7063,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨Z163,(R Z4268 u100 100),Z163,Z163⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5205 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7275,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4595,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5349 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2224 108),Z6822,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z546,Z4809,Z546,Z546⟩,⟨(R Z1365 u28 28),Z5479,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2556,(R Z6934 u80 80),Z2556,Z2556⟩,⟨Z3656,Z7811,Z3656,Z3656⟩⟩,⟨⟨Z780,Z4948,Z780,Z780⟩,⟨(R Z1655 u80 80),(R Z5687 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2821 u102 102) u120 120),Z7100,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z4955 u102 102),Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5693 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2831,Z7121,Z2831,Z2831⟩⟩,⟨⟨(R u84 Z184 84),Z4287,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5213,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u46 Z1942 46),Z6719,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7298 u31 31) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),Z4614,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1172 71),(R Z5357 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6831,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3473,(R Z7591 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4829,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1374,Z5492,Z1374,Z1374⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6945 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4006 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4989,Z864,Z864⟩,⟨Z1728,(R Z5732 u102 102),Z1728,Z1728⟩,⟨(R Z2877 u127 127),Z7166,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z271,(R Z4358 u120 120),Z271,Z271⟩,⟨(R u29 Z1038 29),(R Z5252 u100 100),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2013 71),Z6742,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,(R Z7416 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z436 u105 105),Z4704,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u84 Z1213 84),Z5388,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6862,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3522,(R Z7657 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R u109 Z632 109),(R Z4855 u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u84 Z1425 84),(R Z5594 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2633,(R Z7000 u28 28),Z2633,Z2633⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4074 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,Z5024,Z899,Z899⟩,⟨Z1791,Z5802,Z1791,Z1791⟩,⟨Z3018,Z7220,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),(R Z4477 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5292,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2052,Z6761,Z2052,Z2052⟩,⟨Z3378,(R (R Z7454 u31 31) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u106 Z482 106),(R Z4748 u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1276 121),(R Z5432 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2452 u127 127),Z6894,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3575,Z7713,Z3575,Z3575⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4892,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u126 Z1539 126),Z5632,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2658,Z7047,Z2658,Z2658⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4208 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R Z5051 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u45 45),Z5845,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3060 121),(R Z7254 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4535 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,Z5320,Z1126,Z1126⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z519,(R Z4787 u100 100),Z519,Z519⟩,⟨Z1331,(R Z5457 u102 102),Z1331,Z1331⟩,⟨(R u57 Z2518 57),Z6918,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7754 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z749 71),Z4933,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5657 u100 100) u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2757,(R Z7070 u80 80),Z2757,Z2757⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3955,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4961,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),(R Z5698 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2836 63),(R Z7130 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4299,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5218,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1984 7),Z6726,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3302 126),(R Z7322 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4655,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1184,(R Z5361 u100 100),Z1184,Z1184⟩,⟨(R u108 Z2278 108),(R Z6840 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3491,(R Z7600 u31 31),Z3491,Z3491⟩⟩,⟨⟨Z575,(R Z4835 u120 120),Z575,Z575⟩,⟨Z1385,Z5497,Z1385,Z1385⟩,⟨(R u116 Z2590 116),(R Z6961 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4023,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z881,(R Z4996 u100 100),Z881,Z881⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5736 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7189 u80 80),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4422 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,(R Z5256 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z6748,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7428 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z461,(R Z4721 u120 120),Z461,Z461⟩,⟨(R u84 Z1225 84),(R Z5400 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u63 Z2407 63),Z6875,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,(R (R Z7688 u28 28) u31 31),Z3531,Z3531⟩⟩,⟨⟨Z653,Z4871,Z653,Z653⟩,⟨(R u84 Z1431 84),(R Z5601 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 Z2642 116),(R Z7008 u31 31),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5036,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u100 100),Z5807,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3022 57),(R Z7228 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4488 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6770 u31 31),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z3385,(R Z7461 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z486 106),Z4771,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1296,Z5438,Z1296,Z1296⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3593,(R (R Z7735 u28 28) u31 31),Z3593,Z3593⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4898 u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u126 Z1545 126),Z5636,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7054,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4227,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),Z5195,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u109 Z1911 109),Z5855,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7259 u31 31),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4542 u102 102) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5340 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2212 u44 44),Z6801,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3434,(R Z7526 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z535,Z4793,Z535,Z535⟩,⟨(R Z1339 u122 122),(R (R Z5461 u102 102) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2541 121),(R Z6922 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7769 u31 31),Z3645,Z3645⟩⟩,⟨⟨Z770,Z4939,Z770,Z770⟩,⟨Z1634,(R (R Z5661 u100 100) u102 102),Z1634,Z1634⟩,⟨(R Z2767 u125 125),(R Z7075 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4979 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5703 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2848,(R Z7138 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),Z5238,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z6734,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,(R Z7356 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z402 1),Z4666,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,(R Z5368 u102 102),Z1197,Z1197⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6845 u28 28),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩,⟨⟨(R u108 Z587 108),(R Z4844 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1390,(R Z5503 u120 120),Z1390,Z1390⟩,⟨(R u116 Z2602 116),Z6975,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4039 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z5000 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1770,(R Z5743 u102 102),Z1770,Z1770⟩,⟨(R u57 Z2945 57),(R Z7195 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4443,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1073 u93 93),(R Z5263 u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2030,Z6752,Z2030,Z2030⟩,⟨Z3353,(R Z7437 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z472,Z4735,Z472,Z472⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5406,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u63 Z2420 63),(R Z6886 u80 80),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3550,(R Z7694 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u46 Z659 46),Z4883,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1435 84),(R (R Z5605 u102 102) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2646 116),Z7028,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5040,Z909,Z909⟩,⟨Z1822,Z5812,Z1822,Z1822⟩,⟨(R u57 Z3032 57),(R Z7238 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4498 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,(R Z5304 u120 120),Z1110,Z1110⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6779 u80 80),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3412,(R Z7469 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z497,Z4777,Z497,Z497⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5443 u100 100) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),Z6905,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3614,(R Z7742 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z714 7),Z4922,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z5641,Z1585,Z1585⟩,⟨Z2735,(R Z7058 u28 28),Z2735,Z2735⟩,Z3830⟩⟩,⟨⟨⟨Z156,Z4248,Z156,Z156⟩,⟨Z969,Z5202,Z969,Z969⟩,⟨(R u46 Z1926 46),Z5864,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7269,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4547 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5346,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2221 108),Z6813,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3445,Z7547,Z3445,Z3445⟩⟩,⟨⟨Z543,Z4797,Z543,Z543⟩,⟨Z1361,Z5476,Z1361,Z1361⟩,⟨(R u121 Z2548 121),Z6931,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3652,(R Z7790 u31 31),Z3652,Z3652⟩⟩,⟨⟨Z776,Z4945,Z776,Z776⟩,⟨Z1650,(R Z5676 u100 100),Z1650,Z1650⟩,⟨(R u126 Z2803 126),Z7088,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3987,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4985,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1706 u105 105),(R Z5720 u102 102),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7153,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4334,Z267,Z267⟩,⟨(R u84 Z1017 84),Z5245,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),(R Z6738 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R (R Z7402 u31 31) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),Z4687,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5384,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6851 u31 31),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3506,(R Z7646 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z4850 u102 102),Z599,Z599⟩,⟨Z1421,(R Z5589 u100 100),Z1421,Z1421⟩,⟨Z2625,(R Z6993 u28 28),Z2625,Z2625⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R Z5008 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R (R Z5750 u102 102) u120 120),Z1787,Z1787⟩,⟨(R u121 Z2955 121),(R Z7205 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4464,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,Z5280,Z1077,Z1077⟩,⟨Z2042,Z6756,Z2042,Z2042⟩,⟨Z3372,(R (R Z7447 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z478,Z4744,Z478,Z478⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5412 u120 120),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u109 Z2431 109),Z6890,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3568,(R Z7704 u31 31),Z3568,Z3568⟩⟩,⟨⟨Z683,Z4887,Z683,Z683⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5620,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨Z2652,Z7041,Z2652,Z2652⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4193,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,Z5045,Z928,Z928⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5840 u120 120),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z3047 121),(R Z7249 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4518 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,(R Z5310 u120 120),Z1121,Z1121⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R Z6784 u31 31) u80 80),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3418,Z7496,Z3418,Z3418⟩⟩,⟨⟨Z509,(R Z4781 u120 120),Z509,Z509⟩,⟨Z1320,(R Z5450 u100 100),Z1320,Z1320⟩,⟨(R u57 Z2509 57),Z6910,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7748 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),Z4928,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5648,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7065,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4269 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z5206,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1933 46),Z6714,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3201 126),(R Z7293 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4604,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2225 108),Z6824,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3469,(R Z7579 u31 31),Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z4810 u120 120),Z547,Z547⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨Z2560,(R (R Z6936 u28 28) u80 80),Z2560,Z2560⟩,⟨Z3658,Z7826,Z3658,Z3658⟩⟩,⟨⟨Z781,(R Z4949 u120 120),Z781,Z781⟩,⟨(R Z1656 u80 80),(R Z5688 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2825,Z7102,Z2825,Z2825⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36177 ok36177)
