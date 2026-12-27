import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 1117004865827602456) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 981896874993303628) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526567) (lf 7969876233336327274528) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174032212100) (lf 100059182202891) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 9150566931048665137180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465227) (lf 6493929528659879837704) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 7453376426261984362564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 3288473613) (lf 3288473613)) (node (lf 1507476) (lf 128658162139236) (lf 1507476) (lf 1507476)) (node (lf 48934106488855) (lf 6493920523659648335884) (lf 48934106488855) (lf 48934106488855)) (lf 210014640652382)) (node (node (lf 48930482233365) (lf 1117019160485757030) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161633475) (lf 1053942375477067830) (lf 14161633475) (lf 14161633475)) (node (lf 14832853205) (lf 7969714097152671875092) (lf 14832853205) (lf 14832853205)) (lf 3309863))) (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 4362346513) (lf 1117018059967332376) (lf 4362346513) (lf 4362346513)) (node (lf 936859236700815496) (lf 8634058127770183745620) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361843396968520) (lf 8191327236412815376420) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 42334217805837) (lf 819740903148535836) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 112162400469046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 7674566185375712411656) (lf 16040714443) (lf 16040714443)) (lf 958547)) (node (node (lf 14027071633) (lf 119852807749643) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 1026915279751872556) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901717) (lf 7305604284502109274124) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 120407194820755) (lf 11543085080) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182403) (lf 1026932871938015296) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087631) (lf 828750302432985110) (lf 6376087631) (lf 6376087631)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8633850931400998748188) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 9150621013826612281444) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458493610) (lf 8191246172719034187814) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980976582794) (lf 12214919222) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 16643981376) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 7231916385199915925512) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 46731190542357) (lf 112155958018059) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752076954) (lf 8043735273822407524396) (lf 12752076954) (lf 12752076954)) (node (lf 1794139) (lf 828755799320117260) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 88521223397525) (lf 954857684640038936) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1117012562409111616) (lf 1630279) (lf 1630279)) (node (lf 1585318752055590944) (lf 1071957876451164182) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3162439))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 900805693153017884) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301387) (lf 828739306377019400) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941677) (lf 999903583229689918) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 14227783764) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237843) (lf 7453376393276635529224) (lf 121510599237843) (lf 121510599237843)) (lf 141303956054201)) (node (node (lf 84023517438318590189256710) (lf 1117009264881107028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047702576) (lf 954863182198341686) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999920078253867210) (lf 8191246158425383026700) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375389)) (node (node (lf 2214846491) (lf 5771886616) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 8634031099575349706824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 7305793443383040573466) (lf 1876069) (lf 1876069)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 1053958868151468056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973286921) (lf 8634058123372137234508) (lf 5973286921) (lf 5973286921)) (node (lf 131407143297191) (lf 8191246169420499304480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 109960827576454) (lf 112159246352408) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745452195) (lf 11543248940) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (node (lf 17248936113) (lf 7969930296323065118788) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957257) (lf 100064618528822) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7305577262904345001996) (lf 1777753) (lf 1777753)) (lf 2105593)) (node (node (lf 10330573015638421454856) (lf 774704900767711256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 55530505183301) (lf 9150566945342316298294) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832803997) (lf 891813891221798932) (lf 14832803997) (lf 14832803997)) (lf 3244331))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 10805821596) (lf 10469507100) (lf 10805821596) (lf 10805821596)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475786) (lf 855785095410728998) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95117487743109) (lf 900805696441352220) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 125356540198966) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 6272631650169745866760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811091)) (node (node (lf 1543675923) (lf 136347495432199) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552431766) (lf 8043681230626878980140) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426865689) (lf 828750301761896460) (lf 66526426865689) (lf 66526426865689)) (lf 3326217)) (node (node (lf 1286173) (lf 13690830872) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 981901273039798336) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177917086) (lf 7969714098252183502870) (lf 122610177917086) (lf 122610177917086)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8412535038512355262492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058123378647646346) (lf 720660610626617370) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742821) (lf 7969786166841337839658) (lf 7315742821) (lf 7315742821))) (node (node (lf 385041) (lf 13422878792) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 882806691161735176) (lf 6107586579) (lf 6107586579)) (lf 974935)) (node (node (lf 117108525670547) (lf 1035940073541779532) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 981879282807259180) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 8191120057635816423436) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227927)) (node (node (lf 121506572230805) (lf 1035922479140667416) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 1117019159478976576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 7969876227838769135638) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 7822338307344378200092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871693) (lf 5682263782215928414216) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 972885284000301124) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 15704580202) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 128657088397396) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 8781541966586139164680) (lf 117112149942421) (lf 117112149942421)) (lf 136905708208312)) (node (node (lf 819742003734659206) (lf 128651921014870) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187618913386528) (lf 1053942375476887606) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999919527894007962) (lf 8781559983183671934988) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077)) (node (node (lf 2080595991) (lf 128649974513688) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 1117002666804428872) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 828753601639006240) (lf 130307497435301) (lf 130307497435301)) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 4362346527) (lf 126450683002904) (lf 4362346527) (lf 4362346527)) (node (lf 119311039013063) (lf 9150639015030982262860) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071983720075411622) (lf 8191327234213792120864) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 352267) (lf 125353386082328) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 11543429164) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (node (lf 140753462198480) (lf 7969930297422576746566) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9731940489) (lf 109960223064128) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 8191020978444014092300) (lf 48934106603545) (lf 48934106603545)) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 918820090991050776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 918844280247222336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376087639) (lf 7969885233938512265236) (lf 6376087639) (lf 6376087639)) (lf 3457325))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 10469687324) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1117012562409111638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 936849888703545382) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552868493) (lf 85767678558219) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 13422362688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448525) (lf 828753600028393480) (lf 14027448525) (lf 14027448525)) (lf 2023635)) (node (node (lf 10134659219) (lf 109960223178824) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 9150485875051465343020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426767385) (lf 7453205258689818394636) (lf 66526426767385) (lf 66526426767385)) (lf 3326221)) (node (node (lf 15944730714125) (lf 15301640216) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1117009263874179136) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610177917086) (lf 828753600967917590) (lf 122610177917086) (lf 122610177917086)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 954848888547180572) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 999910175803162698) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 7674737344151785357360) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 14227767303) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 972878683709308936) (lf 14698569923) (lf 14698569923)) (lf 16712130791)) (node (node (lf 14295474325) (lf 116557292945492) (lf 14295474325) (lf 14295474325)) (node (lf 11732417495893667069982) (lf 1116987273641639980) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350219) (lf 7969786150348663422988) (lf 122610379350219) (lf 122610379350219)) (lf 3424537)) (node (node (lf 121506840682637) (lf 900819985864507416) (lf 121506840682637) (lf 121506840682637)) (node (lf 113812943986883) (lf 8412634141893413404744) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789635) (lf 8191327228716233981974) (lf 15369789635) (lf 15369789635)) (lf 3244363))) (node (node (node (lf 1122313) (lf 9060401163) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 8043735265026314502172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 7305577260705321746440) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503516619794991923246) (lf 972888582535184458) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 16644137080) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 15435874390) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 8191327221019652587528) (lf 121510330671253) (lf 121510330671253)) (lf 892989)) (node (node (lf 819742003734659206) (lf 1053962168632688730) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 8486403093894271664182) (lf 5033746499) (lf 5033746499)) (node (lf 6241869901) (lf 828744804740546580) (lf 6241869901) (lf 6241869901)) (lf 3277089)) (node (node (lf 6375596055) (lf 109956934729752) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062975421309026468) (lf 891813892027105312) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 1035947767908483096) (lf 4362346525) (lf 4362346525)) (node (lf 114912455598217) (lf 1053958868151484500) (lf 114912455598217) (lf 114912455598217)) (node (lf 6913040457) (lf 7969786163542802956324) (lf 6913040457) (lf 6913040457))) (node (node (lf 1400971) (lf 10469212167) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 128654404042796) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 828750301493461000) (lf 14966989007) (lf 14966989007)) (node (lf 140753461969072) (lf 8191291228506517274698) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10805715081) (lf 116553870213131) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 900814488306450476) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 7453160222693544607756) (lf 66526426882121) (lf 66526426882121)) (lf 3449251)) (node (node (lf 10537361555) (lf 1026906483658555416) (lf 10537361555) (lf 10537361555)) (node (lf 117111478853827) (lf 1053952271081603136) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376054815) (lf 6125012669280108625942) (lf 6376054815) (lf 6376054815)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 128653330300956) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 8486529214475047567450) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 7305766428382346068006) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552966797) (lf 1035913685262712860) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 14630469696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432081) (lf 6494019600652427411464) (lf 14027432081) (lf 14027432081)) (lf 958565)) (node (node (lf 14161207443) (lf 1053952273028038728) (lf 14161207443) (lf 14161207443)) (node (lf 1556650) (lf 8412634126500250615852) (lf 1556650) (lf 1556650)) (node (lf 16644776148) (lf 7969732107153134878732) (lf 16644776148) (lf 16644776148)) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 819749693805658136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 136347495612480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376005665) (lf 7969786155846221561878) (lf 6376005665) (lf 6376005665)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 1035913683047809052) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947140) (lf 5903588682303826657288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 882809992917844030) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 1106006) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7305793433487435923464) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 30238650343447) (lf 1035944471588290644) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356260913) (lf 8634103141776224976940) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610245066955) (lf 7305793435686459179020) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 990879889489084556) (lf 1035927976698888216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 927851487757353094) (lf 954873077937373256) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15504007331) (lf 7453205266386399789082) (lf 15504007331) (lf 15504007331)) (lf 3457357))) (node (node (node (lf 9740205138888510980100) (lf 1105944) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 1026906483659030556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 8191020976244990836744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 999917876880851032) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 94563771711499) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 126458467762266) (lf 97318457409680) (lf 97318457409680)) (node (lf 990909030104334484) (lf 5903624713299868942348) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105565)) (node (node (lf 18143619768329) (lf 1117012562409111563) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 8043735279319965663286) (lf 15235326147) (lf 15235326147)) (node (lf 761885) (lf 7969687075554907602964) (lf 761885) (lf 761885)) (lf 3162407)) (node (node (lf 12819112095) (lf 954875276826345496) (lf 12819112095) (lf 12819112095)) (node (lf 5436416069) (lf 8043735291414593568844) (lf 5436416069) (lf 5436416069)) (node (lf 7449927719) (lf 1071957877122252832) (lf 7449927719) (lf 7449927719)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 116554004594712) (lf 12819095703) (lf 12819095703)) (node (lf 5973352521) (lf 1026932871938097228) (lf 5973352521) (lf 5973352521)) (node (lf 127008828350631) (lf 8191237162221244547104) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900799099506311300) (lf 9060220952) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 8634103132980131954716) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 828744803935240200) (lf 5436465223) (lf 5436465223)) (node (lf 16040960209) (lf 7674737355146901635140) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 5435957261) (lf 5435957261)) (node (lf 12349374612) (lf 136354743648356) (lf 12349374612) (lf 12349374612)) (node (lf 52232641372183) (lf 828743704692031500) (lf 52232641372183) (lf 52232641372183)) (lf 210014640652350)) (node (node (lf 48929945329673) (lf 1117021359509012586) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 1116992771199778870) (lf 15235375299) (lf 15235375299)) (node (lf 14832853197) (lf 8191075026037589147668) (lf 14832853197) (lf 14832853197)) (lf 3326247))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 1117021358502264856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 972888033719779464) (lf 9150566961834990714964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 197920146899016) (lf 8781623046772594769956) (lf 197920146899016) (lf 197920146899016))) (node (node (lf 80999653353768227677749252) (lf 819740897712504843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 7969714090555602108424) (lf 14966972615) (lf 14966972615)) (lf 974947)) (node (node (lf 14027202705) (lf 125351036977163) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 1116987273641459756) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 7453178237092054122508) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 14698143899) (lf 12214255640) (lf 14698143899) (lf 14698143899)) (node (lf 117111747322053) (lf 1053954470104891456) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 7010483406417541988374) (lf 6376054863) (lf 6376054863)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 9150639028225121796196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1062978719843958954) (lf 8191327237512327004198) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980775231620) (lf 12214255627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 112163608428616) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 7305703361494888349704) (lf 6107603027) (lf 6107603027)) (lf 8121147479)) (node (node (lf 10182728842672787832836) (lf 981896874993221643) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575917) (lf 8412670155297269645356) (lf 4362575917) (lf 4362575917)) (node (lf 52232909905995) (lf 7010528436916257636364) (lf 52232909905995) (lf 52232909905995)) (lf 3227925)) (node (node (lf 88521223397517) (lf 94563771711512) (lf 88521223397517) (lf 88521223397517)) (node (lf 47834058006599) (lf 1035953265466703936) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585318751787155488) (lf 7305766419586253045782) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3211591))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 8043681221830785957916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 7305541231908302716936) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1071961177267748926) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 15301640203) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 7674737322161552801800) (lf 119311307530437) (lf 119311307530437)) (lf 140754200477912)) (node (node (lf 84023517546408279848181766) (lf 119855827861590) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047702560) (lf 100061330014262) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 999920078253867162) (lf 8781541968785162420236) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391773)) (node (node (lf 2214846487) (lf 119852807749656) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 7674737332057157451802) (lf 6778560549) (lf 6778560549)) (lf 3293521)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1117009263874179096) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 9150566957436944203852) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 7969903254934091546656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 116557292929048) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 109962706092076) (lf 15772016811) (lf 15772016811)) (node (lf 6375989323) (lf 7674521149379438624776) (lf 6375989323) (lf 6375989323)) (node (lf 16040730801) (lf 8191327254005001420868) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288604689) (lf 981884780365135883) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 7527091331768779194412) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401685) (lf 7453151215494289850380) (lf 5973401685) (lf 5973401685)) (lf 3162371)) (node (node (lf 10330573015638421438472) (lf 819740897712504856) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042054213) (lf 8486529194683838267446) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832738461) (lf 972878684514615316) (lf 14832738461) (lf 14832738461)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 88521290514576) (lf 109961632350236) (lf 88521290514576) (lf 88521290514576)) (node (lf 58829979623499) (lf 1026940568519524438) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475754) (lf 882806693175001126) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112709673787525) (lf 918820090991050763) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 126456051843126) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 6493992579054663139336) (lf 1712209) (lf 1712209)) (lf 679987)) (node (node (lf 1812111379) (lf 136348502523968) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287311014) (lf 8412616112101741101100) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 7010483400919983849484) (lf 8120901705) (lf 8120901705)) (lf 3178765)) (node (node (lf 18143888236565) (lf 14227767320) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 1026937269984591936) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967062686) (lf 8191075027137100775446) (lf 14967062686) (lf 14967062686)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069256880132) (lf 8486322014807327686684) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 909815093511405600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742797) (lf 7674737340853250474026) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 13422911560) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 891813890416492552) (lf 14698586323) (lf 14698586323)) (lf 974903)) (node (node (lf 14295408787) (lf 1053954470104891403) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 1026915279752052780) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287955624935450) (lf 8781415867995595816972) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277079)) (node (node (lf 121506572230797) (lf 1053936877918584856) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 1117021358502264896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 7674737329858134196246) (lf 7181492323) (lf 7181492323)) (lf 3342663))) (node (node (node (lf 1237127) (lf 9059893259) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 5903624711100845686792) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960551) (lf 936857586492899398) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 16643981319) (lf 1695883) (lf 1695883)) (node (lf 35737416605713) (lf 136353669906516) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237829) (lf 7969903241739952013320) (lf 121510599237829) (lf 121510599237829)) (lf 140754200232120)) (node (node (lf 86871553228934) (lf 128649974693899) (lf 86871553228934) (lf 86871553228934)) (node (lf 1597507) (lf 1116992771199598646) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 8191327223218675843084) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 4228112411) (lf 136347495432216) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 8634058121173113978952) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741859012) (lf 7969741125347505913888) (lf 129757741859012) (lf 129757741859012)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (node (lf 35736342732825) (lf 128649974693912) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912455614601) (lf 981901273039814740) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108012517094375590) (lf 8781623044573571514400) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 126452897726488) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 6051252706886319079432) (lf 7449862223) (lf 7449862223)) (node (lf 140753462198448) (lf 8781587036667273412678) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10805715085) (lf 112159246352448) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 8412535047308448284716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 8781316788803793485836) (lf 5973401673) (lf 5973401673)) (lf 3252619)) (node (node (lf 10404368998033136959498) (lf 954848888546885656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926681115941660810297348) (lf 954873077803057216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778331) (lf 7674755343157132083220) (lf 778331) (lf 778331)) (lf 3522861))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 119857237147676) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1053967664244621398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245291) (lf 972878685722574886) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 95118293049477) (lf 981870489734168604) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 13690830912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448521) (lf 7231871349203642138632) (lf 14027448521) (lf 14027448521)) (lf 1859795)) (node (node (lf 10403094675) (lf 981894678989979720) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7822338316140471222316) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 7969714092754625363980) (lf 136903762026697) (lf 136903762026697)) (lf 3162383)) (node (node (lf 33537051025429) (lf 15435874328) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377182341) (lf 119852807929920) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376103969) (lf 7010510428015306260502) (lf 6376103969) (lf 6376103969)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 85767678853148) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 999917872384557144) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7969885249331675054128) (lf 7315497005) (lf 7315497005))) (node (node (lf 385031) (lf 14228185172) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 116561923440716) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 999900281473581064) (lf 14698569875) (lf 14698569875)) (lf 16712130743)) (node (node (lf 14295408773) (lf 981901276059746388) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 8412697176895033917484) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350171) (lf 972878683977744396) (lf 122610379350171) (lf 122610379350171)) (lf 3490073)) (node (node (lf 121506572181645) (lf 918834384642424856) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007083520195) (lf 8486421118188385828936) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789603) (lf 8781623039076013375510) (lf 15369789603) (lf 15369789603)) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 136348502523915) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035923583015338118) (lf 8412670146501176623132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 7453151213295266594824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943847) (lf 999910180299456586) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 94562295316491) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 15704342614) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 990910679573217476) (lf 8781623031379431981064) (lf 990910679573217476) (lf 990910679573217476)) (lf 761917)) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 6241869853) (lf 7305586274501646270484) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 6375858207) (lf 981894675969933336) (lf 6375858207) (lf 6375858207)) (node (lf 5973286983) (lf 8634112164368642523208) (lf 5973286983) (lf 5973286983)) (node (lf 129757741613220) (lf 936849888300892192) (lf 129757741613220) (lf 129757741613220)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 35736342700049) (lf 1053962166686400536) (lf 35736342700049) (lf 35736342700049)) (node (lf 119310502109321) (lf 1117009263874195540) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121016393) (lf 7969849213937586257956) (lf 8121016393) (lf 8121016393))) (node (node (lf 1663115) (lf 10470088732) (lf 1663115) (lf 1663115)) (node (lf 33538393350157) (lf 136350985551916) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 7010483398720960593928) (lf 16040730831) (lf 16040730831)) (node (lf 140753327751344) (lf 8191327257303536304202) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 11879456905) (lf 9060401216) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 918828887084367916) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106505241) (lf 5903651734897633214476) (lf 48934106505241) (lf 48934106505241)) (lf 3514795)) (node (node (lf 120407060603027) (lf 1035913683047514136) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 1117002666804314176) (lf 125907571876035) (lf 125907571876035)) (node (lf 778319) (lf 6051252714582900473878) (lf 778319) (lf 778319)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 136349911810076) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 8634103167064992415834) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 7305793449980110340134) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 1053928081825431563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 15301640256) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 828755799051681800) (lf 14027399313) (lf 14027399313)) (lf 958549)) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 14161240211) (lf 14161240211)) (node (lf 1556634) (lf 8633995055385167888428) (lf 1556634) (lf 1556634)) (node (lf 136354006204616) (lf 828753600296828940) (lf 136354006204616) (lf 136354006204616)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 94562295316504) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670170696942895236) (lf 1026940568519524416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 5973352481) (lf 891813891356016662) (lf 5973352481) (lf 5973352481)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 1116978477548437532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 6051162634893771505672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 891817192172601406) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 14630469639) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 7674728314962298044424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264583256)) (node (node (lf 47830836387863) (lf 1053958870097805396) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356260897) (lf 9150611975841031946284) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610245066907) (lf 7453376395475658784780) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 990878240020267148) (lf 1053942375476805656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 8043735289215570313288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 7969714100451206758426) (lf 15772442819) (lf 15772442819)) (lf 3490125))) (node (node (node (lf 9740205143286557491204) (lf 196619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1116978477548617756) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 5903633718300100444168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 7969876249829001691198) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 981879285827190828) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573102740) (lf 6051198665889813790732) (lf 990910679573102740) (lf 990910679573102740)) (lf 1941725)) (node (node (lf 48930482233367) (lf 1035953267681312868) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 8412670160794827784246) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 6125039689778361270292) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 14966595743) (lf 112155958018072) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 8412670172889455689804) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 7969849211738563002400) (lf 6912794663) (lf 6912794663)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 981901273039798296) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 1117004865827684428) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 7674737335355692335136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900799099506311300) (lf 4295163915) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 9150611967044938924060) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 7010438362724686807048) (lf 6376005711) (lf 6376005711)) (node (lf 16040960177) (lf 7969885260326791331908) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214731785) (lf 100059853537291) (lf 2214731785) (lf 2214731785)) (node (lf 1343636) (lf 128658296356966) (lf 1343636) (lf 1343636)) (node (lf 103367511432038939215151174) (lf 7010429357724455305228) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640521278)) (node (node (lf 48930482233353) (lf 1117021358502264843) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 8412697182392592056374) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 828753600833699860) (lf 14832853149) (lf 14832853149)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 88521290514576) (lf 94568469331996) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211819656) (lf 8634103163766457532500) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925227) (lf 828755801064947750) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 85770967187484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 12214517814) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8191075019440519381000) (lf 16040714439) (lf 16040714439)) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 126452897726528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 7527172396562072010796) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 7969687071156861091852) (lf 66526426865737) (lf 66526426865737)) (lf 3260681)) (node (node (lf 14698111123) (lf 524312) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 1117004865827602496) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 7231844335302459260950) (lf 6376054815) (lf 6376054815)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 1017906985415508131) (lf 7379517370382741323804) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8634004080183119200394) (lf 666609718516678668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 8781650069469870669862) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 1105984) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7969786148149640167432) (lf 6107619411) (lf 6107619411)) (lf 8121147447)) (node (node (lf 83418980732527781374738436) (lf 981896878281670732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575901) (lf 8634031084182186917932) (lf 4362575901) (lf 4362575901)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 121506840682651) (lf 981879282806915096) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687899719) (lf 1053967664244621376) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585317652275527712) (lf 7969849206241004863510) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3227975))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 8412616103305648078876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 7969624018563054534664) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 891820490707484740) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 7969885227341442498568) (lf 119311307530389) (lf 119311307530389)) (lf 140754200477880)) (node (node (lf 84023517546408279781031942) (lf 125351037157387) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11806208975238779502624) (lf 1026920777310011446) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 999920078253801626) (lf 7674755338759085572108) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440925)) (node (node (lf 4228128799) (lf 125351036977176) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 981894675970048072) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 7969732118148251156512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 2214846493) (lf 119852807929880) (lf 2214846493) (lf 2214846493)) (node (lf 119310502125765) (lf 8634103159368411021388) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846534) (lf 8191264183819008819232) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 106507) (lf 9060401176) (lf 106507) (lf 106507)) (node (lf 15771984035) (lf 112161729380396) (lf 15771984035) (lf 15771984035)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (node (lf 15906513073) (lf 8781623064364780814404) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436088337) (lf 1026920777309929483) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 7822239236948668891180) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 7674512144379207122956) (lf 48934106603593) (lf 48934106603593)) (lf 3187075)) (node (node (lf 1269787) (lf 85766202163224) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 8634103147273783115830) (lf 55531042086981) (lf 55531042086981)) (node (lf 995415378645057692) (lf 7969876226739257507860) (lf 995415378645057692) (lf 995415378645057692)) (lf 3391789))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 10805821584) (lf 112160655638556) (lf 10805821584) (lf 10805821584)) (node (lf 58829979639883) (lf 1035947767908483158) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535279146) (lf 891813892429758502) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293082253) (lf 954848888546885643) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 128655075131446) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 828752500516749320) (lf 5436448841) (lf 5436448841)) (lf 13651122103079349665842)) (node (node (lf 1812127763) (lf 136347495432203) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287310998) (lf 8486403088396713525292) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973286937) (lf 7231844329804901122060) (lf 5973286937) (lf 5973286937)) (lf 3195149)) (node (node (lf 18143888236557) (lf 704536) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 1035944469373550656) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610177917086) (lf 8781370837496880168982) (lf 122610177917086) (lf 122610177917086)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 9150404801462079504412) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 972865488294707232) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 972878686393663536) (lf 7315742765) (lf 7315742765))) (node (node (lf 253963) (lf 13690830855) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 909828288926007304) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 10537312389) (lf 1117004866834595916) (lf 10537312389) (lf 10537312389)) (node (lf 4362592303) (lf 1035922479141011500) (lf 4362592303) (lf 4362592303)) (node (lf 12765561280206010400794) (lf 7305703363693911605260) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293463)) (node (node (lf 88521223348365) (lf 1116987273641295896) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848774) (lf 7822338331533634011208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 7969885235038023893014) (lf 15504023779) (lf 15504023779)) (lf 3162443))) (node (node (node (lf 1368199) (lf 1105931) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 9150503880653881835548) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 6124985639985762959368) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 972886383511928902) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 14630469718) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237781) (lf 7969930263337716285448) (lf 121510599237781) (lf 121510599237781)) (lf 958525)) (node (node (lf 100065692762246) (lf 136348502523990) (lf 100065692762246) (lf 100065692762246)) (node (lf 4765294659) (lf 7527172402059630149686) (lf 4765294659) (lf 4765294659)) (node (lf 761947) (lf 8781650055176219508748) (lf 761947) (lf 761947)) (lf 3178785)) (node (node (lf 6375596059) (lf 918844280247222296) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 9150566955237920948296) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741858980) (lf 7969786161343779700768) (lf 129757741858980) (lf 129757741858980)) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 2214830105) (lf 136347495612440) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125705) (lf 1026937269984608340) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 828753601907441700) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 136348502523928) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 6125039683181291503624) (lf 14027448523) (lf 14027448523)) (node (lf 130857723101360) (lf 8191327255104513048646) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11879456909) (lf 112155286831115) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 8633895976193365557292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 5903633720499123699724) (lf 8120901719) (lf 8120901719)) (lf 3318163)) (node (node (lf 87421711769747) (lf 85767678558232) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681115943860034904068) (lf 109956934729792) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376054863) (lf 7969930269934786052116) (lf 6376054863) (lf 6376054863)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 125354795368476) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1117018059967332438) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 999900283486847014) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479093893) (lf 981870486713761803) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 14227767360) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432137) (lf 7305658325498614562824) (lf 14027432137) (lf 14027432137)) (lf 16510632146)) (node (node (lf 14161191059) (lf 1026930675263766600) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 918828887755554860) (lf 16644513974) (lf 16644513974)) (node (lf 136354006204616) (lf 8191075021639542636556) (lf 136354006204616) (lf 136354006204616)) (lf 3211535)) (node (node (lf 18143888187405) (lf 15704342552) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167502018) (lf 125351037157440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376071249) (lf 7305658333195195957270) (lf 6376071249) (lf 6376071249)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 981870486714056732) (lf 15369347237) (lf 15369347237)) (node (lf 59928551710733) (lf 5460866824533992112136) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941739) (lf 8191327243009885143088) (lf 1941739) (lf 1941739))) (node (node (lf 385055) (lf 14227767307) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 13690912844) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 1071957875511640072) (lf 981901281160872082) (lf 981901281160872082)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 981901273039798283) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292319) (lf 8634058105779951190060) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 999900281742016524) (lf 121510733439131) (lf 121510733439131)) (lf 3162395)) (node (node (lf 720662262378037388) (lf 981884780365135896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486189767) (lf 8633995070778330677320) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772475619) (lf 6125039693076896153626) (lf 15772475619) (lf 15772475619)) (lf 3375437))) (node (node (node (lf 9739988966106397196292) (lf 85770966892568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 9150539909450900865052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 7674512142180183867400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 972891881070067792) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 900814492534374444) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 16643981398) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217428) (lf 5534689831825006821388) (lf 990910679573217428) (lf 990910679573217428)) (lf 1711431637323710524)) (node (node (lf 13745439023113) (lf 1117012562409111559) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 8486421108292781178934) (lf 13624713411) (lf 13624713411)) (node (lf 761941) (lf 7969669061156398088212) (lf 761941) (lf 761941)) (lf 3227941)) (node (node (lf 10805829787) (lf 1035937872303685656) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 9150620998433449492552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 1117012562409111576) (lf 2214797329) (lf 2214797329)) (node (lf 119311039013001) (lf 8412697198885266473044) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121000009) (lf 7674737337554715590692) (lf 8121000009) (lf 8121000009))) (node (node (lf 1155085) (lf 10469212171) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 12214337590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 7231844327605877866504) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 8191327260602071187536) (lf 974965) (lf 974965))) (node (node (lf 14026940553) (lf 5771886603) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 954857684640202796) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 6272586616372495335436) (lf 66526426882073) (lf 66526426882073)) (lf 3383707)) (node (node (lf 14698127515) (lf 1053928081825431576) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289283) (lf 954875276826345536) (lf 117111747289283) (lf 117111747289283)) (node (lf 778271) (lf 6125039690877872898070) (lf 778271) (lf 778271)) (lf 3326257))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 7379472334386467536924) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 9150612001129799385178) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690250) (lf 7674737338654227218470) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 15435874368) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 7305676339897124077576) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023543)) (node (node (lf 945840594210685075) (lf 954875280248963148) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12752076954) (lf 9150503889449974857772) (lf 12752076954) (lf 12752076954)) (node (lf 16644776136) (lf 7305658327697637818380) (lf 16644776136) (lf 16644776136)) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 900814488306286616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 1035947767908483136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585318752055656528) (lf 972878684648833046) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 6272523563778688778248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941733) (lf 909831590682116158) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 14630838362) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 128656551526476) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 7969876220142187741192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956299961)) (node (node (lf 47832447000599) (lf 1053958868151468043) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356162593) (lf 9150638997438796218412) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 7674737324360576057356) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 990879889489035404) (lf 109955995140120) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035937878814244998) (lf 8412670170690432434248) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787)) (lf 3178833))) (node (node (node (lf 9740205143287027277830) (lf 1138712) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994466657705893576714) (lf 8412697168098940895260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898083468) (lf 6051207670890045292552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411994831) (lf 7674737351848366751806) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 981879282806915083) (lf 1140957193) (lf 1140957193)) (node (lf 12416491669) (lf 136354072559706) (lf 12416491669) (lf 12416491669)) (node (lf 52232775721031) (lf 6124985642184786214924) (lf 52232775721031) (lf 52232775721031)) (lf 17181802716)) (node (node (lf 48929945346057) (lf 1053967664244621323) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 981884780365398070) (lf 14161600707) (lf 14161600707)) (node (lf 6241820701) (lf 828750302298767380) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 10671579287) (lf 1026932871938015256) (lf 10671579287) (lf 10671579287)) (node (lf 5973286981) (lf 8634031101774372962380) (lf 5973286981) (lf 5973286981)) (node (lf 61029808136231) (lf 7305793446681575456800) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 1035944469373550616) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 8412697194487219961932) (lf 5436416009) (lf 5436416009)) (node (lf 135805726941351) (lf 7969885240535582031904) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960357789828) (lf 109960223064088) (lf 109960357789828) (lf 109960357789828)) (node (lf 15772000427) (lf 9150638988642703196188) (lf 15772000427) (lf 15772000427)) (node (lf 7449747535) (lf 7231799291609604079624) (lf 7449747535) (lf 7449747535)) (node (lf 17248936145) (lf 8781541999571487998020) (lf 17248936145) (lf 17248936145))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 3288473609) (lf 3288473609)) (node (lf 12349374612) (lf 136354877866086) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038939215151126) (lf 7231790286609372577804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014103650366)) (node (node (lf 10330573015638421454868) (lf 10469212184) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 46734412161093) (lf 8486484158687564480566) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 7453250299084138692628) (lf 14832804045) (lf 14832804045)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 88521290514576) (lf 100066027552796) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211803272) (lf 9150611997831264501844) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 85766202163211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 119858981978166) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 8781370829800298774536) (lf 16040845519) (lf 16040845519)) (lf 974899)) (node (node (lf 1204243) (lf 128649974513675) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 7822320301741961707564) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 6272613637970259607564) (lf 48933972287513) (lf 48933972287513)) (lf 3293449)) (node (node (lf 8043492070650799079562) (lf 13422362648) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 116554004594752) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967062734) (lf 7305631311597431685142) (lf 14967062734) (lf 14967062734)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 720652914045222924) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941613) (lf 7305703380186586021930) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 524299) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 13422477384) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 855785093397463048) (lf 5839151123) (lf 5839151123)) (lf 974951)) (node (node (lf 10537312403) (lf 1026932871938015243) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 9150539918246993887276) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625001034) (lf 7969759128750899150860) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211543)) (node (node (lf 86322065875085) (lf 1026915279751708696) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1117018059967332416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040483) (lf 7305793441184017317910) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 8486403079600620503068) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 5534689829625983565832) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 936856486981271620) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 15435874315) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 8191246156226359771144) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315055288)) (node (node (lf 100615985488019) (lf 126452897726550) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047604256) (lf 1035927976698970166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 990912328639266970) (lf 8191264172823892541452) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473693)) (node (node (lf 6375612447) (lf 126450682822680) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1053952271081717832) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 8191093047033168429088) (lf 125909316706469) (lf 125909316706469)) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 2214846489) (lf 125351037157400) (lf 2214846489) (lf 2214846489)) (node (lf 110514274869385) (lf 9150611993433217990732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846502) (lf 7969930276531855818784) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 119855827861528) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (node (lf 17248690353) (lf 7969903275824812474438) (lf 17248690353) (lf 17248690353))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 819749695953223724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882133) (lf 7969660049559096819724) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 10404098780955983101962) (lf 900805692213133336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926090784102505085681668) (lf 9150611981338590085174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 7674737328758622568468) (lf 1826911) (lf 1826911)) (lf 3440941))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 10805805200) (lf 116558702215196) (lf 10805805200) (lf 10805805200)) (node (lf 99739700883462732043010058) (lf 1053962166686400598) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355929156955920744490) (lf 909828290939273254) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112710479126669) (lf 85770967367708) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 7969732104954111623176) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023651)) (node (node (lf 3422740499) (lf 954873081225707592) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675685179542) (lf 8633977040986658373676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901657) (lf 7305631306099873546252) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 33537319477275) (lf 14630469656) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289221) (lf 1053958868151468096) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966964382) (lf 7969732112650693017622) (lf 14966964382) (lf 14966964382)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 900805692213428252) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 101166210785318) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 7305766433879904206896) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 13690830859) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 936849886690279432) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 117108525670533) (lf 1117004865827602443) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 1053936877918928940) (lf 4362592287) (lf 4362592287)) (node (lf 12765570287405265141786) (lf 7453277316283856453644) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326231)) (node (node (lf 121506840682645) (lf 100059853537304) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 8043699260418551283784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 7969930271034297679894) (lf 15772459235) (lf 15772459235)) (lf 3195211))) (node (node (node (lf 1630343) (lf 9060220939) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 954848888681562140) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 828743704423596040) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 1071965575314260038) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433735) (lf 16643981323) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 15301640278) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307415701) (lf 8191291192222633558024) (lf 119311307415701) (lf 119311307415701)) (lf 893021)) (node (node (lf 100066162565254) (lf 1026940568519524363) (lf 100066162565254) (lf 100066162565254)) (node (lf 5033730115) (lf 8412616117599299239990) (lf 5033730115) (lf 5033730115)) (node (lf 6241869909) (lf 5903633724897170210836) (lf 6241869909) (lf 6241869909)) (lf 3244321)) (node (node (lf 4228112407) (lf 954873077803057176) (lf 4228112407) (lf 4228112407)) (node (lf 5436416071) (lf 8634103157169387765832) (lf 5436416071) (lf 5436416071)) (node (lf 125909249589412) (lf 882806692772347936) (lf 125909249589412) (lf 125909249589412)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1026940568519524376) (lf 2214830097) (lf 2214830097)) (node (lf 119311039013061) (lf 1035944469373567060) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121016421) (lf 7969759141945038684196) (lf 8121016421) (lf 8121016421))) (node (node (lf 1269899) (lf 136348770959384) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 126455380754476) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 6493974564656153624584) (lf 14027448519) (lf 14027448519)) (node (lf 1153052362329948336) (lf 8781650087062056714310) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14026940557) (lf 116557292929088) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 9150404810258172526636) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 7305586270103599759372) (lf 5973401625) (lf 5973401625)) (lf 3350935)) (node (node (lf 10671595675) (lf 981870486713761816) (lf 10671595675) (lf 10671595675)) (node (lf 112713432342723) (lf 981894675969933376) (lf 112713432342723) (lf 112713432342723)) (node (lf 778327) (lf 8781623037976501747732) (lf 778327) (lf 778327)) (lf 3211569))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 126454307012636) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 1117021358502264918) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 1071957877524906022) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552835717) (lf 1026906483658555403) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 704576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 7969741112153366380552) (lf 114912724066449) (lf 114912724066449)) (lf 991349)) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 10403111059) (lf 10403111059)) (node (lf 12819194011) (lf 8043699245025388494892) (lf 12819194011) (lf 12819194011)) (node (lf 14564360392) (lf 8781370831999322030092) (lf 14564360392) (lf 14564360392)) (lf 3244303)) (node (node (lf 33537319477269) (lf 16643981336) (lf 33537319477269) (lf 33537319477269)) (node (lf 7822338331541218279556) (lf 128649974693952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376071201) (lf 7969741119849947774998) (lf 6376071201) (lf 6376071201)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1026906483658850332) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 5534653800828964536328) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 8781623053369664536624) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 14228217940) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 119860458373196) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7969849198544423469064) (lf 1744981) (lf 1744981)) (lf 136356019617974)) (node (node (lf 1237015) (lf 1026937269984591883) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 9150566939844758159404) (lf 105015575691422) (lf 105015575691422)) (node (lf 121510733373595) (lf 7453340366678639755276) (lf 121510733373595) (lf 121510733373595)) (lf 3195163)) (node (node (lf 990879889489084564) (lf 1026920777309929496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486173379) (lf 9150503904843137646664) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007363) (lf 7305631313796454940698) (lf 15504007363) (lf 15504007363)) (lf 3391821))) (node (node (node (lf 79791760533807327459983364) (lf 85763786211339) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 981870486714236956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 7969660047360073564168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 999913478834339920) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 954857684640038923) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 125358956118106) (lf 11879686289) (lf 11879686289)) (node (lf 972894631594852500) (lf 5682263784414951669772) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105581)) (node (node (lf 48929945346069) (lf 1117012563415990362) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 9150503894947532996662) (lf 14161584323) (lf 14161584323)) (node (lf 761933) (lf 8191029990041315360788) (lf 761933) (lf 761933)) (lf 3309861)) (node (node (lf 10805829783) (lf 1117002666804314136) (lf 10805829783) (lf 10805829783)) (node (lf 4899528713) (lf 9150639012831959007304) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 999900283084193824) (lf 7449927751) (lf 7449927751)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 4362346521) (lf 1053967664244621336) (lf 4362346521) (lf 4362346521)) (node (lf 972891882211819716) (lf 8486484175180238897236) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 197918938923080) (lf 7969885242734605287460) (lf 197918938923080) (lf 197918938923080))) (node (node (lf 42333143965709) (lf 774704900767711243) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 7305631303900850290696) (lf 14966972619) (lf 14966972619)) (node (lf 958563) (lf 8781650096957661364312) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 119855827861568) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 981879282807078956) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 828747003226963980) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 10671579283) (lf 1116978477548142616) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311491) (lf 981896874993221696) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376087639) (lf 6493974572352735019030) (lf 6376087639) (lf 6376087639)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690218) (lf 7969885243834116915238) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046280383705464964) (lf 1116978477548142603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 15704342592) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 828759097586614280) (lf 1728595) (lf 1728595)) (lf 991351)) (node (node (lf 1220629) (lf 954875276826345483) (lf 1220629) (lf 1220629)) (node (lf 1392794) (lf 954857684774584364) (lf 1392794) (lf 1392794)) (node (lf 136354006204616) (lf 8191102043237306908684) (lf 136354006204616) (lf 136354006204616)) (lf 3178773)) (node (node (lf 85837127663781805736230924) (lf 918828887084204056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670172896167501956) (lf 1053962166686400576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585318752055656480) (lf 999900282413105174) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3342661))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 7822320292945868685340) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082885) (lf 6493884492663606050824) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 936853188446388286) (lf 1941709) (lf 1941709))) (node (node (lf 1187975) (lf 14630469643) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 8781532959386884407304) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775325369)) (node (node (lf 84022336846697872777953286) (lf 1117009263874179079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738221944865) (lf 900819985864589366) (lf 35738221944865) (lf 35738221944865)) (node (lf 120410684874907) (lf 7969885229540465754124) (lf 120410684874907) (lf 120410684874907)) (lf 3326235)) (node (node (lf 1302559) (lf 116553870213144) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 8486457146985404858440) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8634112179769926238370) (lf 909828290133966874) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601))) (node (node (node (lf 110510650499205) (lf 100064618266648) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 8634058096983858167836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 6124994647185017716744) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 8191327250706466537534) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 1026915279751708683) (lf 2214731789) (lf 2214731789)) (node (lf 1507492) (lf 126459138850916) (lf 1507492) (lf 1507492)) (node (lf 52232775720983) (lf 6272559594774731063308) (lf 52232775720983) (lf 52232775720983)) (lf 7449862207)) (node (node (lf 18143619751945) (lf 1117018059967332363) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 1026920777310191670) (lf 15235342531) (lf 15235342531)) (node (lf 6241755165) (lf 7305631310497920057364) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 12819095707) (lf 1035940071326973976) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 7674728328156437577760) (lf 131407143526599) (lf 131407143526599)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p36239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fea812c597185d3e4e7c980da9ee70b147b95023824640823e7c84d0f9d408604c82d101f1111e04d8446a03f018406d873310961c7c03c80071eed407617b80f89f2b036c7ca81608f8b036c3998737109620f438f87c500ee00241e3444b8136112a80dc06d05a603e280cc4ab0d35404e0f5808f2025405e4308700a02b0c347c15013825a0c347d950118bc2096a807c039014d40363918788a017041c2448ff4a00f12040308371200d4026030900787e20f22802c107091e17ec7fa5001a002036a801c84b0fba12ba800c7370e4601e239ec73d01b53ffe277853e9ffb01840bc81609ff7189c2194ff9861209c27fbc7230fc13fd61fb871380c21c4a7f9c73301b53dde7bb82649fe3054427c4fef80c200f403a4fed8e461e627f5c179020a0afc7c14fe980c200fc20080769fcf0d741794f8380c23e7c403878104c600440038f829f3f0184393874d1f3d3e4e7c982688f4f20c43d34fe59f2e1d623c5c8070f153f8e16b86809fc301ac102816a8f7b20f43de4fdf82623de23e5c7ab0f951d76403875c8e2f1c5c06d47358e6a036a7eec2d70d213f6e7e683689fb3045417c4fd787363b2a7c5c2391f153f56391872e9fa704b40af4fd18ada13142c885489ed701b47b5427d812209f27b2c069009a3d927dfc0691f7d1cc63f287ab0e613f3e08a82af05f13eae04a8115055e3eaa7e6c8430f613f2e16982709f931bd4420885310a13f1e07080ed1f393dae1698f6a9f8b3c7c2df4fc390c21ff642987fc90872114421473b8e76036a7e0c7f91022219a3f4c8530fd13efe08d8f9c9f7b1b242cb87049f77126c07c4fb9894e16b27bcc06b04063de23c2c84b0f093ede11b85fd04d51df641e877c8e4720f43914faf80ca3eba7dac11101013ece03180db1f2a05923cbc12104591e1e3c3879705dd3ec602680829f5f00ec03a472d909a1cb27b8cf7105dd3eb642e87049d831adc7aa885d8dea3b0442e4fab80aa02ea7d1c84d0f0d3e4e7c9877c9f1f01947d1477981b6029438bc73310961caa38ac7cb01b61c5c39e470d8ef21e0438687150e3e1f247c74fa98e6e036a389c0db0e661cdc38687130e3e1f147c7cf8f00f13e9e41e87c49f4b1e0440387c89f4708dc1324fa186e2140c1e74f9f80ea00140af4797909a1e5a7cec04d01013e6e04d849501f13e667ca80da9f233e4406d4f97907a1d227cac7491f2720f439b4f918e723c0c0af479b8e2a1e6a7c7c00907911d1642587449f1b018c01e810502f23dbe03a80db1ede1c7a7c5c2df00da0c5c138475b90621d6a7bfcf7f0ef13e260f4815e9f0f212c3bc4757909a1d5a3e0c84b0f813e1607082f88e971d2c418877e9f07057c03a8f818e8a3dfe425871e8e8321343a04ef781363bda7bec7150f013dee430882590a620927bcc31902d13dde3c080db0e2a1cea7bac41b010d3dce11b82629ee3036c3ca8f6f90961cca7b6c06d05be3dae11c8270810f01a40434f6986661b927b3c06d05be08e41394ed180a23b427b2c11901013d8e25185b09ec30e8c7afc58709e53d7612086b49eb714cc3714f598af208542df4f57815e11f238ec83f0e3a21747aac6bf0e093cfe090822a8b831bd42e08f3f10a11b9e369870906661b9a7a9c7090dc53d4677d80349e9f087c28b85be9e9b16fc35d84c1101a1d4c26e4f4b8e3a21747a34f498476015412d4f478d961c127a2c15109e91e7e42f879e9e8716f47a0c7e91e7f214c40546db8d6e1b6a79ec65f1e77160c37e431382ba0c4a79cc58b1e6f197c37e47eb86660c023a9c8450fd51c6e38d87529e6b016412d4f338fce1fee42f87fa9e63047c17c47198e321e8c18947f390be1fca797c24305ba0a3a796c6cf0a2e3cae0ae85069e530b641474f278b0e198c1d684729e4b1964791c583087a11ca790c5bd1e3f210c422880c9e3b17ac37d84f286231b2c1a583109e371aec28684c109b53c6600e8031076d3c5e11d833e9e2b0cec19f809904760b6c1474f1380d2046c0404ed986f63b62788c09b093a0dec2254f0f9e1e381c1f78e0e9e1f100c1f98e049e1b3c3467683ef19c93c3620183f319c500060038001057e0994785c2ef0ef2212c3ca4f0981c203942d64f07840a16a2041c0690232020a782c7c71e0720c43a54f0181320cfa77fc0eb01e200d277ec6f5102e211442a4efb847a1ad277cc06f093a0f6277bc49f08953bd603786e30da20f82779c069024210740414ef18d221a6c16b8eef894e03e2776c13509a93bae0fd85a89dd31b443744ee78b261702772c1191dc701a40404ee1823201a420d80829dbf04c40aa422f81be03b41154229845e03841144edd81e608aa76dc0690236021276cc09b093a110a76bc1fb044d3b3e04d83751d9d16ae24b806f08160dcc1ed45a78b5603d42d34ed583f612642d64ed380d2125c20983da9da301a408e841901053b3e22f849508853b3624b841307b13b2e12c825100693b26362852f0db53b1e2c586fc9d8b15c4215864b0a8e3b0e37a87fb1d83217c4274ebf8dea1e4441b88569d7b15c4215854c9d7718247544eb98ada152275bc7031d6b20fc759c85f10b93ac609d81a69d5f1acc35886130c1a0b841384ead8d6e1b1436d4eab899a133c01a4ea9847e0b6413c4ea78ada3a962c884c50a8d3a8e28a852b17293a865dc85131735) (ReplayFast.packedGroup 6 0x18c28188511e0a0592876c1b5014543ae160835d06a143a601f8107080201e2873c5d50c794396160835d0e761e041a850e38202114c02280a6a1c300fc1f583c921bf400c03b50dd826e05a286dc66708f5156e2ad8eb0a1b317dc33850d783de0c340af50d586e6420a869c103008a115c0534787852608d43c346858d0a1bf27cec2c5046e0c347ce50d183ee08b2867c1f90459433620e8088a19713fc0b250bf882205b485f907aa193081c2d750438bba410a863c031026a0f84862c5ff0c0a1ad2861c09503b543062c486fca17f0c8485ec37f06fa1ad285dc1cd04513dfe7bf82649fa70c347e9874b04c542e680583b6a16f10441ef50b584663fbc859cf7f04c53e967d28266a163105404250af835a088a856c03907f6115c855c07721533f5405250a7840a05c2852c6590c85422e32a908aa147007477150a18b9e17aa84fc2d705f140d624387328d1f01ac81a468d8d1e1a3437e509d81ee12f284dc541032542662c386fca12f07ac0c74ff985aa081c7fc4eef840e3bba84ac36d078d424e33a80f8a12319c43d58782a11f402c1dd508d857e17e43384eef85c63bba845c5cf0c853e967d283cca1131d0c39750878e820512842c6550c85420e25183d88e7f1cfc0a150138e461d0c7cb901300ed4206096818ea0ff115c052507d8b0e13d283dc49707b141e624b84bca0ef045c0e98471017941d60238142a0e70dcc1db507180660ee2836c8110e7a1c7c3e5906ca0df3bec12d506d80f241ae00483c69e170afc2fc8f0b04c91cfe3a2873e8c4309943bd87830f761f2c41083930796143c31050698a060592833c37307c141962fa83e0a0c71c8c03c5061894a0dcc1ed505f809e3b8a82ec5fb20b70db41e45059892e0f8282bc7b50de941561719053894a03e2828c4b50d35413e2098738a09b1df43f04787857a1e1c13f4efd9dfa1792825c6631d8d41263a28f88a05704b40f0902b0e55411e08b846f017d40ae3aa818ea02705142868160a01f1bd43da8362a0170de41bb86b4a01301d47c08f88a00b121c2574ffd85c60d5a7fdc7090dd53fce0268ee29fd7215440785bc9fcf048425e4fb78f360bca7d0c1791f113e767b9877b1f460a027c9c2691f1b3e941e4473780da1cda2d0c1f30b411c5e04687169eef01947bb4f0180ca3e4a751c09320153a8615f90048e2b122438a470d80ce1c3242fc1e31f19216e1608fe690b3024c7fd48578596404a429c0671f6d21462458fa0909b025c780484b9d463a82422c06f205520f60f18ffc906f078c7f5483589064022419c08d201d01e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c8bcb1ae42f2418f811e063a131c06504c5029e04680a684ff024413f4191811e06420c9c08f03250f2e03383ca8793019c1e440a3811a028a218c09308610f1e03383c6879f019c1e743cd80ce0f32133c06504cd09ae032826a84cb0194132426980ca09a20b2c06302c90586031816082c7018c0b1415f80c6057a217c093085d029604680a489bf1aec26f44dd8d761372140c091050110ce049843289b71aec26d483180d63e723fbc8450fed1e8e42287a28ea321143a84817908a205a416c85310a11f5e42987d68f1b214c3c6476390a61d8a00bc83d002d207641e881c8eeb20f43ba4743907a1d0a408c84b1fe51c2e425870a8f9b212c41647b790961f323dac7b70f691e4e3db87928ed71edc3b5480f9022203a401c81110051fe640887f88fdf20443f747db90221f6a3b4c8110ed120a641b88288fb320dc3ec4819906e2062388c85f0e21208e42f88228f571eac41a48218f5620823f2c7ab0fc91efe3d587be900f201c419481f900e207a3bbc8070eed1dc641887708e1f213438747bb909a1eea3b9c84d0ee51bd642d86f490ab216437a485190a21bd2427c84f0de920ee42b86f49073215437a46ad90761ab2388c8390d59005e38880168e1f1c3c00b470b8e16005a7b9c0651ee53e2609680631f1104ae0f0812a9f9701b47e54f5b8da23d6a797c0991e5d3ca604c8f289d9b01bc76644438136110a061c095018502fe04a80be9d7701b475d427180da09c2222c09b0889112604d844884f301b413c427580da09d2139c06d04e509de0368276851f026414743db80de0f6a0b7c06b02dd05c60358170811301a404440bd812a02f205dc0950175030604a80c082db01ac0b6416b80d605aa042c06901093ac604b8eb0834f025c0d343dd80de0f721efc06f07bd0f6603783d8a08b1b447a94ef986f63be276dc04f1db53b860288ee09d5301b4754476f8ede088a095c08f025606ac0c750438bb600d23c8c8370f213ebe0838fae82d301ac0fb81689fa707ac032830d1fa516862cf85a11f650f8603783e0a0833e5c3d247a98cb60ad23c0c8070f511d763ae8780a07f165c5a447d38f561f4a81ec4b508e51d564258754a077023408082990086028a81cc133006940de03681f7063a05a281ac1f701f140ce11c825aa0630b74340473980d2013c04240db8e72036a7dac04b00d23ed2817c04f1dc940b60278f12a057048c24b80f89ff3048c3a4c49901f10206012801f01011c5e38b80a68e6f018406d80610e6e20f43a48ff902bd40a62158ac8a0071f0438f473381b6400c399471580c2024c38a9006a04f1d5c3e14ffb86e2)) (q (ReplayFast.packedGroup 6 0x465a95bd2b71cc34ae443f80f101de03b44418357069616bc73052b980da01ac369832ea56f142437092b7066621fa95bc88306963d1c433880f0b7a15ac2bb86fd256b197c44452b386963d1c958c361255f1ed443452ad83920cea955c887043e2442954c46b0df94a9e15182f8a54b161437e52a380de01ac0348dbb199605e46f852a190f223640ae88c0a53f095417f529d80da01ac197529b80de01b494cc5cd0c25491646288d901e203bc07686e50da623041ab85af0696491294bc01f04e14a5639287c707e20f1c0048076a52718e431d860ca1d707948755291857e4412947c2bf1eed1c363868264a51b08cc945c2cd04c9418e2c484f28223418c3f0404b809604427bac0511ee94a2625283daa50f03d4072822ca50b19f42ea860ca50703940718680a503119c93fc37508851db63b68222a4fb0b0c0808fa8a4f702ec76380bea4f315140c9527783d204b40b2527580c607c439d527387061ad2938c55d1db149be162826a8d33016c1dc83bd09de109234ac6950dee1a62936c1ef02c904460888084a123189c11b909104c949ae3a987b0a4d3128431a83830889499e4148800a4cb05ac198526380da09cc01580f8931726e4050898aa0b3108c82c8426a4c30134043525f8a663d8292ec1f9238d46662ba9198a4ab0d1c92a525b8df607640eb8053017d49662e685eaa4af1f6c40d51798bda17ac02e9178a4ab194c050925390761f6422e525182960c12927c56d0b26151a926c66701720ad2925c39b075600d2924c34b23c1491e02b80c2a48b165c7304f7f9efe01e2921c6b70a5615e491952418afa0504912523f8136025c2c28564a47b47242df46ad8fde1ab291dc58b08f148e63348702a46f19cc3495217812a02643329216a46b025404b858902a2076a919d10b107148c607580e70136025c2d78564a25f15d4897522f907248b64219136a25f1adc290885510721fbc897522b8856151a914c523244f130c26e52218136025c2c0922086271b3c18952258982144426e5223885618ba910c4cb0acd487e37d81d8a43b00e403a521b8cc20ad290cc8290c5543de24490f6a42f095415b5129a25218aa38cc71910c548562c98548a42700e403b8fd5106544f689e8838a2eb45d426d5211836234ca907c2d9047e09ca906c4010bc62b2a905cfe924133e040af520785a647d2902c057017d480e5728ad307122b12351c6a30d521412900c64d0cd620b443091eaa3ff090c35a51fd8d6a090c19f51fb9d4e14542c891f98ffa202c2df51f781220af439d51f5847209ca8f9c12d1f2947c6049848b102147be16581f31f5133be2db85bb19dd47b60be8162a3d71b1c38151e9823e479e0fc80f8a3cb047c0fd80f8a3c712941ef5011852240428f0c34306c5477e2e485e4a3bb017484751db88a2113c68351d98d6e3f2675683431f91209e3a98826a1bf437c1e351d79a1e05f467a51d59f861522879c6450cb2110a353c1210226343218ac48307e243cc1e6430f861e1a9c18a47878c4e1e1a8e9c03908a202928e8c60904f142060f49080a39f0b5417c51cd85aa0d5a7fbcff7095d472e7ea80a2a393203c42a51c781320b6c07c51c59e223b648e1c6590c7d4706094812d19ed3e560318f949fcb07a40c78fe502c14036806827ca37f08dc13e51bd80ba00d28ddc5d723731b5435a4235857a08d4149827ea36f12442fb83c8a36b03dc0728273003e02128d9c1fd026e05c28c2c49d23093e660f18f9902c546c631591af869246b613d8338a3571a8c38051a9822a02fa8d3c58b017207728d2c6f32342165c3f391a39d661c027a6c6f30a163d328d0c4c10a1613728ccc4c12331467e2cb8fbd233b16fc8cdc80f10cd46662858fbd09ba1d4c43151978e121b928cac3491f79464e1c284daa32313cc8c7c6b30bd546362658f60a3170b6c1ab5189899613ca8c3c6550df946161bd83daa307198437e43bf8cba1a6a1dac3b500420efa8c0c65d22ff1c2437e517d822e02fa8bdc05708ce45e61ba83b6a2ef1b8c35785eca2eb1fbc42a51738cba17ac35786e2a2e3164c2b685bea2df160426584f4a233192488c516d850e45ae0ce833ea2d315ec1c6845a8a9f167c2a751678cba1bf28b2c4cb09f1458e12a8304a2c306740ed515f8cd21c028aec2550bd9456e41d88290c5d456635985ed0bd601741bb83b6a2af0eb42f85155850e0cfa8a9c5cf0c7945461a4914f833a0cea8a6c583087a15828a5c76910a945263f48597228f202c2de4f1d874e3c728a2c5d30069450e2c9854aa2831fbc42386daa27f1ffc89ec75309b944ee35f819d0db61afc41f8eb30e0a44e61a4833aa26f1afc36d51358f761f7a899c585226306742b1512f9086137435286daa25b053c27c512b8ba6174401a51158af24452894c823109d449e2658560a24b1ac42b0501d85ea4072883c56f220d3f367e68362a24705441825121850e18fa88fc287067144762998f52a23708ec14751198126024488451179086209a88ac08f011a444e1a29111843206ea887cfd1221b1ffc885c8430db544262e4862ea20f130c2a6510580ca1f247d38f7d1f5200341325103812612344085101812a044c07c50ff8b06159a87ec373081a0f6287dc057017943e639687c2a1ef0dc41fb90f5879243ce8018078a1e307ec0908748a1df) (q (ReplayFast.packedGroup 6 0x3644271856100de01ac6b9806918e24be46bf81790b26223a6c8c0f101be12f423592e70dfa3636370853e9b133ffc37093189abf0f8c037806d1abe362497386fd0e121a1c4768611263536260348d891b1a0fdc6674d8d9b120fc495a4d8980d201bc66584071cd5357e1f181cf00de1be42758d5f07ee4c4c6c44d5f80d213ac37c931318dd33be6778ccb07fe3992677c3f507ce33224a8c6c30db5073e0e78d5f07c603c406f84bd08d62544922806f00d231dc6c883eb1b1925466af86fb07c6073c07880df097a1be498741cf9abe062c0378d95039e373c67789511b763a424a8c3e300de01ac96983ff080a3a0c6e584f109fe25426e7c1cf07c601a46e792d307ea0fb427e83e712a213c466d4dcf80d64c7c1f893291b9d073e07680df039e089a6afc18b1abe387c03780691e19387e037806b07ee387c20293271b95387e0378e9125f236ee2dc8e069abf062c99192911abe36ea438c48f00be07c428188711b9b041c15f88111f2a1c7c00280749abf0fdc97683e301e2037c25e806f00da01ac02f8d911ca6373471f8e85020e07c415f845f08de3a3c6af809309163dc414c8e1e9b774a44037818b00d636ec7368dbd2653140c46c4dbb80de062c03583f51b764c9e27f88d8a5234c8c0c583e3248a0f8c07880df097a01bc036806b00d2017c6628ce5191a32dc24781f107d217ec66e845f08de33ac632885102024a42992c3f307fa3362976c3e32489365603792ed1b2a36442028d8e9b2b0fd41f88d94a5db01bc03492ed18e14c8e03780690d1a4c849848f0ca64301bc03483f71e193a1620084091d094c7e0348ca30b7233b2677c58f00de01a464f8cef19c94c7611b8f769f1f0b147c74e1f85fa387a989c02700324c4a98dc61b11c94c66277930d09de4c5a913c56f244d4c5e01380190776198c1db531387760edc331930ca6230fa4664530b87d23372984c40708123a4297fc40718e14bb663b83ed18e9062e03492ff0d9a4bb40c5861518ed337e3e38fa71e063ea400581608c2b0f8c29e418ba5da1b3497f8ce707c601bc036806919be062c6718ce5257614fc27693090c2a24963088893043e2492984c06900de0f8c672853f02a2186c98552ed8d9a4bb266fc6cd25da4c2497f8ce72622337c334806f00da17dc30888e499bf0f8c366806926263ffc29f84ed19be4c1c95d861499bf0fa466f531380d20bf4657531187c601a497f8cd10d9a0fa47ff8cc88317170c4068751031621e2984d2ff07c61b3498492bb048e0f8c1f983e926264c44476861d11c24c562e685eca62701b40348cb71ffe32ca988c5fb11c925ee30d861d12f54c3e2c3930d804600647638154a61722f410c892aa61301bc0348f0d00d2339c1f186cd1ffe4c1e1f48cdaa60b440c38f53038f9e1dea980c2cb20294bfe1f186cd08120fdc29e80f101da01bc2d78e94a5fb1a1c95452fba5f237f230ac6870df9184630a86af0c214be6076908981be08b26ebc1e319e937560f18dd49a5f06d48444d219a42375c0d88d2e9a4306d40d58d20a5ef1d140af52f580de01ac6d392f382ea35fa978c6bf0e014bbe21e863ca5db14ac2968894a5d715742d652e98cce02e423e4ce7a586339a973c0270032197c32e83b8a3e707a48f952d78b021bf2844c0a52112051295ac06f00d20fbc6654e4580de01a41f78c708d9b3914366515f8fd2202c87ac5750b7d398600a800721e9323e037806b00d20fbc644488980de01a41f78c9e8d9b4b5c73086e1191e1b3467380f101da16b495a84ad1e762222366ce6125ae1b7c3708509191e12ac03780691106221c2998421111a222c1c284c10aea136c3f387e91d66202c2df821910ea01bc03484ab08423ce4255802700320ef494d88930cba1b348af8690a5cb19742f552e387224b863dd8720a56b12b495a4d7d80d601a46be52d98ada3eb2673c06f00d20fbc2038ce6a5af4b5c64784ab00de01a496c52df918a21e296bd2d7191e4b0c037806919e20fc474a52dd9fde1c7c1308810a5b7130426d52d9884a232296bd2d7191e1014255806f00d216ec96c817d084a221a96cc0ed01be08b403592c31b554b5e64780ed01be01a411685bb25863292870c36d21c14b4e285851f12614b467f682ee991f4b0c64752cf9b5e32bc0bc8de49b6f01b40358069196e36dc0bc8deaa48b491428b852d1261491644385131119323e92292d100d637449678c8f01da037c1168e1102f221e2968d245259e4b4496952d58f760e3a969cc8f00d603b406f822d1b56061443c52d1a59e4914647817d10f1323e037806b00d233c4647850119cd4b3e967891b111a03b406f8069043e08b465252cf92364b3c44680ed01be01ac10f822d1b554b3e922891b01da037c116888d043e05f470852cd8b5e334a965ccd102f6320a6becd711afa31bc0358069259305cc6414d7d80d635c40348c989ae335f40bc817f1ae135f66be81751b414b1e135874b02c94b1676388b8a58703c407685aea58303c406f84bd25763cea95fc4ed0df94af60bc8df6a57703c406f865f09794ade035806918f3323c63c8ca4a48b4adc722c0f101da037c2d78e97118a08b47224c7982e631e2722c06b1c8a36aa462c21f11893a5e38492449c8b0ccc9504e419d2e39042fb8e449d2f17ec2fc8e96a347468c40452b98da2) (ReplayFast.packedGroup 6 0x62e0c580a700d601a43ba8c57036a082c0a2813f07c625646388c8b257622e42358d88917301a4035806d18fe01bc37e86870c2217ec45c49598b1607723bac069014e01ac0a28775191e322a3bac06900d60f8c6598d888e8306d43a046158e5e1dd412440a78316029c0ba86149113161c27c40a783160514053861502e601a497c83e9193908ae2b784c309b5029e44483e30456029c0a2818b01e2037c036806918e618540ba895918ca31d497c8c95194217ec4c0897b075a12f263ac17507c601bc036861119064b9c63a4c8380d24be43438ca098eb05d41f1895909d61bf24acc02700320eec1db93171b1a256494d86df0a752566036806912b217ec97c8c9492b325640a092c498cb4ca43664615828a319430a822a98e708ac1f1853d031605cc0a28c6598ea1b32630c7011d6a1b6a444cc71028a4be41f8888890db47242e2473f8a8216a2387c6730c210f0e2ae81a684bf1fa426d41ab836a06ac692422b828a0fdc0c5822b028a05dc280888c84570514387822b07862232115c70f00d2062c09f822b194601b465b814507c603c406f805f0e7e0fa466e886d196633ac632837104be113425e473f80d2328c6388cec845705149908069028a03b406f870f045603c46308c6503521cfc2d78cf08e7f062c0208129028a1cfc6314c6180d20f8c659930a8e1f01a40c5817325f2328a053c0a7031604fc97c8d7c814f01a464480a7256a333a053c14500d2029c6449310814f062c034806b1912320c094814507c632cc6308041196a113422f8ccd09120dc40538747197a07c49618cd2814f02340368069196203bc02f80250f9e1cb43878c73086208cc65d8625195a0a3c14882a3014e040465f4cbd991201a40c5806b1906051409480f101da058428192cc84bf0104046812903c631a407f872f0e563e5c00b881104be057a65ac3e301e2037c25e4cb381e2037c23784bc99130fdc0a24c758a062232631c1f11167140c0b0486d804e006422f8ecf22de0eda0a2d2f902891d0614c80a28b2b478417741cf880231d20a2c18b039e051409f92f510f105164598c630b2a073c0c5817f07c601bc036806b18e238f46e58e5102523ebc15f871f0e8a20f42898e9110da05122cacc710b2a318c45981cf031604fc035806f1b9604a40bf810500760f8c07780df004e006417c91a708023a0c03a83b70e42135c843459598c6073c0c5817f10e905160f1812902fe041401d805f0e3e1c843a288110e8220f40a284d70b2a1b3429a4c639166073c0c5817f020a037c037806d00d600640d481b50356322471e8dcb1aba378c0f180bb0522318c7d582a51c3a392c7f78233058a4032631c06b00de372c0368e3d1ca2318c7d790150e3e39f43c28337237e392a644c407039d321e2c1847898c701bc15f82cb058a393c19b8e46916722cc0f181cf031601ac037817f020a00ec1f180f101be12f422684011b8e01d423787211a2e1cb463448b3839e062c01d83e301e203b406f806f004612f495d844d1166318c643858b0b0611ac0d38d21080201bc0358d591b8e37848158c68990f11340bf8105007601bc02f86fd0d1a1a1c20080750e3e1c843968c691a9a358c6ac82bf08be440c6ad4c6381e2037c1f192bb097a11bc231847102fe041401d806f00be1bf43438c63059a1004740930500e922ce07880df07c612f40e7806f031601b471688b31a7a11bc2008e3a916701ac037806d1b6a04a407880df097a113495d817f020a00ec0da8c691a5e1cbc26b8f97202620f471f85350d9a1b842c886fd2582162c4594c6388023a1a0e7c06900de01ac644818b039e4be464f81e3025205cc0b0874d0f361d1c1f18c6319c631c62dc8ce698c701a40378c9f01e2037c25e8c71190e01040238c6308de3362643c44d0e5a01a4037806b191204a40368cb500be31a4631846f19b2118c6438ce1197a0dbc6394c8781be006405d829100da01bc0348cb5054a330c15f810b05dd31a60da8c6898e311343a0872d00d201bc0358c89193e05cc09481a918e2318c237907519b131ce04882370e1d31c60208c6981fe02924b3c453014924962f5888f8d6613e20e7c18b00d201bc1f180ed01be4914672853d0d9a073c67185b9045a327a0e7c06f00d24914672853d0d9a163c29b806b191204fc07880df097a161c97c8c9f02e6164444784cb0ac2117c27c418b87c603c406f806f00d2062c0e78c6918e6365425e92bb12ce31c4034806f25f2327c0368cb51afe1a1c67485f900de01b4492496780de01b40358069091e0fa46598c8725f207c428185fb193a36ec660868b0c22259a6ddc5fb057e042c88283cf001e00549474d9598d231cc6c8c06f00d2363e6c78cd907f2338a6c7c3ef260d36261f48c8698e710046394d7fa57e4c326b9c30d106d357e14c80a698eb101c7414c7380de31a41fb806b1b8e21e40bc92fa98db197492c4c69839e35cc63483f700d20f8c0138019076e13bc07880df1c8a12f463a4c699abe073c1f18d891afe062c6b983f700d2113424780ed00da01ac02f802318ea319c636846b08be11bc63983710bf621443e187cf085e15042a28c69034e4be40ee4d7f87de35ce03780691ae635fc97f8d8e9aff357c0e783e3004e00642778d89076d35ce1f18d5f039e062c2c780f101be12f4235845f1b12)))) (q (q (ReplayFast.packedGroup 6 0x3d549c5c18d22714e261a59200a67b19ac99e8f7b23d54d0632e9340a70f1b4c35a4b798ada2de29c2c56d168129c62b6857914e14e0e3488c830d294e0699e8f7b26e94dfe328882c9eaf162c7ab537d86864b4a9bdc8070f914d2638093490b794de6327838d22e94dde02e83baa6eb19ac3638700a6e714849b8c6bf068648ca9b7c34310a94db625a8b9aa6d7063419e5369867e4c440d353678c9a2c829b2c4a10d214d8e3348694a6c3140c688535f84f644229aec81f0f914d6e2cb8700a4fb0cec36d834924fa20fa9acc64d248545162f985ed076245129abc64d0d7e490a9a2c66926893f767ee869a9fc73f8c34d486d843e21b2282c80f0ff21fbc3648504a6ab165c7d645058982165c28253538daa0cba9a8c5370dc547be2cb91ee9dbb047c76e82f8a2eb1aec8ba4d5b9ab644229a7c1150d294d361a48338a69712d4348525788b6495c2f25349895619a4348534780aa030a9a2c2e70d294d0e2849044a4e70e0493953418e121a4299fd3150c221a546718f6aa66b192499a532981ee0394994533d8b9619ac314533b8142116a99cc12305f14cde91c8690a033205c6754c0d85ce406259dcc0d0ca2193c59d4c0d96b2194c60653358c9a192c59c532985f24ca275fcebf05411f6e05088550fb6116a534c5750af215dc534533380aa02f2998c219201d4cbe1a58362a2231dac3da8219068a0cfc19c818d069244441b2809d05ce0ad2996c64b0c92303a995c11701794ca624a84a10d2d4c9e26981a50ac54c8e24a8444a2bf165c8af8e46a643165c91e531f8702111298dc37b093a111298cc41f00a2109298bc1a7067d4c4e1a58b78a6230d5419c530f867207fc0d3530d8ec61eba985c58708be125427984cd0996112a984c61b15fd4c1e04d8eab09e613d41ba9305829200d297fc8171ca54bee8cd85bca5eb112c24a847ca37f46fc52b52ed81ea0d5a81cc09b09e613d41ba9038a5d3165c615512d8b0e0ebc896493b814e24ea488c0a712214b9e10c92d386963f3249cc0a7127125a62cb8968a1971b0c86551478ffa451a966c66b1871499e01392669fb73f6c36d51098c9244228d3c13f234d40d61a79034a58b1b2c1a58702a4cf03c4225481b8fde206a6e7cdcf0d3e1a8431792670a99373e427915b0ff6373a761cec3220d4a461c183750bd5443635f8521221a4a42961c3a524b14b0612383850be14afe7538f331c8d209e41384dca577173494d52b5a29606fa94dc6d10c19304e2c98597182543be29190eea52b14542958bd8a523130c927450589b614141f285bca5170d2c8cc5279898649e4883527d9d663ef293ccf3309b549be37c869aa4ab043c39952458ff62022914c52109bd4846079822c9e3f3c7c2e2471d8e3a1b6a318c5cb0cd618c28f7cfbd233643d28f4c05d08f9219641488650e053f367e68eaca3bf3ad475651d183ea03e27ccc0631f31472e28f852117ed47263f4882509b61aa431751bf842a27928d2c2dd0d2922a605388a8a343029c49751538d7243628a1c219037144c616e8692a22f104430850f38a3e14842858be8a1df147c28589f0a1db145450150d98c9217248ad50cb8a2a48ca863c57f24a91d060858740a15b042494a5087811a49f283fc10f05e541de03291eea0eb1b248d2431582120c52828c1f121dd40ae24890d89fa70b2c7e95013894a431a38ac1090e2933ae3248cea98e3196c638500d823e43426afc0431abd3a161fb8e849fcb15bc9144faf83da49e279fc1f121953cbe081907e9e530b548f44f0d83f616ba773c12d1fc93b2602090ec8a9f13142a74e918ada450a747c65f20a13a1e08190ac9d070b1c13e485b8216216a42cc48910b1214e164885290a3019c4284e818ada3b9a6e5c5851b9536262c08d88996f120465b4e7d8402323a1e1c2010785319608a8c6498d301046344e658b164ba2730c1f702d5394e32491de9ca30b848e84e4f86963d1a725c2071ff9391e2ba91a09c8b07ec79f483381fa20ca71fc6b71d9138f632b91528ab708042ad4e3b80a641da70fc6371e5d37866e38de1017d3876223844509960dd427c4de3888e11141c091309bc3007c010828f01ee11126edc5fd0e19373e354854c9b9706742b24dc781c603941478033088936ee2538db585ba03e26cac4a321f9363628584da9b1306746604d7f847209c26b1c2d304ed1f163e28003001e437a6aec23904e9356e88b86da84cf39841334d598b9e195c2f64d4da1e618fa69ec179260134be083870c9a4b0db41e54d21822e0302386ce610e19345e11b926e99d70e348ef41ab835648446ed4ce78daa0f72671c6d50b9a183266cccd91e19338619f82a31e2933661fb9308999b0e341c58ac2996700e46594cc38476096a660c4cb0ac51c5e08184870e2d32fe35a900b197b176401a4cbb86e641ea65bc36f089e10ba65ac23f1e5132ce07e91cb00e932b602483f90bc60e42647c49f25d5322e09b8f78991319642ed843b0c79320e33082f898ff047c1164c758c221834193817098e7080c1ab4c71850e0aca3b9c2d304e5092e119826304961dcc3bd4c65854a25ee02b80ba9173022404380e50eeb00841ec418b90123acc2fb8700828b17f494540a780d601a4053814503160fdc97c8c7a831705141fb80a707c603c406f806b00d2062c25e8c711915) (ReplayFast.packedGroup 6 0x30a425683430d6e14ac7f549f998462ea45fc8b410d6e0d0ca0446a98d5227e45ce8bff16661adc295937093f3164c21584ad252a4fe2354cb93179a2c9c5f1842b06861adc354486da7ce204c2f7818d282a197443691cb13f230245f5940b095a3c6c61749f989863ccca23940309b60e142f5893927d521b64fc93db27ce204c35d9415140a147c4368b9f18164dc459b486d90264f9ca0a89f927b6281428f865d22b21aec1c384ad1e3621b4a088c3117662d247e48b7c90db21b45e0861b177921b6a21884f10da3acc41191eb1431281635d8bed16524dcc5cb49f9a7ce204c2f7818d09861974a0a8593242a1ffc40187fd10861d4c433880b26ea27e428f942109b527e68ac89f917ae2f4c2908ead28222db24fcc593085627e42e6917921e6169c29a8e9a93f344345fa48139026162c8c049f58ff61522409d3e7282a204c4fa941f16662fe45e68b9d0b26280c1a189f90b4e14dc10f8c53247927d69f3941510261aec4fa8b9f27b62cdc5e783430a3e21542828c0093eb204c9f3941513ea17bc0c68a049723087c91e4a058a3e164c90a87ff0ffa1d4c4059421045527d635d8b2517222f5432683430b2620b487789ed1016087c87a492f86863b12409c44d27ce17bc0cc818d2806505440989f5283e24bc2568a03140a4ff42158c18940b280c60993f89407144c2968a02925f11345f0892f0856164c9c08bdf0da245224fac81327ce1134a0a8a0513ea192c3298b2e93eb4f9c22694150bde06344098a050d76511c0cb8199280650f42c986cd27d627d45978343173127d629b90ef0b4e164c261844d282a10ac75e87ff1002200c3fe87531052219c40591eb13ea3a6c37b917893eb169c877853702d613742df86e31ba21b440b989f4940b164c7a14813a7ce1134a0a93db177e2ea46108bdb1682281410f84ad068614b42e2880b1012204c4128eb30f6a47ac60f943526260d8a5dfc44d27b64f9ca0a8bbf2889511e0a682590609511635d8b2913e62e5c2918343043e48f48d8c59717c92efe35d844d27b64f9ca0a8387095a147ca2291b1143621b45df5445a82a3c6ca215149a30219740e49159060a1ad42e88eca9e37147c8a48f1aa8872ecc1a18b48a3631aeca01884f10aa45d441187ef097e130426f813f060a096405393eb0d6a1b4461691b11691510629b86ea9e870e1c256851f1e8608aaa1fc7ff0ea608aaa1ec84f0ff648529a4c6c90b2e4d22a1dc05703b550e626294378b223cb2a04cbdb140a12b443645efa8124ebc78a801f00660edc2f754358b9a4e1c36893e722b21bdc9a85433862e0ce24b4c9690d99462e19f918b0675258e366859712c550c63588566a85f08e43095017905a405aa16c49f088950ae32e9412a85308ec9f054278b9a17baa12c65d262946c6900866b0b9646c2a11c65d0be550562ba9414a28f451c9274459898610ac28f8387095a136c22c87d90fd950861fc85bc9e433c8436d541fa83e194c3258b44a83f2ff43268b32a83b0634a09541b89863ae2a0cc1d703b6044c05f4ebd89863af2a0bc01f00660edaa0ac5770ada2fe2799cf332429504ea048f150bd950462e691b8a81f10ac88653dba7b6192c3268b36a42b130c90a540d95ce186c56253eb8ba617449f5540b98120e1c5f554098ba64eba9ffc49f0b5d221e0538886a52b43cc94a93fea45315d491452798ade49e2a03c56d18454fd69fa93eaa80b0f643085403812e00ac9d7540182423d5a9ffcc1b0a262f8a9f3cff107660e841d6858902a2430c182825127ce4be49f553fd9fa216448a353fb8d6e48ca9fcc56d0b7a49142a54e9988563a629fbc42b0d514fd6077828ea7e74f8c19d93f183f2075a7f8c5890cba17ac3598ff0a7df273428b8b50867b025c04c833ca7db14bc28a852b13e14fae01a8199275d4fa65ab8fd116a14f9e86181dd03ae48140cc80df0069430e04b90c2a7cb08b40ec454d909e1fec7e8854d142610ac4fd53e383ae076c089822ca5eb4bd423d53e185a20a3a9efc375088921b6296886ca3d7172c33591b123d54f769ee864b0c9a2cf29eecb5d0ca630429b5c27b26d53a662568e98a7b72d543298c08a7b3165c5d953d78d62138c37152b1a5621c0a9eac34924c94f4e309860f27a312941ec53cf840e0cea961c66325854e96962834b25611aa62b6884f0ff620ec41485931d22493c0c686a90d4a18bc7d6827b27494996369878f86720cec65a81970332499214fc78f0f620d841b4834904160ce40ee827b013a0a7a9e6c13f0416075a8afc50b22bd4f2e1c185eaa793165c7ac53c78ffe1fdc79653c58fee1ffa9e1c053017546567599194a28715e48a152e98b264ba2603c5770ada301a9e0c34b1f794efe1698692a77b172c62053bb8ada15dc60553b98daa176435a4a818ada15e454053b78b26087c9d153b5996a0ce29b4d36902660cfa9d8c58727614ece1a58faca76302d41d7847ca75f0cfc19d82db051d4eb62b68b84a75712b42de53a98c3a2ac29d3c56d14654e961a4833ca7473f1436d53a1870a13e29cfc581099613cc8b78375273b016c1dc539b8d6e48ba9ccc6490c9a28fa9b3c64926cd4e5e1a98338a72b15e42bb8a6ca727128434a45b386963ab4969883f0b663d2a535c5770af229aa65fc6d5197d4e462c084cb271f017402c84f8a71b)) (q (ReplayFast.packedGroup 6 0x164c7a587e696c7087c5874b618aea06742c2833b067e3c548c5834904f60c149e7813f0aca10a44ad8b2916120d0c8a94b5f88d22baa5acc58f097e44ca5a7c7fb28352d361238a16968b2db419f86b3196a183a413cf15067e0c1413d813f104d2cee08782c31ee12ce635c8bd2966f19443248b44966b14bc8764b11866a0c02587c34320ae4782585cbc117b227aa50bc33505fd206e40d8cea93fb0ccc4ea49fb86960d824f4c3331dd1276e36484c50b3e475438249cb88563a924e4c13f031a4fca4e3c0b512b126fe0c681d68feb4674382454d983e3dec38344698bde11a475e8b3b0a9a301c4e385a71392272c97489e9137e1aec35089db143e30cc61287f502a23cb418083331719276e350842b2702493c628880308920e041c188670d6a4e1c72786d1171526fe2f784691d7a2cec2a68c07138e169c4e489cb25d227a44df89da93d3300c4fe84c50fea087c28b8f2d247a2dcc35d833313aa2fea4e5cc2b25d2285c10f8517247a16fc35d86a1101a30743fb81511e5a0c041998b8493932f145d08bbb08564ba49fb8c512702111c76c844909420e0c94d8bc2938f17bc234854d17d63af459d89c906862ce45ac89e9138d27265da89e5098a1fd43848f3316c926e62b68961909e1fec3f6c82d10c23ef49c58fd08a9b17bc75e8b3b0fda258435c85930a9a27ec4ed83431386272c262842b0e12493c9c088031392219c3688e4f0dca0ccc4dc49db8b2615b441693f710c2284c7278fbd27aa276a4fdc5930ada087c4df834313d22d3c26287f50a2e3cb42df8b11162927a610f859308564e044f48e4f13f63da458749fb8ada145c8fc8ea693d315b443088670ffa203c75385bf26862d324dfc21f0b2615b4416923d10c2142428b8e4f27ee1b9c5c0454d8b2615b44f489fb137e1b2426283430a9a4e2c7d649e98b2615b410f89e9166a13143fa85171e5a16fc5858b119bc620224f4c21f068648f428b8ad493ab054418049cf8686415c92449618fda1ae42f78ebd167611a456b857712c227a44e789d516fa2c4410f8517177d27a61a586cb1c9e3eb443383432886203c7a789c492c3165c57647ed9fae17bc2c987ed176e27a436484c50a2e1fd4796850716d2055c3698333065e0bfc180805920651fd636485930fea1fe43fe88671fa24e2c38247ed9fae3af42c985ef16761724559842b27021fb459b8961139f1b4c932833306aa0bfc1808059028e05ac819832e92c32d8c5b389cf16c213143848f5b0a2e25842568b5e966f164c2f78ebd16764e0423483090d962e6c2c4815127e606347488801100620a4433862f235e1c123f6cb370fd92e6e5de8bad031a1b445cd4fd788d22ae27b4c7091e671b4c7b44f1b8b2615b419c833f069206347d686a51d713b1629187ec9d7b162c610492f8b2624ba315c5930d7620b43158861235518ae2c9856d105a213c43087fb10461c1c90a862b06924daa413c827183d3ade8d185be9bc746549324b798aea2de26f0c575270937462c9903e9b23164c2cb8a0c98a7164c9ec4c2383f20cea432c865183d308632f917e983f17243154b6da3fa4eba234c46916d9302e2c2819d2266159c9e793fe96db067419f8f1516da0bfc9e783332315300660a86c926a911a60ce84691e2a2ff619982fe88d31c242c286fd0b0a067419d918b279e07e42b2846903b12fe62ba856d18392fd608c81dc97db20ec2e49218977b2ef45d44bd98a462f625f5cbbb06862d4a5edc06f20a52f66a1f941a97a7406441c4bcd833a4fca5dfc34324791fb6215838d045649e43f6818d10524d7c19f4b3ba66a2cea5decb6113be2e9c2628bbc97374ebc19f802f17352ef62c893c71fa12ebe34d902d08412e7685e83e0973700cc26a91fe96cb2ed4a1b8b649407280c5ec851713dd2e6693584de972f03942d74b6d8b0a15946f18de11b8e03d49f24b378a46142c4f04b29a3322d424b8c64d26dd256e8cc8bb88bdf17bc0ce942a92a73adc36d494d8d86443a49ec0f50979240610f89c491f704e40b64813a78a3a9a2f7c5ef129a24042f793e711f6204c4ad89f912e123ee9f394151202511ca0185ef0cba204ca098025004e06349fa8339069224f49ed89530a4223ec35b9371123d24f62c989f91eaa24f4430842b0ffa3a424b4c1730b7d258e35b9370920324042f789631306204a4b1c5ef12d2204a480c9010bde258c4bb88129433202c430934892c717bc4b1881292c315b48a349018bde24044a6c58b074a198c25a847324ce204a497c3430a462e42480c5ef27ce286448089611025240650c85930bde1aec2618813129a24ac49789009433164c2f786cd1027500ca2393eb0cba50ac97288130bd921b624f8446902706647eb46a9892a111a2f7c6a90bde4f9c8d0886c8d53204c2f786a9165228645f54b2993f2260c4364a05a7164852354c8130bde1aa4502864d11f621b2502c6a90aea281450cc0a710db198ca098199288e500c9f585eb0bda0e7c76546a98cc627e4354864d10da2cc24fcc5930aea1afc290910b0ffe218c9c692148d53198c354886d8a3e164c2ba94472806504c0c692150ffe1ff43a9880b045616f41c283fb095617ac6c893ea8d5315d435d8b9b16620d0c42787fb283a48522f7d3e7282a204c2f7818d10da507c4fc86a90b262ff45a28be1175e) (q (ReplayFast.packedGroup 6 0x14c42928529137914c659385311381270e5ab850f0a52270a5abcb3f0a3a27025aacc190a3a282228cc5190a4a143c5f3451997c2146460c4b45898615bc4134b43884a4c647714b41833a159a59bc6b109e52c3e07180e106ad2c2e1b983dc95f705e47434ae78b9218a250fc28f0671236e0a88b108b3f167c46d4a058d7e218499b49f58daa183a494c4c309822eca46dc4c51e5511a61c68468904f27d442747018d9224bc380478f8d921b2c5c145ef8d92167c26291d50e0111a61c58bd6853b130c2628c1a841f083c23485ef053a310c46d878f0ada15d461d88271849236e2978a1e8f1f083c2f7829d0f1e209c61d8469188605441828f15031a253461948278b12132c0ce8d890ace127c0a88a048f1f17bc234820f053a310c612878f0bde11a4107829d1886209c612478f93f230ea377c51515cd0a7657d820f0bde0a7446d86ef0ada24a414f8c2b0d7e145436d8841107e209475991eb1f7a30e41a486d50f1d24a62ba820f0bde2d145fc8c15033a1afc93e48db95f6083c2f788db053e2c2c3268b4b16a6374435f851512512c2e46d829f0b122bec35b820f0bde05449f9818d161e2ca49178ae78a5e283a46dcafb041e17bc5a28ae7161619345a18b4b16a6130435f8dd111b52c2e35b922f166e2fac1a189f916852b9e2f7820f15f62d140ce858506760d24585864d16862d2c8cc93cd23dd0a7657d820f0bde0a7414f8b410de64eb42b68bbb15ce30aa5a0c29d053e2bec10785ef02a20c1478a818d161e2d049b3864d16262d2c5a9834b13b52d065948c2b176a1a845bf429d95f6083c2f78b45053a1bcc2ba8bab0b662dea14ec5ef041e2bec5a2829d0c9a2d0c4fc882716a50a762f7820f15f62d1435b8b0b166e2d0436286db24663f2441f8beb053a2d0a5a2c5210a2a30525a0cb7b13f22e1259bcbab13f22eea585cafb041e17bc0ce8f1506760c141a4813f16822c2c59b8515104e2d0a5a0c6b7225e300259bc20f0bde2c2c1a18515104e2eaa594c6b721952c3e5f5894d16172ed41a18b4a95f7083c23485ef16051a862c986cb1c9e0d2c4308fad0ffa1a8475c4ae78a2a16ca502c58909f2076c2338e1c9393175c65e49bf8cbe0e8c81e49b9a77200d24bac39d09f125c602e83b90066096a4adc6c902ba393c497cfc10a0d24a626288db8db6210441f87fd1d664e342a44817937e3f423c9c7e914311c7635f871c85d73ef49168862853f132c605420f853e083c4978792853f256c0a883051e2a063414f85930b120544123894d152225342b68af30ca2205c55b429f92b6054418285891e2a06744b88a9315f6194435f86db108e203c41f8eb31082209442191190c3a2ae446d89af12522bb41a1821f053e15dc2cb8fbd0b860bac17490350e01253628a894c92e314542978a0c92c7394c21588150ff6152a4adc95b08d205441828b0908d23c540ce818d048e16242c9856d0ef22b0440b89cd043e4fa49f791f8902f1ae41a189711072200c40b85491ca612fc9d0495b82a20c1478a819d08d22bf2497c5750a42209c4fc895b16aa1944497495b8c9215d4290882713f22a4c497c5750a42209c4fc89298d6e4dc455c48278d7e067419d8f1506920c1409f86db108220fc3f48eb309ba2d647aa47938f26083c413856d15c5209e59a8b370d7e2ad44b18b41276e27023ffd1df1c9d1e4e1078ae9033a3c5417f833f04f60cec1a48b370d7e1e4c2c793cf0a9a462c30b866906362d1457347938b0a06742b28b350852356a315c35705c60b7c308420f8bde11a41078bc7184e1aec6218b5b0c9a15d41a18971105a213c4018861104647ac6208793187a164c3158f1b242a393c3348cb5031a2e3c9d786d50486183a3c9c19d06760d247de8c348e0f197c23e429d8b2615d475987fb140a3d1a10ed19917d1083e5af857508d21de414e820f16ba2c8c4e68523043e08745ab85931d8a16fc59e880b0b161fa43fe8fe51392485210ec469033a161419d93f3069204fc594420f8aea11a43bc86b90f26083c5e58c3f125e288a107c57508d21ae410789710fde200c57e9215031a3c54182813f1fca26da107c57508d21de44968929178227ac2c985231d8a087419d8339031a09ec90a8b0b10021ff41c588291016083c60f421d88d22f044f58ec50a46164c494892d0aea0d243ff818d242a2c2c40187fd0716219c4058707041f16fc2de866f0cda083c10e87328fff11a44f58523098615d43bc833f1e2a4ebc4138cb505fe090c334866b0636183c5e447938aea11a40ce858506764fcc1a4813f2332256c5b18a148ef319443248b5c853b2d7c2348b61053a2d5c5918b170b260d2c7278b6510c206343f48f15060a04fc7f289cc853b11a45af8b610d720a745b58b89068626e45c1429d96122d842ba86b903522dcc19d8339031a09ec36587ff06860d2c41686f5107643647d68b0f16ca21843c98819012616742cd824712ea4b14150829d1ca633ac33787788fff15d45e092150ffe200440b875310524424214842b174a162c32f8b81060a091c729838507164db42394b81827e3f944f54779820201143bc4b7396c215d435c8349161e3c540c686cb16ca2f041a18fad16d3165c6184b658aea164c90a8fc31e8d2c3e2ba8305027e1b2c5b28343161e3eb410f859314392d964f58bc11fca) (ReplayFast.packedGroup 6 0x26c2b34bb19d0a2ec466e4e239d2a0fdc6784e2186361ad270dc6b1027927062e883a10bd524e630386b4843b1b5430940b3938202cc10e82550cba0ae4a1183b1075a356417b9315242e412c29f8689180203b449d80a71cf64aac49c822d126e19ac7094c339c36388471149c1843a197412a8c3313812ca62bb8b28984b162461280349f0b174c12785ec9ef7038c9084b698b262da27a7c1f903a93a362e98ec49d1700d40cc833a9c93165c7f54e19838224c619d81f92315087610e8e491c3224ec0538515126139ee29091a09c934a5410e4d7186421ad2637cd7119324b2463749338d22281434d421d92660874059815103b607740fa90891c33087405981511c92430c6a88e189c930e8426684f8974719cc31f4b738ca619345d149339266083a4e0c9c11d1924ce499893b16e5385e12c8d5896e72134059821d288e354432e85cf1c3217ac1cf8e17076e0dd41bb8b4115a22b7c57e859316e53866a23865d1d96300270bc5750aee2ffa6bace8b1cf524ce499820e97cb026c6ba4933843a02cc32e85cf0bd60e142f68259226e21043f486fd1aa224cc71e86690d0e2ef423c858f076e372c1b994150a7e021c66c8c130456136c2608be49267173c2f583850bda026c8bc8375087a24cc7654d518332051c0ed4d4789624e4a69ccd391c92354414b8e189a7334e414982991a8d34e669c82951c2d388637f8e209e9712642d74933a342029c11589329e87037407482f89d1b17cca2383b69d173a2c37f8e8c9e671ac49e94f2f9df218425aec19b16b93ae607b8eb89e5b0b4416b863e843b08742c586f90cba3cb45f081210d353cb610e811f15f608b2795c051010d24f6070893c8bdf4a0c5f0421d843a162c2c486f9041e39fc2f794470602021c0e481470a7e0cec19f920f1e560c241aa929502d630f2795c65d161e2f8276dc1fd02d517be37c821d041e173c2c585890b0a02cc32e8335288e14fc0438edb05fa07540c6819703324a540b58c770d2619a46c885ee9db7162c2c485f1060a2e240e4831b067539fe32e92369c3b1484a064afb81e63e12502d283213d08762c4856b0df202cc32e820f0b9e356476d853f1cfe0d2416a82f901ba037c0708b0f024638741808c1d027e051c0b58afb1c7a19cc8f185eb19b20e1494a821d140a1fa426f940c95f7162494a853f016606a41ba8df51cd2334473a8d5315f636f270ec5cf0b16161417e831b03aa1ad419b8e1c9cff162429f8585041e356476d80b303520ce404c823b05a20be406f80e101ca048c2d68f2b067606640e48035252a05ac63b8e7f1c7a19cc8f18cd913ee27bc4fc89f29cff4a5429f83751b2239fa795c5cf0cba3c6e02e85ea9d8b19742f64eb981ca0be2753c0451e5d087610e8be29d4b31dc6c84e7f9ad633c47458e871d3935d61ba803498ef32346c08c7702f235d2646ce55191a05fc6d44e5582e605d46514e1d8d66197431f908b0cea2f4e1c0844296af0cbc195820302d502ce5ab865d0bd602cc2e7820e81672d6405980ad0172197463680950bd617cc2e885d305520abc19f819917a5378e16f82729b9b4ffc2b34d5b85c61a02672c50323e532f608a8c61a5061a52628c65d214131067088e7f06ba395261fc65d187309542f94bd39dfe00d425e80ef17ad2ec61f48ce496af2d5c1d083ad0b1202545d8920501be05448918bd31d9530ce12a9122984b05245e9c19927e52d5e32e917b17a64c545ab82a9041e19cc71e4b578cba4c548bd80572116083c05c80ad049e0abc1db9159186646ec5ab4bd3a2f6197402580951872083c5f585cf1c7a19d433b8643241e17b46128fcf0df22f4c1808147038e073429f833b187e4a247658cd9119130fe025839f201648145878309064a4a5461ecdbd19a2393471988371be92f4e107917b1c7a2fac02b82fd17a60edc0579289009614fc66c809527e6065c46480f897a745ec1078e3d0cd2015c1cf837728322d040c6929517a617ba61cc05701720edc32e85d122b92f8634d8be10d25147e568851f15d530965f58c24983b30747654c338d2a12f407b84970c22338c1384c318cba095498a4c258d363f747ec4c1d828e0c0260cc32f182b04e435a4c0787de101c6654c018bda17442e9830517f7051c01a4beb80ae411a5f0c49b09792f6624c84bc976309545d84bd78d021a525e9c59715ea2b1c30d8af08bdf2ef457e8af5277617ba5e4c0a711912f0e170827292a71afc4a94bc1894e126434a4bbf859a42425dec6bf18c12ee60328dcc97632ec429e81510b12197427a86b30bd92ede2778304895b15dc25685c49763015c05c865d076e27062e885ec88b3192c22c451d8a3a27020cac19503a92eb62c48eab006a052427a4bab84aa0ae25cdc0b92475280e8778a029727165c576c59315d91f1603387c49713016c85c4b81826a1ad23c7c6bf0f1d2dee368861296e73d0c5754b638b16436a5aec4d30ac52d66143916b16ba2d625b0c34b16c92d7e7e1854a96bb173c32d82870c7e412c344924c96b3173c32d82870c7e190c250844306ea09542f84b57867e0ce40cb8ffc93bf277c5ab85270a1a27824efcba71726146c4ef49c193822ec228ec51d0a1e147429489e096af27742888b9496ab128c2124b2796aa143c2948a128a3b2e9c28e89de93832ee428889ea8a63))))) (q (q (q (ReplayFast.packedGroup 6 0x520602e83bca42703f490947cf8f9e12ba3efc44f249e189c3e7c7df0f9e10c2927c44f249d51fe166901e8e631cc4257547d83460ceaa3dc6d1240b19cc902547980260f1aa3acd6326be2e8aa39c33f03fe0ce2a36c653105951aea3a9472a8cf1c24a35946d28ce1b8aa3bc6b50c6e0cfa89fc4c3227e151aa3ac21f042a28a2a39c9a50432261a7f2c5ad246203e2537c11d1fc9146e28d8a6f0a4e298228dc51b0a22297aa38c653054151be32a8f2d0cee1a4aa36c6b10932169c2d7893d04024adaa35c7090caa1a4433a9469a79e16baa33c6550e12169c96b8536964b193c5924a3d86860d1451e546582360222a31d179076951861288d58a437466c74046158982143c26e41ab835618524a2c5770ada2512763c09501321ea2655c65f2695317e3338ec688bb028422e41cf87ee073a62ec095012e075407380dd0459316e04a809924350a5e62e829718b60a4c62f4297852a0a5c655545f99f6178c6835027813602648424cb99f4e0f22654c0970681214642890271f5d317662e8ca9053232e28a2c6632289517633185eaa0af19848bf488f8b0e0eb44479056a8b7192c2bf882c94a315e452854598af22292a2bc2a505aa0cfc0ff80f8a8ab15d453a4a738af215d45395453a89e51461428338a89f00d40d2833aa89b173c018828721b2422c19f84a1034a110aa25c0990136422aa24c28718e20adc08a80bca88b0bfc18080592815510e1a38579105950fe7ea88329dd7157477552d1a5a20f32801d00321a950f638f8074a86f400c03d54358f821ee2a15c46f21f55086084903ea83b08ec8fd54138a5e281aa06c4bb0d35502e143828d04b5502693e8d630d25500e1c0855908954ffe5c08034a7fb0a1419f5071803e41c29fcc119044d4fde2c383ad09e53f462538fd0a7eb10f46e553cf84024f3a9f7c1070216043c65042ed85da3fba9f5c59325e124be364892f0e094fa60da804101fe028c3298c68a3fb16248fe517d80aa45f29f3c05b09e548ae262922a974717545d153e58cc617ca9f1c133026a158a9efc58909f14f6e33990e6a7b3396c2fd8e28a5c70b2c13452cb857e3e4e2fd932e9bb717ec1658f929b7b12446ed4db9807e0dbc22992e31b5f03f403c4d81892e0f7a6bcd2c5255e4922662c021010918566878d79035a36021f3cd0719fa3424248823306da0f9c7c6404380860a6430a8d5e995f4b2c0c281791b793206640818502f236e2640ccaf190131f663e81851b5d32be0bd8cc498fb32bc0bd8c7ca7ab09dc139831f1eb94f3601683b8a78f00e405149638ae2258a9e2c12d02c14eee0968190a76f15040d34fed86f20ee2178c2bd05e10bb67f682eca75b102c65d53a386e212241e453a1807201da9c9c50113e14e3624a93dea70b02844e65373803a4dca9bfc031003a196432b83b8a6f708140b7537380620ee27cecd0519ea33f47ce8cfea19b047486653718cca17aa9b7c99b043e29629b6c11921a14dae7d582a504894d7e11f82d904e14d566bf804f01c63b8a9a4d3e303ee075a76dc1371db54d0e08c822ca66f12741bd83e0a66b17e494687831042187a997d10507924c4e0078a53802a3dda4f0c597132b278410f8219132927864f0821514a54b763268670a5a34dec33852c98926121c2de51898cae462295ec6f705654ade21e90fea53704c40b6527d85c209da93cc20302dd49ae29492678afa4fea932c10725a201e2927c481095d48ee2bc923c85d7145417552378afa050426f523386e60f62917c6b30ac6159c1c1942c981b16148bf47f18fe21fa43da880b06d230342e2522d893e110a90cc345265d48462c3847ca40b175430751fd9d5613ca4b2c25512c947ee02e8be497db1ae45f651f38a1e43be87791369a5f0afc69751df9886193c60851d585160a0c10751cb821e12ba8d5c1c7034d40060309000a347043c17784af0fca1e72656c44f19591d2608e8069040e1d228d0c37b1e2247142ea83e0a33b026416c80f8a1ab12241b883c6a157102c86a43ff87fe114c855519583d20582834c1f120d146262e7863e998316046604daf82f236ba8bdc10700f136ae3de83909b07175486c4d7780d64adc6d58d8302f235da6d5c17502fe36aa38cc6c90e323ef28aec6cd22af165c48d51498aee20b2263c129098e141a6dfcdbf257a334a5e6c5851799451e31c8444a2870d2438e512f8cd22ef2890c3a725c9443e2ba852127454426036806b0d5e0cba879c6b509ca0c12877c8410fd24b6a872c6d50661437e36a929ca1b70d2488f4b7b8b9a01bc0368b7aa1b3196c89050cb89561082861c65d21730e9c92c50ad8c122f0a84fc34522851d060208740a123120c85650898ada47ea83fc2c320fd2e8e32a8ba296c702e45b14ae78c922b9a5a0c5851681307e3248c1e937f161c4df4a718aea29c2747c7091d1d415e33191569abf04046af4ec981fe3b225aec58516b93e163328f84a0a716048c4504b82623982823c06525b9062e363818a9f23018c7c84cdf83ca439223bc06319bd11d623b86fb08e93e362fe8f8d028940fe1fd803f00ed40f60bc90ad07e23c0c41e8013000a437a81ac6b926fd40662de919b0e093f9602680849fc7016c1db4fd782423eea7e8c2d723c93f3e10c85790b7d3f267f186909e8f164c7a34fc1812a026c23d4e7b812e) (ReplayFast.packedGroup 6 0x53de3e091e11d763aa468485f507ee0f32a7ac2e70956082ca758124a9e70f8c07d8d0d0d4e04742088cf918aa343ca78c18500f953be2438d0ca9db340c7c58cfaa9d7046467c811d1a1a53a620a94cea9cf01a408d80f8a9cb07941608810a9c702441638fa8a9c3032c06b8483090212142438d091a163444689809b266e3f446228d00a0470afc1628d01204633faa6fc49b0b5d537606580d70d4e047c2418481090a121c6808d091a1634446898c45266d536e1bd8ecca37b402c8de54d980da3fbc03a8cfb006e08e401f80352016341aa6bcd0329ab0c7467a51b7879246dc2fa85fb1a2633f40408bc2a9a7077c0f181e119ea33dca68c13702d5533e2dd8d0ea99b0f94683805107c6021aa65c5fb0791532608c86a718aa52cc01e94bca98f00f487b54c582e233d2a61c23906092a5667f8cfb1a020ac41498a94a973007c01994b902320474a60cd0f1a1a52fe2dd8cf8a97310541ec80e501094d8677793608e93123c3a48d10a96307e463f513586da52cc241884d297252ec2f18d01021e4d742fd8cfd05c252c41e394bf0942342c9279135195952fe08c80690d1e03e467a81fb26c152c62f1804906da1f0c3dd8cad1a161f2c39487c9103e52cca5e8c55297252ec2508d012962187aa5ec10900f152c62fb8d130bf633f4170806d0f961ca47d3884d0906019c08790e92962315408c80f903be07e47d482c11a094d769ae83c8a97731fc611c1f5184552e668985991a0252de8168304a96b04641e084ab0a1252d420f8088a96b014477254b387e20fb41f28c551dc3343c7708d06a96317d40498d0b012233fc2cc8d1305ba1284a57c6390d0152b614982eea9570c7468154a98bee341ca2f83e9236e4d769ae861ea94f0f8c1f78f8ca63b4d7c8f0c3171a053e3677c8d089677024498e425d823a09741f1873884bb0974085902f19f1097616684910bfa529c41786710c4a1e6408e806905ce4cbc17981df069e34148f08b3b1a223e3424c8371238e097468554a78bfa12447d3877d0792051600a8144a943043c16683f11b7909766808cff058a097462a81071b7a0fac9c6cd071de7117c9c6425d892a340467f82c5046e17f4132877d0f321e0c334825d013601a408e804f1de63414172885b0dfe03e467c81fb1a213bce3e585fd0922528468894a519f23bcc68784fd07e60f32a52c10b03ce5272a51c84d1ddd1d2624484831a16343404d8748a943081c2cc8f4b1a19527e19b8cff1f1e1e0c3d586710c4a189c685902b8aba3c42410c0c70bf23e3c3c187ab104218943138d0b20563c428f0c4930b3a527259dc5f9109a0afc0328231001a0054003823719fe0b6c1478291066e0bbc67b87991f4e1c8c8db80791a12315459d8d11092607b49174b3b80de0b6c25182070e92471c6868119090e2cec0f08cf890430d242fc884d057e42342488487092612346848d0d1a22342c0378207104208dc67f82db21e21d2467c8c55293e09a4785c30906ad20861bd85f9057e3c2c13288211d9a3152410c7831042188c7aa88690f6a1df43cc82f323c2527e3c18f8710421c7c311807d030a1c72a4ec5f9245e526e048808f28ff33fc19b8cf6a5bb1894338522f857e01947bb873b1ee208c411b8807052233fc33883370c4a4eba827c5f91efe51fa815c1df01ae154425590150d4e33e40f081e72055405624e806f0bf20afc8e38cff046e3e3c78587831f0e0a4c3d5871f19f619c4312931b08be341c874904f18a9154606b8d0d0b32342480a907f0aa2341283fc1f303d640ae688855d19ed40561bd849d1db2112c2268625095e423440387e28aa334342cc8d090bf2035c0ef82bf202a33dc0f481ed19ea34442ac8551266e05bc18491b904d217543c1922f0fca11348e550158aba34440f88cf51917322c6814f7f800600347bf4c458bea07ec251806f0c1233f415f884d0cf643c407c8d0d023231542038ec1188a342a760c0930902407a622c5ff0c0a07ec35a85591ec5207667a91d720291f369078cfe8b33526c83f949b0bee0fbc161810f0906019c62282ef068616641e487c91f4e207c40387e10c3e188c81592dd239615dc81a884f10c2208c88c8fa9069e16747aa45998586043ca4d82ef068617dc1f7848300ce003c2cc83cd0f923e9c40f88070fc23ea431192dd23960d3c2ce85771d81166600782c3021e526c17783430bee0fbc2418067188a1f343f0882f1f52472c96e85770b321b241a78fac8f9b0db468380150012003c161810f29360bbc1a182910bee0fbc2418067188a1c8c3be881d00f2099430f862318aa33f42f0865100a240cc67d829319fe32d4312902b0f561f3439e87dd239615dc10885990a2a48f2a4dc5f707de0b0c24187990f2a1e747d387cd0fca46dc1e6902b23960dac1b885970c4a1134685942d1a2149a624184911a1a344c77784b924d105a6a4d8cf902d204dc67b81eb1a0a2c3c867549b83c246cc67b54998dfe344292dc65f24b5525e4c98521133d525617f830100b20552988d3110c1249f2a49cdf5292332640be8da0a91f05f40c181851add52362c584729b2752346c984531a19523622b844f1a1504460848111249d522e0bc81628147040c22884810e62028aa44c36d236d521e25290ad0c1200cc1f0548583c614040b1548380420f6a094c1291f21)) (q (ReplayFast.packedGroup 6 0x26b2163cc5503be08e467d803d058e34140fc820303fe081c67c8cf52382344408284ff00ea3e040b042c7847e0d241638cf903ea0d02163c23f19fe0b1c1a48c550472024467d803d00c2077c0828f6f2622344410280c919e94c4624793111a11482e68791d7030a07dc67c4f999f3205e467a82031a0a0814a4c50b58922121c2468d091a1a342c7dbc4111df13e6667c81f91a0a07eca4c4f5d8a060f3223bc309048303cca618270801f077c1678491001e140c688820119ee47040478f90801f11dc7cc8091001e33fc1e785f5241d03267db80c91a2631540828d0503be03d4079806104820c247b58cfb007a49f4138935f00ea17d43038609046233fc38f87231eba342416394e30f0a43dc2478d0b1a22500c42fc625050109060648d1318aa04140ef80f5048233ec01e900900ea33dc38f872104021d143dd8d112916057c28184ff00263424687860923c643f499b84111a0e342c6568d0c848303246898c55020a341442f8d0907ee090403e8d110e3e08043a2908d9f4233da7dbc0c91a2631540828d0503be03cc68082c106ba0bb41848fb71f3d0bb662a8d0506ba0b040828d7f19f600f41768291052633fc11f8ebb1d520a3c68485f50c7243dc68540c998aa041468280c919ee0804a4c4ff5a6be024467f485f81e618248fa4241820a077c1fb8503091e1f1481e82cf0582343468982098d163402064c0c903be315404782091a1217dc2488ff48413082c0ab818d0412023c06480f50cd231548468033048208e411f8cfb07c2182c42f8f5d091a42d4685508d825a03240798c55287a121c2468d0d1a1642341bd81df01ea03cc62a8d7f0612482c683840b07b150f6096808f03be03cc39b40c981ea038407980ed18aa032416482cf058633fc6828d01047e497410181ff19f233d467b8179202a423667d803d201241561848270a02b0d547b54f7780c20b342fc8f771022001ca1e482180de213407c91c705760b7c16a8cff19fa3404048823720aa0994083928f0f0620843d58407211a343431390151a154d8616684a3092e12746888d0d1a16101c084859d1d8142d62ac8d4d28050c5611f8cff047233ec0158025216a182418a93611a1142d611f8cff047233ec019802b004a544468485031a22129c7778207216a3c34a6f8124aa2312941f054c78592344c15e8d01062a42d2a54d4a90bea49f2a54c0c9295234047b594c719f552a615e91b6a63b2134a548d05296a4c7467f54a985820b3ca5454b5857a0b24a54cd011a26048c24d901a84cf0fdc2fd8266a36f4d7c67f503782360b4c1398ee30daa33d47708cf929fe008401b804f00a2517c68183171a0a40dc6838d0d07f23b8467c810d00c6046c04494c1082a3424241836d236e1f0c7d387bb29c60e4467f844d1b264a4ca1692978b72344281bc0511a0e17d47708cf902360c248668d0f07fa05ec04484131a121404a428f051a491a3e08f868e9dcb01b435a900b02723aac26a443189020dbc2184ee1a52e34240418ee11a1e52d46868ed11a0e0db4681902f1dca517c00f801d206e33d42809511178652a46895511a84e2bbaa85d4991a254a5e041806902324a5c68881fb109a128c07c82e1203602242098694a52f542c94b550f8dfe344aa86c413198a3b4aa85c083298642b294bcd1301064a5c89ac6ff1a0918861868f730f061f2c2808d24810733f408c80831a261884680902d01123b8c67d83e300a244d2310c6211a120464044902f07c6103c99accfb226b517c99a408399fa0464a5d8d010c4234240418089205e103ca2f9423152918867708d0f296a34347688d0706da0fcc2fd82bf02323b8c817803719f6517c11986209dc304648668089205e343420a8cfb1a1244d4a5a8ee0a52f340c16f8317252e3b9279fc3e308020f6c1b98d068107129408c80690132497416e8d0501f21a3c16581fb03ea33d4688830d2382020c3a68f7d2a1608cc13140839e7e343c20a808300424f4282ac84d0bf617e468490551a25542e8178cfaaa130b8468980f701e61bfca82550785b233fc04882d31a020b846898063057603dc079810f090e1cf439a87ab0eae19c431386ff1a1634442d885410aba33dc8e08192aa0707bc031830d258e3ea47d9877d002209aa963c00b001a4b1a93bc26b0e9649da5dfc48d177d53fe0f181e529a733d41918d04862b02443048d0900ce03ec07280e101c6037418a8c55023a0464a738d0d19f2340424182bd0526534c7b843158c12342407d803d07ee01e438f8727062a1e6c68082bd29590c560918d0d062a120c2438d090c12344a18ac11f19f2048c68680fb01ca038401e85f5012253fc68483152a060b1c1648d051a26180430395092a0e33d2a84c323182a05c2a81c06110be204467a81e103ca33dc6828323236553fe08f8cf902463434072803d080e52f42fa82470e4e207c203861f0b76517c87e8d0ea16b048c68694ff01f6046c62a81231a1a047c67c90b519fa038ca848d092a0609caa84c11f19f2046c62a81231a1a03ec07280e1207a541e28195058b5e3442a81c03301ca0f82a80c309161d53fe240848329fb342c99b8d08a16b02440bc81e3058a42d442f9301061212142438d051a22392c68954fb82f2531213ec2bd052609f2a7cc503298943760f881ed03ce33d467b90dd19f1) (q (ReplayFast.packedGroup 6 0x3d4049808f019e342c67b837b03fa07fc1008cf51a0a3444a8184ff07b210546874315810633e40648d0d04c222cc94b4083819234341308081001e33f40ef808303ea07e462a8cf71a0a023c165901e84c304240868314810317d41048d09019234340408c551dc233e4a7482091a1203d40708cc507b502062fa82091a120324686800f19fa01940ef80f50102215c1ed918506e6342c04991db0e6502060078cfd059609846828f77209e020242bc5f510ae343c905908d00063a0a42bc2091a12003c67e81df01ea03cc2068d07202a00fc68990010122024c67f94af1a150f2e1f2909484130324686820919ea07dc67c82f3840a4a5a104c0c91a1a120c0078cfd00ca077c1048d0f05e633e408683cb0a06344410382011a0a33dc8e082cb061a023c7d48f911f4e05e462a816307c6106c82e8d068797032468682f319f20f2c3a3cd05040e4a5a1e5c0c91a1a0bcc67c8483021a003c67e82cb0bf6540a179c0c91a1a120c0078cfd010607d40fd81f918aa33dc6888d050212140c42b420981923434241800f19fa14041048cf9010607d40fc8c5519ee34140848856841303242dd8d0c8193032462a8ee119f234f468782090e9e0f2c67a82f31a12104c6ed42f382f6003c67e948505e61d1a1e5c3cb1a02032462a8d25001e33f40708203205a341467d8ee3059608cc0108ed304c934f61e58d010192315420e94649a4b1e0c104c7cb1bb6032462a800f19fa0f8c20e84130832343c6848d070bf6349427e8501041234421e5c0c918aa3b8467c800f19fa077c15f810b1bb60f8c20e84130832343c6848d070bf60db49978d3d091e1e0c68887cb040a0f2c2808cf49da717d42fd8ed31a11376e064816318a908261028cf482c7038404440c9801e33f4104810519f207dc0fa81f919ea33dc682830d1bb603247e9874d1e06001c7be872502c617d49714ddb8412041c6808f990d16344a2acc30d0bf60fdc2818ddb002a3e92104c559001e33f40ef82091a1217ec1fb932f059634147bb82f3209f3e0403e4209801e33f42ac81df209e342c049909b04123e649058d131eee34148568cf527a200c485f8d02a15b0b2c1868f010bea478a7bbc1f9040633e40bc8cf48413413c6858093001e33f44598d110ab2077c07a8f771a26423468782091fd243f46834209801e33f403281df0e3e08248f8508d801e33f44598d110812423284dd04f1a16024c0078cfd116634442ac83e30822343c905908d80fa1c7c391874520ee341410181ff19ea33dc27f91c12329413e0078cfd0ab2077c77c83e30822102c683803f202a344c7418209857e0822741d20b001e33f403281df1ede023c67b81fd03fe3a0a80ac2cd209d3e262ea86390c1d156606588b31a22122c685855907c6100480a45599f12344c06588b31a22123c68485590e3e122c685807d00f2482c01f8411202b341c22f893c9167003c67e81df040a081c0fd8cf5116634127c4c0cb01b2003c67e81df092642d46888205040e3a0e40e8d049a7b03640078cfd0bf6123c1348d11040a081c67a8747861a34122accf870eaa1d1406c800f19fa15642fa8f8f04ca09a467f80110e8e33d41868d0503f2081c67c8d11107a122c27f8d0b1df21044687474783be03d40fe820519ee34442458d0b06f618e484d844a8ab3032c0078cfd03be1d1c68285591a2208140fd8cf5116734f467c4747840e34442acc48b266e342a23bc10b020e0c5667c8ee118a90bce0ef820303fe081c67a91c111663442120c2c305e5058e03a807b021210041fb8d0d1a0e16ac68440c983ee07d467a8f8919ed02060fc820303fe33e48468cf4801f003ca558240801f003c23b80c8801f058c68980e1010234242fb8315001d0206120816319ea018c07994c304e640dc36a86031a02340c68982c31dc233e408581df062e341435a885b0f2a440c68586ff1a2215642d3400f84820c247708cf902c6344c67a8081206e3404085800f058f4784682408181c20202064c1631a2633d40ef8c551f32405408280c91a1e4c448f68f030e4a102403e416399ea038407982c704e609c40b190ad0bea0c24684831518aa05e467c81f503f607e48e08d111a0a1d1c834431599ea3b84771808919f2013c02883e302f6341ca2f8d0f219a0db4686848326b90b1e070801f1dc60c5462a8cf502f203241638d0e8e8f1d1c3a78fa30f96500c1188239047e33ec67f8e8305220a4c7988d00a80709cc85685f51a12123c1fb8f5ca02b33e40fc8d0503f6344418a81632a1d0c5667c81f903ea08fc1a040c998aa04140bc90151a26058c11c8cfb007a01d438f87450192077c0ff83152382058280acc5502f204140ef90b508ee500c0018005007a3e4467d82c301924054680540382f211dc08281df280601d40059208a8073e6403081df020a11dc8048f6f19ee0b3c0ff8d04a6233154687920b09fe50f4688477581ea038420a87750109058e0798273215a342413883090bea077c0709311280631541fb943d1a22123ca558cf50a063d747828162a87b081410381fb19ea032467c54039dc63dd4027942728be26c2988d0ad1a1203cc1398d0f07e609c418485f501c24c44a018d11040a07ec67a8cf901921404a428ee30e9e01443e58d251a0d500e8568d0909fa26b2988cd0f0406081c67a8d1109fe) (ReplayFast.packedGroup 6 0x15426edc0290046003c0a280f91f5e33e435383251a261a3c680848701f6376c6828ce119fa04dc67b808f204648ba7d7c8351a120c9468980290046003c0a280f900623ebc2438d0d097641ea811c3251a2633842fc8cfc9f5f04dc67b81e119c233f41928d130bf2338467e8065026e33dc04780170052008c007814501f203ec39d880701b61d6c31a8d0b064a344c09380310326150496e844a906b0c9468980290046003c0a280f901f6376c6828ce119fa04dc67b80170bfa12447d78cf903c220d27d7c0fb1dc21a9ca598dbd18a918d61928d13091a00a4011800f028a03e407d8ce119fa04dc67b8017024e18d4a824325826e04e47d79477001e376c682832506ad3f4e31c833e9f5f00a4011800f028a03e407d8ddb1a0a338467e8139026e005c0188d5b0bea43146848faf1a163eec222844d0972392c686830909060fbc257904d04d13ebe0148023001e051407c80fb1bb634146708cfd026e33dc00b8489106a078467c8ee10d4e52cc3868c54906b023c780830924f118d6032808f106905a631a8fba828b05a40a2483583da036c3ad8fae82d3338409b813904c23ddc6868499092a15a467b82611a1a125468584991a22151424b8d130c2233f41308d0d092e34242fe8af8828b376c68281451a060c640b4414588fe338467e8065026e33dc0478017003a036c39d8fa90eb63df47d38fd31a26417424e84951a1234342fe814508fe03941e488352045417609b8cf7011e005c23f8ce119fa019406d875b1fa6344c7d48fa701ca049c00e8d0b1f5e344425184991a1234342fe8371200e0f24811cc5507c602127e9c127094e12842198d1090bf07ac00b8127006208dc59d8f8f032612243bd85411a163e8c42f844a9f77112c22285830ac53dde0118029001e03ec13080f909363432782c491091a53f26edc13722713386a558ce08c17180c30586b486471d7c68984910bea023c1fb81690e25005e15d802f002e0c8c138474f9a1a1a9c08e8cf918aa05e41fb807c86473ddc6898f051a120c8c00b80d9024e00a400783091f7617d433e875f0272134c67a85b11a2241a4828874f1a161f2c31c8f5d19fe0fbc6ed8d0c9f77005c15d8fa5805e09ca7bbc017057600bc13882cf1eee34127ccc0311f313c1600b8f05058e005c01882cf1a263e6630495109eef478400b4f05802e0aec670c02f04e10c8e00b82bb005e0c8c13844339f5e342a191c0170646344c16782c682cb3c140b24323802e0aec093802f0866126c25284a7094234346848d111a16338413c83091da60c8c67a850320d23c1678290d4864700bc00b82bb19c20c8c13c4ed387e2533462a4323826e0c8c19d4ce18866129468484a11a160dc42538d110936343400b80d9024e17d41f783c90f861d5c7d7875f027633da219c2bb002e00bc219893984e61d7e3008938886700c400b82bb024e003c09c84d3027633d42258cf71a161a042fa86091a1221442d88d10802f33f41658d05002e10cc8648d10886733f41658d05057e3404014801700463ca467c8e8301a716e4686401799fa0b3468984a11a1612946848371094e34440118e831a1a0b1467f82bf1a020b2c68280d901a6033c093833719ee15147d787590ebe3e9c3e984330c4a338467d8233002e00f462a94cd29953a0e1668d13001e126c8114ddba96a0b1467e4c8b83e207b40f98cf519ee322c6824d93801e05aa6b8c16b19e909ae2fc9360804b00bc00794c5090e09842fa803300c635c40128cfd047e33fc04882c90e76204440387dd0ce218943138d0b093a111422694a7095d00966b88261046200ac012800f059a09ac048809319fe342c168823b093a33eca7380f918aa047c67c826502f23e1c38f8fee84d70b34031848704c208c40078fa90efa09ac18691cd1a0935c6015802503e2078c0f78d1119f234142518f289a7b0b3428185fd24ed34962438491091a34346848d0b013621120abc1ef0e46018c13094e319fe1c7c3e081570016004c40882cb058233f46808d2518aa483c2fa8609106a3422692c23f206e4d7a3e6c1ef00c609840bc80091a4a1c7c39187c10e8a057c00580131972344ca438d09090620d4a7185f50f9934961308cc5880e01da004c1ef00c609840018009000a00f40af8cfb0e9e3e5c90387cb0bea20d468486091a2632e624382cf1f5132b66838d0906da120c033809b07c60984007849f195a344ca5d8cf9219601a408d94e72036408416a8cfd19fe34142fe81e51972538a656c49f0956003c16b94e7084122ce09c8d708eeb129400782d7109a539a3a3c2bf046609943bd87bb252e129477c8d9507b2342c683836b19590c5617182f3801e0d5a104c2d71f7507f6082818500ed058e04882931ee1032608e80888107420c1bd83731a0e020c68684751b260fe44f64083a10604746624081801e0aec16194e71a01003e0408c55001e0f8c0b14081801e03242038d0c801f03246868261001e1214688808111663152040c0c91a1a003c2408d0b041234240408d0f082a3be2040c0c91a1a003c2428d1103f652fa007c0c91a1a020c67c8747019234341308081062a31540418cf9001e0bcc67a400f801e33f403280c91a1a09840fe81df05963ea43be82091a120c3413580110eea3e4442bc17b1a1d07f60648d0d04c20824684800f19fa)))) (q (q (ReplayFast.packedGroup 6 0xf5420994eb1a1a03e413082e305aa0b7c6898d01293a33f22d1c01d010d032e0a28cf5003a032c62a8e511a0a168c3ae4e518196315406b88070bea1544184814519ea00c4017830d19fa09c4a838ecd1a191d760658c5508fe00c40118029001e1d7407c82e31a263b34a77475da9d604740418d0d090a34422d1c5a3010d032e23f85510612051467a8023005200bc00780cb23ae05e485a8cf91a26394467e830d1a0a0b8ca6e80f881971d74065847f0062391603e83e307b11d762a88309028a33d47228d0d090e12146898d110eba33f4782c30d1c963412722c03108fe049c06b814519ea1c7c3a2816107b2003c2088d0f09fe54126edc14519ea008c014800f1bb5201e018880707c1376e7fc81231a0a406c1868cfc99c300fc1308111095e342c2269270998b3b84a5f4bbf866e33fa403c5510612051467a8017024e007401780f701ca11fc251849d092e129413c8d111a1634346898cfd03e2024c130830d1a0a201c7ca8bbf010a433c62a8bd982f233e25dfccf507c6168c80a8c54900f125c6868261028a33d4031847f094634440f88017093a342c04988110e3e1544018815d09fe0f74687840d082a341c81f8c548aa315442518d11028a33d423f81f1092e34341308127002e127468580930b2e3eca2a8c0310aa20f623a6cee1010605ec67c4551828a0f8c4038f030e4a2efc62a874d19fa15446808bd923ae1034622d0e91a0d2f6623b807c90af104420591d71fd2341a3aec4871f32344a2a8c02f001e1544169875c8e9b2efc62a88071e061c943a68f7d07c6005c42f88571a02032c2a84bbf9dc2104c20a94c090af0f8c00b885700f1217e8bd8857800e098a403c14519ea201c0f88d11106b003c2d74807906a34141f1814519ea005c0938031004600a40af85a307c231542fa91d702f2104467c8d0d1e520984a708806906b0f8c0a28cf5002e049c018802303de057c1f085f50b4631548eb8179082233e468694e104c21544403c75919fa1e2630486948eb33dfc78045a39dc2105442b8cf88aa3051467a8063002e049c01885a305ae0b4c16a82d11a2633f46828cff03de02442a88fa904c234341ec84110bf2345c7be84130e9a31548eb90d68e971d2c68b45a3828a33d400b8127004600a400780f9108a539c07d811f1a1a315467c817903c6057c7c88f0300061c9466243418122051467a8017024e00a4017800f03de0d0468085a319fa0b4c31a901b29ce047c62a8cf902f21d647c8875d9a4a344c30482728eb30b4c39dc02f20a9168e31a814519ea0c3411b83411a0207bc0488063002e00c40118029001e15443c48fa9050219b468982d70eea03e462a85a1823e33e40bc8f828683051467a81ef0122018c00b8031068233dc2d08d0b0b4633f418686350aa21e947d490eb0902122c67c8d0d1a2239140cd8ed48b47168c31ac4a3094a542a2d1c34119ee04ec305873a8b430d0467b813b006212742d0863519f9168624e834119ee051467a81ef0122018c00b8127006208dc18685510f123ea4140862520563dcc688877f0b463c0c93645518efa419468b4341828a33d40f7834904f6049c1a081930a821a3c2a885a11a163c443128f9c8b43049c0a28cf503de0d040c9801701221504347855119fa0c342d08d1100620f842fa8bbf1a2e344c3bf8c450f4e43ac67c468f8946127468885451a15154600b814519ea07bc031827b0aa247dc40380310d1e344c39d85f50c06471468586270ce11cee01883e084eb0c2413a4551806211fc2a8868f8c120f822a8c47f1a2612348d08d0a8683051467a81ef0122018c00b87590eb61c8c06d832319fa15441a0461fa1d231522a8c2e11a26121c68690b508fe05140188ecd07b231541f191d700f90d0623f8031004600a400780f907c21824689848729e60f62191c7590efa08dc1868262828b00c41918d1306820514a888d08828b05141918d1305c233f42a882dd19fe08dc00b85fb04c915460a283231a260b8467e8065026e33dc16e8cff046e0b5c68084770aa203dc0478017024e00c43bd877d1f461d5c7d4828103261224312861e868305141918d1305c233f416e8cff046e0b5c680847705c6341407b813719ee04e400b85f5218a342442f875d04c90c8e0a283231a0204dc16a82d10681187e2a0844b1a150c8e0a280f7027200c430f8cfd0646342431ac60b07c10c8e30f8cfd08ee18d462a8d03026e33dc09c8017005e0c7419182748c6b051407190a28c3f11dc2a88145026e33dc04780170c3e3444249868f18aa17e47708cf900ca11dc39d879b167633fc16d885b1a09187e23b8017006200740178635090e12442468f051a1a342468585f520f642aca6d83e31a0e315487493350e4e1e6c40f82ef2022187a31ac06508ee154409b8cf7011e005c39d879b0c6a34143478c551dc2216c67c468f8aa204dc67b808f002e051407b8031001e1a3c68485fd1e020c240b7468f87c20f642fa83e3203d18d623b949c8aa3051407b80e3026e33dc09c8017004600a406380d703da07840f58d1119f234147778ee11e520b7c6898c551a0233f41928d091b7a52841f183eb1a1a341c5ec845f21fe3c1a192c00f1041051601880230052003c6708cfd028a03e407d83251a2618d468588351a123ebc67c81210d1e34046ed83d907c6) (ReplayFast.packedGroup 6 0x51467a8063002e3ea43be82691a260b747b98cfe84d3031c68480170bfa09a2163c2ed1a220b1c16c8cff05c2344c048801705a6340423b814519ea018c16f8d0503de1cf43e9843301ee003c2d8443384ea33dc0638d090a82157442c8d0a858f0bb4688827519ee008c014800f058e344c25380f9034a3c22163c7150866031c684814519ea049c017873b18aa0fc47d285f5079a1f1c7818271061249b4163471588660bb4688827519ee031c684814519ea005c017873702b61dcc689873b18aa05e467c874b1a161d2438a477384ea33dc09d802f12711cde21982ed1a220c5413a8cf70276051467a8017024e00bc39b8c551dc233e40f1873b1a261d7c1e7827906123e4239dc0c71a1205140178271206e16646804737828a33d41768d11062a005c093802f0e761cdc0f78d05005e168a3aec4a71e191d2e24f8eea8e770bb4688827519ee003c0498c8f1a1510ce1768d11062a09d467b814519ea005c0938023005200bc0078d0d21e2126467c80f903c6047462a81790b52157468580930e6d0c560118029001e03ec13080f909323432176c02f062a33f421982df20aa0c5467e843305be051467a81f1018e3424281827519ee005c09382ed1f6602445df42ed805e0bb2219c31519fa00bc68284330e7611dc68082d305db0bb43a4c5f504e51cee68280c71a12049c0a28cf5086607c428180171f660f3ca874433862a33f4184802f2a1209c218ac14519ea0c5418687491a090c562198d01018e342418a8d130bfa1cec0a28cf503e2140c00b812705da4b1c7d94749886634040638d09062a344c2fe873b001e3c2a39dc0c71a12051467a812705a20b5467f8d05061a1d2c8344315862a0f3e13a8cf7006202440498cff079e342a18ac4331a020b5c7bb814519ea07c40638d090a06005c0938fb306120c3418a8d048aa34104875443388ee051467a81f1018e34242818017064717ec19143cf894218e40d2844a8647441498983ce84eb031c684814519ea018c00b808f03d209d467e873b1a0210cc23b85f506463444281848f0e7a1f2c52983ce8647154468280290e76008c2198275028a063470d80c71a120c8c2448d0b24d2184a191c0290e7634041918023001e11dc3a480f9028a33d40f4808f00c6005c09387350eae064c2a08f088aa31cec680827519fa051467a830d0aa11cee39d8d1304ea33f40a28cf503d2023c0638d09002e049c0118029001e0b5c7bb874901f2539c08f812318aa33e46868179090633947c88d1106123c123a4c73b1a26051467a81e9011e031c6848063002e11fc25084a709361cf46858d111a1a1f2c3a444338e76344c0a28cf503d2023c0638d0900c6005c68084770eba1cf43e584330942129c24d8d0b1a2234343a4c3710a063b4c1e34433831a0cfc0a28cf5001e1cec6898d0106461d2413a8cfd061a34148648d110052008c07c847703d2005c04780630eba1cd43ab8127250618e4219475d9a020c8c39d8d13031a031c68480230052003c23f848901f2342c7e992828e933404191827519fa031c684814519ea008c014800f0aa234143ae847f09061d2407c86a718aa20dc67c475d9a0211dc39d8d13028a33d40f4808f018e342400b8127001e3ecc2818d110e9f129c2d74551864611dc13a8cfd0aa2031c684814519ea008c014800f08fe120c07c8d0d023a1a9c62a8d7319f10c8e23b873b1a2609d467e814519ea07a40638d09002e049c00782e305ba341467f830d064615440c9848f0a823ee4688473b84ea33f40a28cf503d2031c68480170bfa124439d87731a0211dc3a7830d0eba34123b9c73b01ee031c684827519fa051467a81e9024e003c16882d519fe341411b830d1a7a214c688877b0eae1cfc0c9473b818e342413a8cfd0bfa051467a8127004600a4007873b01f6098407c8d0d0932125468888511a151cee0a28cf504ea33f43a7830d1a0a1cec179474f818e3424248814519ea07a400b808f04ea33f42fe8f008e77031c684849104ea33f42fe814519ea07a4047801706123c04176c0c71a12051467a8127004600a400780fb04c203e46868499092a34448288d0a84eb00bc176827508ee1dcc6804275831a0bb439d802f0e9e0b7c1698d051a0209d42a8474f85da3e9239dc0c71a1205140118029001e11fc248848f1a26344417080f9027a134c78442ed805e0bb416f85a3a3c209c22a8c14519ea023c0f48127002e018c39a8757212e06a466f822919f10bb60c680c71a12051467a80230052003c2a882e11eee168c23f848301f23434353874f0246047467c871f1a0231543a28fa102f20c2417645a3828a031c0c6855105c23ddc3008cf503d2023c6848063002e049c017800f01b63c0c39d90691a22129c2d884d3237209c22a8ce1b0c1a1acc09e4341892e3432065c13b0c15031e2d18c55100e17d42a8814519ea005c018834119fa0c3468280cb018e07c40f481591a2233dc251833719fe08dc1328f870e3e3912065c14519ea15441a08cfd061a341406588070bea0c2400b800f06ae1d7616a82db1a0233fc23b8b3a86831544184802f1f964d7c1388d0119fe0b7c23b83411a09168e40385f50aa20c240a28cf5005e3b8467c81e30eba34141868cfd0b4609c420995071a191d762d1814519ea3b8467c81e30196201c0118029001e)) (q (ReplayFast.packedGroup 6 0x20467e8607010a52f2064cc7f17b102160328c55002e00fc01e8d0719f6020e11c91bc8103019462a800f20ee099c7858d0480cb0324032821b1a01019606480850bea019468480811a2621340348017001e020c686849b1da203e468382e105ba0b8c1f48cfd19fe34148668d0f0c4235c2041c0c90102344c4268069001e020c17087a501f1032608e8d0d01ca3b8467c800f0b725412042c0651a123b8467c808519fa17ec06480fb023604746808d0d057e120c1f787d31bae4cba064c0850102344c4268ee119f201a4007808301923402041ccfd00ca0204689884d00d2003c04180f909361e04686408380ca34242fd80811a263b8467c82dd05c633fc68280831f1d086e0408d13109a3b8467c8069001e03260a282d71a1a1e1c07c405180a23b8a042c0811a263b8467c82e124fa483c5e191f529fe33fc00f8cfb1dc602440328d0900ce03ec08d811d1a02343415e829309063dc2032c0811a260194064808519fa52e45e140858102344c3ba8d0100ca021467d8ee119f2086c3f1879b10b634143f0877d057e08cca808262810b0214032421b8192020468987751a02019408e8d0d08ee129406994eb07b5034e1b9837b1a0e342c1fc924e8193032467f80811a261dd4680860919fa18142fa8065023a34344268ee119f2005ca7a80d319f61d1ca6740d380d2013c11d90bd006903260408d130eea34043048cfd057e17d403284771f1e1df43cc94ad19f6021602794eb010d01960408d130eea3404252884d1dc233e4034800f01f20aec17082dd05c633f467f8d05046e01942fa826501071df43cc885a80cb3b8467c80811a260b8c68281e505ba33fc04887751a020b8467e8065057611dc0418d0d10b61e5440884811a160deca884081810217dc68485f919fa17d404280e3297209ca042c0810bea17dc68480831a1a17e467e8ee119f253a404291b52905020e08e950c810302040418d0d1da2433468780d301920f9c67d40c9810634340408d0909223b4468383e906da0f243e48f7d0192034c67e811d00d2003c12e8d0104363e3c67f421b89664082069c21b11ce03240408d090922020c6868ed11a0e0fa41b683c90f960474033884d1dc233e4007920f19fe0b2415894ff0e7a11dc0698d008563483c67f8d631aba34041588cfb05262a5a10dc0811a1212440418d0d1da2341c1f4836d07923e9c0338669109a3b8467c8069002e003c308821b009e08e401a85d70c1a31d436a8cf51ed64d7c7b681e31a0233fc682847729c5086e33480810c2203240418d0d1da20474034800f284e086c259919c8437020c6868ed128be032408e884d001e2a54069c4b32035032604180c91a19020e0408d090b323404a328cc51a1e020468485991a020fbc1308ee119f2106c68387cd0b723e9c68887e1195a493c685408181023b8467c84a31a22125c0694081909a003c0408cfd0106340408d901a81074d1408e8413011102060408d11226a124c4268ee119f2003ca528d0105aa539a040c84d01023b8467c808301ae07940f08d05293e33da041c84d01023b8467c80831a0211dc10d885b100e341467a949d090e42d46868d0f08261d3210dc065109a01a400b87990f2a1df48818265251a342c1188cfb06f6013c01a4083909a0204034800f02364084a738cff05aa3414041830d0ee5020e7c7877f0f4e0d447c7877b1f4608dc7708cf90502189433686271676342c130821b2636343425a8082900f3b8467c801710b634147bc8d028fbf0cdc68247d39dc233e400b85b91fc234423e6c48307ca416a3d2cee119f21e1e25392968f03342467e82bf04c211fc2cc8d13094e34447698c8b1f251dce1768cf482c7344c2538d1100ce098423f8239047e33ec67f82bd02c61cec86e47499a0211dc252849d1a26342c1398239047e33ec3c38cfe8e7707c40f994d28b631cdc688920719f600f42d8849d1a16101c0888d0706e616d4687840d07b916c62d8800f24c51cde25183e10e6e343c202826100660dac1b9837b1a0e342c240920f178633fc3ef8d128e6f36542038d07266e00fc0888d0a8e2b003c2d8901a864f34048f08d0519521c54a7f830908ee005c87587a50f021c8c7cf94d9064e33d238ac17929ad16c66b1811f19f2048c68685a39a060c2418e831719ea1f346824433857e11dc00b800f0e461df403e885f23ae0c240b843cf99ea07bc40e43158b9e17c2179c2c718a90bb600b8d92858f041467c82611a1a003c3cb427585a6168a134c1e723e1082620089a6828b048c10440c788fe20d200bc0c71a1209d467b8017091e12246888e7d1a15005e1638cfd05da34440638d09001e005c1308477062a343468080f71bb60b5c16885a91a2633fc2fe8d17260610ca00bc0c71a12051467a82c719fa0bb468880230052005c0f18cf91dc21d7462a8d1304d243c468694a11a024a1c8f2426981ee3c3200bc2c719fa031c68482691a0a005c16a82db05c6340467f8d13012208dc2fe928e802f005c184826905e6341200bc0c71a120b1c00b8cfc84d3031c684814519ea0b1c67e830d002f09a468983cf0bf6005c1638f0119f909a613482c719fa031c68480170bfa3c041768d1104ea33dc0118029001e024c685849f0aba3c2407c426985da344413a8cf7001e03dc134809325d6342a134c2c719fa) (q (ReplayFast.packedGroup 6 0x5961768cf503de019462a800501f6037c06e80171a060c7c0418cfb007a101c80040c9800a019462a811f0191031e1768cf51a0a07bc00280fb00ca3154980830905da33d468281ef000a03ec072806518aa475c0bc8cf90d4e047c68080c71a0e43f468483f102ca000c00690b322f5031e01f81f307f6400438f800d1f0e098a012c40529e1004600280fb06450016002800f05da33d40f18260800b05c468680c7043634240378025000a33f415f806518aa11dc00b800f046e33fc0088d07007e0fec0f990010e3e024c0068f871a16098c24e8309238e0972008c23719fe0264063821b1a1201bc012800519fa0afc0328c5508ee0184007837300223ea40498d0b093a03e416e8d13032617d47bf83e31df1064e0028cfd0bf2239a008c21b1a1209041ec877d00ca3154030802508ee031c0028cfd057e086c684849d1a16024c39a875701ee08dc67f800f04d634141ab8309066e098c67b80110d1e064a135c21b0c6a342211bc1711a1a031c10d8d09004a001467e82bf00ca315423b8061012208dc59d91f71f5217d43c5872303e6341c1b98241230a4a246858d130c4e0a02120c06518aa00940028cfd02e2343439181f31a0e086c68483e3081a10ca0f9c03f07f652f20b8c0c7043634240378025000a33f415f806518aa11dc030800f092e05c442680f905ba33fc04881f31f522cec39185f521d216ac68341f382e2086c684806f092e003c42680f905c607ca0b8c1711a16024c689821b1a12125c0638025000a33f415f806518aa11dc030800f0bf2208468281f322063c041a58795048107ce6828497001e07cca8241718436342499b8005001e086c684806f1f3600941738d1304d60b9468280c719fa0afc0328c5508ee005c16383e3222e0f3c0b890150daa41fc7c48f10858f086c7c6426b8436342424b80c700ca0c9462a40c7843634240378025000a33f415f806518aa11dc007847f05da031c1e791d71a0a471c67f826b1a1a0b1c1648d130b56341c01f80750e3e3e1c2fc8f8e84d709ac6888025000a33f415f847700ca315417680c7079e341410d8d0900de121c2408d131a16026c77742c9801e086c684806f058e344c2468d0b08fe00940028cfd057e11dc0328c5505da031c1e78d05238e33fc2fa8f8f1df23e1c38f8856858f09ac6888025000a33f415f847700ca315417680c7079e341410d8d0900de528a135c025000a33f415f847700ca315417680c7079e341410d8d0900de003c2428493091634346898d0b05c63e6a063c21b1a1201bc00790b51a26031c68884850916343468584111f3619ec8c2421b8436035c13541598612005c00781592989086e0328c55004a11dc0028cfd057e17ec10d42b1802e003c0ad8d7084d700940028cfd057e019462a847704d617d410d8293891e099a135c025000a33f40328c550bf60fdc4738d2f1d42099e0638d1082cb01844088fa9200241b438f877d000e01f40ae826282c7154c0d34005800a0b7c16c8338800b01b400780051a1a3e6c685816502c634220b2c0051a1a01b4007849702c9058e0028d0d00da003c0b18d110932059642680f882c70014686806d004a019462a800f109a03e424d8d130bee0b0c6458ea2800b01b401282e700ca3154007884d080e03e413387491a1216646898163094e128413c8d111a160c2439d94d70a06059486a80050f961ca40424267804a12ac17382670f123422133c025001e166468984a71a2216e4130c22d19f100960128d0084bb341418694c4822300fc1fd811084930b4495340c98b4633e2042c3f129790206a7d8cf8806f08cc01e94bd04921ddc393402580ca315400b800f109a00942fa803719fa1c54903808519f600f40408d090bee0fdc68980790942129c38f8d0b1a221f0486a8d030a065354a7c408185a6019462a85b1068100de012884d001e17e42fd8d131a120b5c5ed4025804a01ac67a806518aa003c0648878804b0204689884d00ca31540078267004a33f430882cd04ba408407c8cff05e60b540488f8f1a0a1df47c3871f006e01f41768cf523ae07bc18690b50eb100de0328c55080210246838d0f1b2a42d483b8d10804b099c0408d13109a019462a800f203611fc0128d09006e343424a8499263a342c68882611ed633ec163826a84c3019462a809307ee1cec1638712806f019462a83f7109a005c130826b19f63dac11c86d5237a341c3e6803f0f961ca4a5e402585a6213400b800f108a128c1eb83d51a1a344414980371dfe09b4012429380ca3154169884d001e21146868407297a1c9c40f86230db216d429e8d0e84cf21340328c55001e099c67e871505a6481c67d808504d6342442285b11a1909ae0328c5507ee00f423f8017001e43dc03c8d0b0e3e127c3e08d11079a3d74a6b94f884cf0204689806518aa003c166825d204233fc1798f8f1f0e1c7c1338d090922086a133c06518aa3cfc0328c5500fa01e401f82ed1a0e475c1b9840d07b50976166806518aa11fc042821b04d6342210dc3f70e19021603282f2810321340328c55001e051416b8d0d01f2098423f84a50942129c6848d0b1a22401c04987c91f4e3df404290f7007a33ec903808119f90216007884d028a34340328c550942342c2528d09200e1f2c39487c91efa3e9c04984a71a2211fc203826105ae) (ReplayFast.packedGroup 6 0x35621e90a481a7094c0a98304819315e4a2a40c781be500409091fb08f1021632c8667041d02062ba940680f31be437b847308f601ce08b80ba80cb1aec5a240258cce2e6a00bc2e323cd004609991aa801f013485840098df20772003c1ff1e9d001621b865921cd000e0048309001e33f41768cf5000600140038f6b19f6531c8db400780120c240078cfd05da33d40328c55002233e40bc800301b2001407d8d01024a0b0c15e80071a2633fc6848ea9295217d43038d0b21c24a4c9c6400985da33d40328c55002233e40bc8003000a03ec0048d01057a0b040038cff1a0a34241fb807d066e1c7c8248cf68013003c67e800305da33d400280091a0a005c67f94c719f608e413a4017801234140078cfd05da33d40328c55002233e40bc800501f60cdc67b9009007a53b2004c005024634340078cfd05da33d40328c55002233e40bc800301b2035407d82cf0012344c03a871f02ae4bda007c003059634141628cff000a037c7418d0d05da33d40328c55002233e40bc80fb01c6003c19b8cf706ae101c184807d1f023e82008c003000a047c68082c11a0a0af467f82c31a260afc67e80d905da33d40328c55000e3424008871f29ee140c3ae8d108023001408f8d01000e342400182c11a0a0afc67e94c929d9001e00182c11a0a0af467f82c31a260afc67e91e11d75000e00280df0006001ca7086a6800f000c0328007000a04940088d0b0526342425d8ef88023122c1334007800e000c06b82ed19ea001407d80e300ca31540078123023e34946868cf91a26121400881791a2233f472593011a09001e00180d705da33d400280fb00ca3154184800719fa16840018309000e33f400b84ab000a037c03294e10249005e1768cf5000a019462a8d0d0d4e048c67c88371a01001e18480d705da33d400280fb00ca31540038cfb00223434353812319f205e410d8f9f064e47043cd8005002234340918d010d4e33e442d87de80230a4c684806518aa12142438d111a26182439b4007800a038c1498d0904720bb40328c5504e618246898487216a343468791d7081212ec4d34003800e33f40018d031f160c12003c06518aa001c67d8233000a03ec00180110e3e3e1c13180170f0a0094680827d19fe09941768cf529360cdc82381e919ed005e0038cfb0466004438f8f8704c6000c00280fb00ca3154030815929362042008c00719f6019462a803d05da33d400280fb00ea01e40bc8cf9080e1a9a003c2ed19ea001406f806518aa005c039817919f21a9c040871f03e6341c00387830efa3df43e580110122024c67f941d1a1500460328c55000a0bb467a817919f21a9c0f98d0723ae03ec0308fa924ea0ac46888d951a120fc48358084800f00141768cf500ca3154039817919f21a9c040871f03e6341c02e80070fba047c680800323ae03ec13282630bea05640ae80111a125274069840d2512344a003c06518aa07cc683800501be037400b8231000e00d404283731a110206001806518aa0bb467a8073000a03ec0308f87293620440ac81e91ee651fa039c0251a02000c1768cf5000a019462a949b00e607a40f881e319ee344467c86a7018e1c7c3948f870fca020468494a11a26392c1848f73177d020600282ed19ea078c67c86a703e234440f48cf701ca037c06e806518aa005c04080c919c2341a064c05d06e600d411882650bea419a040c00505da33d40f18cf90d4e07c4688806518aa0fec20280811a0d031e00282ed19ea078c67c86a703e2344407d806518aa40fc03e8d072966101468480819b2a343a039c0251a020bb467a800501f603940328c5500c220447d48f6f17721c7c3be800700fa09941f183c50bea0f7c68440258006526c1768cf5000a047c67c81e30246343407d80e500ca315403088111ede1c7c01f807d004a341c1f88d0f21fa3422001c2ed19ea001407d806518aa34140f780031a02047c67c817901924c0467e4003800a03ec0328c5500c20bb467a8d0503de031c7d4877d10221c7c00180e50102341c0648cfd061a4c04780885f02e217d4039808520ce3422064c00300ca3154064803d19f608e400280e304e1032600182ed19ea34140f7806518aa018400280fb018e204438f8017001e3dbca7d8cf9046e1a9a040c06518aa00fc00280fb00ca315400b800f03e601d43538080818f000c1768cf51a0a031c67e830d1185031e7fa800385da33d468281ef000a03ec06f806518aa005c18480c719fa05940488093001633fc685823f0326341c8fd8cfb00061a9c67c81790435000e00b809119fe08fc0498d0b000a037c8fd8cfb011e33dc005800306120bb467a81ef01f603940328c5509560324092821b23ae08dc38f874521fa3424834874b1a2108de0328c55000a03ec20380788437057c7c08fee83270594005800306120bb467a81ef000a03ec0328c5503263404091811f1a1a33e41fd8179241201da0c9c1650126342c0488cff00160c241768cf503de00140328c5503261a9c67c81790aa2057a0c9c2e7000a03ec072806518aa12ac1fd81251a060c7c0c987270e521e6c3f284af05de113414882291b8e2f3431d8bd30d69064e032861e82cb0c241768cf503de001407d806518aa0184408871f02e203240b28c451a0105c600280fb00ca31540308d0d0d4e048c67c8cdf1a01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229448d48838a5e220a452c8a528b2165c366892b0a2a131c10a88829d77134c75bc28d067d3ad602d943a9d47132c7584e838d861b144844e5595a22c0c30c8b069ca312c425c8fe4924b198c1d685871249392e1d385330dc61bdc37c91909c8b162427d4ddb8d5e1ac42998f1c8c2b15f40a086149baf11444194dd5812e47421dbc3bb076e198c98a40838106021a6e3cc5128151f3622b804507ca0db43e694350721348e04680931a450f3624883cc9b831ae435d8c2685db3aac27c42cb85da0b2a6ddc4c51751182635a84d389a6134401a4083a6aa3da404140dd870246ea065c3d3019600d2041c04f1dc6038c8fa811d01ba020c11c80691b76182420f875f1d5614e26ddc04f1dc6047481686948107013c77180e323ea40b47688dbb010536f6176949681074d540278ee301c601a442691f50daa020c6de86b502760c047c5833a9b7b4d540278ee301c647d436a902d109a3b440348083170236ee30086949b6b0d2c1a2900e9b5f04c47e3816a9b3313a477641e99b3207840f48d9c9b3337546cc4d7182fa35c26c9c17d1c2535ce0be8dea9ae3413c0b047a9850e1ea26adc4a1228d34f60d284d3027934961e590f921a5345e04c8dba820f0afc083800124c9344e2038ec09a2303f46de4d0f9d5a3ad49624d0d9476185c51b4d0b80d201349ff4075890e495201dc03b020a05fc03a4d0787d6341a684c091057a3ea24fbd3ed0a2e27da683d095007e50da67ec66519fa3e149254c43a13e15e48a54be9a7da28542968be892f711e44bd8472967b2cf4607865316b52cf6328864f16791de63bc8b5b0c9a310a682c6510c9e2a32382c6c70b261c12681c01b279934060bd8c6699fb33f42f54cffa7522aea67ed12b04ae17ca67dc0fd243933e62bc933099ef086490c4cf5843248ea528c57514a1339677184228e871d0c7274ce1814e4aaa13ccea904f20b848c44cdf8b0e3cda282c50d0a09335610394de999b1b249ad4cc58ade44fa65dc571245532be083807c995b07ec1164ca9890e472a5dfc6b3177d323e2bc9112937310444dc4c8b889e10c21e5c483079531fe3338f3a98eb0aa47a44c5583ee1e5a4bac58712e9311607e93a0987700e46d74c2d80da4672529c65f14a5306e2c091268c0f07343034c09883a29ba30fc1c10c3d2fb632a93da97b7045ca1546a18ada1a82432c64910c91536324854c9673193c59c45b38de616ca5ecc64f24ad2f36368860e977f1344799459f8d92167a5cdc589260d2d160bb8e5488b315bc22c4b3b8ade485254ac65d267d294e384934a9417187498449b9892e3f9a49ccef9197611e242fc63d0c8612946da485b881641e242cc0591ea1215e0f493c490a70a549e34163840204cc0e4816290a3157477b484585ba18e488d483787d2522241ac4b30cba19e41ea933e90431abc2d8481f829e05244e4481d8b2e4062403c66121811f8e92f86b122391f7e33183ad13824b9435985d327be44b4982476f8b2e1e923a1d19b1f9d16f632e940c898f3f144a841438da24aec94c931505c235fa023c4c10d8614842ba86db221e210441f88470fd21fcc407861525b6141c26385bd008e078c0b98143021a1d0c3b747dd884e419c21245058aea14123d2c2190f491f6e10f852321e9091613682448fa71aec89e42f38d760bca3e4c34710711e9e1d68c6c8f4b393c95792188f33132c9c8906e8f2b37e46e0817919a91e262c2819d28311e1e32994428f0b173c0598783874a4b923c0c56b18411dfe6f48db102f232c23bdd35f06720cfc16f81ff06ad06de40187fd10aa202c0db85be862b195c18a47778a1647ba3bac0d50d664ada0c4c06300c206223b9c52f226d1d7628a895082e3142c0b84759a08642123abc57727551a26241903c8d0b1a243424747874a4f9239bc7370e8e2b623a6d0bd07b11d2e00f802f02a91d260178033282e45141dd4747a4061cdc1c38aca8e7b05340a389c88e77016c8474737999a480a225c47d0b06112c23a43938bc601ec97083928e2b125422141d783b2014c0eb471380b201540ed470da0621a9e6ad83388d1f46ec4dc46358cc24b5a313d12b26e1188e09981a68c43014c995461f826607d40d34607822602f602980bc8b6342f41ee45a389a6134476545a18b263ada2ccc5bf248a151a2a4c56d0b2647e42a445518c860adc250928089171964977447f8bba035223bc66124b510ce017801d04b5021e0278086880b196c14382b687070e0c22443e78b0e30821ebc64f0c9230221e7c64917d90f269668c3a86a319549ed8ba31db24a4a1a0c67721250c9e37c847c864b094c191c14d06090c7e352857d22790bce2be814122790bb629782ec85df1484a0942ed8a2e148c60d42e58b2e30b216bc1f527f10b2e1658a0b0a162852165c52121d90b265e1863e858f03cc13942c599e233cc37f8cd68563311c95a42938caa38f47f6863c850301b4041427d995e524a13ac4f1060909ae0a3916284cf0d1c32987da84c70d1c32980a10afe3afa130c3a709ee1acc972425d8cae0a3492590a08483102c34842378a1e05c2119c34912a5086e1438ba283e7162427a841727bd064e96180b282e313041c6857b09b50596768902d0d35056600e81472831055e32d82870c85049618d835681b300d42ee828d01a9035e0a993910609) (ReplayFast.packedGroup 6 0x22be00c8eca81f3006407c4035803200d2454c0191d55228600c8eae913740a456748959db60cb2449c6cd21b12246361850f2215223651e8a4f068e2c62445c6511649221e327864917a90c6618c9278836f45d435293fa836719443248b2e835f16440d992271e9a1f9c0d78b4e836706cc0db941a90ff199c05c82b690f3185c56648758032173c21e90a5051a21d426983b118a121d600c843d0b9e4294146887110e60ec41cf944e81b30ebc06c487380324adc0d1914d087a160c32a8f25097239441a0828b0c8121c600c92b7034a453421e8655066e1d643208eef097202ac643486b851a0ce2431c0c3248e014c27c47f780a60154182478981ae132c0ce815122da4adc3c447a38b0a00640ce87a32266053475d47c58b0610f406a83370ac911a65f1846917e11e8e182819d27ea1c4c8aa941881b300641dc92b7034a03623b6c6b50d9b006482145a9864a16a235ec9f717d1170e32c8f3a8b5300648b59133050a134a112c1f5038208922d2c31726bd167e1ce8f5e8ab3140c6924313803205345fd43118032196c3d482870c8251cc0a242cd84da27d2108c1232035056e098816a81e330540b540ed859a344206fc36d071d029e26087d280df3c0c848406da30e083a035c2fd18ed01a6335886480bf16048b24027992e367c0be8dec804719248f5401990f201b402f821f01da037c116806b00461b6400c8bc9004e03c429c821103e6236403484cb062101b602f821f01da037c116806b00461b6400c80270a12084446c875d108e203c034850300da170a034c06f00d24bcc64f406d8046017c10f802711b21d7442487b500d6056c07680df045a01b428480a700d2120c28184c70de60da49f792ca862316a42818d7680db01ac01186d90032009c02f80ed01be01b4034822d043e32540ba8d7b0423054429c40ef8a82110a035c05f043e01b403580ef01da037c1168d9c81df03bc472805f043e03b406f806f00d617ec1168da6804703bc47288ed1792009c29992df01da037c1168027042201bc036806b0a720ccc9508d9d0bf6369a00cc89b00460064188815501da037c11280270422017c03582190a720ccc950887911a605046b74311804e2f24299850910f2236446288ed113615e42cb84c681df029c464806d00de15643088669004e142402f80ef01da01ac03486bd06222254439896d1306175410e878f121e0d5c0ae834b258a32146d98dc310c621a43d187f70f6a0c4c2cf86ab12ee141c2d28ea1229e0d9c10988bc862301bc03686d10622184a35ec6bd0d9a2dec47046bd80da01bc10886110cd2017c35e88610d9a0ccc96288c08d9b156447646bd8c921ae4036806f0c2219a44128c1f04f6156401386bd105a15d4476853311a51af62ac805f068a2364476889b0d9a0cfc2c8819d11b9156610886d90eda01b403786110cd2009c28489528a53087c2e1430d82ba36a2013c6bd0a52029c07680df00de01b40358069045a009c49d888719c224dc29786111b6e36a46518e070cd22ef44a9848f0ab1009e29480f100de01b40348027084a12ac25a87c5061a1844222868b10f203b406f822d0a52029c02f821f10d614bc28b896c90d701bc0348db71946381c7058ded091234ba3e2c05f112626044a4852f043e1dcc2bb8f1e8a531af429488ec8f3f31ec0bb8c6a8d7b1b342cb88d88a53185c360806f00d214a442086db1792108c290852f11220e9c4454529814e1fa429488c900de01a421145298c2e21e45e488e1074e234c1c2852901da037c0358069045a323491444dd82a23912188c5d511d10c36037806d0e1d08be1a5877684433e0442b42118d7a084444589d51d2e1af444a888d0eba211c40785150d86017c43a821904423f3a108c6bd1d2e225435e821100d601b4194834905d62232110c06f045e37c40358da10a061af402f806f00da01ac034822f115e36846f88de919320d144388fda8423084447a852100be1af407680df00de01b4035806910d608b443f8da11be237a464c86c51d5a0c348878849091e07c43da8bb906cd084647a852100be1af4110821110fe3ab4420883f0fd23acc3cf88a10d7a21fc2ba88a907c6017c07780ed00de01a426e86ab06ae393c962859b06960c4466382cd0f8a396a47ac5210aea254426088410fd21374450c13f06011af697c806b00d209f435e8e970a711af607680df045a3a5c02f80f101da01ac0348d7d2546054410f8da10d7a25b428185af1b7d1af6035821f1b4201a413e8509254601b43bf80f111ea2284194929d06921af436d90c9109236fc3da850306c60d1445748a19d061b6c423880f121222842818f5891eb057418688af068a3f32454ce9700be01b40358069014e24ec97c891313aa22a4443834504261dfc6d0949111ea241c1868fcc9227221c03580690a7e09f247ac0a700da01ac19491090692244c1a188f521be0bfc12a89370c2e24d2489c0a700de01b41b187b11086087436d86c1126d24462778300914b08643bb4883a8160ce2437c48b0d6645323b6c34900da01ac872833480bf22948ae892b123606a448880f101da165c2d78047122e054402f856d0aee247c48984cb0746222202fc75d108e203c28a8597177a0bac16781a910de017c44184c72592043410581e5102235dc3b648838d7e220c8ab8f20914b)) (q (ReplayFast.packedGroup 6 0x7ca600d117081613da59ac8a92371155602684f6895312cc25d80f885f319e41ea82f90706183217cc67907aa12a2119c5211669032e60992f080ff05a436a86d90a7201fc259867907aa33d4670860c80ff1b6429c8169180208cc670826d0daa213403f9487084a107c041900b1a160c1203fcce104da09bc36a884d0c1a1a541e9855517464364a2285a505f20cec03f80ca8aab1ad468983171d2e1552689c33b067204ec65a84d503462312119c6d9059608cc689407f909a007c00e807f0d0a109a6cbc6d51af9344e60086d90a7205a45b6c6d50c1e17643598695240a21346be835506a63a5ca7388c5084e2db459281a513061a164bb868499c3180c30084252632320e7898694980305a436a84b5097630045d1920506a223946164c0182d212ec36c8539109a3004641826f19c203e2672ce9f19e6374c6cb81751b21338636a884d177e1ad419d947d0276135401083d306ee3392641c16909761b544268c3298833bb47524c33977e35f2600c84d02d212d425d85d70bb21b545df83391d360cec6be8cb5185a067c330947d13061634129868d060a014c15c4bbf86a630ca472c1a306aa0cea45ecfb508411cf602e868580b60c12305cf15165d15561808b81292908ce33486d5046635f2108cedb067505a60b486d90a7a4fb4305858f225e1b54426855504de09b410880e501ea126425186950c1a320c16286f91179182e9f686d90a7a05a43058669177a3b042658cc1183616049dc8e5b11c9182e9f686d90a7a05a436a884d0aaa09bc1368211250e182c3068ecd058a51ac2c08ec11c21182e072884d092e182c34a88a901a60be2108c26d0daa213410882c50e9a1832162c6b30bae0b122aac84d0c1e3aac35985d90bae1be4162cda709e905a616286d50cf21d343348525177a254c2c78ec1069205a43af86850aaa0cea342c2c50cf21b543a685250cd22ef42c78ec112a60d240b4875f04da1afc339867b0db214d4268834919fe21347758e9b28fa0cec34286f70d0e08a4a3580f90abe3afc7878ded06b23a0a0b4c6d5043a2efc6cf83311db605a42b442c58db214d429286d5058a163c39e80e50932128c24f80890c1a336435985a7226e211c5a0880f28d6297c2df473da8d20b1636c85350a4a1b5416286fb0df239443488eab024609bc670808905f2162c2c28ebb1d820c5c73c42c599fe149436a8d1319c21cf40728c01250e022436c85350a4a1b54426820f0b520c94760908f1cf21c747088ecb062e310415182c48e7b14946898ce104da1b54426874d0c1a17542eb873d06020c5c74dc20f064a245a689ccff0db214d429286d50bea18443078ef911721acc2eb85610e9a41ec76092871d3a1c747218e9b19e23844086834f069a344a775d1832769369e0a98da69dc316bc769c2010acd3a0e5ea93fb110f3a0c4438bee9d9b1624359881f09e9084642686fb0df2161c7288691127a0842765d14306713b0663e861d25d13afe2c18c870ac202ac2694895912a0cea75dc3b5058a3abe15183388a4b1494563850f15893aae308860f0bae1d3483d80f701ca4e0a750c3130601338636c853f045251ac6fa8e131c220c5c6704e9786aa23141074e8ba92a10cc17f4d7586260772619c35501f10b166ba82c5241a30ca741c8870c962f4272dd3e709e9149630e852515c9395e35f856d0b263c82728c6fb0df21a4a722c9e50c3a2772620c20b06ba310437f8e569c17216427c4dfb93e218745074cf58cf20f543084bb5868a33d25cacbb50c3a2e526eac4970e99371698d84b50d29300632a8c009b87081c07c4db7a66e10826d9c597008d369e0a5803485e713041794d9f977e46ea6cdc6b30c1d35f619d8edb066135ee136821c9aef052401a4d6f8cd2254a697c4d30d1d3496098832e983330645ab4d178b2e14545de4d1185d629e2522c345148a4f045304bcf82660552531c43b00f1297e2ba857914bd29765e78a5d14c5299e5338347165933f6220815699c31bfc6fd4cd7864a45540cc8892997f06748a785a9040e462a64cc2530069325e1a3903498fb164c8d84c258172162c0ec471982ba1c6260ec59325b130569af8f2e980319f4942849d21cd2fee6e28cd702f237ea5f4c80717d12fc602e88a897d316240364be58df60ae25e7c5730afe2f3a52ec57114b92f8e2bc8a4497ab15e42bb8a5c979313e41828bb9899e1334129824d00692eb69b98976973731f45cd8de502fa366a5cdcc7d19252dee9cf8c1a969f07fc9f84b2f8e960c12592c1a70c4610cc18242ed822a030200cc01905d928f600c8d168197006406549f580323752304c0190c11134e00c84d290b3006442c49c9803233f242fc01910bd207e00c881e8fbf00643ef475980321d6212ec01904b9168e00c85a28c4f0064313474980321d224c1c01913911cf600c873c8d1f0064347434180320d024c0c0191f3525de00c91bc92db00648fd41458032051200bc019002d252600c945692770064a2949378032513a49ac019225524ae00c91fc923f00647eb491b80323f4248bc0191d15244e00c8c00921f0064612490980322f92483c019183923d600c8bac91db00648a248e9803232fa472c0192071238600c8b9a91bb006492548d980324972469c0192041232600c8f28918b006480e48c18032440245ec0191de1) (q (ReplayFast.packedGroup 6 0x2c7a5a1c84d1685090603f82d30db208cc23a89970cba17cc12083850d7e0c1409f81330db60cec42083490fd2137c1758ae09687237449a85ea933b19d493f49978aea15dc5694991894a2d0a3efd5110d2109ce1398bc3277d090632e884d0be63a3446e41aba41e0ce2041c6d900fe0b4c23a884d0cba496486186d5284a17341c283ab073630c445782510c12505404182cb282212fc09d81590df206ac334825e8357197492c824119c5020e36a86d900fe0b4c23a884d0b9a197492c83ab284a09443048351073622bc61880832186491c29c82cb0452173436a9411170204e409d8c77035626444ce8993281e265a041c40f01064a6212fd137177a210412f8c1288eb1e0c2e883a518a212d43a392c3109a197412c825508963ed456d84270fbe14e2225c47508963ae46a34adb81763eac630453584324dba256c4e30d690b4e16985350db201fc05986bf1b2e14bc36d8847101e12b456d8ab095f30bf4a114adb94562be456344ad8c3651ac2568ada9a1b08645154c97a6660ad21d8c84d0be617b41d9893485a74fb464b85350db201fc059865d0452365c6cf82d31db60ec41908d0d05fa095412882591b5e00c409c83dd0d6a173c2f38bb1145606ac05d8fab097231826d7c84d126a25dc9724d0d85a601fc32e8d0d02620c126c5d1f314610ec6114807f1afa0ec40989494876333446c5817f1be90b4e03f865d1b3e14d46cb86d9016608a464b8d7d27da213413e8c77191a1d2c89b82fd108217cc2f68d591a1a1fa41c2839f07622c2c35986af02660b4c1a48de30e3a254c3348daf097212c46194daf8b1e33643488c7d0df24f8a169c33127aa483c5e180e301e603dc16982b31ca202ec2d78fbb1a72158453884df151d367e0438f2b0be5365e4d3861b136535f61d6918f27ed35be225936508e9343642685f3073e23b264bc6d900fe1974426853f13820eb449285eb1883174c6d34af98b2e3f3a509c4b9096203e229ac07f0cba213436a8c6d284a173402e8a1300fe197429a9159282114d636c807f18da509402e85cd0daa02cc42683ad073e14d494a93d304da020c30485a728223b941148c4128d63842509c9c127a609b459a4a0b86860d1451f485f89824de2399cbbf06711c6e1cc88f48313193c8a4410fa66e217a03fc07f1426344c4d88abb043e1dcc423880f22e2282c4718af7021e28d48a7834905d62bba087c21f0ee6211c38d818910921ed440786bf0af20d147e793fb0b8a3f6c1b1859d0b36043c1a687330ca63dc2509c07f1a26282c36c861713662af410f8773107e211c759880f22e22be464b8d0d229e0d245094c978ee621243da8847101e210410f86bf0af20d147e78c9727f617147ed83630b36193c1a691a29a271bbc30b8d0b8a5e26ca50fca1f19c3165c5774a1f8b2e23a2177ca1f0c2e0bba5dcc0330042096a5cbc6d90c2e343410c8abc96db185c3278ada95db185c4748b2915b5287e30b8e5715f1284e7de88e98c2e2bc243cc2ef0c2e1bba300c4f5082e13e2137ca0b10f2282c565416981c22e5a078c6550ce61a4203fc07f01e205a442681530296260c36a826e82d303c403f86d502d209be73c85a682d303c403f81690d6618041d1826e8c0313e42c085a684df03c42d3884d00fe1acc0b483a911d203c42ea85d7285a16040d2856681e321340b4826f096603c417cc4bb177d09be03f884d04de054c0a5898305f219cc1668b3485f31b5403f884d04de054c0a589831cf203c40a8834926d22cd413d82cd0cd2254c297851515da283c2a68a1284df03c436a826f174648142d2830084df09bc426807f01e20d243008355060a2ee478a820f1d450b166b7869484df0b14426816900fe03c413786d507520e8c1a886b5099e22a41aa8305049a08ec1079316858b21340b4807f01e209bc1a486d50d66175430083a305f20b12300c4f709f2142437d86f91ade1a42162c0f102d201fc1808317109a2efc3598349058a342c2ff8b6c858b14242068d6f0c2109be2658cc10b0213e41d488e91db634f2078c07f0daa0b1430080f109ca1ad2078c6d500fe180473c826f02d203c432f8587137e0e8c23e8fb508423c445d1860398ea0c12078c6d500fe18040b482c504de213435a84e109c62f240788695060a365c0419487084103c636a807f1cf20d4457d80f1276a4392300c84d00fe17642eb8da702d209bc6cb86010c061a541828a1f1d5e096a50fc3a9009e1082162c26f02d201fc16286d5109a287c0a986b509d222a4213826d1b5e0cc250fc6d500fe09bc0b482c5109a1ad46708a1f115133861d484270d07013c18242c582d21b546708d7c84df01fc36a826f0d0e1a0c1628d131b3d39e626586b49b3f1ad427086fc9a2709bc36a86011af90b1636a82c5143f09b46be42c580fe1b540b4826f0ce6213433d84a9058a1ad445480d3143d0b1636a86b30bb2175c3008da7066213dc0b383a911d109be0b484bb00fe1b544268c0104da09bc20884170c1a1acc2eb8da71a2613e2137c84d02d21b5403f8c0104da12ec137860d0bae0b146d38d139ca20c14124833884df213436a8c0104de12a413683d30816180c6d38b3509f6034c57d8e509803213430786110d6617642eb8da718012bb628a8aec9a17109427a811b0df649ba2aac3a90aaa109a40fc6b3103e) (ReplayFast.packedGroup 6 0x20947598b0523d6149451c40cb8d8a011c03f84b50896032c5338abb14161f22533c07f0c2e2e5c5558a9726fa2af2528c1a5275d030e9cd8a5101862b743298a9894a328b43258a388897112c3a38a4980aa2b6a4e9c6112636274a522c3130609065612888af062606524fdc6951ed618424e9c5610d62366a362c20f0d89032e3798a510ffe15d4065498b8aee15e451646c580fe1b140238c6d07561974a12825116861b6478a813316211f263ff87c9273521264c589d28fff3ab442487b51a1e4d144fd47c98f922c4c3248b148f9319343288b8c8d8b01fc36c83351d16011c03f86d90d8a285c1808f1502a6330c81983390f9233d40ff835721922c9433d8dc518351b1603f8afb05fe0c0402c8cc3239a0ce2360d42f11410f66290939a85a712a49b141b389521a52076c07f0af22922065c07f1545011e02386d90ffe2914065804717561adc51581b315862a2c3c388411c7e365a065c07f008e2eac52283d9019603b43608a5f151628ac5678e1d068e0b4a076ca5f16e203b45338bdf0d8a14849fd4a45808e2eac52286d90ffd2eae03f86d904de2dbe19a929e8197161c32f83ad124a508c0a580ca948b186c0238a45160b2a5c1a38a36948b291436280471609291630d80471489030e35b86db01862102582c61b160a2a5c9ac8a36948b01fc55547ff816609ba2d9cc9705650f66023826e836701fc54f40478db2011c1ec81b3186216cc14f8ec1175633fc35e87fe8b6706cc1ec8c310b6633fc5d5807f1d5a2dbc41f8eb314892dbe5e28baa9633094445441b3808e01fc36c884d03661974a1289c104a2293e6d38b10911b213c7598e4f069616dc80741b383660f642d9c52f134d06ce1ec807f041e06cc4468b6f0d8a1b6c9fd88410b662c6435b9443149d06ce0d98b2b0c9a2fba5e2cab11a1a4b4a5b7c20f111a2dbc5f181b327351856333909887b30f64618861d0c292e5603f86d9142d073e0e78d8e952b301c66783f71cd52a2673683f719a12246099918a87b32244023865d1382173426f942500fe094454483d9152a1f2433d911a952b0f64a028a95196a24f43158338951303dc33c8eb904e21a5424b8610950731dc6c88e22912301fc023889114c31b6446d48918a5601fc30e889115062a2430e807f11222a0c36292e714c122465898a49068e2242541ca3f1506295c9cc85b323b12a265058a65868e2c82530cbc526ce490a448cb13171a4d5c52447038d7e1c0a023c04718621b6494a88910d7e1b6c41f8eb300fe2ad455193c115c1224636c9295008e31b41c286d90166224437985251b1522460238c6d070a15d435f9141036e4b6c548864d15e51f2619c8f1503fe18aa292c347068a2a22023c525008e18566198cff15de0d2c17540478c3a2b14426807f0f92187454f86bf0db620fc7598615035232fc63e8e4f008e2e5230ac61d0db620fc75988410fd218549e0861d1bf62f9c5308649068a49aa30acb95149e185472247c98d7e1f244488bdd16562fbc3268ce5041e2992672c34724cd22463e486bf15ca2bbc36d8505108d1f2630e81b3041e1adc5458ac5158e28ac2be88910f91338e7a38ac8986701fc5544bf39306183a5d5c07f153e18745544b8182623f825b9c5cd109a27042f593d304da097a596c5e709590e7e1cf945c92672e040aa485d80aa01640ee444b8cba1e0c1d285d10895137e1d6945c88eb15dc42e8ccc87633acc66642f989a61582169c64d27f50b163328baa84bf17341d98b3484833e146d39162827300741d980cb076103b65f9864d1659032e4e0884d0bd61acc3578e0a818720b4a2d864d1519020e0a493de80ff0b4c03f865d109a020c06183a72242270462894230d66174c12a8da709f21be4499807f0cba020c16980c32242174c1d386b3109a27046d384f90df209cc35784b3097630ca061c0830db201fc1698475109a030c6ac8c5104b20954128839b11ba14e40658313027203b45b9819903a904e61288259096612ec5df891681971b6403f82d30186356442685cf0a72094462888dd046608a406581390d6a0c84087d46b1be9032e03f80c31ab21b641698475010621342e785390d7e094462888dd070a08cc4cb865d058a0be412083551a7a043c81686db0d2a210441f86690fd23acc065424185f20b1403f80c31ab21b641698475010619742e782510482213429c86bf18a223741c28233132e0cc470d86db108220fc3f48eb3033e0694087902d0d2a19a4065cbbd04be032c6c884c10456137c0a08a7685f301fc16986d90d7e08cc23a899709561b6c423880f059351ac2e242c580fe030c6ac86d905a6020c32e85cf04a2090429c823305fa0ca41a482c906aa043c81682c4821f21343ee842501ca043a164c07f0cba020c06185cf1ab20944120832905a6213425982f88483483c16440c380fe090412a820f01852dce7da80bf01ca1f72076d287205e1f72061c6d900fe0b4c04185390cba090412c8251168600c412a823308ea08a40618f15034a3b6c099858d0dfa03b45e1833906922dca5e1c28f05a24692076c5a707c6213425984bb0d0e0f847718bbf19ca31dc19c8d91241e390c6b58cf101da3a525b9c233132e44dc4a9871d109219a43da869505ce2dcc2c9946b06ce2c7c1a38a5496e744dc42487b527360d84a0f8b7313f2)))) (q (q (ReplayFast.packedGroup 6 0x309a41cc83925fe30a4608885f186d0e1e1c3838b181d0e261c4838b17fd34362b185690df611849b28fba99ff0d1c1a18a5a99eb1acc81388a899e308644f549898da214f2307c9890c1d2b9e49e8ae694c70e74531909895cf069c8c545358a6a279a322c597186d1276252849d0c8918a657393bd0c5133be6e68562940f28448cc8a0699db0bfc1268ea099cb0b8ca024cc58b26331266dc20f067607248c34c679fc60c125f1cb7116110ff65f1840907fa100c66d4bb197623a149924c5798f6319c0da8c5699bb195434d429788120a5a298c531168e149c4e64cd780620eea668c52d0a5626da5f8ccb5076a340c838815122462fc427a4cc9860a174c2e8831297c72f8c1fc840119d932d62c4858b076932b60a883b4992f02cc1da4c41a7a21a4260ac67317da30545d14c0799be0ee25d5c65d0ba617c218cc31919611af635e93ed175530062c3847a97ef38cc0be8db087d733bc1f54bf597ea17e42fd8e6e97eb38b42fb8e3697df2a6c68b8a9087e3330c5f343199c5a0fc47184211863208425f3c63f0c82026c3664be39d12101c66e493380b624ca5efc05b07752f7611d8bc2949f0aa419f4519949e3a2a230c4612645143628c8c37185214345fb4bc5806200840aa42a3854650a2183c05b00ba0c1a360c6b30d621b025b6cb6d080e0fe46644bab8a5a144c50a4ba7a4c2021c1834b978bae17645c6cda706012dc656f842b15f90fae7348cd107d639b25b6cccf0802399a5a1d33708e52ce60d2833e9633026404a82b6928b27240594929a44225122acc9290ab12c5619f94730c452c461cf88af11d92c06126830493130d141a189888c4f09541d3862695db01646614adb810e2b66930830494af0224025926117e9293e17f83011e2a09645e74a1f9cca24240124913a42e1994a23891293f71934a214627a4a2034c3134241a42e19944e0824087ff03f41ff419f8052067a4f0c84d19ad1e8e91f87a28b5348fc2d4426f84de3952429c0fd10a51d2601587488d13041434448ed873e23b2166c5d9059926ee2c2916086ef0ddc6cc498d824232b21cfc5d1073d25d60478d2292a71adc6e0469d899a25d22a8c5510c7d031e0308f6e815f02bc06343938af2444201ec03d072516662b6859884cf15fc133431f8d3a0c7a2d0c56d0b4101d61618074929302544a443ff808a0ffa12ec09904b91d2600f87488217042ca724937867a24da49dc65b2891241e2bd8b388c4f485c31348bd867a24ea450c90705fd207e40f8219237d207e52b821f13311f2694d83008c1f26341a389ba877b016c1de45739d62462a2accdbb174d131e913917102562cea138c3a702a2448c9ef8259163104e615791a8821f00cc1be88a08187198c6be4047808e28b42b88a32808f15fc2b98ad68003011c0618001021e1984263835b152e09c409c86f0898f011c08780c3152e1bc425a827102731f24379813886b7161c1d189bf08fa4cdc45e413982721f2450f851505d60d6c26342ef874e508a087c00100fe1b6446d80470186000408782ef172a19e44268a6500fe030c02380010cc2043c34d86f9109a2e54129824d115208a436c833505de19a41488301218a4a6c6d3839909e610842848fb51dc605a42ac89e1177915666fb8df31a5237bc6f885591b410f4e6d3830485df01fc36c884d142e09344fd83d3149d07fe0ff8ffc821f00040618047109a043c2c4881f02a22f240f9840b0d62133c18282810c25043e06180470002034c25984bb096a198403f86d9109a285c1268a65115216cc9af810f0d0e43148c1833506023b8c27684f10845043e728810f0d5e3002087c611222e183c9d68b36820f0ea402c84fa80030004023810f018612d4732839700fe1b6442680a3942e09340514001821e030c0008107152e21e436c807f142e1bc442686bf197e1b6c41f8eb305de19a434a82f505460f2619c947306ad0bbe6878ada84e32db456c864b1601041e02380c3152e12cc25d84ab0002043c4268add069221e403f884d197e0bbc4a98e5707910006023807f0db20004259867907aa27ec50b40a3866a3a82000c0c315da17d408781a90cc20a4402383e300fe1b644268cbf088e041c11980e301f60bdc0568271066a14e473a8d531ce23934719800101452bb602384bb0186041c087462b8db20cd2083c07f0db221341928a1714ca093456e81070c56462c1e981990069041e03f8f6d0bea0a441f186d9032e51cc0fc82330552075417e8fc70a7238cc66881071c992b7619d8339032e475407c4adb80fe4fac5c38617170902a612980a905712a5e03f86d916dd299e0d193cf0ac9043e03f86d9066a08cc29c8229021d299646282a328e5067e19c833b0506067c07c4271a6be09c412682b294734f3c8c54a0b833e04f2474c617141d1f2609c8aed16522b6209cc8e915dd020e2c49121074e04e4359808312690b962c982e48d8b237497240c3841e030a076d31b1de6108a065ca0b14ca295a061c0cb0d8a011c061850901da344a378cabb04c3185c55e40ed909a197489089c118820982061c0cb00fe011c36c884d0186197489089c10ba6293a061c6c50d7e011c5338abb141603b425a898b018503b6505807f0ffe03b43e440cb8466032a225c52514520d0c51240cb8d8a1afc0658a690db6030c420883f0de2) (ReplayFast.packedGroup 6 0x14b4600c51313591186114846095f319748bf870922ee0954746846b1d2d277e277853688c328ac4d3946b18ad01ce0398ff10a6e277a039caf922c60cd44ef86e118a20c1412c865d22fe4b942e88e8d00e6118429b8c011d2f326c74ac0e321393a369a08a05077d277e19a870922e51e7e45484f68a3731dc4ef948f0a36084c3cf4c198d623062745ce2d091e38d2163c6d3058e0c040a5832d05fd091614282449d13230415c4a778b2629da742d1711e82489a09ec33702793a0e99b8c1a90731b1c3fa482190422c2c2f545058a0a219a286ca130e0d0e1e35c85e11b5e0e1c61a88390b92143273dce7516122bac56886490b920e2c61a4cfd8bb633f273acac1068a28ea67eccfd16a9392e4db8a3b1be62bd20c4c6b90311378e2bc8a3a9a4b15d4575430384da392a163c30306020b1c12682fe96af391c7a08df286572e4c3fa43038e960cac1818433065b2d5c7b391f5065a03cc0b5474b85fe0c040a6814720662d5a195c74b058f0b1c6f18d2516ad0b1e196832b058e056a738c9a9071a26aa733c02f003a2cd429b4e4da4e611220a7c589029e3ad49ef4e4b8da630663598c189bb73b6c7268cee91eb44b448744cd899a23d41d7814f09f536de83e83b909ed360e02a807292733be449c847a99df16046774549898a152268bc5871a2e3002677c4cb19dd31c6638820e99132f9c32184a1002d24ae34684788e37026404a82b487e3051c50f40a38e3624aa012c46307e2162c00086d9004a317c34686871d8e3224051402588c60fc400086d9004a10ec04d80a29a0b305413743f188c6000468285e10db2196479c8687066a285c180814d07e13416000865908c61b642f08a17146e502c1f88677079131c632c93b118e219fa1cbc65908760e5ca464c718cb20e7421d948c968336dca464a378b1602d48f4494983320cfa378c43b0069122e37886b3091501ae035827c90f312dc7ab486b91521db23a7cc8923860a3401a46f1887a2d0221bc659238618f48ea84368917162c21e848b27ea299c3a7467f90d6245a231c67f0002178437884630002175433986d9091631c2378c6170db219fc2f086f104de376c5558a37096a1ffc28488790f4a463417244638cb2447c1438949185e2cac53286770f521a54231864098e336ec19a944492930a1c638840506722cac4a44c2f850e0f2206cc0d910e52ca60c692b6954302dc15c4a1b943637cc6174871887a055c88f86b310e1220e2bc93a68cff17845ca867f1542000444182eb15a92ace39890d29543178433f8d05154228b44c58e67156519fe32786171c9600045948ddb050e360c33f83c89c97112c5944a778b2e29da441c2530692220a6edc6f1068a28da594cddb1652392a58ac301288a2c52737c42904f6190a736d251006939a62ea91b8965315fc5944e4b9c962ca4733c6b7043236d2594cb291461392e5948aa49bb72ca455b49138caa03cc16d8d8a90eb512c43a488384aa220a122c5d90489167e12a8912899b13342cf4c439bb6392a5b9d0b916e506561a28c4281cf039c0ca4cbf909a32fa179c51105e502be2c580ae94cb2134532481d8d92207201ec4010079252608a89489a43051c18242ed812e026c2b240c185da3484060869519ba4a0a732c655041d39562bd8ac485f3242417c499d8b9e195c321899d23111a5e2d78f4b094e1a5a726c205198139161d5839b122d046e08d82b88aa30a1c2a84e43a87e33ea49dc93b00ae101271fca8f0ca62b4a71cc57f267500de7078deb006e328a70eccc91d89386e90794329c17494449a4dfb9ab200026f9c517279137c643c939a9bdf19cc5d18bed26be3b6430844e7a30e139c3b64b63809a416206ec147049a0c4c4bb80dd16c5373e7b284249b9b28742158a009b8b461494486408a2b14544db851715e937061a28cf89b1f363c1824437886e03e26ddc33f28e62c920cdc5850336056265dd23502a22f241d48399160200d2599c5770aea2cca09cc05502712ba65708ae915a632ec5714dafa65a477a1dec3bd29020c12238c66101c60bd416d85b3056a11c434b45f18d66168c2f84da38d6618f25c6c2ff049a2e32614cc370a1630a2362c2510d8914562978515135936862b6857715ad2a165428219178d1b1649a86c487e310cc1f84d9b98a200024c1c98321e53666509869496ab0a1c58a446996aa1f721c3c38708d130d635c8efc984f30d47238c269a6710ac6e74d2d9b022ec268ac7150d21316610980a11a2a3164696817d09de34ca62bcc77291e31ac5a28c569b2f0c148aa81c70809363e49d805308090e861d08da69b170d0431f4cff99fe409a6bec03508821d6268bc07308e533fe3598e7a94c721340a98da70cb2298a5e5c21f1af92a1e5e58a871a2e310a42fccff10be2c8a121cb150486188e9d78a390c45217e67f885e9afb27ac10a8a5a9ad7197c25a8d53874648426a3c579133d28e6079828f28e51e8e0ce8a390f4534f68d9918b0407080c19d4163a79e058c8c54c9ba2360f22642cc9b030a05ec6424c9b993605f46d14d2989de2f7a691d18520c218f268bcbcb068a2a1a678ccf1133d344e0d0813c982325dc1814bdf978a2f7a607c1a10ac52f460ce858509a211042b34b2b81ee4bb2445c5f90bee38e242fc34514850e264458bd10ca62caa1c3c389070e)) (q (ReplayFast.packedGroup 6 0x1be46078c2c8ae719742968d5904a2197429685cf18a2356424a927f28c6144466081a512d914b69918ef32795146e254828b1b15144624a8c5124fe157419d44e189c24b942e885cf26461082170c2e10ebe4f52273c11d1dc63fcc34144e198a24c6a193c6f7064d10de10a936e873733745eb435180021b6403f8ba3043601cc50b4095812a026c23c41f580ba0e9c661413986a21b546f74073847601cc073865f096a28dc66187830b9e2f0a073c0e71986016402a89bb009e01740398099041e475409c8be927be162400486b10e264a1c1a88b9d03ea069e25484208273039c661805900aa26ec039820f23aa008432a804f00ba026409c870909c22fb40ac84a9032e001c19d41598fbe108209cc0e70272330c027805d00e64a1c0ac84bb0a72109a0acc09911b22b7209cc20f0caa47540738cc300b201544dd805d004201cc04c800903aa13840cb8bed09521f7c5d740e780e608ec04c820f18a20e6c09c917d097612cc8ea8e4509522364073413980e6083c628823b0132391410780730cba026411d8c5107360cdc0d3867502b21be434d813911920c4c0ea415998a2056446e41a78d221a5437c813929620762039c20f034e01cc27384b90b16197c11d80990166330c5dc8c7500ba01648c38d7508f6076c343863b03ea10da273c65f04762f0c51b87851985069e11d85111786069c33b82d10d29069e11d85111786139c37c80730166330c42e89711e621a5442281a68a23139c37c80730166330c39b885c89cf01cc1078be9192e31446e38bb918ea01644dd81a709c3195431c8d14834f31445f6826e80e71c240d3865d1e72083c86085cf22b24e1c8bc8bed00e6510213ac27507d2100464f41a7834e0924384820f1e7219545f041a7998601643f5935f01c6446ca22947b034d13361d280b2891f173c3c144758a16165c2ba84c1199a1c0443088670fd2203c4b492248203040468443e78e1251021c4c7450f82140c247947918c50c4663b948f06222d140c08c7a8623523c6808c6a839f32145fd410f866a069c188810f0b9a11d4182410f86220cd40e781a707ce0c1462e86d107120174266825b206608f40874389a7be1acc23a41cf866a069c36881cf0dc20e2423a86b30b9a175c1f384e100ba0ee430a906e89c30cd40e78311034e1b841c4847507ce175c35986d109f21bec2708dd5188113861888335034e0e2423a86b30b9a0f9c444805f0baa169c114808709c251ac13a8b9307d23822270c047110e2cb223ac6d10d6a043c3608d7f01ee1d321f3c537039d0ed61fe8dd517610e261888304821f1ad408793d28623213417e8335034e1b440e7853724a2054c4c142759bfa0fdc64e41cf866a41140d3c84d066a1c240d38be90a6e073c19a81a71d7a01cc1da808708ea084419a81a71d7a01cc1da8510834f073c19a870900e609d436f84e7034e18d43cc41a787ce0e24270893d231615cc0d38b251df61ad401885df0e2a0c42270c70909c2460c8c38bdd1b75138638486fb09c23f74348869b0d6a0f2431b92830491139e29b8274871331d499980e3079109d610881cf05fa021c19a807304ea0f9c8b784e716164dcc1c48ae719b1139e0e782fd04ea45bc19a83e70422021c27b838907fa24f42b943898452021c63e85a70a5a263c4e887a513b909d610881cf05fa021c039833507122c2c1da8c21045211ac28d8cd904e90e2610881cf05fa021c114851b08ea09d64c789ef13a227744f8834b1149073e1c4912315b20c140e783350c461b7c1c4870902a6052c27684e509ce1ad41f39183127a090c13a8f4b183509d69399322839f0cd431186df04ea01cc1828d290b62073a311c30514be0e2419a870900e60f9c49e8bc909e241c48c191871e962dec3114bc994be36045d8827494bf09d452ec3fd161633621c4c275066a01cc1c48ebd15b20ed429b84748e6f4a1c7f34389860a09d4039926117be2f141ee838888c349845d843898a6e2ec213ac2750609046e330811a84eb04fc13a8ac5153e2ac49458ac684eb0cd43848389230609d41828073066a1c241c491830b0231f42d3858904524984a35846087130c1439b8073066a0e2475e8cac87131cdc039833507122f7a39bc3350e6e01cc52e91230a6d297629b838987ce0e245ea8b2c8e6f0c1452e9123066a3af4039929b0a232b144d38a9f158e1cdc0ae85111b91297603983351516297452f8acb0ca22cb252ec3e720a60e2452e8b2d959628ac54f8ab128d61ae46da44cd80ba093426686e10dbe317c5d644cd996a2fc42668c5f0dba423a57cc58917912a0e00e8cd693bf49cc22142d586720b541e449bd930e15f44d5460f89ee13ec35886f90dc5046e7da811b011111d669683fc88c3380c6f3920d194901ce19a80731e562c2c32e870908c2303475e859f22fe169c2c48537282e3c6450186e322ee05b44b686af041e51bc71e867508ea01ac6c88e23134d11d67f38f31077d118619a807308c21b7c4ef8537165a0c12230c3350e1219740398b0b0dc645dc357825505fa45fc57c946708c219745858f2b1a7a08a428d847508d633644d344759e5608a428d860f14062c2ca318e3d0cd211d47118597135911d64f789bd13da27c435d865308e9118612a8f2b075a45bc9238d3d08c114b6035948f18f1118611484611506) (q (ReplayFast.packedGroup 6 0x38407180e5007638c471a85b91bd2230469d85b51c66115c87e8e2a80cf038407180e5007638c471a85b91bd2230469d811f01da38bc03a80670d2901d60768e2f01c2038c072803b1c6216e46f488c11a76023408c8cb100c2047c71380c702020a4414c82951c2a38944228e370b3a01d2080c0e101c6039401d8e310b7237a44608d3b023232c424280c701f61cc441940ed807638c42dc8de9023e389c07080e301ca230469d811919621214063837108a203b46eb872f0e563e9c3db90d50b2210ba076c03b1c62114406380fb01c60a4414c82951c2a389488d86250f9d019e08f8e27023232c40468067007638c424280c701f60394070844d08ae03b47158e2506ea0af4222862502023e8c3c5873524ea07b46d894d11bb9040614a82bd00ce09fc11a82311c2a25b408b810103da07c46ee81371b61045e3918c3a81db113422b8d5b06ea38aa063c03b1c62031c2018e32818f00ec71880c7080e0fe46588e2b023236546f480c98b7238d2063c3e3007638c418c8e2d07ca3cac715403b822e047469d8cb1065a33ec08e8cb1007603249d680c681930b0c65840c7880238aa01dc1211bd2031c39287710e421cb438f8755065a047465881211bd2045c69d81231c4e03ec01d8d85036a088c429835d1c4a38a419b812b1bb900ee06487210e5a0cb401d8e37023a32c408b8d3b024237a40918e2701f6079c134829b089a0ba4390872d0e4632c4030842301da3b3c31c8e251a12214c74581ad0aba3772174c32d134d0a6e9098d5f05220a5470a88451c4909a677c837b0e421cb401d8e37023a32c40908de9022e34ec0918e27096e356c7128853035251aa0f3c7210e5a047465881171a76048c7138e2f04d238b40f3840b1c56114c8718db91abe0a4414a85e11c2a2bb471241e79c5e09a40f38e2c84d30324719871f0f821c8c01d8e37023a32c403081171a76048c71380e1091243549d1810109fa17d47128e35250618cc343869683cf0324719803b1c6e478c56386050dd227da064c1e71c5e09a406441e781f612ac0918e27022e34ec0908de9023a32c401d8e37065a14240f3829b1b0a3edc2454269824237a401d8e3703ce03ec0918e27022e34ec08e8cb1065a1c943b8871f00c209a416082bd1c5238941748223035a0cdc6ee42e98246389c160832d023a32c40908de9022e34ec627835f05d2390c659845519f10a6e39287710e421cb438f8061189e06d43a08ec918d24fa411188531c2a0a4414d857705d238944228feb04d238ba0f3c1e703ca38d466a8e28891738b43928771065a00ec71b811d196201840908de9022e34ec0918e2701f6038424584891d1638bc66a8e7d1c5237741ae90ae89171c7c046810b1c52335471a838902b636c2196c11d196204846f480e102ff1dfc0bf848a85870fdc716403b819200ec71581231c4e04746588061022e34ec0908de90926079c843872321d1031e0f081e31bba3b6c6d8403ba75a38b424881231c4e0b0c08e8cb100c2045c69d8039011a04846f480fb01c20cb48438723018e00ec3bf848b82b63612196c1211bd2079c064c1691c690206064848b0522083c4cb832d0612122c14880c90ad621bc3c08bf9004a308404047818192265c75e8784865b0cb4064899709160a444378b78865b0cb4064899709160a44437432d80fe3da404043038da60ccc17f830100b20c0c196448b8f02122c4a24817909a02e46a8832512d2287c126881710fd25a625884b9177e2b72245cd2500fe032424594150b3e00945fc448b932e000424580c8928b03246f0886f16650c0e199868f060634ba437c48b041d1f161028f4a8f0315ac384905701923ce459940c98f8a21bc53984630f020322437ca6914e21e04064887500011e063c08a688f8b29a42b58c2100fe032202bc65f087a453443786b309a21bf484287c50d0e11e4239828d00ae24da49dc68d0e0d14d63699350886f10dc29a48d9868a33e49c58194914b1e144ce8c50910f06646a88a4f1a41205e142828d041d09ae13589448fbf0954762479985060ad23afc1a51af9144610a85108107020c0594737834a2c42380c573067d1b962c8856d10aa48f4401820b102d1b86617911f05c62782341c073174519d628b85488c6f0d2c54f46358b2e4bec66646238aba48b218bc4991b850b7e16f83170791185630a83f707de328230ace05080e327a2e9c93528b917462a085a68b4719644bd457380e63b122a9c5530b4d15466438f088a5b27f428dc10f13a90c5633285cf16b20a1c18a855101aa24ea288c5231d090ece199810e87571b447b4823884f31b4411cc709021e1b920b3c65d02ce4a4411c8449088631446ac80f701ca12844ce92a70d2908e611c833b0aae39f432e929101364c9c45742398cba026c76285f304720ecc70542398cba3b1494885d30be6319c2f983ab126d06863b18a1882cf19742968c511ab2125493f8511013615cc0d082390daa09e44b6816702624f8c37c82fd04e60ca20b3c6b10b9e12ec32e851b02ce344a13cc65d28c214b211ccd590136173c11c41a18136125432e852d0b9e3564628927f034208e62d186b4834315cc25d865d0a5a173c6288d59092a49fc28886b104720944205870f092a49fc04d896d06760684254946f0e121b5a11ccf6b047209e44b68e7f1746) (ReplayFast.packedGroup 6 0x1ca43aa87bb0fca01dc22b844f1a7638bc30380bd1db24c6c99b8de90352071c0a485411cd2377466090a703c2031a03bc01514020e5480280010c2e38dc33989fe807b13bc71580131c62135c00a803b007a38b40078ef9196238bc1fd803f2842113c1b7804a807b13bc71584ed002638c41f2803c80974b54390403d802a00ec4f6853d08ae34ec0299057017d004e025801320a60382009c01309ca13b407081011835004e0258e2b0026135c00a803b0136125425e80771c663024208853319621384716836d007a3854073871526461c3c076805909ca00ec6ed8db10a0638d486483290dae21640cf906e81cf01dc7198c09002a012c009803b092a12f427085330852039c0008daf1402288c2bb8a150a6612ac2cb8635270219a488b8b0681cf1104070c0150b4e038203bc0130076125425e804b0a12414c2218bd30d523b640198031004213cc71688e100ee140427e8db11fc238d203bce3b1a7614241f18495002a108c0818f651bd216dc71a83c3040a37746d881ad1dcd012e009803b09de216c7198e2d01ce0f8c20c839900963b3c779849500ee040c07981171c6a33044fa85b71bd1045e0ef8cb11c66188c6ee81fb040a37a46d88105025a35c2081c625109a38b401d80f906820aec71b8bf509224b4203bc50109fa01dc6d8404b81ce106465880130076216c71684ef1c6613c42748e2f009638d42d381019da63d2a025c01509fa16dc0258de90c0e34ea073c0130076216c277805b127a3a5425e898109360a4c7fd861117ea000458340778f8a38d2025c3f520063112009ccdf0dee11340258de900ee38cc0098ed108de0e8c22f8cb11a7638bc01c80e71c5a16ac8228bed081203ee0008ad081cf0fd41b8848903fa1c7c3e083c70e1227da009ce330b0e00547158fc11ebe414c35886b3026a30640b68db101ce004c658804d0826174c3748e2d0c261404076ca1111d22852009c3e31c66113426b803f03fa1c7c39087450f760e3c009883d09fe03ea073ce33002a29bc6ea8e2d07d64e4a03bc4d7181213bc6588e2b08020414073803f002a01dc39087bb01be0e3c716836b20f5039e01f801507c6104403b8e2d0e421eec06f404b8dee161c22684d7002a012c1f183a31c563f048258db101ce10742088cb11c5a00fc06f87b90f7e1f041c48729106e38d46578e371236389a073c015231a3b54070cd911c69012e2c38015009613bc22f8e331c5e263427485611c6a187c6ee854513e6144c506404b94de32c400a82091c5500560708de9020232c400a80ec802f1a2c713401581c237a411480151c620404658801708020fdc71593ad1c59005e00b81a901c237a400a8e31009634ec0808cb1007203f4081811701ce26e208bc61117ea2b32081c04b1a760404658803901fa005471880e11bd2126c7f380e7987611348544017809634ec0808cb10072005471880e11bd200ec1f18411082e213425a84b302061a2c00b8e271c520b049328291052a0a6471280e71c29040e7158e2d07c6012c69d8101196238dc41b87cb0e5230ea080c0151c6243340708de902023d946c241019c6603846f4817726da36c207dc5a71c69012e0708de901f607346c2804b196205d46d8801518aa38c2025c0e11bd203ec0e181cd1b0a074400a8e31009610747198177269236c207dc0e11bd200ec1138fb5196203846f481f71b6205d485d8d84802b03846f48229002a03846f4803b039a361407d8cb102ea43446d840fb9f6a00560708de9184604046d880fb002a38ac69d80e11bd2045c08c8e3317ee05dc6588d851f620f8c2078103239a38a2081ce2d0a0221340318103011a07bc2da8e35123638dc5fa8cb91f4e0f3208cc0151c5603ec0808db101c237a401d8f75196205d46c294b1044a0cea08bc0e11bd252c4194410181c237a480680fb8076005471580511962101c07d81a91a7600ec00a8e2b00a232c401c8e270202385481d8fd52979040607d81a91a7600ec00a8e2b00a232c471381171c5e026c1ba8c3b0e421cb442981011c49045e07d81a91a7600ec00a8e2b00a232c401c84510902010a080c23b1d4103ee07082291bd103b67198bf70306412c6c2404382061cc40524015807600541f183fb011232c200acd3b01c237a400a804329620cf2021c0e11bd203b422b810300860a44559404381c237a407684570206010c0d487311d4d010e0708edd1bd1005600a8cb11c4e34ec08b84570e5e1f443f088331abe32a414882951c2a38dc712823b108a0b741478e2f0c4a10c200acd3b08ae011407d801b003a013c0268e151b0a178c08081191c4e357c021872f002a36aa08cc457008a046408f8e2d0f7a10541ca84d91c65047e0708de90e5e3a9c0d481b105ae377208cc457008a03846f483c106da1f341c88bf50f72246c3e08e350796140c7308db081db121c2428e37123638d2070c03b01c232c40768db102e63fcc6c240fb80763b8a076c0e1196200ec07d8d85030238cc8518fe11c6a040420e80ec820300ec04440fb81c232c401d883081db16e471840e180e2082c3bf80e1040601c4105817e81c301c41058edb0efd031e0c8812d1b6101d67868de880cf120c22b84ae807705a401d8e3101ca03840718e35090a16e46f48119118232c469d8067018e00ec71880fb1fee30ea033c0671c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c408082af11da0b54182868f179e0d6c137410181da129c2588694816303e42c1923101fa03b453380b105060a9451e8d9881ff43fc9fe84d281f3197c2c186fd086a03b404d80f9118a081ca3e40f981f210e4076855d0136197c07f8f17193103fe15c92bd016e0a1401a40f981da10e421a802f003a432449b40ed8b060bb407c85a901d903e62c1932705da372c2b285610d66134407e80b7117a00d419b80f9055e4dac16f82fe81f3160c2b2856109a20bb407e80b70cbe4c9c07c86fc81fb160c533865f190e24ac3cc8a1281db160c993865f086a10e463f80ed0346231407c8253154103e645e8035066e093495e40ed8b0610e4993865f067e158c66082850d621acc01a8253016e0c1415c89331275039e36485970982142c35d9321014e392442a90171f5a079408687f9090e0b3c094850681c314149e0409d8b0615d4792843d070a11e426d809d097e2ca464740df8b9e055c1278257289a110401a40c9870a366a063c5cd0bd643f40a140a5877e40b432e92e5175e0dfc0ac407d80ba0ee4299948080f73ae457d88d280ef092416a4075980e4dda038cb27185101be206814280cf2bec75c812311a60b52031cd73192901861a592b08097148c5624045841e33e451d403d81d203aca25868080773b842d34017803a455405d400f801e0c0200ac15500b20bfa007c03b009600f400a807100ce38ac0308017001e12d42708e711361005e0338e2b007a0f8c007803b1c5e005c0988831196201140aa805300b2018c69d404580ce38ac01d8017106232c401f8e2f007a0f8c00a81a9008a34ec62280fd08a642a2022c01702623f8471a8e2f00c2005471d81c71bba15942a289ae802f36c471780671c5600f41f180171c660114029804d00b234ec65880639c2a178c6dc401780ce38ac030803d002a30242088cb11c5a12246838061007a10447168489181232c4031809300ce38ac2818e350932005c0d48075093221340318015007604140f18fe90e3e1d5440882bb01f208048408ddc802f018401e84111c5a12240338e2b181232c401f809307c600ec03b871f0f824e8c5fa8cd51c523b5c6f4810b002d01166d88061007a003c02284ff0a0238d47168499082601bc2848bc505963ba41f0406f9962142471780671c560184007801503520ffc69d8e3b038e0b2c2d394310dd101166d88e2f00ce38ac030803d07c6005403784131c5a43543e187c70e5a3c0c42b8ddd00f606a40e081c71bd234ec02280ff12cd01ee00a803d07c601842098e2d21aa1f1c78188571bba003c5e7406f9b6238bc0338e2b007a0f8c0078015196200fc03780770e3e1d1442b8bcf1bb901de658801500f501be0338e2b007e00f41f1801503520ffc69d81cd038e37a46ee822103f9019e030803d001e105c7198ffb059501860308e3300ce00f471885bb1b9e37a2033ce3100c238cc2dd8de900ce38d42518f0c80cf38c403085b51c650186718803b00de012c03e8de900ee0324063899503c638ac284803d00c2019c0528d3a80cf0054a1087290fca04341f18067035a38b46ee84a3040216ba052c219002a38aca1087270f36043401d93c305224a7c17f8c751f5638941788e2680c30054a1087210f761c7c3aa8745007e018401e83e3001e04fc01d8c4f132621dc7438d3b00a602f40aa8bcf089a049c6ee815f03221b3c07092be80ef005403e8e2b001e00ec0d48e871a76071c0e980770a7101f66f480a500fa36c40988fe1019101f601e840d1c5a106c658810d07c6005434485031c6a01f42d3854103c606a43ad93bb033a3772052c03d081a38b420d8cb100b637a408683e3001e00ec0aa8bcf024e04d40988ddd03d236c434485031c6a169c2a080a50eb606440d68d3b21f6119c87f40a59962005403ec72500f901be718803d07c6003c00a803b01be38ac02d841b081a32c471680a51dae055476f8e35024e36c4281806f18c502964268e311962042400a81a9039a34ec01c8c450e421cb405291d3089a38bc1ba88a10d31037e06f8f651961037e11480150352073406f403d801e0f9c01e40e18f6e0dbc6458cb707220e3c38585c90986489c17d86ac81bf3a1c69d407788ee45fa01ec03d001e14fa01ece33001e280a009c05b02a9003e06f8e2d007a0dcc0098e31001e38cc03b85b5210638d201ec0131c62003c71980df1c5a414c01e40df801e38cc0098e3107da01dc06f8ac680ef003c71980131c6201dc1d380e7081e038407683d50b7616d46f48f0d1c6903b671980150fba11a407680f51c6a056c27f8db081c33ba407084691d05039e0078e33002a38b406f8ffb142a03b4387800081bf13f42808e35018f2e046d840779c6638c4829841f007b16ec2da8de91c6a07ec7b1400f802638c426b803b09de1394715803d089a003c025cff31961003e0078015021200fca1087210e521eec3f280df071e0e54716836b06de38bc04d9337200a178c71b8e152026181442c400f80760f941fd8e2d001e32c201ec4ef1c56004c71884d7002a00f41f180771c5a0db406380e7196200fc025942081cf00ec7f940c789de38ac01d84571a76181c02980bd1bd206a40e38ddd018e3b8c65840c7802a508438f87550b7238d45c090811b6101de29983e309de38ac27284d7002a00ec20a8cb1021200fca10871f0e42) (ReplayFast.packedGroup 6 0x3ec3848f39025504d609580fb0e123ce4025812b01f62ff45588637159604dc561864f026a050c5678153181a19845458343240205220a9c04b15962b0c3278143159e03ec5588bfd0c6e226c99e814987562b320a1c0fb0e1204ac5fe8a9f0d962ac431b81370caa461c606858915922b1460e8b65068606348aa8a8a826b04d4095404b8256232c70e8ab104aa2a2c1a180fb025614b456289a70102012c10f87090cba4a943f88ac904560e14628820e826f04ac07d86bb0a5a2b12095ca2b156203ec56385970f4a3da454f40fb825603ea09ad1231ca904ae568812b048e2e52095cad102562b2c30b8acd04362b440958acb0c2e2b3403f8acb08c604b63418a1682572b440958ac30d6e2a5c2e786571516366c1c28109016628aa095c9a715a22ac410f852f0ee6211c407917100262b22094c5ef1ca1049e0a08510823f415c38486e1223e30bc33b847082371b4c199874a8233021c08d40d781ae1d1a08bc64b2445045632e8082821701c4059410984c639bc133410385ea1e6206fc0df062904060a88a6281ff21345d640fd8da64472076c3330da60c1c84740d98e121954339947b28ea1a4a06bc709074a4b0c25a80a48177204ca1c40ab831a455201dc5330176285444b8509015600ec2c4827102a2288402f8af90d7228744e686510dca0d0c4f5403b817614cc01d80d7139a19443268a2100e2288a06bc03b0c8e14cc05d899f015628542cb85090c4e288432786491402288c4df84b51e4610a450e89eb098a08642cc403b817614cc4cf8a150b2e142401d862701ad00ee05d8533133e28542cb88970a1200ec02b80d794421ae406b40578296054c36282ee807714cc05d899f139a0d1c6a380ab142a165c02f8a1d0b4e258435c8a2122420bbc038892507064d1c01d80571acd02ae29980bb142a165c28483a3074e2804510864f0d7202ac4cf80d7976a27aa055c4eb0156221c65d40ab93aa448c1d384e3075201cc83786af0672388405540bb80f201fc28480bb0d7e1b6c41f8eb301ae185c1a88a1113b24f044f340d7941e275c9e089e4817701e403f850908c6266450789d70b2e1d0c4f240ab8a66236a03cc3a71b3501c61d38c5080af373451140539e3617b2026d3390d2100ee5009385133d004e038801300763cf44378583246201340298079087a10e4082803500ae22bc5d540578e1200043bc89530002217c0008045155e0d2c5604053809a01c4009803b1e7a21bc2c192310e1202ec02988730fee1c1c25a805700b2285a02bc9530102000442f8779105a1ebc18282471cf62d6c5e38b8f150a4922026c071002600ec79e886f0b0648c4472805700a602ac21a804c80a70074588404d80421c2402680550e0e143425a8687272e0b64a02826e809b08a4384830500a6013438384b50a7e4a54a358e011bca483465140bb803e01c4009803b10de160c918865f0be202ac21e855f275d02ae010865f08e611ec07680530609015e038801300763cf44378583246201e421e8439020a00d407e803b1e7a160c918886f002601e421e8105087200d40388057165e146411e911b1c420ce2038c013007621bc2c192310cbe132c02f8873020a02ac03880d711ca1a3c68b843508721c346d38057142614347ec8694815700ec2c192310026132c4398105162101c679e85832462004c26588730e123d7c01d886f01ae285c12d8c9b1df6038c05d8d6b131209ba009c03b1e7a160c91887090026132c1d6839d075e0e8c06c810500e21a3c50b877b1986326c19c80f719c901c600983a3075a3cf4384826e80af0a249cb40138e7a00ec43785832462004c21e80ab00ae299c1458a1302d2168a009c103021200cc1dd84b500e21acc2ec823d020203fc0094101807621bc2c1865f12f61584941810080e3040c0848033077612d403883c1007621bc32f8583021635ec08a8c87197a25ea08ac071020600ec79e8429010221bc384800112a6217c3bc8b07109e208c08b410b9e7a1c244a983c1010200ec43785830002217c3bc884f1046042c21480ff022a2c1c08bcb090bee18a208ac77b0002184430986690cf61ac464d83c90ac60c1413d818d027e18b4543410b896a00ec437865f0b06321c4bd811501c6039434a83c90e1a08fc30981692249042601d81050b0648c448482f90b06299c01d886f0cbe3d2c0b4897a820b00bc52841038076160c9188875074a040c3a48a5111d9040e2c19231007621d439b8f1481fb157c30540718cbe00ec07e80708203197c25c934f0aa103f643781690e7a02ec07e80ff887a10d421c885121920cea07ec58314ce3d2c643407180e2015e2c1805680e33cf438480fd12a6160c9938081007621bc918865f0002217c3bc884f107621543f9882310321fbc0388305027e016c61382f90e9212d407f834906760ce40c6827b150e307c8a9866908521a546328c8681ff0004022c045158101c63bc8385048e2c0c72985e500e230dc32286a28027160c993803b10de004c18240fd8b064c9c9188b1081f308ec05840ed8cbe12d49bb8d8308f502ae32f8583087a33fc3ba847f214a19043af81a30d6619dc1a08a130ac202ac2a840b1851e4f84898403b81f2160c91880fd01da02c405c80b701fe156c01d40b1816203e42c1923101fa02dc07f81a5017203b42ad8c210cbe)) (q (ReplayFast.packedGroup 6 0x7bc0fd838308920e049c38b2b067607f60e4905683f712844f041ef811a02442238405050e0bf46a041d38b0a415a0e5c1cb0172023c04987090cc2201c82b8c0d03a6167c0f7894712863a444008829223245544a541ef83de192c327915512f907be0f78081012602340fd8955071a116c3ea8823223245544b941fb811e024c0468e9110021f64414845b22320e348aa895c83df248c3f581ee83ef1fac0a3830283e3023c0498e9083df023c486895716c225ba0e5c1cb20ad07b669f8d6d0bfa35820f4c5850b0222b20f3c5790aee22aa014c02900622e3421941e380fe3da458341e18b16205a0efc21f22e102ae143875f22a900960ef81e103c6009406580ab163607a458e40ab804a000423181e722da02ac5cf41e78002118c0f4916d175202ae055894c83c7077c55b41e194c2118a0efc46314c2078423180250196077c54641e18c2e078c1c681e103cd07a636182370a1e45020f3c0810196270c8778a9083c7000406581e70eba20fc75981e103c5079e60b821b167d078e58693c1167d078623181df8dc20002065c0cb01b906fe0098242825b0b8c6a640cb81960a7c0658151060a185c148835100e60b9419c83491a161c72065c6d9052201fc2318001025a032c04086510bc237c2065c34304c1028606e86d9014228fc59080cb19ee01fc58940cb8f62210c3ae8b4a8143194c2268a6b01962e5412386b710aa20b43b48841146a02840f081bf07b22b920dfc0cb03c604fc03f81df037d078e8b7850912a22bba0f0c6b704c609ec6dd41df8382118c40f4095812a1a3438d41d581361bc20e8cb6d01f507365608dc1147507065e58cf0836b514410741b1a6be358c15941af83aa46cc18841ad8a2e207208dc229023603ea0cfd4450545064609981c10029060e29983b280c7018c6ce417d9c0232740be8da48273329c6c98dac8257145c186411ba8d6185203ec05d20160ecc7a9911d082e01f412a82510bce460437d869b0b1a3d0c304411583321b3432c833903fe18fa080cf6901b103f612682b8818f09545fe409d818e03f44db809d136201fc01240c781fa26dc063809d13621ae44d4864f0aee0624420807f134626944468eac81fb04043848f3901f904064d280c7013a26c44d4818910c23da44d193c1135903f604e89b10d72261c01d89bd01fa04047b489a301b226944da946b0c9236d2080c09d020226c207ec09d136226cc07e8617136d03f601d89ab013a26b40bf89a3134a0d2ca358776807700ec07d80fd013a18744d840fd813a26dc07e89b7134600ec4d280fb130e0eac4d689b3069651ac2bc85970a2620e201dc03b022a26dc19989a51346261c04e89b10d721f8c4d4864f0696370208ac09d01ba26c201dc09d136200ec080c9b701bb01fc231403b80763fea063c0c701ba26ac01d887d0202261c2c4912302a2041c05189a516020d0c4d04101868a269206ec9a5020204544db80dd13590406080809d136204544db89ad0e12135c73886f30cc2135c0c1850b0f25045604e89b110fa1b64080800100fe185c2318025066a26cc6768bed088204e2080c9a10686269206ec34313420d144c3809d10fa04ac4d186d317fa05fc19980dd0601031e4d28345130e031c29689ab0686268407d809d136218644d98ebd0cc2303410d89a9135e11644da40c781f602744d8861d136d027604e8101018e26b2080c101010226ac04e865d0e1226b437184c10a161abc50c85eb0fd2464a080c9ad0202027462180fb0b2e045436889b3018e064432e89b51b3e208408d4115813a031c7a94101813a310c60080fa813b14544db9137108202744db86b710fa37ec54b825104b226844548115130e1e1c4fd89a9136a0eb40808888813b26dc04e8233136e37ec4d4819f152e26820cfc9b7226e210435b887d05221e1c4c380b300e625240a4409d936e08cc89b8847101e21043f487630cc602044d586b7033e02cc4c38a9713422694a3582c913f645c425589b5013a26ba0cfc9ad136e01e43618515033e0e148a08182833f366c4db41918cba1c2406386e30d5e4dd42f5886110ce0e143f4880f0306448406180fb1352144c3ab4183935602042608d8c8303173c26f40fd81fa0eac0bfc333058d01be32e8c6d00de09e2078ca9d0432289a06bc22928d609d2063c17f18da1b442e684ad02fe31b41c285970cba1424384808114321fa43fe92db018e14d413c40c791ae31b4a12805d0e121734368865d01ae20d42068417018e05a4078860915d105fe7b4817f0a66043c11c86af12224b920bfc6c90b2e19742848709010228643f4817f1c8e4b6c09f838522c60c146288e8d01f212ac9a6881c82ff14245518ab506961fd410f89aa81bf512c06f40e981d2244a0bbc5891975054e2bf815282eb194c71c41698bb235ea002c67d0009057e494808082b715bc0d741598daa2dca0abc2ed05f1054e329845c82930964362414387c614c209bc84d15b904d638c86ab12b504ae1a5822f2332082c8d3946a8237519c71140fb80962ac409580fb0e1204d41a4863702361fac9569182826b03ec7b4804b1596050c561864f026e2ac409580fb153e1b2c09a8acf0caa047c6068a8b15920d0c60e4135953e03ec095852d158a050c5618135048e2ac40258acb120e33ac1a1881515163acc65f8ce28287) (q (ReplayFast.packedGroup 6 0x23c049824701060246065808d1d220242065c115118d020e06f865500061e24041807306720d247aa92e901963742045c0df050e013c00186d90116447c8aa80d328e603a450b8d9705fe494418d8ea30ed903a6027824d025a0c0404580d31152037c8aa911f00061ff409281a501d21ad42ea88e70c2e000c54b808f012625942a7896e81d30c6c0744125825a0c0406f828728e6034c88f808b112621ac1718124825b037c045815119fa369a041c0030db2022c04140e98c56000a027c04f017f23543fe808f0126441c048c8cf0026237a027c83f1d66000c46386b7017e02442bd80e9009e37ec47f834328d9013e3c68247011a23fc049808f0ffa441c3c68247011a23f42268763118e013c08ad115113d013e06f808b009d03a60748107972a000a074c093011e1ff4048910701be000c0458a9704a6436c4b787030cd2224c1438b3881231e3400189571bf6091c0468a9711ed0236463808d01220d0ca3840bf8fae02fc46a40df8002000a05fc093011a193c8b4404f833600265e888ae800f01fc001c08f012602340018007009e00244798347110a02fc48c80df045215e410a81bb0ece1d843b588290ff61bd40e58e911896312462389271242155c21e855f10c5037e00480bf1232001c479864d0ca2194c49389230302245205fc009110a013c00388f3068e023c046857d028206f43b2875324822472004c04f0012084c43d4009809e44543b487b30012230c90c804f80062272004cf69017d001e06f8003011e024c00388a7116a3a440278801114620a406f80bf0006031c19988b7162a446445d400781be02fc001808f0126001c1a289211d22200441480e9124e447c5aa83490fd6002448240e98126024488c8631020e248a003c57901be023c049808d000e248474888050ed606ec10a8884800f15e406f80bf0006023c0498091222a08643b087690ff61ecc7488007018e0ccc4b78b1522a625ca003c00706c5037e08a80bf01d21c242e189150cb64b5c48c8003114e15e4049808d01be086c49188e7071a171c5ec82471b1d045607480bf022a44543b08eb30cb60a1c38491830436239c3639155223e155c1a492390c81045600180e9011621c445580df116e193c0f3865b017e024c0468709230607a41c6845b0fae04b445841079862239a074c10701d202fc00181151176252c2bf870920ae19842c0895d222a1d8c4b5812d8a16286208ac0bf0e12000c0f380bf0126024408a812d116222ac2cb90570cc24e040f488e70a1628643f491c902e20e1463688b6825b024c0488345222a1d9c3b588290389045600181e70c8e192c96b88ab127e250488a850b0341041e07480bf124e2454384866125ae246448e8003114e192c33080bf0e1215fc04985970a164e044738c311432248c412911881d302fc2c18c20817f24b400188bf222a1d843fd80bf03e225e205fc003117e24b488a876710521dac2bc834501260244009894f017e25fc32e80e9130a192c0e240e9929e1d9c3ec8791125a000c45f83450126023404880df0b9e240c32982a1258205d205fc003117e24b488a8013129e1da42bc83450d72193c42a40bba2d60c9414284d31815000e00188ee809f0d2c004c08f01263a447e18f46800f0d2c485400383ae023404880030da61fac199889506aa001c19f80111a81001e3698333112a023c049833703a6377a001c1d7035e083c04580070332051c18083050012000c35786d10dba1b7c0878f39017609745dc83bd1986013c82c40bb86720f2458780e880131624296818309ba041c0fa83990d9a0ce41e48b2b0259000e0a38305000e075c05d81af041e000c0048f7b00e60f22004c305033234f40458009022a1fdc366814d0672429458780be829b0a3463a897718a10456049808d012234646988d4502e60cdc440834b1aad0026182808b022a25640ee800913be1bec9944115833249cc45787f718ea19fc08a8b2b13bd000e0a38305000e06640eb81af041e022c04680030fee1db40a6927309a90536049809100e6361a0a3c007032e075c05d81af041e38640088093011a02442d3887b043e349c69a8d31066e18e469586ff1a6d001e05d81af041e023c049808d067624c419f918b161e0a340038147029a21ec10f8dd91a36075405f4007969e001c37d86f90fee49ea0ebc1af041e022c0fb87a2817706bc10781d701761e8c49040bb83ae24140498885017624720ebc1af041e024c369833303ae248418089fd110a04fc48c85231989075e045808f012602342c2914f033a0d541a98ddf1a3e0cfc21f88c1051a18ec0eb860883a71b4c045808f011a1fac0a3833317fa347c93988af18e9072e04980910c9a0716317869f0de906be75e81c503de074c0e581af000e07b422389df0f521b4c8e641ed8fd62caa0d7c1cb03a607140fd8ed9011a07bc88f83830892111c1c080e509424a1c9c381fd1c9a1b444738ea903da3644180830520be1b7c0d741fd811a02446a58d490dfe350a0fdc08f011a02444368e7d050e34720e2c1cb011a07bc04980911a8a25d419b8d57038a4a1c0ee8d3103f6154c6b341fb8126023437f8d69093616e46b241c58396023404989750122351419b8d57032e074c04585ad1ace415c46281c51a9e34c41ae8593124107be0e581ef03fa25d20f7c1d30396) (ReplayFast.packedGroup 6 0x19e037865d00ce173ca37804d0cd2007403ec04b00fa186c555407d8a56343a037c65d00ce173ca37804d0cd231441c2806f007a02cc42f801d0cba378c5578a3b03822a6c1a592c510c221a443387d70f6a203c1b282e70d3612ac2e281530a12147c0618ade80df00f45604067807a0004560806709ae020435d803d01660074000885f160e2c2455793891535019e32e8001007a016e00e8335109a0c0417f8aeb04a227046d3403d9ed200f402d8afb239a1c2432e80670be6314407c833880cf00f402d8067007a016c57d91cd00de3d0c3849341140a01f46ac8e170676094466d83a1179d01f601e805b1e863ae457d865d0e123f74a739341239a28146ac80c706020254067807d0dbe1f7408740cf874a0eca063c70902ce11948b3409580e6422c107403d8cba1c2434d8693093602548bb90450dc61bac01e86b10d5e1b4c2f5825105fa043c46e85bd0e1a0d041088a0a812b197438486fd0e1219743498f6900de1a6c24d8095082e314438640959ed201bc86685370a36360402584eb01ad01be037904480b70904384866523061f7c35985cf0b9a213412a8f691c3a458c61c816300b62f3c19d8095165601d42358fc8812b3434948856881234c9c0ab40878222331a03ac58d20ad01ae03f8024809b013434940038006039a02ec0031f2100c600180da805b000c7b8402b8b2e1b242b6867527161fd200ec0fb000f001c00e802b005a021c5d8402d8056001c00e8461060900ae06f8007003a2e9c1f58f690a79001e003801d00621b54015802d063a4a62016c5cd0daa5044180900b09d224cc42688a0805700c436a801d02d200ac42682ff00d6304401491dc805700c403a853d00620074003831d0c2219a410e837900ea05a436a8f2b19b21a2c343805d0056387c5f5802d01a234e45f740758daa0ccc0768ee9109a138c5cb86b4806300c47958007003a3da4137813100b602cc7ff815519b20eb449e816a8063001c03a830506020c8412885e71166402c01840759ed209ba02ec05d00e901ae8058da70e7500ae8058c31060a1cec9ce8da70cce2c62003c0070daa00ac03591230646402c1db406b909a01ac02d8007005650945ef814b09d21a3a003c02b000e2edc00380c7066614fa003c02b018e0ccc795801d19b20244426831b012a4a541378dfb1ab23b1477986b319920c1402d8b89179e43fc0034095812a448c42686b306f20c1402d814b1b4e1db48ff893506f22f6c9ce846d056e06fa04ace790d6a0ddc18240918056031c199809106621abc762826e8123386c063406b860a00ae063833300561b5413780c71e560ccc059853d0d7a01aa015c02b0bce1ad40158251109a3cac0638333012217a417e801d22b225dc29d929502763364235846f03b601ae114806b013902462f3805d04a2213445486b4805700ac063833304dd00ae02e80cf211e033c00e802b00ba05a412d402b818e033c01582fd049a03fc04883330a7a41f2015c05d0056340c12d85870cce0252067c251019e213412f40cf909a179c00e860d04a225dc78c801d018e17a41998f2b0a764bf466c40c7818e1b549a9826d109a0bfc14080e9019e2a0c2f38e671dd103a613686d51e56007414080cf252a14ec54440cf84be00a2063c0c703560ca2063c0c70da60cbc7b38bfc818f0bfc795801d152a21341848f6703c60d4c1aa8bf5028a247c29e86bd187900b642683d2803b007401640279902009a00ec0c7003a1774919828d09390076063884d06e6339c018801d26fe033c6918b352466001483940cfa6fe00741b985d50b9e3714541940b24a1031e1b98ce7018e033c0188a39275e041409d813303321ad418285e71649033e91984a506e60b341ee40c786e6031c4268ce7019e0cfc074830522c62c0402e8977150604ec29e8db681d30cfc1b9884d00b604cc01a824d048a0f72063c84d06661fac0638ced171a2f7a067c37319ce21341428031019e369c1898bdf0cc24a7c17e94251041033e00e8373060a458c63a805f15060ee42c38938806321343428034805b033c018802d06fa008434783df01ca02246c090bd0da614f41fe40cf99ce22e41da80cf01bf0ccc29e40d1852e050a067d07b174e2db2066cd5d0361032e5878076818b0bfc0cf8338817f240458f40b1842a08644f140af903605c2052c1b5122d024e0538b7c8123034c454408f83064ae2046d30b0889022e5558af102ba1c642cb86ab125d017e1558cc280af213402b83a70c4e017c2d38b69060a094412c80190f3e1bec37c90b9160e02940388273082212cc05886a71c81020e2c5801f003a1c4c42e80af009f065c116400d833a083c2e78700801704e40bd81851921001e5b485a71c45000e001807f1186001c43080df0006231c36c834b258a393c334800b0bea17e402791891d520cd4007400b800e210446380031d5a1ebc3d080df0c4a0314006800b01a203340678671105e1eac7cb877d0f3a099418784ff02c205ec2ca8366809f023c0014007809e037c00386e10006013c54b846311c5013e00186d9009e091c041404f8116013c3c68091011a02fa048c00311ee44dc28788f88117037c00186d9020e091c045810b0d06239c047c61711c5022e3fe878d0ec6023c0498090810701fc50b404f80062e54045804f107e3acc3fe878d0ec6)))) (q (q (ReplayFast.packedGroup 6 0x4035c1a90022036c02540018a4a00446fd82470af21afc35b80012736490c6cd86570b9e148407d8385074e2a3c0848ad2802301ac06e801118650376070806b01ba00a4670913a81bb038489b8847101e01ac06e8aba81c301ac37740dd83be26c2064c0c9036d03567df8fb5057102fe346847c8033161c7e08018816b15840144061998200a2006c00d00c102c60fc88c91d1100ae28b802a8143004c014407d80fa0072049cb3b156901fe10f809c809f0c040c88930809700740254049803a00963f18013004a05441d1808510f2161c7e0804909f21a7435984cf009e006403f80b9041e19fc75b81ff0e9d01fe7e0895925ea19fc1468c88809f161c1d1808510f202d44e3804f03b5009600985a7009200945b48071866a07041148df6804b01240128013005226fc214800100e2004440f908916fd012625a804880fb189c29989e902fd0126009804880ab145c990404980923ed46b5404980920e8c2108f11137d01261d186591aa63ed40248f611cd20152024c3a30cb2354c7da804909ca109a024c0490cb2354c7da8587074613ec5d1805580fa1082024c0490b0e0e8c32c8fc11aa60a3400c860300aa223a024c3a30b0e19642398fc108760a346d3403f807e0124649407d8746161c2088b4280cf160c014404b8096019a036d38f20dd019e36c8d05000100a655c802915ee00f4033402980522a9c7b48066805301b401480670e1219848608ae30696415c2b586cb013a087c291832a80db01f42b580670e1201b4014407d86961b2c35c807d068619445c98fac80fb27145a48dd1017e145c3fa406780fa00a457e8067000201fc148806117762e141a582eb185501fe03f8afd00ce0004370802880ff01f457e8001005201845a9407d95fa0094033c07f15f901862e78066808f1e14022c59f041d001e07d8007142d00a606e8af70d72039c519802915722a9c549834b0ca23702014c07d0052035402380e101ce02843848e8f020232ac3f1904505ce19a4284804514aa291c53b92b2808b02c40308093156a01144f1409386d24acc3d683b116f9018604090251826364432481410fa6024c18f80610ab10286023807d005203a452a89e30fc60282074c0e7008e01f401480d51d1e294c173866901d24e945c340e98d8e039c06a8061154d039e7b4807c81c301f406e80e0808f01f406e804701c329f47b48b8517761dbc61540d78042094c1de8b630609011e03e8f69023e011a03ac64f1b69011e023807d00521c2403a86b901aa0f5c416880b20ae163429980d70956038403e80d5105a21844058f690592039c2e09375086d039e6298597111a2df2070ca1b14fd035e330869b0d223f2417b899080eb01f401486d1223a01d203ec0d715f900a606b8afd0052007407d80dd14662bdc55c8ae314e22a9c04e82130716149c0a08b99243100a6014801d01ba28cc5498af715722a9c04e86510d72084c44189ce8053027408c801d01ba1c243308091076600a437e822900f9037e00e810e8053060c0b6802924a1037606b803d15f9036e32e8747096a1e0c96183a5073e173c52483271add012e025800081af037400080d7003a012c0088b8481af035c6fd82470b9e195c54b86b725ca1e0c1c28a331526042456b40d7802201fc5c240d595720d1451940a1956a01160638bb280230c240008655008a2e5400884631742028488f8287161e032c2d9404580260c2400086d9008902ae2ee802f051a3adc06a930e808b0cd458a401186120d2c0088cf70f62210c756830908c61bba008c4631a21000e0088003155e198419f818d06720d2416a83c9161e0ad41718045266627848b58afd17c636847a3859316bd0116008800305aa2b04557866106720d24009924d15fa28ec7a3839310d1000e19c834900050046330833f28e60c1415982b705ee071c00880130179000e123800304aa02ac58140039582035c54d834300062c24326804480072a6c19f80d717462c1c0018afd0026067456f86530399000e3638ac1068630742b6865100062c0a055c33f11e2094c12680db161202ac57e818d0ada276c57a40db867e063400e80d70c9207348b581e103322bf456f81770b262bac1c6896281af1ae435d8b0315d6034602b801c800717d4560805315820d0c184801d00ae2bac35d80d11612173c06b882d10162bd42cb87db0005035e329878315bd034657586bb15820d0c32685cb0cd648048d79128819f00740298ac0818f05045ab40c399ee4c3484f40958cd23942048c3b30dd5012e54b801d182a012a03ec4ed18dd016e03e86bb0cba016c85c8aea80b7197435d805a80fb01f461893dd25861e9c584864d16622d1c0708b5080fb30c403e8c311b82083c521407d86860112037d21b0e09014e557834b11e219745838b6f1536014c1a1805701022bac35d92011612173c6ac8c510f06091c0a4838515be042451d819b00cf15cc452405396de02cc583806715361be40e08a3b155e19743d28d790b1e164c3358afd1612173c6ac8c5100a60944048404b807a012c668803d0166112c04a801d000231446fd825904a2173c32e884d0d7e01f433491890c7a4a444b6806f28c6059c1458da719ea31cc09e406f8cba007400085cf0c7a314401e80b308be1a543ff82e701e23f6a033c06700de0256025861b1579) (ReplayFast.packedGroup 6 0x15dc08586b9022a05ac0b38153218e0d3c1a692530312170404f87af0b3600b41b4406f82b6135c037807f004a0e9c00086b9033a262c0b8816700ea045203fc0cf04dd01be1a5815b02c612ac018807f00dd056e2d581790e124f5c0ad84170336062c09a809c8317165c0ce822903420274514946b0a2e062c6f941a184520c244f384370a2e05746d4937b1c21062e0c58e068337066c0ad870927ae05e455b84b506961ae456a864f1b820674518419b82f21c249eb815b007a066c50789e50ede26640cec15103e5066e0ad81790e124f5c25a8419007a0c24255838503222adc5788c030696087c03780bd0c02460c94d815117d62d2c1148c5914f1064655d81358a2e165c1a5813482b705e4255819b00962bc40ad859703222af20cdc03d15de056c55d8aef0b2e06469e08867101e14a404e41799ed21c249eb803d02f216ac0c88aa5153a105c7fd809d03362fa4114419b8a2e087c70385f70bf6384c1708dea82f32aac3738533003904e601880bd09e9002e00581391ba605e467941919556012c5544019807a00620c7c031016903ee1f780fa830b101c07d418187ee03ea0bfc3f301f505ee1fc80fa82eb0fa407d4173878a03ea0adc51301f505362a0858c8053159401441498ace00a20a3c43f005105060d18028827b11040144113887200a2081c1a5005103f60ce802881af134401440bf8b0a00a205ec581005102b628580ac81772134135408d892a023205bc497216d02ce01e80b28163198408140579886015a056c6ed02b502ae2b88d3281530bcc04e40138282004c09e40998006447a04ac10f0432041a029d0270681010e8668709008612d40484043823a1c243758ff31da23d4c35884f7208a00f41d980d71dc500e613a80fa806f297407d401980a603a200bc0ab013602dc2338035003204cc00b40038006010c14382a305fe0d2404c8285054a00dc01c8337184a02540358335003a1d1c00089530c9205aa04ac6610b0e02fc1ce83af1cd900de1438043054601ac1428337013200e41a482ff060a00dc8918a171b4e0d54068831b19de059c000814d24e600a42d381490d7202a42158e0c806f010c14382a305fe16941828fdf1f7e0b6c04c803905220254000859f16de0d5400e84a907c602740b382cb0a7200dc96740a9823237040884095850e01ac32483490d7205ac143804305460c1417f8fbf05ee0a1416d8099000e285c5228355177e0c6c1e8900b034d010e04a804301f60a1c19b82db0072198400e83571656081c49e80b1005202b400382a9015102c634d86f90aca4c7c2b140ad80d615042c984471d32046409687a502210256021833705b600e46128013005200741ab82070b2601c2034cab51b820282021c28700720cdc0218c250b3e053404c80bb00d60d240348163028e4cf2034c039066e010c05682db0132025403440ad8cc202b425d80a9a4de076204ac0f50cf206ca034c349050e01ac021859f00020cdc04c827b00722efc50b82a90f1e076404a886480870a1c035833705b6026413d83490cc2010c0548001016212ec18b84b3177e1dec0348163017a19a43c78864817b39444e9814900e101a6363806881631a5413d86690a9a163c34d86f9172615942b183811ab502a63308c311872458c1628bdb18c202f2021c04304aa1d1a021c013005212d403580010d2a19a42c9854c8047008c0b14039a96200e411481f90cc2010c1ab89310386040a021cc5b03f219841a9801d045a4a1c25d811301620ad417e833724de4fca01cc22902e607e40ba822d250e044c3d4806b0cc203f40d48c5b161e007418080a901760f8c1f880290b5a111c0a48e731cee334c6aa842d085600e4021417583f24d0a0b9c1f90f2d05c6064802501fd05b66c48028824f049c04e400180022c0a038c00100e1000e000800281a3000406840cf8002033a02dc00100b5014e000805280af000402b416b800207320b3c0010381058e0008b0682c30004725415780020e1a0a9c0011ce905360008dae8297000442f414980022da20a3c00116e105160008b3c8287000414e414180022a0209ec001272904ee0008b82826300045ff412d80022dda092c001180904660008ba4822b000451d4111800229b2087c001148504360008b6a82170004475410980022d1a083c001164504160008b168203000452d40ff80022b7a07cc00116a103c60008af481db000454d40e980022b02073c001155d03860008a7a81bb000452640c980022baa050c00114e901e6000895e80d70004584404b8c3203ea023cb5d005100c626580288023453c0144009a2a200a2000c011152e002405080090002004436c89f9006214ac07d8025008e28ba018c9f90b2615b40048001002244dc72b871d177a210442384ab090e0d2433482cf0ffa203c8b8810d03ca012c214809b0a8e152c264818f0eb600c44688c711131012e7938e3d041e28ba004c04b0a4244dc420883f108e1fa43fe8eb3101e002401485930456131c59d910d1cae4fac8b8871d0eb607ac246844f059e043446680308013012c2908575002237ec0008009144a28b432980c9068636cc5184009841e066ca2580088097012c000801100d601e4517406b80221b64006c00d041d0006025800100d600446cd8079070a38fc290913710821fa491b809c8003)) (q (ReplayFast.packedGroup 6 0x1600084f30df21bec27b86e30da2001406a8426800b498401b40018002001c00c805701a20cd435e801e8007025c04d40018042000400181448003000c00280010d72052c009882d10160582010c0190042164c2e88007004a00740384021803200942c380310042007450b877b177201b49c786d719860ce41e48b2b19c9007e29e801e804700c402d40198006001c08a80c9003203a40768343015203c200cc0030032194c011401981fe006400086510006008e08480f9000e008c08740198c8e0064035864d005200b400e8b6f020a042407c8107012a08ba016c3a5187e036a014c0b30b1613340c984b50e0e3ed45a04023818e027200cc48f003a305400c401f8452059c6fa401b830203ec66740038036026400f802100060cec0a08103031a0ce4141828504f60004035833d0cc201d40098023005204fc182824705520a8c1298035005a00bc1a283cf05a6055a017cab5156e02bc08c40298002172432486b9002600a40ca8ab70a3a1b242cb84c1018e391c05391990fce3d3483a87f30e22083410b866d0cde141c185812f00b9008e035800100ea000c19d86490d72008c04e402d80ce284c0898478804703842cb8dbd01420404009821f17223b6c29c82290eee457c1ac813f191a52dc6f64021803e00c400d8001013201ac3248003067a1ae403a801306720cec142818d020600b409f809d02ce008437a876b03720154070402180ea059c04e80d3006a004c010802f068a165c09a85170b7e037440588090d1e20947598022805f01d40108167013a04fc32481011be6145c405880d101220943a88eb3030e47ac0ae816323760432016c00306720a1400f833b0206034c05e8031013213e418289090546016c5e09468803f00bc0168049003d00be0168003003e0ce413d80750026006c000809900d6192404f818d005e0f3c33786b910aa203c37a876b109e1fec2268291012600cc0508079005201a46478219069e010438b8e80806700b4001801f067209ec03a80130036000404c806b0c92027c0c6802f079e1ae403286ff02ce403a017c01d004a00bc0808127156900be1a280a10b2602e2016c003067209ec00d8001013201ac2e48075002600b4023834500660442016c003067209ec04f818d0036000404c806b00e6000435c864900ea004c42787fb0fda049200fc09f031a026403580030036000419c827b003e00b4039802f023101ce32480aa805f000c19c827b0002192405586a1025900b600f8003067209ec04f818d0036000404c806b0b9201d4016802f008f004c08c8033822e20ac40189cb0041007e04f818d0036000404c806b0c9201d400f802d005e04040198ab5015a0082019c0250042212c0b38548805f004c1a589db004100b606e83450219007e00d80010d72027c0c6807500260264035864900060ce413d85c922b6007c35284c50a8600b2014c0a1032a2ad200bc2870cb630bc88f947301c6473417185b30f52190421d801680432adc1a280e0803721348b1800316de0cec00e8133139100360178f17047651cc9db400780ea0034002c0470052006c06484c3000e0c8c00280b500ea02ec00086510d7201cc19f818d01d20d0c00fc593104d006e00383230fee011c01480210036007c0028075041e16249c78d750d6601cc94380ee805b00b409d4007800a01d410780071986213412d833f01fa195401780330bba035a003c075041e0c14891813f0596195400280b50176000432880290192050c06787d2800b01d4107884d0106001412d8a45000e12d41cb4083810a020c1914005810a0014064802900ea213410780bb0002194435c801f005e3adc1468759031a10a406780e6800b009403a884d041e09bc0028ba317da0a3421d88f50d621d3494940b5816a020204dc09b029102d603a820f0ada057c05a40ef81de190a073c56f1d85035e01a828d17ce190c25080ee819f0d0c07440b581fa00c40a7858901fa02d475b8d77283102ee03a80ec808f01d4732402981fa213405f8075041e011c0a380290292129c6d1404780ea083c05f80b51d6e02ec01a9469008d02ee3898322816b035c09e8148816348d42c480fd0062052475b814f027a243a051c2ad243d01d603a80fd013d01d604f8199031a01d42b680a30232164c058812d016a04c405cd41b0ffa202c3ed809c816b05dc00e40b18696276c09240a38146026403540a38176000400185c90146200441491ad022d028e2158e90813f000c19d402981fa02fc014408f82664eda03fc99b1b82279a03acc5f0172162c38480030162213488f81b5110e0c9419d8a1f032e284a037c06f1c0a0604650406f81f6061464f4011802201bc368808f1ea5016e05e80b4805b4ecc55b401180de016c00884170752102c1c2800101d2135c0b884ab005a21340519123033a05a4360401180b601bc03a800101fe193c49e8e950aee0e1400e80e7182a0d5c0358b4d0b9203a41a58e53186a20540a98eb31e8e004203ac0e900021ae41c2858708be2fb40358649003a039c1a58075048e394c40a8eb31c9e3d1c2c7818e80eb03a4073834b224605aa02dc06f0cba430c074815901ce30541a5805a80df01bc0ad80e880df01bc0ad84ab109a0e1426b807f082e0ea41d38001096612ec0738171005a028c0a89123160207d4399402d8c9e) (q (ReplayFast.packedGroup 6 0x16844348a91007e1ed490c8a30800f00640038ab70036027400084748007000c570400780062ad2002c003156a2a8c09a8ae0800700b400180390015000e0038005000600340048a6f023a3b4444484bc801b0014007800d002210da006c005000e0f7c001800d002638140bf81751c1e3dd46ff4013801a05ec07d8f2b1bf900460258019103d001e002800301ca0222002c003001200bc00284f3000e03940284007800600bc002800909ea3efc0168e5b000e320c66e870c801f00242c4800f005e3d12007c0030b12295a001c00b00060024016802f000a00cc2798e5b09ea00c41cc800f0fba03ac07a8b2b0052023c017802d006600c4595833a801f00bc0028009002213ca001c009005a02f4001800f00c2008c0818141266e002c017842307520e64212808d0d9a51bc254400f80260034a3484a3001e129c00a806f132a10dc0b980351d2606146744015805e11a2009c02d2182007400f400d845200b45f44009805a1ac40128032800f00bc002802d08322cdc0194001806a000457f800d0df6000400480350d72002c5788013004a00f435884f502a2001c01081351335004e01a8af10cc219543238013041e005403f4013806a0d2c10789e7156a296458282f2801b19a401a8001001a00b4349804d05a20b52006c00d005a020400586fd008200ec349869115e20b5417b84ab09660a8c4698305027e004c1a481ad140d004e19d8137029a0502006c02d001a1bf2000c6690001002601a8669001200045c54009806a19a435c800b007600045ba864f16ce2bc44ec80130aee145c10f8bb5233e00ac0048a4a8003002c013802d006e010c0008611222e17642eb8695002e0b5201ac01b006a19ac55686690caa00b434886930246011201ac00b006a19ac55f802d061219a432a86910d2612ec022c04100f60b5201ac03505220d2c184866b013a012409a8af2806b0d2c3358035008a0d1402383090093027432a802d0bea19a400586930d2250240268123239e2bec2738f7b111605bc20881ce808b19a433580350de60d2c184802d0cc21a4c3488041024612ac37e8077060a003409f8af3035a4664504403586960c243358669005a00d4330869305ce0d843d68eb300824f045794035805a0c242fa866915321954a0486930d22013409191cf1d723cb444585db008a104401a4047841e2902022c497230a0f6c1bf863c807f02fc01f4001979a0002021c0d90001010608f8000807f415c000403da23a000201dca53000100e67ad8000806f411400040359dea0002019c6e3000100c63698000805f14cc000402d8e120002014c67f0149009e00d877a801f03d407280f70932003a012c0010a66002a00fc0b1041d0036000800d0306001200ec589006203f40b68149067e127c78680a2800f006c00e80010a66001c00f8a9c80432adc2cb81a0803f08a455b803b28d604aa00ec01d000208a42bc8219068a14cc0028c43004a1c2488e90450d6213d48c1813f01821bf432382b11092236435c8c4d0a2e2dfa00ec0010a661e942c7859300c204e40c6813f0185006e7b48000801f2604011400d80023da400d800f001a027400acaf10a2e022a007c00b00023fec00a85f504ee00743e4800f17e9007600a85f504ee003400f85f50039007e00085f5002a00f48cb8b2b003e1abc34084bb00a65114a39401f800200545958681232e1abc00f86390791007e000803d0e121a041cd9085033e0bfa00ed3d9266e103405b84151cba39640438e5e801f17d4007800d016e105400e801f0bf2398a00fc00f0bf237e4a588694803b082c2fc879501390056000800b01e6005417f83012316040c02c80fd02aa14cc7fd401ba572000200ac59301e603dc39f8f7b01c60bfc69e905f1b7e0272009c59715e10036000834906760ce417f8301001604cc11d80130a6600540e4800d20ae3cd2006c00b109a2374010400b80020ecc180926100020ecc180801d0036002c49881210449002e005801f28d5002e000800b001a00e4037870908da4aa2005c00b003e003456d811a803700041d98027003600041d9800d1995009e00083b3001a06040c28e6a801700041d982ff0602016400e8e950e1200f41d583c90016511402f812922fd00866288044803f000404e8adb003a34f429683b3009e14dc13e400d81be003200bc5df27c217fc1538690801b000417f830100b200743bd884d001a1b441ef8b0b1b02039439c81d0801b42f42d8874d27a203d44488bf280170bfc00e80cb0189001e002929b11f613d2002c0010df2024400086fb0df2001434d86e30d6215547898006800b0004002803d0df21bac27380df096612ec00593ad1dea2ee400691cf00f60ce2006c0010df21b8c369860f25361b4437d9409007a1624114809d28d6009c0be8b9b00c60afc2f1803f04960644577400b80021be437580df09ce1624002803d017a108c1d484f1060a003412d40058002162437c86e30da61b4435886eb0df6001427880df060a059400384b3002e29943868e50800f000437c86e30da21bec3488425094a1f72002c4f31ebe13dc8318005000e000482280430032188437d807d05fa4a6c066822917ca1a2c04e946b1736002c0be80630bc617e457f4019807a0002002c4f3000a001a009cffb0001001e00086f90dd5001600282fd09ed) (ReplayFast.packedGroup 1 0x1013a145c29180028003001c00c801b013a0014000821f08ea2a9436592c51af2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36239 : (runProg 6 (evenMask 217) (s36239,get4 s36239 0) p36239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h52 h63 h64 h76 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),(R Z4857 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1834 52),(R Z5717 u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2652,Z7464,Z2652,Z2652⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3991 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1049 u29 29),Z5034,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1981 7),Z6753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z7797,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4246,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5179 u20 20) u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2198,Z6890,Z2198,Z2198⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z559,Z4702,Z559,Z559⟩,⟨(R u65 Z1703 65),(R Z5477 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2380 126),Z7078,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z778 48),(R Z4892 u76 76),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1867 u116 116),Z5764,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z7561,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z267,Z4062,Z267,Z267⟩,⟨Z1101,(R (R Z5091 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u71 Z2019 71),Z6788,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z369 71),(R Z4439 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,(R Z5241 u96 96),Z1377,Z1377⟩,⟨(R u48 Z2254 48),Z6925,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨Z638,(R (R (R Z4751 u20 20) u76 76) u84 84),Z638,Z638⟩,⟨Z1746,(R Z5602 u96 96),Z1746,Z1746⟩,⟨(R u63 Z2415 63),(R Z7192 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z4933,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5855,Z1914,Z1914⟩,⟨(R Z2769 u125 125),Z7615,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z297,(R (R Z4130 u20 20) u84 84),Z297,Z297⟩,⟨(R u7 Z1137 7),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57)⟩,⟨⟨Z453,(R Z4519 u107 107),Z453,Z453⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5269,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2295,(R Z6972 u28 28),Z2295,Z2295⟩,Z3413⟩,⟨⟨Z679,(R Z4774 u76 76),Z679,Z679⟩,⟨Z1765,(R Z5630 u96 96),Z1765,Z1765⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7256 u28 28),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z4993 u107 107),Z935,Z935⟩,⟨Z1952,(R Z6721 u28 28),Z1952,Z1952⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7738 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4166 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2163,Z6863,Z2163,Z2163⟩,Z3116⟩,⟨⟨Z515,Z4582,Z515,Z515⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5433 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2342 u125 125),Z7019,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),Z5668,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2560,Z7370,Z2560,Z2560⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,(R Z4864 u76 76),Z754,Z754⟩,⟨(R u52 Z1838 52),Z5728,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2658,Z7471,Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4006 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1060 93),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2913 120),Z7808,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R (R Z5188 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2242,Z6894,Z2242,Z2242⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z571 u28 28),(R Z4734 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1724,Z5486,Z1724,Z1724⟩,⟨(R u126 Z2393 126),(R Z7130 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z4908 u20 20) u84 84) u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R Z2740 u61 61),(R Z7588 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z285,Z4074,Z285,Z285⟩,⟨Z1108,(R (R Z5096 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2024,Z6794,Z2024,Z2024⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z389 1),(R Z4461 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u89 89),Z5250,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2258,(R Z6936 u28 28),Z2258,Z2258⟩,Z3359⟩,⟨⟨Z652,(R (R (R Z4757 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨Z1753,(R Z5609 u96 96),Z1753,Z1753⟩,⟨(R (R Z2449 u107 107) u112 112),Z7198,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4960,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1922,Z6233,Z1922,Z1922⟩,⟨(R u62 Z2777 62),Z7639,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4142 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R Z5130 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z6840 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z473,Z4534,Z473,Z473⟩,⟨Z1553,(R Z5277 u107 107),Z1553,Z1553⟩,⟨(R Z2318 u61 61),Z6979,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3425⟩,⟨⟨Z685,(R Z4779 u76 76),Z685,Z685⟩,⟨Z1788,(R Z5645 u96 96),Z1788,Z1788⟩,⟨(R u57 Z2512 57),Z7268,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5002,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1960,Z6732,Z1960,Z1960⟩,⟨Z2825,(R Z7744 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4174 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R (R Z5153 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2171,Z6868,Z2171,Z2171⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z540 u76 76),(R Z4606 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5439 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),Z7026,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩,⟨⟨(R u7 Z716 7),(R (R Z4834 u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1821 52),(R Z5678 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2605,(R Z7413 u28 28),Z2605,Z2605⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z768 48),(R (R Z4871 u76 76) u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1849,Z5748,Z1849,Z1849⟩,⟨(R Z2662 u116 116),Z7483,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R Z2925 u116 116) 120),Z7823,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,Z6898,Z2246,Z2246⟩,Z3321⟩,⟨⟨Z621,(R Z4740 u76 76),Z621,Z621⟩,⟨Z1735,(R Z5587 u96 96),Z1735,Z1735⟩,⟨(R u48 Z2402 48),Z7154,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R (R Z4912 u20 20) u84 84) u107 107),Z811,Z811⟩,⟨Z1894,(R Z5794 u107 107),Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z7592 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z289,(R Z4087 u107 107),Z289,Z289⟩,⟨(R Z1123 u94 94),(R (R (R Z5115 u20 20) u84 84) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 Z2059 120),(R Z6808 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),(R Z4478 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u89 89),Z5256,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2262,Z6940,Z2262,Z2262⟩,Z3380⟩,⟨⟨Z657,(R (R (R Z4762 u20 20) u76 76) u84 84),Z657,Z657⟩,⟨Z1757,(R Z5615 u96 96),Z1757,Z1757⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7217 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z899 90),(R Z4981 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,Z6661,Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z7713,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4149 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6844 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 Z485 90),(R Z4554 u107 107),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1574 u29 29),(R Z5283 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2323,Z6988,Z2323,Z2323⟩,Z3434⟩,⟨⟨Z693,(R Z4801 u76 76),Z693,Z693⟩,⟨Z1792,Z5657,Z1792,Z1792⟩,⟨(R u121 Z2541 121),Z7287,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩⟩,⟨⟨⟨Z141,(R Z3939 u107 107),Z141,Z141⟩,⟨(R Z964 u84 84),Z5013,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,Z6741,Z1965,Z1965⟩,⟨(R Z2848 u56 56),(R Z7755 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4184 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2180,Z6878,Z2180,Z2180⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z545 u107 107),Z4634,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),Z5449,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2356 62),(R Z7043 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R (R Z4840 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,⟨(R Z2611 u122 122),(R Z7446 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z774 48),(R Z4878 u76 76),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1857,(R Z5757 u107 107),Z1857,Z1857⟩,⟨(R u52 Z2669 52),Z7518,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4049 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5069 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z6783 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7834,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4431 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5235 u96 96),Z1373,Z1373⟩,⟨Z2250,Z6911,Z2250,Z2250⟩,Z3333⟩,⟨⟨(R u93 Z631 93),(R Z4745 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1740,(R Z5594 u96 96),Z1740,Z1740⟩,⟨(R u48 Z2408 48),Z7175,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R Z4917 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5823,Z1902,Z1902⟩,⟨Z2761,Z7598,Z2761,Z2761⟩⟩,⟨⟨Z293,Z4102,Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u120 Z2072 120),Z6818,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z428 65),Z4498,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5262,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6955,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3386⟩,⟨⟨Z675,(R Z4769 u76 76),Z675,Z675⟩,⟨Z1761,(R (R Z5623 u96 96) u107 107),Z1761,Z1761⟩,⟨(R u48 Z2463 48),Z7244,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z910 90),(R Z4986 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1945,Z6716,Z1945,Z1945⟩,⟨(R u126 Z2806 126),(R Z7733 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6856,Z2151,Z2151⟩,Z3071⟩,⟨⟨Z499,Z4570,Z499,Z499⟩,⟨Z1608,Z5299,Z1608,Z1608⟩,⟨Z2332,Z7009,Z2332,Z2332⟩,Z3445⟩,⟨⟨(R Z702 u94 94),(R Z4808 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1813 u107 107),(R Z5663 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2548 121),Z7301,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,(R Z5023 u107 107),Z969,Z969⟩,⟨Z1974,Z6745,Z1974,Z1974⟩,⟨(R u120 Z2857 120),(R Z7763 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4219 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5167 u20 20) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2187 u122 122),Z6886,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨Z551,Z4643,Z551,Z551⟩,⟨(R u65 Z1695 65),Z5465,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7064,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3498⟩,⟨⟨(R u71 Z739 71),(R Z4849 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 Z1830 52),Z5709,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2620 52),(R Z7452 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R Z4859 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1835 52),(R Z5719 u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2655,Z7465,Z2655,Z2655⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3998 u76 76) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1051 93),Z5043,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1984 7),(R Z6754 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2907 120),Z7798,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5181 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2207,(R Z6891 u28 28),Z2207,Z2207⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z561,Z4714,Z561,Z561⟩,⟨(R u65 Z1704 65),(R Z5479 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2382 126),Z7079,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z779,(R Z4899 u76 76),Z779,Z779⟩,⟨(R Z1868 u116 116),Z5766,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u52 (R Z2691 u20 20) 52) u56 56),Z7563,(R (R u52 (R Z2691 u20 20) 52) u56 56),(R (R u52 (R Z2691 u20 20) 52) u56 56)⟩⟩,⟨⟨Z268,Z4063,Z268,Z268⟩,⟨Z1103,(R (R Z5092 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z6789,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z370 71),(R Z4447 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R Z5245 u96 96),Z1384,Z1384⟩,⟨(R u48 Z2255 48),Z6926,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3353⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1749,(R Z5604 u96 96),Z1749,Z1749⟩,⟨(R u63 Z2418 63),Z7193,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5858,Z1919,Z1919⟩,⟨(R Z2770 u125 125),Z7627,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z298,(R (R Z4131 u20 20) u84 84),Z298,Z298⟩,⟨(R u7 Z1139 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z461 u26 26),Z4523,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1515 62),Z5271,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2306,Z6973,Z2306,Z2306⟩,Z3415⟩,⟨⟨Z680,(R (R Z4775 u76 76) u107 107),Z680,Z680⟩,⟨Z1770,(R Z5638 u96 96),Z1770,Z1770⟩,⟨(R (R u48 Z2479 48) u64 64),Z7258,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z4994,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,Z6724,Z1954,Z1954⟩,⟨(R u126 Z2815 126),(R Z7740 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4167 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6864,Z2164,Z2164⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z518,(R Z4590 u107 107),Z518,Z518⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5434 u96 96) u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),Z7021,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3452⟩,⟨⟨(R u7 Z710 7),(R (R Z4830 u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R u52 Z2576 52),Z7378,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z4866 u76 76),Z758,Z758⟩,⟨Z1845,Z5730,Z1845,Z1845⟩,⟨Z2659,Z7475,Z2659,Z2659⟩⟩,⟨⟨Z194,(R Z4010 u76 76),Z194,Z194⟩,⟨(R u93 Z1064 93),(R (R Z5061 u20 20) u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1992 7),Z6759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2914 120),Z7812,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4339,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R u48 Z2243 48),Z6895,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3317⟩,⟨⟨(R Z572 u28 28),(R Z4736 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨(R u126 Z2394 126),(R Z7133 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4909 u20 20) u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1879,(R Z5790 u107 107),Z1879,Z1879⟩,⟨(R Z2741 u61 61),(R Z7589 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z286,Z4079,Z286,Z286⟩,⟨Z1109,(R (R Z5097 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2030,Z6795,Z2030,Z2030⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z392 1),(R Z4462 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u89 89),Z5252,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u48 Z2259 48),Z6937,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3372⟩,⟨⟨Z653,(R (R (R Z4758 u20 20) u76 76) u84 84),Z653,Z653⟩,⟨Z1754,(R Z5611 u96 96),Z1754,Z1754⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7199,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4961,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1923,Z6325,Z1923,Z1923⟩,⟨(R u62 Z2780 62),Z7668,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4144 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6841 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u90 Z476 90),Z4539,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1560 63),(R Z5279 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2319 u61 61),Z6981,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3427⟩,⟨⟨Z687,(R Z4780 u76 76),Z687,Z687⟩,⟨Z1789,(R Z5648 u96 96),Z1789,Z1789⟩,⟨(R u57 Z2518 57),Z7273,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5006,Z943,Z943⟩,⟨Z1961,Z6733,Z1961,Z1961⟩,⟨(R u63 Z2836 63),(R Z7749 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4181 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1196,(R (R Z5155 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2173,Z6870,Z2173,Z2173⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4607 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,(R Z5441 u96 96),Z1659,Z1659⟩,⟨Z2348,Z7031,Z2348,Z2348⟩,Z3458⟩,⟨⟨(R u7 Z719 7),(R (R Z4836 u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z5683,Z1822,Z1822⟩,⟨(R (R Z2607 u116 116) u122 122),Z7419,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z770,(R (R Z4872 u76 76) u107 107),Z770,Z770⟩,⟨Z1851,(R Z5753 u107 107),Z1851,Z1851⟩,⟨(R Z2663 u116 116),Z7485,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5065 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7826,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4426 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2247 48),Z6900,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3322⟩,⟨⟨(R Z625 u29 29),(R Z4741 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1736,(R Z5588 u96 96),Z1736,Z1736⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7158,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z4913 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5803 u107 107),Z1897,Z1897⟩,⟨Z2749,(R Z7593 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,⟨(R Z1124 u94 94),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 Z2062 120),Z6810,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z418 65),Z4482,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),Z5258,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2282,Z6942,Z2282,Z2282⟩,Z3382⟩,⟨⟨Z658,(R (R (R Z4763 u20 20) u76 76) u84 84),Z658,Z658⟩,⟨Z1758,(R (R Z5617 u96 96) u107 107),Z1758,Z1758⟩,⟨(R u48 Z2458 48),Z7218,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z907 90),(R (R Z4982 u96 96) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1931,Z6689,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z7714,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4150 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z6845 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 Z486 90),Z4558,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1590 93),Z5286,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2325,(R Z6997 u28 28),Z2325,Z2325⟩,Z3437⟩,⟨⟨Z696,(R Z4802 u76 76),Z696,Z696⟩,⟨Z1794,Z5658,Z1794,Z1794⟩,⟨(R u121 Z2542 121),Z7289,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩⟩,⟨⟨⟨Z156,Z3967,Z156,Z156⟩,⟨(R Z966 u84 84),Z5015,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,Z6742,Z1971,Z1971⟩,⟨(R u120 Z2852 120),(R Z7756 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4203 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2183 u122 122),Z6880,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2358 62),Z7046,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3489⟩,⟨⟨(R u7 Z725 7),(R Z4841 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1826 52),Z5698,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7448 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z775,(R Z4879 u76 76),Z775,Z775⟩,⟨Z1859,(R Z5759 u107 107),Z1859,Z1859⟩,⟨(R u52 Z2674 52),Z7535,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4050 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1090,(R (R Z5071 u20 20) u84 84),Z1090,Z1090⟩,⟨(R u71 Z2013 71),Z6784,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R Z2930 u116 116) 120),Z7837,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4434 u96 96) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,(R Z5236 u96 96),Z1374,Z1374⟩,⟨Z2251,Z6917,Z2251,Z2251⟩,Z3337⟩,⟨⟨Z632,(R Z4746 u76 76),Z632,Z632⟩,⟨Z1741,(R Z5596 u96 96),Z1741,Z1741⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7188,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R Z4919 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z5824,Z1903,Z1903⟩,⟨Z2764,Z7605,Z2764,Z2764⟩⟩,⟨⟨Z294,Z4107,Z294,Z294⟩,⟨Z1129,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1129,Z1129⟩,⟨(R u120 Z2075 120),(R Z6819 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5264,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6961 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3388⟩,⟨⟨Z676,(R (R Z4771 u76 76) u96 96),Z676,Z676⟩,⟨Z1762,(R Z5626 u96 96),Z1762,Z1762⟩,⟨(R u48 Z2472 48),(R Z7250 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u84 84),(R Z4989 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,Z6717,Z1949,Z1949⟩,⟨(R u126 Z2807 126),(R Z7734 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4157 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z6858,Z2157,Z2157⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z500,Z4574,Z500,Z500⟩,⟨Z1609,Z5301,Z1609,Z1609⟩,⟨Z2334,Z7016,Z2334,Z2334⟩,Z3446⟩,⟨⟨(R Z703 u94 94),(R Z4809 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1814,Z5664,Z1814,Z1814⟩,⟨(R u121 Z2550 121),Z7303,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R Z5027 u107 107),Z1023,Z1023⟩,⟨Z1975,Z6749,Z1975,Z1975⟩,⟨(R u120 Z2858 120),Z7772,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,Z4222,Z334,Z334⟩,⟨(R u57 Z1250 57),(R (R Z5168 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2188 u122 122),Z6887,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨Z553,Z4674,Z553,Z553⟩,⟨(R u65 Z1698 65),Z5467,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),Z7069,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨(R u71 Z740 71),(R (R Z4850 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,Z5711,Z1831,Z1831⟩,⟨(R u52 Z2623 52),Z7457,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4860 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,(R Z5723 u107 107),Z1836,Z1836⟩,⟨Z2656,Z7469,Z2656,Z2656⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3999 u76 76) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1054 93),Z5045,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1986 7),Z6755,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2908 120),Z7799,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4319 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5183 u20 20) u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2210,Z6892,Z2210,Z2210⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z564,Z4715,Z564,Z564⟩,⟨Z1712,Z5482,Z1712,Z1712⟩,⟨(R u126 Z2384 126),(R Z7097 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4904 u20 20) u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1869 u116 116),Z5775,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2719,(R Z7568 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4070 u96 96),Z269,Z269⟩,⟨Z1105,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z6790,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z386,(R Z4450 u96 96),Z386,Z386⟩,⟨Z1386,Z5247,Z1386,Z1386⟩,⟨Z2256,Z6928,Z2256,Z2256⟩,Z3355⟩,⟨⟨(R u93 Z644 93),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1750,(R Z5606 u96 96),Z1750,Z1750⟩,⟨(R u63 Z2420 63),Z7194,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z859 u89 89),Z4954,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1920,Z6029,Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7631,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6835,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57)⟩,⟨⟨Z462,Z4524,Z462,Z462⟩,⟨(R u62 Z1516 62),Z5273,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3422⟩,⟨⟨Z682,(R Z4776 u76 76),Z682,Z682⟩,⟨Z1773,(R Z5639 u96 96),Z1773,Z1773⟩,⟨(R (R u48 Z2480 48) u64 64),Z7261,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z4996,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,Z6727,Z1955,Z1955⟩,⟨(R u126 Z2816 126),(R Z7741 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4170 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,(R (R Z5151 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2166,Z6865,Z2166,Z2166⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z519,(R Z4599 u107 107),Z519,Z519⟩,⟨(R Z1630 u64 64),(R Z5437 u96 96),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2345 u125 125),Z7022,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3454⟩,⟨⟨(R u7 Z713 7),(R (R Z4832 u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5672 u107 107),Z1819,Z1819⟩,⟨Z2585,Z7407,Z2585,Z2585⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z762 48),(R (R Z4868 u76 76) u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1846,Z5739,Z1846,Z1846⟩,⟨(R Z2660 u116 116),Z7476,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1067 93),(R (R Z5062 u20 20) u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2920 120),Z7814,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4347,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨Z2244,Z6896,Z2244,Z2244⟩,Z3318⟩,⟨⟨Z599,(R (R Z4738 u76 76) u96 96),Z599,Z599⟩,⟨Z1729,Z5495,Z1729,Z1729⟩,⟨(R Z2396 u112 112),Z7148,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4910 u20 20) u84 84),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1885,(R Z5791 u107 107),Z1885,Z1885⟩,⟨(R Z2743 u61 61),(R Z7590 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨Z1112,(R (R Z5098 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u48 Z2041 48),(R Z6796 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z398 1),(R Z4463 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u89 89),Z5253,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u48 Z2260 48),Z6938,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3373⟩,⟨⟨Z654,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z654,Z654⟩,⟨Z1755,(R Z5612 u96 96),Z1755,Z1755⟩,⟨(R (R Z2451 u112 112) u127 127),Z7201,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z895 90),Z4964,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,Z6333,Z1924,Z1924⟩,⟨(R u62 Z2781 62),(R Z7693 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4145 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z6842 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u90 Z483 90),Z4546,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1562 63),(R Z5280 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2320 u61 61),Z6985,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3428⟩,⟨⟨Z689,(R Z4782 u76 76),Z689,Z689⟩,⟨Z1790,Z5653,Z1790,Z1790⟩,⟨(R u121 Z2535 121),Z7274,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3903 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z5010,Z958,Z958⟩,⟨Z1962,Z6735,Z1962,Z1962⟩,⟨(R u63 Z2839 63),(R Z7750 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4182 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2175,Z6874,Z2175,Z2175⟩,(R u62 Z3190 62)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4614 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z5443,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7035,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3469⟩,⟨⟨(R u7 Z720 7),(R Z4838 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z5685,Z1823,Z1823⟩,⟨(R (R Z2608 u116 116) u122 122),Z7440,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z771 48),(R (R Z4874 u76 76) u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1853,(R Z5755 u107 107),Z1853,Z1853⟩,⟨(R Z2664 u116 116),(R Z7491 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R Z5067 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6780,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7827,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4427 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),Z5218,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2248 48),Z6902,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3326⟩,⟨⟨Z626,(R (R Z4742 u76 76) u107 107),Z626,Z626⟩,⟨Z1738,(R (R Z5589 u96 96) u107 107),Z1738,Z1738⟩,⟨(R u48 Z2406 48),Z7163,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z4915 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z5805 u107 107),Z1899,Z1899⟩,⟨Z2757,(R Z7594 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,⟨(R Z1126 u94 94),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2068 120),Z6811,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4490,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5259 u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6943,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3384⟩,⟨⟨Z663,(R (R (R Z4764 u20 20) u76 76) u84 84),Z663,Z663⟩,⟨Z1759,(R (R Z5619 u96 96) u107 107),Z1759,Z1759⟩,⟨(R u48 Z2459 48),Z7220,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z908 90),(R Z4983 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1934,Z6713,Z1934,Z1934⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7727,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4151 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R Z6847 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z488 u76 76),Z4559,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1591 93),Z5288,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2328,(R Z6998 u28 28),Z2328,Z2328⟩,Z3441⟩,⟨⟨(R Z699 u94 94),(R Z4805 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1797,Z5659,Z1797,Z1797⟩,⟨(R u121 Z2544 121),Z7294,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3671⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3974 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z967 u84 84),Z5019,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,Z6743,Z1972,Z1972⟩,⟨(R u120 Z2854 120),(R Z7759 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u122 122),Z6884,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z548,Z4641,Z548,Z548⟩,⟨(R u65 Z1692 65),Z5459,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7049,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3491⟩,⟨⟨(R u71 Z733 71),(R Z4844 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,Z5700,Z1827,Z1827⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z776 48),(R Z4881 u76 76),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1862,Z5762,Z1862,Z1862⟩,⟨(R u52 Z2680 52),Z7547,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z247,(R (R Z4051 u20 20) u84 84),Z247,Z247⟩,⟨Z1098,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1098,Z1098⟩,⟨(R u71 Z2016 71),Z6785,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),Z7843,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4435 u96 96) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R Z5237 u96 96),Z1375,Z1375⟩,⟨Z2252,Z6920,Z2252,Z2252⟩,Z3341⟩,⟨⟨(R u93 Z635 93),(R Z4747 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1743,(R Z5598 u96 96),Z1743,Z1743⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7189,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4925,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z5826,Z1905,Z1905⟩,⟨(R Z2766 u125 125),Z7613,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z295,Z4114,Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u112 112),Z6822,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3018⟩,⟨⟨(R Z436 u89 89),Z4514,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5266,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6964,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3390⟩,⟨⟨Z677,(R Z4772 u76 76),Z677,Z677⟩,⟨Z1763,(R Z5627 u96 96),Z1763,Z1763⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7253 u28 28),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z4991,Z917,Z917⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7735 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4158 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5144 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z6859,Z2159,Z2159⟩,Z3104⟩,⟨⟨Z503,Z4575,Z503,Z503⟩,⟨Z1614,Z5308,Z1614,Z1614⟩,⟨Z2336,Z7017,Z2336,Z2336⟩,Z3447⟩,⟨⟨(R Z704 u94 94),(R (R Z4826 u76 76) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1815 u107 107),Z5666,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1044 u29 29),Z5030,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1976,Z6750,Z1976,Z1976⟩,⟨Z2863,Z7777,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),Z4223,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),(R (R Z5170 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2194,Z6888,Z2194,Z2194⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z555,Z4679,Z555,Z555⟩,⟨(R u65 Z1700 65),(R Z5473 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2367 62),(R Z7072 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3501⟩,⟨⟨(R u71 Z742 71),(R Z4853 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 Z1832 52),Z5713,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2632,Z7461,Z2632,Z2632⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z4863 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1837 52),Z5726,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2657,Z7470,Z2657,Z2657⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4002 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1058 93),Z5052,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1987 7),Z6756,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2912 120),Z7802,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5185 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2212,Z6893,Z2212,Z2212⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1723,Z5483,Z1723,Z1723⟩,⟨(R u126 Z2391 126),Z7112,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4906 u20 20) u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1870 u116 116),Z5777,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z4071 u96 96),Z270,Z270⟩,⟨Z1106,(R (R Z5094 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u71 Z2023 71),Z6792,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z387,(R Z4455 u96 96),Z387,Z387⟩,⟨Z1387,Z5248,Z1387,Z1387⟩,⟨Z2257,Z6934,Z2257,Z2257⟩,Z3357⟩,⟨⟨Z647,(R (R (R Z4756 u20 20) u76 76) u84 84),Z647,Z647⟩,⟨Z1752,(R (R Z5608 u96 96) u107 107),Z1752,Z1752⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7195,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z4958,Z864,Z864⟩,⟨Z1921,Z6041,Z1921,Z1921⟩,⟨Z2772,Z7636,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R Z6839 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u90 Z472 90),Z4531,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1520 62),Z5275,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2316 u61 61),Z6978,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3424⟩,⟨⟨Z683,(R Z4778 u76 76),Z683,Z683⟩,⟨Z1787,(R Z5641 u96 96),Z1787,Z1787⟩,⟨(R u57 Z2509 57),Z7265,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z4997,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,Z6731,Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R Z7743 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4171 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5152 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2169,Z6866,Z2169,Z2169⟩,(R Z3120 u122 122)⟩,⟨⟨Z531,(R Z4602 u107 107),Z531,Z531⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5438 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),Z7024,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3455⟩,⟨⟨(R u7 Z714 7),(R (R Z4833 u76 76) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5676 u107 107),Z1820,Z1820⟩,⟨Z2596,Z7408,Z2596,Z2596⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z765 48),(R (R Z4870 u76 76) u107 107),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1848,Z5741,Z1848,Z1848⟩,⟨(R Z2661 u116 116),Z7479,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R (R Z5063 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2924 120),Z7819,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R Z5213 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2245,Z6897,Z2245,Z2245⟩,Z3319⟩,⟨⟨(R Z620 u29 29),(R Z4739 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1734,Z5497,Z1734,Z1734⟩,⟨Z2401,Z7153,Z2401,Z2401⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4911 u20 20) u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1893,(R Z5792 u107 107),Z1893,Z1893⟩,⟨(R Z2744 u61 61),(R Z7591 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z288,(R Z4086 u107 107),Z288,Z288⟩,⟨Z1114,(R (R Z5100 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6802,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z401 1),Z4474,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1391 u89 89),Z5254,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u48 Z2261 48),Z6939,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3375⟩,⟨⟨Z655,(R (R (R Z4760 u20 20) u76 76) u84 84),Z655,Z655⟩,⟨Z1756,(R Z5613 u96 96),Z1756,Z1756⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7211,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z4979 u96 96),Z897,Z897⟩,⟨Z1925,(R Z6409 u28 28),Z1925,Z1925⟩,⟨(R u62 Z2789 62),Z7698,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4147 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5134 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z6843 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z484,Z4547,Z484,Z484⟩,⟨(R u63 Z1563 63),(R Z5281 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2321 u61 61),Z6986,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3430⟩,⟨⟨Z691,(R (R Z4800 u76 76) u96 96),Z691,Z691⟩,⟨Z1791,Z5655,Z1791,Z1791⟩,⟨(R u121 Z2538 121),Z7283,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3923 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5012 u107 107),Z961,Z961⟩,⟨Z1963,(R Z6738 u28 28),Z1963,Z1963⟩,⟨(R u63 Z2840 63),(R Z7753 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4183 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2177,Z6875,Z2177,Z2177⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4627,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z5448,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2354 62),Z7038,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3471⟩,⟨⟨(R u7 Z722 7),(R Z4839 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1824 52),Z5694,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7445 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z773 48),(R Z4877 u76 76),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1855,(R Z5756 u107 107),Z1855,Z1855⟩,⟨(R u52 Z2668 52),Z7508,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4044 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z5068 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6782,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2928 120),Z7831,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4430 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5220,Z1372,Z1372⟩,⟨(R u48 Z2249 48),Z6910,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3328⟩,⟨⟨(R u93 Z628 93),(R Z4743 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1739,(R Z5590 u96 96),Z1739,Z1739⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7169,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u1 Z823 1),(R (R Z4916 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,(R Z5812 u107 107),Z1900,Z1900⟩,⟨Z2758,(R Z7596 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2069,Z6814,Z2069,Z2069⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1487 93),Z5260,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6945,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3385⟩,⟨⟨Z664,(R (R (R Z4766 u20 20) u76 76) u84 84),Z664,Z664⟩,⟨Z1760,(R (R Z5621 u96 96) u107 107),Z1760,Z1760⟩,⟨(R u48 Z2461 48),Z7223,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z4985 u96 96),Z909,Z909⟩,⟨Z1937,Z6714,Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z7729,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4152 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6852,Z2136,Z2136⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z493,Z4567,Z493,Z493⟩,⟨(R (R Z1604 u96 96) u127 127),Z5290,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2330,Z7003,Z2330,Z2330⟩,Z3443⟩,⟨⟨(R Z701 u94 94),(R Z4807 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1803,Z5661,Z1803,Z1803⟩,⟨(R u121 Z2547 121),Z7300,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩⟩,⟨⟨⟨Z163,(R Z3975 u76 76),Z163,Z163⟩,⟨(R Z968 u84 84),(R Z5021 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,Z6744,Z1973,Z1973⟩,⟨(R u120 Z2855 120),(R Z7760 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4215,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R Z5166 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2186 u122 122),Z6885,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨Z550,Z4642,Z550,Z550⟩,⟨(R u65 Z1694 65),Z5462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7050,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3495⟩,⟨⟨(R u71 Z736 71),(R Z4847 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u52 Z1828 52),Z5703,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2619 52),(R Z7450 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z777 48),(R Z4890 u76 76),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1865 u116 116),Z5763,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u52 (R Z2689 u20 20) 52) u56 56),Z7548,(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R u52 (R Z2689 u20 20) 52) u56 56)⟩⟩,⟨⟨Z262,Z4055,Z262,Z262⟩,⟨Z1100,(R (R Z5090 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u71 Z2018 71),Z6786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2935 57),Z7850,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4438 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5239 u96 96),Z1376,Z1376⟩,⟨(R u48 Z2253 48),(R Z6922 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3351⟩,⟨⟨(R u93 Z637 93),(R Z4749 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1744,(R Z5600 u96 96),Z1744,Z1744⟩,⟨(R u63 Z2413 63),Z7191,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R Z2767 u125 125),Z7614,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z296,Z4115,Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6829 u28 28),Z2083,Z2083⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z440,Z4515,Z440,Z440⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5268 u107 107),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6968,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3412⟩,⟨⟨Z678,(R Z4773 u76 76),Z678,Z678⟩,⟨Z1764,(R Z5628 u96 96),Z1764,Z1764⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7254 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z928,Z4992,Z928,Z928⟩,⟨Z1951,Z6720,Z1951,Z1951⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7736 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4159 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,Z6862,Z2162,Z2162⟩,Z3107⟩,⟨⟨Z514,Z4581,Z514,Z514⟩,⟨Z1620,(R Z5431 u96 96),Z1620,Z1620⟩,⟨Z2339,Z7018,Z2339,Z2339⟩,Z3449⟩,⟨⟨Z705,(R (R Z4828 u76 76) u96 96),Z705,Z705⟩,⟨(R Z1816 u107 107),Z5667,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2556,(R Z7356 u28 28),Z2556,Z2556⟩,Z3690⟩⟩,⟨⟨⟨Z180,(R Z3990 u76 76),Z180,Z180⟩,⟨Z1046,Z5032,Z1046,Z1046⟩,⟨Z1977,Z6751,Z1977,Z1977⟩,⟨Z2864,Z7791,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),Z4231,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5178 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2196,Z6889,Z2196,Z2196⟩,(R u63 Z3231 63)⟩,⟨⟨Z557,Z4687,Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5475 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2368 62),Z7075,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3503⟩,⟨⟨(R u71 Z745 71),(R Z4854 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨Z2651,Z7463,Z2651,Z2651⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36239 ok36239)
