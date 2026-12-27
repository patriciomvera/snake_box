import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34808 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441009) (lf 7453367393773962166294) (lf 155653)) (node (lf 123708011454609) (lf 1026937269984591896) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 1117012562409111606) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941733) (lf 16443064362) (lf 1941733) (lf 1941733))) (node (node (lf 106507) (lf 10470088732) (lf 104464342564896) (lf 106507)) (node (lf 101166882275464) (lf 8265042150715703230492) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 9150539929242110165056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958517) (lf 855785093397463048) (lf 958517) (lf 958517))) (node (node (lf 5570207763) (lf 954873077803057163) (lf 891813892698193962) (lf 5570207763)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 9371954907919625748556) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244301) (lf 7010483400919983849484) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 954857684640038936) (lf 108864402407486) (lf 102814874558611)) (node (lf 1564735) (lf 8855392017465150701620) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 9150666047623862812768) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 7010483405318030360596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3375485) (lf 7010483408616565243930) (lf 1204363)) (node (lf 12013854883) (lf 1026943867054456856) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8265006138411358617658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114734831) (lf 16443293766) (lf 17114734831) (lf 17114734831))) (node (node (lf 86321394720901) (lf 98965106638900) (lf 7231889378995314442276) (lf 86321394720901)) (node (lf 26941055131685) (lf 131951865233436) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 9371972915721065496640) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1117009263874179083) (lf 972878686393663536) (lf 29139004497941)) (node (lf 3691421747) (lf 8855419034664868462636) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493385) (lf 9150566961834990714964) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326231) (lf 8781415867995595816972) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 1116991671687872536) (lf 13153992772) (lf 1279039888305635348)) (node (lf 1144019871287689390) (lf 900822184887795766) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1892579) (lf 720652914045222924) (lf 1892579) (lf 1892579)) (node (lf 3342661) (lf 8781415872393642328084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 85770966892568) (lf 882806692369694746) (lf 4630683653)) (node (lf 11611185285) (lf 9150359765465805717532) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 9150539925943575281722) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713616) (lf 76974940848136) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433745) (lf 1105974) (lf 7305766427282834440228) (lf 1433745)) (node (lf 1062946280693907620) (lf 9372062967922403770396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 8855392028460266979400) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640414) (lf 5534689831825006821388) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087049461892) (lf 1008926169741606919) (lf 891817192172601406) (lf 954862087049461892)) (node (lf 101716973740181) (lf 954862082686631988) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 126458467762266) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244321) (lf 7969849200743446724620) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 1116994970222805016) (lf 118760812511306) (lf 4228128799)) (node (lf 106115624272048) (lf 918844280247222326) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820014244) (lf 1103469879702585366) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 107762072190996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 123154362794008) (lf 90170691190816) (lf 319495)) (node (lf 15503581351) (lf 1080949679992520732) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 109964048269376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 679987) (lf 828750301493461000) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 12483387450) (lf 107763280150566) (lf 5435957261)) (node (lf 12819243183) (lf 8486340038001930223660) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 9371954905720602493000) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 7453160222693544607756) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 864776894657298456) (lf 13557497930) (lf 18143619751945)) (node (lf 16711688377) (lf 7822320306140008218676) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 139654083887216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522861) (lf 7010438369321756573716) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 981894675969933336) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 981901273039798326) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 134700912476192) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440993) (lf 91269531746326) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 108861718052886) (lf 548883)) (node (lf 8265006124671624773776) (lf 1144030862041055256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289221) (lf 1144037459110920246) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 1103490772168654896) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155211) (lf 864785690750451723) (lf 8191237162221244547104) (lf 1155211)) (node (lf 32438613270563) (lf 8855355975473992138780) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336231399437) (lf 125357211287616) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 101164197216264) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 1026930672914726923) (lf 1071957877793341482) (lf 10403094675)) (node (lf 132504104607919) (lf 116559775957036) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070629994644) (lf 9372026965513663807564) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162383) (lf 828752500785184780) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 1026915279751708696) (lf 999903577189777470) (lf 120409073901723)) (node (lf 69823350956079) (lf 123157382692916) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101313240) (lf 9150666049822886068324) (lf 15101313240) (lf 15101313240)) (node (lf 3244351) (lf 87970862596116) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3473789) (lf 6272631660065350516762) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1144037459110920216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113812943986883) (lf 7527172404258653405242) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203907735759) (lf 2007120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112710479093893) (lf 954862086377865268) (lf 93469494558756) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 8412697168098940895260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 9372062987713613070400) (lf 5436465223) (lf 5436465223)) (node (lf 206716307144792) (lf 891787498379329544) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 83417800140907063963435012) (lf 14630871130) (lf 7305766433879904206896) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 9150593961442522431532) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554312) (lf 9150593983432754987092) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195163) (lf 8191147079233580695564) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 109955995058200) (lf 909835981749305414) (lf 88521223397525)) (node (lf 1144019321196232862) (lf 1026922976333217846) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1103478675124649996) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 8191147083631627206676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 98965375057944) (lf 12349292570) (lf 11074084997)) (node (lf 15369281669) (lf 8043591149838238384156) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852101) (lf 131953878499386) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192107185) (lf 828743704423596040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 125353386082358) (lf 107763145932836) (lf 1695883)) (node (lf 1433647) (lf 8043591158634331406380) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 123158724870216) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310388927) (lf 828743704692031500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256524826167014998022) (lf 1144034161180262490) (lf 12752191550) (lf 10256524826167014998022)) (node (lf 1098979476296319124) (lf 1035926877187260468) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122060489244874) (lf 125359358771296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162407) (lf 891789697402585100) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 954868679756480536) (lf 14898937936) (lf 6375596059)) (node (lf 106115221553312) (lf 1008916274136809526) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400242012121219110) (lf 1103486372377247766) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 8191327227616722354196) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 7969786161343779700768) (lf 1368199)) (node (lf 11208532105) (lf 9150422815860589019164) (lf 11208532105) (lf 11208532105)) (node (lf 50033081294923) (lf 8855337980866691924032) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 720650712538939400) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 1080966174479351866) (lf 11140726822) (lf 3288604689)) (node (lf 16040452267) (lf 7527136367765052981292) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 9372026963314640552008) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3482023) (lf 6051225687487578062860) (lf 3482023) (lf 3482023))) (node (node (lf 10330573015638421454868) (lf 981870486713761816) (lf 14497022040) (lf 10330573015638421454868)) (node (lf 1414164371814629418) (lf 8412616116499787612212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 8855446081551400173658) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 82473304375316) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 1080973869248479256) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 1144030862041055286) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906660555) (lf 1103473179177041956) (lf 15906660555) (lf 15906660555)) (node (lf 3539297) (lf 891813891356016662) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 8191327228716233981974) (lf 1138821)) (node (lf 2617548835) (lf 15435874328) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1144039658134208566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906480301) (lf 2007224) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 11543863340) (lf 909815091028377632) (lf 1155085)) (node (lf 11745468587) (lf 8412670146501176623132) (lf 11745468587) (lf 11745468587)) (node (lf 1495237412451287052) (lf 8265123235300205346880) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 1071957875511640072) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1026932871938015243) (lf 7453376411968333201450) (lf 12013723795)) (node (lf 106114751766673) (lf 119858310889516) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 125358553464916) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 90169349013516) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 98959670804504) (lf 122058542137406) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 136351522422836) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101264032) (lf 9372063014101892137072) (lf 15101264032) (lf 15101264032)) (node (lf 3408193) (lf 6272640663966070390804) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3383707) (lf 7969741122048971030554) (lf 872488965)) (node (lf 10773132750418740527108) (lf 1117019159478976536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927851487757353094) (lf 9150485882748046737466) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 6051162634893771505672) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 1116991672695062580) (lf 792723699739787300) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 8486511165991677591580) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8486421118188385828936) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 111059801817096) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117110136283283) (lf 15301640203) (lf 891809488611885104) (lf 117110136283283)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 9371972926716181774420) (lf 136354476007624) (lf 136354476007624)) (node (lf 3375389) (lf 891813890684928012) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 119852807667736) (lf 972886377069412422) (lf 720662262378037388)) (node (lf 175926223028256) (lf 900825483422728246) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604253569890156580) (lf 1103469879568367636) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490121) (lf 101165002522644) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 109960223064088) (lf 108861986488346) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8855247889082935050268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460469257547055112) (lf 9150611983537613340730) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175186096) (lf 5903633718300100444168) (lf 16175186096) (lf 16175186096))) (node (node (lf 1433759) (lf 136348502523958) (lf 11006509092) (lf 1433759)) (node (lf 7449485359) (lf 864785690750533676) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 136352864600136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204243271870) (lf 666609716033650700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10134634630) (lf 1117018061242564708) (lf 107764488208452) (lf 10134634630)) (node (lf 30239992635415) (lf 102266661453876) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 139653010145376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 8191327223218675843084) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 1026926274868150296) (lf 130856782774366) (lf 10805829787)) (node (lf 13356277955) (lf 1144024264971190326) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 16442900502) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 84672461881366) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523928) (lf 891813892027105312) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 105563585773596) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 112163071557696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 6493992579054663139336) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 12885426183) (lf 828759099868315690) (lf 10805715085)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 119860458373196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1116978477548142616) (lf 7305793463174249873470) (lf 50031738740763)) (node (lf 105015911276715) (lf 8043699249423435006004) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144036915530023070) (lf 9150612001129799385178) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473717) (lf 6493947549655459119124) (lf 3473717) (lf 3473717))) (node (node (lf 87045020344130017658339344) (lf 1008918473160097816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926090784102505085681668) (lf 15435874358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040681643) (lf 1103478676869480486) (lf 16040681643) (lf 16040681643)) (node (lf 3457381) (lf 12349259798) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 6125039693076896153626) (lf 1138823)) (node (lf 11476967587) (lf 1008926169741606936) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1144050653250650166) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438291535) (lf 1071961172771455038) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 1080958476085461003) (lf 118757993938976) (lf 42334217805837)) (node (lf 12550791339) (lf 9371900838335818137628) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 7969849198544423469064) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 981901273039798283) (lf 999892582073499690) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 131952938975276) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 139652204838996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 765688907835981836) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 1008905279020367896) (lf 8191246189211708604484) (lf 18143888236565)) (node (lf 140200686117023) (lf 8855419039062914973748) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 1103478674856214536) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7010528441314304147476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 7969759136447480545306) (lf 1409392645)) (node (lf 15369281699) (lf 6641602571436743295004) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 8855355991966666555450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81605370723245044590002182) (lf 109960223064118) (lf 882806693040783396) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 8855464061865049227292) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 116561655005256) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 8191327221019652587528) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283269) (lf 16644104312) (lf 8191327243009885143088) (lf 117110136283269)) (node (lf 1387172460461703188) (lf 837768490630168628) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 9150666041026793046100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 999900281742016524) (lf 3490077) (lf 3490077))) (node (node (lf 87971467526284) (lf 139646432886808) (lf 122059079008326) (lf 87971467526284)) (node (lf 106115691389105) (lf 1008911876090232886) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260036) (lf 1103478675661520916) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440973) (lf 7969849205141493235732) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7231862348606289805445) (lf 196615) (lf 10335420442) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 864776894657511452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 9150666026733141884986) (lf 119310502125705) (lf 119310502125705)) (node (lf 974931) (lf 7969669054559328321544) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 864793387331960843) (lf 972878685722574886) (lf 1187857)) (node (lf 4228243495) (lf 1008900880973873196) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8412724213885960978504) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 6272568601973985820684) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 1144050654123114616) (lf 1071964475802632260) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 8043645206227906461748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 139653278580836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 5903633724897170210836) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 1144019866924613656) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1008918473160097846) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 1103478676466827296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 87970996813846) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 810733704162213916) (lf 7305766425083811184672) (lf 13490004101)) (node (lf 828759099600830600) (lf 9150449837458353291292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416439491) (lf 9371864829330008408128) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 1116998270033264704) (lf 7969786166841337839658) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 7527172396562072010796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 136353133035596) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 837764092583575576) (lf 107764890763326) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 116560312827956) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332689952801) (lf 9150612004428334268512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 84672327663636) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454623) (lf 1144026463994478616) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289283) (lf 1008926169741606966) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857723052202) (lf 1103503965637296166) (lf 130857723052202) (lf 130857723052202)) (node (lf 3285391) (lf 855766397941694486) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 882787995705966614) (lf 286725)) (node (lf 864779649745649808) (lf 1035944469373550616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853765) (lf 1026943867054456886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941709) (lf 134702523875376) (lf 1941709) (lf 1941709))) (node (node (lf 221195) (lf 10470121500) (lf 7305793446681575456800) (lf 221195)) (node (lf 101166882259080) (lf 8855337961075482624028) (lf 101166882259080) (lf 101166882259080)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 882806691161735176) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 13422878792) (lf 972878685991010346) (lf 1812127763)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109332) (lf 9150611993433217990732) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260685) (lf 7231844329804901122060) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 11543085080) (lf 7969903271426765963326) (lf 120407060603027)) (node (lf 35738356244535) (lf 9150539922645040398388) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738332016672) (lf 9372026976508780085344) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440955) (lf 7231844334202947633172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3391869) (lf 7231844337501482516506) (lf 1335435)) (node (lf 15235080355) (lf 1035951066443415576) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 8412580091001303466042) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175194287) (lf 16443326538) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293082253) (lf 98965375074356) (lf 765702101975515172) (lf 95118293082253)) (node (lf 26941055131661) (lf 136349911810076) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131000460) (lf 9150620994035402981440) (lf 129756131000460) (lf 129756131000460)) (node (lf 1693419988264583256) (lf 882780299124572168) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190542357) (lf 1117009265149542484) (lf 999900284157935664) (lf 46731190542357)) (node (lf 3959857203) (lf 9150566939844758159404) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930389) (lf 9371927890719907987540) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408153) (lf 828759097855049740) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305635340) (lf 1144013269854748696) (lf 8191327254005001420868) (lf 1279039888305635340)) (node (lf 1144019871287689374) (lf 12482723894) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007363) (lf 1103472078054785036) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 828759098391920660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 85771235328024) (lf 101165405175834) (lf 4630814725)) (node (lf 15369347237) (lf 810733698457960476) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852103) (lf 9371900854828492554298) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713584) (lf 5534689829625983565832) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 442379) (lf 7969849213937586257956) (lf 1695889)) (node (lf 1062946280693907596) (lf 810742494550982700) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 9150539933640156676168) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640382) (lf 5682263784414951669772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087519248516) (lf 1008926169741606923) (lf 104465953325118) (lf 954862087519248516)) (node (lf 99517816152213) (lf 12080037940) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 131956025983066) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 8191210129628363997196) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 1144016568389681176) (lf 122059347443786) (lf 6375612447)) (node (lf 106115624272032) (lf 954873077803057206) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 1103473178237517846) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 108861583835156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 123154631229464) (lf 828753601639006240) (lf 581639)) (node (lf 1035923583015338118) (lf 1116978477548355612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303624) (lf 8265042170506912530496) (lf 118760746303624) (lf 118760746303624)) (node (lf 13651122103079349665842) (lf 7010483398720960593928) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731785) (lf 981886982677020730) (lf 891803991053746214) (lf 2214731785)) (node (lf 16040468655) (lf 9150422824656682041388) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 9150611991234194735176) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 675616915288408076) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 900805692213133336) (lf 122058139484240) (lf 48930482233365)) (node (lf 136352328261812) (lf 109963242962996) (lf 136352328261812) (lf 136352328261812)) (node (lf 140202699612367) (lf 139654620758136) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 7305586274501646270484) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 1008916274136809496) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 1008922871206674486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 999887086058979360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473761) (lf 6494019608349008805910) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 909809593470238742) (lf 548899)) (node (lf 1008911880453079184) (lf 14630469656) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 1035953265466703926) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 134701986218032) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 918828887084204043) (lf 107762877497376) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 9150503880653881835548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 131954281152576) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 972878683709308936) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 7969849217236121141290) (lf 12013707411)) (node (lf 12953460909) (lf 8043735273822407524396) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 9372062994310682837068) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7010501415318493364236) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 1080958476085461016) (lf 12751339582) (lf 120409073868947)) (node (lf 69823216705591) (lf 125356405981236) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062240) (lf 9372063007504822370404) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309887) (lf 6272631656766815633428) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3506557) (lf 6493992588950267789338) (lf 1597603)) (node (lf 1351717) (lf 1080989262411497496) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 109963645616186) (lf 127007083520195) (lf 127007083520195)) (node (lf 140203907735727) (lf 16443441240) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 12080701492) (lf 828759099465662500) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 8855419025868775440412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 112163608428616) (lf 6376005711) (lf 6376005711)) (node (lf 136905775325369) (lf 7969885227341442498568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 7969849220534656024624) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671304) (lf 9371954912317672259668) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244315) (lf 96766418878476) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 112155286749208) (lf 8191264204709729747014) (lf 88521223397517)) (node (lf 1581121) (lf 1035930175722176566) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1103486371706159116) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 9060139032) (lf 8191210137324945391642) (lf 13221568645)) (node (lf 99517413499013) (lf 8264952078723155656732) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 139650460008506) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175186156) (lf 666607517010395144) (lf 16175186156) (lf 16175186156))) (node (node (lf 1302663) (lf 125353654517814) (lf 891802891542118436) (lf 1302663)) (node (lf 3288719403) (lf 8486313016404165951532) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 125357748158536) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310257855) (lf 7010429357724455305228) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856606773254) (lf 1026943867054456843) (lf 1071961177267748926) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 1080962874132054068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060489244826) (lf 126458870415456) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211559) (lf 108861046964236) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 12885426200) (lf 15972810832) (lf 4228112407)) (node (lf 1597507) (lf 1026930672914726966) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1103490770423824406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 118757188632596) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 126453166161944) (lf 96767761055776) (lf 1630343)) (node (lf 12416589991) (lf 9371783744745506291740) (lf 12416589991) (lf 12416589991)) (node (lf 50032947060803) (lf 9150485886046581620800) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 1116994971498381370) (lf 8191327237512327004198) (lf 5436088337)) (node (lf 12819226791) (lf 105564659515436) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 6125012663782550487052) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421438472) (lf 1026906483658555416) (lf 1071975470918910040) (lf 10330573015638421438472)) (node (lf 1414164371814629402) (lf 8855337974269622157364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621479582) (lf 9150593986731289870426) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375413) (lf 6051225691885624573972) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777241) (lf 1117002666804314136) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 14630469686) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906660523) (lf 1103475378200330276) (lf 15906660523) (lf 15906660523)) (node (lf 3375461) (lf 101165136740374) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 118757322850326) (lf 1204357)) (node (lf 2885984291) (lf 16107044888) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 1117019159478976566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 999903578733396030) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 981879282806915083) (lf 111061412429856) (lf 24740957921293)) (node (lf 11611234467) (lf 8486457122796149047324) (lf 11611234467) (lf 11611234467)) (node (lf 1495239061920055308) (lf 9150566950839874437184) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800679) (lf 7231979435594699227144) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 891806190077001770) (lf 14161207443)) (node (lf 132504104607917) (lf 123156845821996) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 126458065109076) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 6494019602851450667020) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 900818886352863256) (lf 130854635290686) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 139650057355316) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 1103463281693196296) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 7969741118750436147220) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 6494019610548032061466) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1117024657037197336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 9371846811632964010042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718415) (lf 6272523563778688778248) (lf 17114718415) (lf 17114718415))) (node (node (lf 7527046286980976582794) (lf 1116991672963498036) (lf 7969786163542802956324) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 8855446047466539712540) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 8855355999663247949896) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 972852292208951304) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516339626117) (lf 15435874311) (lf 108863462883376) (lf 99516339626117)) (node (lf 837768498751226002) (lf 9371981911925203976236) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117015867454554312) (lf 8855473099850629562452) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3391773) (lf 909828289194442764) (lf 3391773) (lf 3391773))) (node (node (lf 87971467575444) (lf 123151745204248) (lf 13288210502) (lf 87971467575444)) (node (lf 1441187619047604256) (lf 954868679756480566) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603345245796859940) (lf 1103472078591655956) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3195211) (lf 972878684514615316) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 116557292929048) (lf 909811792493494298) (lf 11074183301)) (node (lf 1368103) (lf 9150395794262824747036) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095304) (lf 9371972912422530613306) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175169712) (lf 6493929528659879837704) (lf 16175169712) (lf 16175169712))) (node (node (lf 1695903) (lf 136348770959414) (lf 8191327236412815376420) (lf 1695903)) (node (lf 3154468903) (lf 918828887084285996) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 139651399532616) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204243140798) (lf 81373255860236) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10604437638) (lf 1144039658134208523) (lf 972885284000301124) (lf 10604437638)) (node (lf 34638307581975) (lf 9371783757939645825076) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 126459138850916) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 118756651761676) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 1035933474257109016) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 954875276826345526) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 16442933274) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 828750302432985110) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959384) (lf 972878685319921696) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 8043645193033766928412) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 8265060184905422045248) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 828752500516749320) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 12886007872) (lf 7231916403891613597738) (lf 11879456909)) (node (lf 35737416605713) (lf 8486367059599694495788) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 123158993305676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211529) (lf 7010456379322219577356) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1144000075715018776) (lf 882809985938522174) (lf 50031738707987)) (node (lf 105015911276699) (lf 8412634130898297126964) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 9150621008329054142554) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 828747003763834900) (lf 3506485) (lf 3506485))) (node (node (lf 87046200935750735069642768) (lf 1026932871938015256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342723) (lf 16107044918) (lf 112713432342723) (lf 112713432342723)) (node (lf 15235375275) (lf 1103486373450989606) (lf 15235375275) (lf 15235375275)) (node (lf 3506533) (lf 1071957876451164182) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 6272613645666841002010) (lf 1204359)) (node (lf 12013838499) (lf 1026940568519524376) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 1103490773510832196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295883) (lf 122056528871456) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 119857237147676) (lf 12550758563) (lf 12550758563)) (node (lf 129756131049668) (lf 9371954901322555981888) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712130791) (lf 8191210127429340741640) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1008922871206674443) (lf 118758665027626) (lf 1220629)) (node (lf 132504104607889) (lf 136350985551916) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 8412697198885266473044) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227927) (lf 7969759128750899150860) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 1026919677798285336) (lf 108864805060676) (lf 18143888236557)) (node (lf 140200551866543) (lf 9150566944242804670516) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 855758703843328008) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 7231889370199221420052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 7453277323980437848090) (lf 2483134469)) (node (lf 99517413499043) (lf 7084324429206577840156) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 9150503897146556252218) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 7453115184498247565320) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187979) (lf 112159246352438) (lf 891813892295540772) (lf 1187979)) (node (lf 130304007577741) (lf 9150611967044938924060) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 8043735289215570313288) (lf 13893198023) (lf 13893198023)) (node (lf 1999084) (lf 118756383326216) (lf 1999084) (lf 1999084))) (node (node (lf 810733704834072708) (lf 16643981323) (lf 118759067680816) (lf 810733704834072708)) (node (lf 11363716796102272647188) (lf 864790088797044788) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275530) (lf 9372062998708729348180) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 12349177868) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 864793387331960856) (lf 8781650087062056714310) (lf 1302559)) (node (lf 106115691389089) (lf 1026926274868150326) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820260004) (lf 1103486372243030036) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457357) (lf 104463537258516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 1105944) (lf 118757591285786) (lf 1105927)) (node (lf 10847144912193109417990) (lf 900805692213346332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502109321) (lf 9372062984415078187066) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 82472499068936) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 864793392365174842) (lf 999900283486847014) (lf 1140957193)) (node (lf 7449468967) (lf 1116987273641377836) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 8486511190180933402696) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 6493929530858903093260) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 774704900767711256) (lf 972886383511928902) (lf 18143619768329)) (node (lf 12953526453) (lf 8486367063997741006900) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 136354877866086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 6272568606372032331796) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 918844280247222296) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1035940071326974006) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 855771897982861344) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342687) (lf 6272631657866327261206) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13490069641) (lf 954848891969896476) (lf 855771895499833376) (lf 13490069641)) (node (lf 101166882275492) (lf 9371810766343270563868) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893198019) (lf 116561118134336) (lf 13893198019) (lf 13893198019)) (node (lf 991349) (lf 6494019600652427411464) (lf 991349) (lf 991349))) (node (node (lf 792721505079361672) (lf 1144019867797536832) (lf 8191147095726255112234) (lf 792721505079361672)) (node (lf 11216124826914795126800) (lf 7822320301741961707564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 139651667968076) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 84671790792716) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 864785690750451736) (lf 7453376422963449479230) (lf 87421711769747)) (node (lf 104466155454618) (lf 8043735278220454035508) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287299617) (lf 9371972933313251541088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 6051252713483388846100) (lf 3424567) (lf 3424567))) (node (node (lf 106113677893777) (lf 14227767320) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 1026940568519524406) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757540335786) (lf 16443031590) (lf 129757540335786) (lf 129757540335786)) (node (lf 3309935) (lf 7969849206241004863510) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 107762206408726) (lf 548869)) (node (lf 1008894837821505680) (lf 1080980466318344216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 1080987063388209206) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941677) (lf 1103486374122078256) (lf 1941677) (lf 1941677))) (node (node (lf 352267) (lf 1026906486276390940) (lf 882793493264105504) (lf 352267)) (node (lf 1400875) (lf 9150485866255372320796) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 119859653066816) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 891813890416492552) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 13422362635) (lf 999900283755282474) (lf 5570224147)) (node (lf 12953460911) (lf 112161729380396) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 9150621000632472748108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293453) (lf 720652911562194956) (lf 3293453) (lf 3293453))) (node (node (lf 120409073885339) (lf 981879282806915096) (lf 111063425695806) (lf 120409073885339)) (node (lf 69823350956091) (lf 9371900851529957670964) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401054597152) (lf 9150621013826612281444) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473723) (lf 720657309608706068) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3416479) (lf 720660608143589402) (lf 1597579)) (node (lf 12013887651) (lf 1080987063388209176) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 8486367067296275890234) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 140203907735783) (lf 122053643190352) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479126669) (lf 900818890580885556) (lf 7969759141945038684196) (lf 112710479126669)) (node (lf 24741897609229) (lf 139648446742556) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9371981922920320254016) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 7969876220142187741192) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801155093) (lf 1144030862041055243) (lf 12349472816) (lf 46732801155093)) (node (lf 3557187603) (lf 8412724198492798189612) (lf 3557187603) (lf 3557187603)) (node (lf 136903762026697) (lf 8412724220483030745172) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490073) (lf 7010555458514021908492) (lf 3490073) (lf 3490073))) (node (node (lf 1279038238836817932) (lf 102258474139672) (lf 118760409858116) (lf 1279038238836817932)) (node (lf 9371810785588751483038) (lf 981886979388424246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 1103473177566429196) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7010555462912068419604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 94567060045848) (lf 972878684917268506) (lf 9463472261)) (node (lf 12148056197) (lf 7084360458003596869660) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 123157785346106) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792661942320) (lf 5903624711100845686792) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 1138742) (lf 8191210142822503530532) (lf 1302667)) (node (lf 1062944631225090188) (lf 7822230229749414133804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 9371900862525073948744) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 6051198665889813790732) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 1026940571136852058) (lf 972881985465417790) (lf 1237015)) (node (lf 101716973625493) (lf 981883680853508148) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 136354072559706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 104463000387596) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 900825483422728216) (lf 999917870841004112) (lf 2080595991)) (node (lf 106115624206496) (lf 13422362678) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365607) (lf 1103478675795738646) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 909808493958610964) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 125353386082328) (lf 91270202834976) (lf 1122439)) (node (lf 11879637157) (lf 1144000075715231772) (lf 11879637157) (lf 11879637157)) (node (lf 118760746287240) (lf 8412616123096857378880) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023669) (lf 7231844327605877866504) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 1008908580441292858) (lf 108862791794726) (lf 3288473609)) (node (lf 11745452199) (lf 9371783753541599313964) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 9150620998433449492552) (lf 14698569923) (lf 14698569923)) (node (lf 3416479) (lf 82472767504396) (lf 3416479) (lf 3416479))) (node (node (lf 48929945329673) (lf 954848888546885656) (lf 1507408) (lf 48929945329673)) (node (lf 1531963) (lf 8043681235024925491252) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 8412724223781565628506) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 675621313334919188) (lf 3211569) (lf 3211569))) (node (node (lf 8191210140627843104918) (lf 1026930672914726936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1035944469373550646) (lf 1613893) (lf 1613893)) (node (lf 16040960203) (lf 10738376736) (lf 16040960203) (lf 16040960203)) (node (lf 3490145) (lf 855785094336987158) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 111060741341206) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 15033171992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182341) (lf 1080989262411497526) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 1103503966308384816) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 954857684640038923) (lf 891800692518862880) (lf 1400971)) (node (lf 10994466657705893576714) (lf 116558702215196) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104516) (lf 136352327729216) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523817079) (lf 999900281473581064) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 13691314252) (lf 8191210146121038413866) (lf 14161191059)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 119860995244116) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 1116987273641295896) (lf 8191327250706466537534) (lf 6862900449933387776138)) (node (lf 69823216672815) (lf 126455917625396) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101313184) (lf 9150666050922397696102) (lf 15101313184) (lf 15101313184)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 828752501724708890) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 1117018059967332376) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007486189767) (lf 8265042167208377647162) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114718439) (lf 16443490398) (lf 17114718439) (lf 17114718439))) (node (node (lf 6346382602072256233604) (lf 12080021515) (lf 7010555471708161441828) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 9150566931048665137180) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 8043699260418551283784) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437720) (lf 108860778528776) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516339626131) (lf 15033524320) (lf 104465416306736) (lf 99516339626131)) (node (lf 12148170899) (lf 9150611975841031946284) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 8855464092651374805076) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277083) (lf 855785093665898508) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 116553870131224) (lf 111063962566726) (lf 86322065875085)) (node (lf 35738356162593) (lf 1116994970222805046) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105732) (lf 16442818572) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342663) (lf 882806691967041556) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 9328574488) (lf 107762474844186) (lf 10000375941)) (node (lf 125906229502117) (lf 8412526031313100505116) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 9371954898024021098554) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507124990128) (lf 7969660047360073564168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433735) (lf 126452897726518) (lf 108862657576996) (lf 1433735)) (node (lf 3288719399) (lf 9150395803058917769260) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 126457259802696) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773386943) (lf 7231790286609372577804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86871553228934) (lf 1117015862219309152) (lf 891820490707484740) (lf 86871553228934)) (node (lf 1098977826827436180) (lf 1144013269854765108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060489179290) (lf 131956428636256) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227943) (lf 111060070252556) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 981890277923356696) (lf 122060286967896) (lf 6375596055)) (node (lf 4765294659) (lf 1035937872303685686) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1103492969447112726) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 5903651740395191353366) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 131950455947288) (lf 855785095008075808) (lf 1122313)) (node (lf 11879637129) (lf 7379562406379015110684) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 9371846814931498893376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 87970057289736) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 118758396592166) (lf 5436219409)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 116561923440716) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1035913683047514136) (lf 14899675230) (lf 1269787)) (node (lf 1414164371814563866) (lf 9150485879449511854132) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9371954918371161129118) (lf 9371954915616207143002) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 6125012668180596998164) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293661) (lf 1144024264971190296) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 15033172022) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906463915) (lf 1103478676735262756) (lf 15906463915) (lf 15906463915)) (node (lf 3391845) (lf 972878684648833046) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 122055857782806) (lf 1335429)) (node (lf 2886000675) (lf 16643981336) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 1144040757645852726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 12751642686) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217707533) (lf 1008900880973791243) (lf 999887084515360800) (lf 42334217707533)) (node (lf 12550774955) (lf 8855392004271011168284) (lf 12550774955) (lf 12550774955)) (node (lf 130305886871749) (lf 8412724209487914467392) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800631) (lf 7305766411889671651336) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 14228185172) (lf 108863060230186) (lf 12013756563)) (node (lf 12953460881) (lf 125355869110316) (lf 12953460881) (lf 12953460881)) (node (lf 48933972287513) (lf 131955623329876) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227925) (lf 828755799320117260) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539877081226) (lf 954862082686615576) (lf 891820483728162884) (lf 8043618172539877081226)) (node (lf 140200686117051) (lf 8412697181293080428596) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 1103464381204840456) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 6494019607249497178132) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 7010528444612839030810) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1144046255204073496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 7822338323837052616762) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 6493884492663606050824) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980775231620) (lf 102263641554998) (lf 8191147092427720228900) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 9150593952646429409308) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 136905573990584) (lf 999873890375827464) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117108525670533) (lf 15436144742) (lf 999895880608383024) (lf 117108525670533)) (node (lf 1482805) (lf 9150666019036560490540) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 9150621005030519259220) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 101164465651724) (lf 3440925) (lf 3440925))) (node (node (lf 87971467575436) (lf 131948911968280) (lf 8191327255104513048646) (lf 87971467575436)) (node (lf 1441187619047604256) (lf 12885426230) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909316706469) (lf 1103473178103300116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 999900282278887444) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 116553869885451) (lf 8781559990880253329434) (lf 13221666949)) (node (lf 56628540137507) (lf 9371756723147742019612) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502125765) (lf 9150620990736868098106) (lf 119310502125765) (lf 119310502125765)) (node (lf 974965) (lf 828744803935240200) (lf 974965) (lf 974965))) (node (node (lf 1695919) (lf 139647037456438) (lf 118758262374436) (lf 1695919)) (node (lf 4228243499) (lf 11543167020) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 8412697192288196706376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203706269886) (lf 5682272791614206427148) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143619768341) (lf 1117019160754192486) (lf 999906881764573252) (lf 18143619768341)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 131956697071716) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 122055186694156) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 1080969471201902616) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 13690830902) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1103472079396962336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 720658409120333846) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277830) (lf 139647305891864) (lf 999900283084193824) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 8412580074508629049372) (lf 12416491657) (lf 12416491657)) (node (lf 13758980291) (lf 8412634137495366893632) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 90169080578056) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 12886040640) (lf 7305703380186586021930) (lf 10805715081)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 126457528238156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 7231817308207136849932) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 810742494416699416) (lf 7969876249829001691198) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 8855355988668131672116) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 9150666044325327929434) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 7010456383720266088468) (lf 3522869) (lf 3522869))) (node (node (lf 106113677910173) (lf 1080976068271767576) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 16643981366) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857723248842) (lf 1103489671985922086) (lf 130857723248842) (lf 130857723248842)) (node (lf 3539301) (lf 7305766419586253045782) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 6493974574551758274586) (lf 1335431)) (node (lf 15235063971) (lf 1080983764853276696) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 7822284280641524072506) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503521126143398363182) (lf 16443277380) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 130852622024736) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 123155772080156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 8855464081656258527296) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783975) (lf 104462731952136) (lf 17114783975) (lf 17114783975))) (node (node (lf 29138736029715) (lf 1026937269984591883) (lf 122057199960106) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 139649520484396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 8486484175180238897236) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 8191120057635816423436) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1035926877187244056) (lf 111063828348996) (lf 15944730714125)) (node (lf 140200551866527) (lf 9150611980239078457396) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 16442785800) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 765693305882492948) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 9059893259) (lf 7969786158045244817434) (lf 4630618117)) (node (lf 125906229436579) (lf 7822194192156302082076) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 116560715481146) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 630578719991365640) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 112159514787894) (lf 909828290805055524) (lf 1187975)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8412670170690432434248) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 122054918258696) (lf 2089087) (lf 2089087))) (node (node (lf 954848892909928580) (lf 17046757502) (lf 122057602613296) (lf 954848892909928580)) (node (lf 1387172460461588500) (lf 900818886352879668) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275482) (lf 123159932829786) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178785) (lf 1071957875780075532) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 900822184887795736) (lf 999910174259544138) (lf 2214846491)) (node (lf 106115691323553) (lf 1035933474257109046) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099004218327990436) (lf 134700107169812) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490125) (lf 7453367392674450538516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 1138712) (lf 122056126218266) (lf 73735)) (node (lf 11745419427) (lf 954848888547098652) (lf 11745419427) (lf 11745419427)) (node (lf 118760746303684) (lf 7527172407557188288576) (lf 118760746303684) (lf 118760746303684)) (node (lf 811091) (lf 828747002958528520) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 900822189384204346) (lf 12349390886) (lf 2214731789)) (node (lf 11879702699) (lf 1144008871808253996) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 8855446071655795523656) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 828744804203675660) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 810733698323546136) (lf 13289062470) (lf 48930482233367)) (node (lf 136902151184565) (lf 9371810779537410097204) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862875) (lf 139653412798566) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 6493929535256949604372) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 954873077803057176) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1117004865827602486) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 1103486373048336416) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375457) (lf 6493992586751244533782) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900799099506311300) (lf 954848888546885643) (lf 7969849211738563002400) (lf 900799099506311300)) (node (lf 96768164659336) (lf 7822320292945868685340) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698537163) (lf 8043735284817523802176) (lf 14698537163) (lf 14698537163)) (node (lf 958565) (lf 828755799051681800) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 954873077803057159) (lf 96768432144426) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 109962706092076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 9150566957436944203852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 6272613637970259607564) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 900814488306286616) (lf 891817185193279550) (lf 102815008792731)) (node (lf 104466155389082) (lf 8412670159695316156468) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457315920) (lf 9150621011627589025888) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522871) (lf 6272613642368306118676) (lf 3522871) (lf 3522871))) (node (node (lf 123705863938193) (lf 981901273039798296) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747322053) (lf 1035947767908483126) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857051963562) (lf 1103512761730449446) (lf 130857051963562) (lf 130857051963562)) (node (lf 3375473) (lf 8191210135125922136086) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286739) (lf 3539313) (lf 891795194960723990) (lf 286739)) (node (lf 1008911880453079196) (lf 1117009263874179096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 1117015860944044086) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 1103489672657010736) (lf 16175177957) (lf 16175177957))) (node (node (lf 614411) (lf 1116978478823964700) (lf 7969876233336327274528) (lf 614411)) (node (lf 32438747504683) (lf 8265060165114212745244) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 123158187999296) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 909828288926007304) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 13422911560) (lf 12349423658) (lf 10134659219)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 16174686383) (lf 16174686383)) (node (lf 1098995421161226388) (lf 9150666036628746534988) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 87970325725196) (lf 3326221) (lf 3326221))) (node (node (lf 102815008776339) (lf 1008900880973791256) (lf 972881979022901310) (lf 102815008776339)) (node (lf 69823350956087) (lf 119858847760436) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179297) (lf 9371981942711529554020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522875) (lf 7969714097152671875092) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3441021) (lf 87971265249306) (lf 1335443)) (node (lf 15235113123) (lf 1117015860944044056) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 9150449853951027707962) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192058031) (lf 958544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 954862086109429812) (lf 8191120070829955956772) (lf 95118293049477)) (node (lf 26941055082509) (lf 8265123215508996046876) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150666030031676768320) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583256) (lf 107761266884616) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801187861) (lf 14630838362) (lf 1071957878195994672) (lf 46732801187861)) (node (lf 3959873587) (lf 8855446056262632734764) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 8486511196778003169364) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522841) (lf 7969786150348663422988) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305586188) (lf 105557411676184) (lf 122058944790596) (lf 1279039888305586188)) (node (lf 1144019871287591070) (lf 1008908577555300406) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859779) (lf 1103475376589717516) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 7231916391796985692180) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 98965106622488) (lf 999900282681540634) (lf 10000343173)) (node (lf 15369412773) (lf 98966515908636) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 125356808634426) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723467824) (lf 6493920521460625080328) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433739) (lf 119855827861558) (lf 104464611000356) (lf 1433739)) (node (lf 1062946280693858444) (lf 98967589650476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1071978770998051014) (lf 119860189937736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140204310388959) (lf 6272559594774731063308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84022336846697872777953286) (lf 1117012563684425818) (lf 999903583229689918) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 1008905279020384308) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245001371) (lf 139652607492186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 107761535320076) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 918839882200645656) (lf 14496235600) (lf 4228112411)) (node (lf 869299194036617376) (lf 981894675969933366) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808136231) (lf 855766400424722454) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 9932767252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 125353654517784) (lf 792721500716531744) (lf 1237127)) (node (lf 12416508069) (lf 7084387479601361141788) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 8486403099391829803072) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 7305631303900850290696) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 1026922978950807610) (lf 999890383050244134) (lf 5435957257)) (node (lf 12819226795) (lf 7379562415175108132908) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 9150666034429723279432) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 5903651734897633214476) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 10469212184) (lf 999917876880851032) (lf 48930482233353)) (node (lf 34638576050203) (lf 8265042163909842763828) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479630) (lf 8486511200076538052698) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244337) (lf 7969669061156398088212) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 1035937872303685656) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 1117009263874179126) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040960171) (lf 16442982432) (lf 16040960171) (lf 16040960171)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 10066984982) (lf 1106053)) (node (lf 1335331) (lf 15301640216) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1117018059967332406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676909) (lf 16443113520) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 11543830572) (lf 108862389141536) (lf 1663115)) (node (lf 10994520702000933650442) (lf 8043735265026314502172) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920104460) (lf 139650862661696) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147495) (lf 12349145096) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 13691347020) (lf 104465013653546) (lf 10403111059)) (node (lf 16174686381) (lf 9150539918246993887276) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 123159530176596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 8191093036038052151308) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 1144008871808172056) (lf 118760007204926) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 131953475846196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958062240) (lf 9372063008604333998182) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375425) (lf 7231862348601457147924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3359103) (lf 6272640667264605274138) (lf 1089541)) (node (lf 55528894341157) (lf 1144039658134208536) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 8855337977568157040698) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 16443621486) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 981883684142137396) (lf 7231916400593078714404) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 8412724189696705167388) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8412634141893413404744) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437688) (lf 909801896888844296) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108525670547) (lf 15301927012) (lf 107763951239216) (lf 117108525670547)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 9150611997831264501844) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326235) (lf 882806691430170636) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 442392) (lf 8781560015069509140550) (lf 88521223348365)) (node (lf 175926223028272) (lf 1144016568389681206) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603345245797105700) (lf 1103464382010146836) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457353) (lf 891813891221798932) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 102263909990424) (lf 891797393983979546) (lf 11074117765)) (node (lf 125906229436549) (lf 8486313007608072929308) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 8855464078357723643962) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507124990128) (lf 81372987424776) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695879) (lf 131950455947318) (lf 999889283538616356) (lf 1695879)) (node (lf 4228259887) (lf 837764092583657516) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204243271902) (lf 7453151215494289850380) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 86871553228934) (lf 1080989262411497483) (lf 909834889216999492) (lf 86871553228934)) (node (lf 1098979476296204436) (lf 7084387492795500675124) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410617757850) (lf 136354475212896) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309863) (lf 9395896332) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1008911876090232856) (lf 130856380121176) (lf 6375858207)) (node (lf 5033746499) (lf 1117002666804314166) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 134700241387542) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 6272586621870053474326) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 131950724382744) (lf 882806692772347936) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 7822284264148849655836) (lf 12416508041) (lf 12416508041)) (node (lf 12175202411205714526218) (lf 7822338327135587500096) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 6272631650169745866760) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 1144016569262653498) (lf 122056931524646) (lf 9731940489)) (node (lf 16040583343) (lf 8265006130714777223212) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 9150539935839179931724) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 6493947545257412608012) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1080949679992307736) (lf 15973417070) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 112162266251316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621381278) (lf 8855464095949909688410) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424565) (lf 6272586620770541846548) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 13690830872) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 15301640246) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040878283) (lf 16443015204) (lf 16040878283) (lf 16040878283)) (node (lf 3424613) (lf 999900282413105174) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 6051252716781923729434) (lf 1597573)) (node (lf 11208532131) (lf 17046683672) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1117024657037197366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897071) (lf 16443228222) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217674757) (lf 1026915279751708683) (lf 10738073632) (lf 42334217674757)) (node (lf 11745452195) (lf 9150539909450900865052) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 8486511185782886891584) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 855758701360300040) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 14228217940) (lf 909820588586516522) (lf 14161240211)) (node (lf 16174817457) (lf 126455380754476) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865689) (lf 136353669906516) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 12080021528) (lf 7969885260326791331908) (lf 1286173)) (node (lf 140200686117039) (lf 8486484157588052852788) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806339) (lf 1103473177297993736) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 828755799856988180) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 12148056227) (lf 1144050653250650136) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 112162668904506) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773452495) (lf 828739306377019400) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 105562444922934) (lf 96768029491236) (lf 647215)) (node (lf 130303739125901) (lf 9371954881531346681884) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 9371864833728054919240) (lf 7449731143) (lf 7449731143)) (node (lf 3113076) (lf 9127460872) (lf 3113076) (lf 3113076))) (node (node (lf 117110136348821) (lf 16107233392) (lf 11811815472) (lf 117110136348821)) (node (lf 1387172460461703204) (lf 9372062976718496792620) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905947) (lf 9371981933915436531796) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473693) (lf 972878683977744396) (lf 3473693) (lf 3473693))) (node (node (lf 86321998758028) (lf 136347495350296) (lf 118760544075846) (lf 86321998758028)) (node (lf 175926222913568) (lf 981890277923356726) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 1103475377126588436) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 12349243412) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 116557561364504) (lf 999883785980477466) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 837755296490635292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 9371981919621785370682) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 675614716265152520) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 139647305891894) (lf 96768163708966) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 981879282806997036) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 9150566955237920948296) (lf 1728595) (lf 1728595)) (node (lf 1148553160883421374) (lf 6051207673089068548108) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 13745439023113) (lf 1117024658312331376) (lf 13154844740) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 105565196386356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 136354743648356) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375405) (lf 5682272796012252938260) (lf 3375405) (lf 3375405))) (node (node (lf 14966595743) (lf 1116998268757737496) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 981896874993221686) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 1103473178908606496) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 7969714098252183502870) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9731907717) (lf 810733703893778460) (lf 12349341728) (lf 9731907717)) (node (lf 12416589961) (lf 8486367050803601473564) (lf 12416589961) (lf 12416589961)) (node (lf 14698520779) (lf 9150503900445091135552) (lf 14698520779) (lf 14698520779)) (node (lf 1108019663920054450) (lf 828753600028393480) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 792726998274670634) (lf 11879456905)) (node (lf 62126769446929) (lf 9371810775139363586092) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308436063486509076) (lf 131955086458956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 7453178237092054122508) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 94561624227864) (lf 8191237178713918963774) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 9150503893848021368884) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 9372063002007264231514) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 7231817312605183361044) (lf 3359031) (lf 3359031))) (node (node (lf 123705863954589) (lf 1117004865827602456) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 17046683702) (lf 125907571876035) (lf 125907571876035)) (node (lf 130857723248810) (lf 134701315129382) (lf 130857723248810) (lf 130857723248810)) (node (lf 3424615) (lf 7453340372176197894166) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 828750302701420570) (lf 1597575)) (node (lf 11476983971) (lf 1117012562409111576) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 105565599039546) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175194343) (lf 134703462613062) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017446539126980612) (lf 1144008871808172043) (lf 828755800930730020) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 9150611986836148224064) (lf 129756131049612) (lf 129756131049612)) (node (lf 139654621749478) (lf 7305793433487435923464) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 29139004465171) (lf 1117009264881107028) (lf 855785096081817648) (lf 29139004465171)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 8855419056655101018196) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 93467883945996) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 1080962874132037656) (lf 972885277557784644) (lf 18143888187405)) (node (lf 864796144299262110) (lf 8855473082258443518004) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 1103464381473275916) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 8191120062033862934548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 136348770959367) (lf 96767358402586) (lf 2483200005)) (node (lf 12148121765) (lf 8264916049926136627228) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 8043735281518988918842) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 7969624018563054534664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 116557292929078) (lf 12349374500) (lf 1302673)) (node (lf 792728653582860428) (lf 9150666010240467468316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 8486457146985404858440) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 130851011411976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519248530) (lf 17046790270) (lf 882809992917844030) (lf 954862087519248530)) (node (lf 101716973740197) (lf 918833285130797108) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558297154224209946) (lf 125358956118106) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211553) (lf 7231979437793722482700) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 12482723864) (lf 13556645962) (lf 2214846487)) (node (lf 106115288670369) (lf 1116998268757737526) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074083391570215076) (lf 16442884116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 882786896194338836) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 119856096296984) (lf 7010501426313609642016) (lf 188423)) (node (lf 15503515811) (lf 981870486713974812) (lf 15503515811) (lf 15503515811)) (node (lf 110514207752328) (lf 7822320312737077985344) (lf 110514207752328) (lf 110514207752328)) (node (lf 811059) (lf 84671522357256) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 12483354682) (lf 104464745218086) (lf 3288473613)) (node (lf 11879702695) (lf 7084387488397454164012) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9150593976835685220424) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 7231799293808627335180) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 85765531074584) (lf 111063023091786) (lf 48929945346057)) (node (lf 16711622837) (lf 7527172400960118521908) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 136355548954736) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506477) (lf 828744804740546580) (lf 3506477) (lf 3506477))) (node (node (lf 12819095703) (lf 13422362648) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 14227767350) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 1103489671583268896) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 8191210140623480274976) (lf 1138699)) (node (lf 101166211170440) (lf 109961632350236) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698504387) (lf 8486457142587358347328) (lf 14698504387) (lf 14698504387)) (node (lf 958549) (lf 96766150443016) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 882806693443436586) (lf 1812111379)) (node (lf 11216124835161333661712) (lf 8265042159511796252716) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 828750301761896460) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 918828887084204056) (lf 7969885257028256448574) (lf 120407194837147)) (node (lf 102816283967642) (lf 8486457135990288580660) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457315872) (lf 9371981940512506298464) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359035) (lf 828750302298767380) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454621) (lf 1008922871206674456) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 1080983764853276726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974509) (lf 1103478677137915946) (lf 1974509) (lf 1974509)) (node (lf 3408241) (lf 104463671476246) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c147531b8c22126a3aac1d70b0e08120a5c14b0ea910e603584388e37075c2b8414b901a1c6c0a553198b0e4c5e0eb856ea62b48942b7478b8c421b523c4c7d90f151d363a6880d0f114c4e33686d28f6f1e343db53118102037c153803b0135051e07e8155028d4c3e0148416829b074c0a6470f8056105a12cc06104b102e638780b8a54f14e46784a67a54e027a52bca57070e299a986c30501ad4c2e18380d6a61303541d4530785c20ea2982c7a30de11ece403879b0f320eda3d3c7a5103e1eca386c0f904091c2605c87090e1a207440686f10f4e107c0028072800f0d4c00353038dea1d523dfc4a700ba0f3c222842089a71efc269530180ba056c0a44af78e1202e256fcadf15ee0e2c5685291a5220962956c05d25594bfe37a8766a5fb056c97dc0e300eb017403a52ad806a01ba94bc15b01c60b34003474f80ba4a3238fc57909a9001e02e871f0fb21d3c12b800700064a5a38fc05d0df21c7c956470b801a02e438586dca5f3019c0f0814ea5ef041c96c47ad8f1a1eb2953d2a701711ca61b380b90e5205d297ac74103e10a2e042828aa4b719ec92d52f3870a0eba978d1fb06d620cc3c0c8250f014b0604480f305724b02977c8130f254bb635288238d6e204441288228d4f19ec26c85170d4d4b3e34092cea4b71a3435247d3904a1f4a3bfd25b0efd204e40a88128e231c4405c47c7904a1f1a975c68102aa0ce2913c32306711d463a8922705f14ba61d79265a4ca1dfa973c1ff07894b9619183378d020cda971c1db07514b862ca91f2a5bf4a941e452dd864e0e2c1b552a581e24a92417c831105e47ea96dc2f105014abe95783c88e9303bc3a4528b817e031494552d980ce077c0a652d7877603d410152cf86464b3a96ac81d0ea14b4e406874c8e831d0437ac80d0de94b2603092c8a5a3056c0f852cf866e49441b552cd90621dfa3b2c0d307511d4e3a9876505f54b2e0239220a59300cc03746ff903e1bfa3b1c76305f547de33186b723ee2022963c6ef0d8949d633d9274a58b478c3f552c3a43216ba960c04f01594ad60428061042a4ad4146874b103e1d4a95fc1ff07914af61f5921aa54f1c2440e86fc8f57037c15382fa8e93022402280ac8dc7011402381b68db71d243a786db0dc61bc43d592a6a5771c3405c52a7a54e01ca95cc80d0f4d4ade3a787d90f554ad610a8258a567077c958c06702a54abe0ea83a8a55b01bc0008146a5571bfc3b2c81f0ec94aa6406871a8ed31b8c3b452a7800a1082952c089035e4a2a38bc81d0e2d4a8e02f803501c6056c946c06f01724a34378472d8ff21cb2950c2eb07514a7e0e28146a53b20743a447a3903a1e8a394c7290e17207c385473d8e7a07ca0c8c08b03214a6e1d482e107911b7e05c870d0dbe1c6c0a45299820e053294bc14700de4a5638b881d0de14a4e39f8713903e1c4a948c74f01721b8c388528f85f21d8e05c8763251b2074384528b809a02b2944c0bf250f03041d45285906e200e32186e98dd2200a941c68d0d864a068f286a2a4ff1bbc3614195811606528f3c68d23cd0e8e260858887430e8c06883a0a4fb1894368477d8d0e0ff428046ed8dda1df2928d2510efd088e11082230ced49ee934857ca4f3094c1ab46eb8d321abe34183610d5d1ab634185250d591a9e27887cd0d4e1bac40c527780f6117a93ac6ef23f5029605284a2a4e71a3c351527182de06828fdc68d0d891b96372882323f549be408876d904a1db2936c1ef131149ae06a856ea4ab1adc2c0925510451bbe41786ef1043208435b5269a48e1f7a933c6830d5d4996377878ea4c71a0492652618fca1bac3cb83b0a4bf1a54362525d83de0ec292dc6ef0f1e0ec292cc3b106b21f263c7877790621dda373c7c90dce209e41386b6a4af1f1c92ac8250fbd1dbe3b783b10dce1e4a929c82f24a320c43b5524f8672485e35b92170edd49360f6924b876249263c892478dca208c35b52458d060d84358480b9016198a39ac735248720543e452418d321b42392c16b0dd61c9291fc7c50fa320c43e8523d8d061ab291dc1ff0b210c6e40a876e86130c6c18480d6a473199c35d523785ce0a723cec66b0cce148c35646d987e200343ce881d0db148d63018477093548ce40988150fc148c634a838706ad48be0098029082148b61ca837aa4570d0c085813a8ad70f642b552298d120d6c1a35227903a1d8a912c0c301a60812911c4431d5910c60358430a443019407a807c8e3b1fe438e521f86520d1a90ec0c9019e00b290dc67d0b66486635b87ef242f2054413421b8436087433b521580d612ec21852138d32159a908c4c501ad483e08684e8a41b075c2b446b38d361aca905c5550b01482607a806508b601f2903c1070279083605e80cb0411081e10680bf040d1ad629386b4a40b1a0c35a52038d061a64358520181f20c728ffc2e30c7515ae04784bb0901159e2b580d30acd47f635b83af104620943c851fb8cf61ada8fcc6b70fa247de4188820a3eb087c14e51f38cf61a942d791f190221fb641287eca3df0aa48f6c6b70eba201441451eb8c221aea8f4c5d523ad479e35286c323cb203c8f1c831105d478608b818ea3bf19ec34886a6a3bb1384271802ca3b70bd432351d9864e0e0c1b451d7843e0b9413151d585ea0aa2351c67b0d45474e26584cf19fd) (ReplayFast.packedGroup 6 0x506e1e98410a8330c84a0bc775066d16fe33985bea82b1eec247541389be140aa08c8250921503e194837ea81b1f1c3f685ad0cba13baa05c4df0a0d4f56040808527a950262008508a80f091c1a7540586420e1c1ac5403852a0dfaa00c59b0be94ffe33486baa7fb07fc1e153fb87020dea9fcc4770a914fde0c2854aa7eb167c01653f38faa490c27853f18d1a1a8a9f7c31707914fb640984f10cb21a8a9f5c1ef0b094fa632b85aca7cf04d428353e58b3e167401653e3a3f214fa9f0c825091d4f7e26f8548a7bb4f642c653dba5de0ec29ecc1fd03ee035a9ebc13706994f5617a82aa8f0b1d743c253d3848e0d1a9e8c4010a014f3e1c083b08e634b3439853cd8cce17da9e5c2950bed4f2639d86b6a78f0a541bc53c58c42192a9dcc08701024ee29e1c35b069d4f0633d93bf8d164ef641186a2a7770c2c1e053b9899a123a9dbc6cb06f54ed60f681a2a76713642a053b185ce0dd497147378f761cda9d7c08901e2035a9d6c3d108aa10c29d5c051015d4ea637f87a4a74f10849d2d30500e5051e01c805f01ba4e940a387178e2e1bf29d2c19f01351e262d085f48e230b3c1d687110f120e3a9d1d30500e14e8602280aea73f1844250539d822a0ca40c6539b821207440d4818ca733038401e848b013d4d76300935ca72f06340c881170a914e5615082130ea5299e0288a66a727199435d539183aa082a9c7c03500e54e369ad863aa63f16a498f51bd8a6a15a28d4d1bd095612d48d451bda37a12a48d5538b8052042c08684390b97172c2e88676a7131a1c35d538785c20c72394c3dd07b619da16ac08505aa1ca2314c6290d9d4e163359266a707116403e53818de212ac3cd537f83aa0e7a9bec6030bf54dee31986cea6f317fc9bbc6210bf14dd60688202a6e716542d8537183c60e7a9b7c6090d754db60ea8202a6d70e4c06b521183c648429b4c13d0286042c1a35367879a107a39fc1f3013a1bfc39f5365a44610529b1c03103364bd29a9c4c526a54d862608438a4230bbc908535f898210da9aec59b0bf54d6e2d085dea6b31d040f9535787a24d562608430a6a71b3499d535186460da29a7c48b01394d3606080bf073d4d2e20a860d093d4d2619b876d0f220eba006c1490e3a00329a3c54f0ae14d16193836b259a20829a1c3d108614d061e88410a67f00ac209533d8d061aea39ec79b0e79134e3cd84d2a6770bbc31d5339804e094299bc12d046e00b299ac19702754cae995839ea667485c19b533187a210e210dc21b04a14cbe26183d108654cb6344868306c54cae17786cea65303541cf53018c06194a3a9c2cb0ea60a3295bc6030d754ad601381110692094291cd2390b714a8e37a806ea53f0f4420a5297a48e1de294ac60505854a463cc83b0a4470f5c1ea867695ef013c15e8a67893202c2418c1c90f3520b60379295253d20ae1ab88298eee1daa412c7bd1011207e21d8530903b4adc210475185961d4240ac08114cd203603092908db7018c36d480b837e4a8a38fc4ab0e3d051e0df8146900b06fc98047fb837e4a5a3fcc2d325691fde22792228d6b1a0c35a407380ba01ca037c05d00dd01c602e80708b6319f42d8425780c2095a04fc081013d0a36042828c82ef020c0bb4179810605e2211c0630845108603184208137020404d446f810e11ba20fc063083d109e0318426884b018c212425b80c2096a0a4c05f029111b6043846c813b020404e433b8d020cea19cc68106710cf6340833c89e719fc27944f78cfe13da27ac67f09e913c633f84f088e3021c23846a58cf61a92354c67b0d5113be33f84ee8b6719f42d945ad8cfa16b22d7c67d0b5d1fc640a880a8fdf20543fb477b902a1dea3f3c8150fdd1d6641287588e6720943994745901a1d1238ac80d0e291e6e40e8af68f331e6c3cc47878f361e1a3bac79b0ee91d863cd87608e771e6c39d47278f361c9a3f2c7e70fc91f363f387cc8f7b1f9c3de47b18fce1ec239cc7e70e711eee40287ba8f5f20143d747db900a1fc2331c8310cc51e363c687da8f871e343e147a18f1a1e823ecc7d90ff51d1e3ec87468faf1fe43eb46dd903e1b723cfc81f0f3d1d0e40f87428d6f20b435b480990561ada370c8290d6d198e4048662801b1b8400646dd8dba003297ac0e300ba4bd294fc10300be4a7a0bac1bd02e9489e3409226a5af075496b53278d361ab291bc08d246d1ace34186b2a457014c9154481811e120205ac089016902c604480b08b771a142dd434b8d120d2a1a6c689069947a603491e884c701a4131429d811a0a728fac08d23e9140e3438502886701ac219407d80ca01f2057c089015d02b604480ac81670224059414f80ce053a2dcc6850b71170634285c08b7b1a142de45bf8d0a16fa284c6870a11141634385048a031a1c28045078d0e141a1a4c68906910d3e344834e868f1a241a346b18d061ac28f0c08b23c1063e045818e831b022c0c641938116064a21ac06b086910de0358436a64b1a6c91e521f8d12487a90ac3d9242948260259208a3af01a48eb47518ea20a32991c60d0d754bd697a806ea643074c94cc067253105d604180ff033205d298fc5a700594c76083815180ce05423aec8050eb94b2607292c8851f1aec306835b04a10536033814c82a7019c0e981528297020c0e383670206018416c821506a6)) (q (ReplayFast.packedGroup 6 0x22cc128822f205a3c2485e909f02e205cc04b8095050e0a242344f1592260224045809912af05bc77849179eda21744628327124619fc48b8957011e023430185fb0b2616848fb869712a93ba634e927c92af023c04584d709b2153c4a3494d854e3c5248bc28f1eda21744a6891712ae24fe18b892d8bfe194a48bc9131246023c0128011011a13349ae8951082e0fbc8a8485d851e24fc7b98f39125a245c42e867f0112022c7748f7090bb144442e4f3981920314044808d011621fc0da88910ad23ce4823910506ce0a8c8a383bd22453dce441893f051e3e4406480c5011624a42b48f98927f0a3c7b9828f127e499a801c4cb0c8124fe34c8929125a155449f4ee3811e022c2a64edfa0063b8c2428edea007121c2449002a03b1a649335019837a4d8a80bc0c70046098c7e7c69b24cd3e961e7870a9f3305bc8234f91851e3dce7b992669ef7133493d4f7381920314047808b0cda1a642b785509ee349a42bf4f6d918a3dae3488f618cf64bb27adc08f01123d5e301849e9e0317fc9bb4eef87de16b2774c1e703693b9e2fd85fd0bfe18ea76ac6a30f4e2042764cf7f1ee6066c764494590221db4913428f851e25144484ecb8c123d6a762c3391d871dd440d86a2928b0c2c4a24db78c86184c36848d791ae40841b38f6c928b02240469294917b148428048af8b5e228e3ed877090f30c84090833890af0c8419c48498112022c0db428f851e2382235c08901163d5a147c28f06b6406c1df83bb08d6022404688491e3e0a9c87e484986b6406c1df83bb08d60234854808f011a0a7c008802310ad11ae14f808f01120044046802308d60d9c79288571e1511ae14f808f002202340118878851f0d6c14f9485011e0044046802308d60efc1dd8883051e212443cceef2032215e9ae825090930084008813b011205bc1b388571d960a8c7d2428f87760efc010801102760a7c044808d00462124451884d024236dc7638f9501320a9c45e828f1f152126010801102760224046808b109205bc85688571d8e0a9c43c485790ae21fc42f8121115d21e643c8f991f160d4c1338f9090933bb47e79033206a0d4c153902f04ce40a2235c883004200441ad813b053e52140478089011a008c04588d708d63b0c7b58ed51dce0554424935d04a2219c1178ee888d70d6c01080110276235c06380c501120d9c0b78f0107520ee44a2846b115d251677e8f6088d705bc010801102760a7c0478089011a008c42f935d024209444a2822f1ef6066c762446988d211ac3854f6b85460a940cf901d04e2405a761c08901163b0c15182a51ee209c47b54ef39e8a0a948634eeb9daa3bac1a98ef29edb02240458f6d204142b6044808d1e2606747ca4f25854a0a847924f7da42e4b927b0c0c9018a023c046808b0a9e1534338856f0bfa1b341e24eef8112022c15282a11ddd3c2e78582a321593d6e0478089093d3bf6047808b0aba153246bc08d11ae3bf40cd819d1ef93bf646b8089011a3b1c0cc8efc9eaf07fc0da4ec18cf6143c40488270f9a4fb2454c4d909e121fe047808b1f9921e67ad8ec107763d8242bc87910fe2124093885690ff048c09088a890f3210c43c812510fd3b067ab8ec103363d627adcf5b06ce3d5aa49c4d90a220494a48c4f120570ce43ba87cea037022404581b4a0330224046808b1dd240a4151902a9f9b137c2a74f6d9eda0d4c7ab8fcd033e3b527b6c089011640647b6819f1dd53dbe37086e90c81200e40186e091f71b843ed85ac91af0224046808b1dda406c0cf8f6e916f23ec46b8385116d23ee1c1838b11f5523e37086e90c894dde047808d26ed51f611f82c4a04302240458f759eea3c06a3e8f81033a3c027bacf75204147e68fc853ca8ff1dd4a3f548d84e60f22a45c6890d755226191924ea4b31a44193838324b1521e1c1924aa90b0084062814e8dcf1b9c27754838c42193aa40c67b277951fe40d86a49eeb3dd40cf8ef2a8fb06640cd8eca91c7155447151a380a202c23d3c681248d11c611282270ced109e25783cf084e1e9c2385089809a51f2843d0870aea15ec8445087a34615e4843547d81e60ac4058547b83b60dd40c654798d261b0aa3bc0f928eb075406b5473892a1aeaa38c0f928df075c06b546d898610da157c2dd055e51ae10c829ca8d3075417083bd073d20be024807c901f20bc40754678b6647c43525465a8a6035c045837e9d9b121c2428ecca8c7208c8ef546185ea47f2a2fc64328bb1ba440b53dba7b6477a9d1d3a3083d516e2fe860309014e962548445274a1092a2cc63f2729515e0298140a8ab175413152a3a5461c02a29c08d05ce035aa28c56b289f180c2fb5303822a065236fc05f0dbd0a2e981828aa89b0854145428d80ae00b2109c2cb04260a84146544b8c7e0bf20ecc1d9021e053aa14c4bb28511cde0ed837505ce0e7a0d2c09909261cdc0d254498576511e07980b0a88b0c6c3c95443815606e2a20c5950b5d50fe2bf88398fca20e2a1ec4f1248620d2a1dc30b079150e61af8348a86f0d849025435847e0d1aa19c68d0d4d050e084818c827f050c009813ea86319c42dc542f85ce0e9aa16c4df0a0150ae2ff86baa8530f6421954278cfe1b82a12c67f28471b9c27854218dce13daa0fc33b0cbe16c220cc6810dc1103e20780170831507637086e90c8d) (q (ReplayFast.packedGroup 6 0x44460df801b019606340b080e300d643d4894911129d2129c8d65129817a003c05780ad0c2201ac24b8e1f0d754446042808722220dd4003917aa1eb01ac00d82cd05b20b4c894947b21e953a60df816101c600cc02d928ca9cf0664035905090170b4c40554e5837e4d62a71c1bf01c64d6240fc579103d53860cf80dd0139537e032806b1d591c5609587150e5552d633685029ccf1a8c3d884509ccb3994734843d1ccd52bea5794b529bb01ac0328ead00ca3a9c21e94b8a9b7006c007813aa9af0d4c3fd535982b64d6403754afa9b6112ca6b94ae813f0a9c04f54dba9ae52d4a6cc06b2335535e2228441296a46823c6c5590f1a1c82a5ad4cd087652d47e394d700ca111472754d780d63f0ca66843b2969535630a838728f14a8e0ad80e32545534e8cd844d236d534622084472349387e70f844b1c3553360358065299a1fdca6894cb1d5153462238eb6a99b5344a6694caa9a3019475d54cf888e533622291c6a99701aca5e54c98396001a40ac60b0d7510761668211054e205404f841d0e024b4c12c54c7926e23cc17a888ea98b007c00786870d0a1052a5ac4ff296a13fca614eaf8036003c3448687028138f675784891c793b0e7619226a987007c00784150c1a1042841d083088a4212a60c65b067152fe3b68856a97b46cc22791b6a97720443e384f6a547066c95154b980ca3adaa5bc5990b7552d600d800f291605023d8c7b1103152ce16c8006a96311048d054af80d646ca2f0c76d067917762f0866b0bb952b606580bd0415529e7f3815b20dd4a8e01892a30139207ea53844f103e10ec430806b0a6246daa55c4770be9529e43094a70a3224e2a53c06b103e0194755843b294d52a630880ab0945529e4308530901b0844406481f90c2207aa52c01f001e18243038412903f01942228443103e3aeaa50c68d2779527e41186a8a9332044a48c76d066d25164a286a8a4af08bc2d95123819602f41058f7e90c3527c42d912302ae056c43094910a1601ac03289031256149422f891507ca15fc92b84f6a247032ca4c80bd10b6082c89180671fb14e9e0058003274d527e0659499017a216c105949e90c3032ca4c80bd10b6082c43094a1293f448ca4f54a380ce019472d54a180d6019c222900902b6423aa4fc0651cd9527630385b8a93716542d64f7f80ce01947bf549986c2499ca0f916ca92f111475e54958c1e1aeaa48d49110c25254a4b806b00ca3ae422291b4a92f507c91e5495a692240aa48d491269301ac0328462a5ff0c849a44eb58b02510217dd2ff05f5218675a941f10c248f2a48c85b1256146c481541f819e032c34c856ea82f3a2c0ae8e549eff395c7bf8e4900ce01949f6c1551ca93dfe0338e5700ca398272bce5702b605847af4e579efe055c7e94e4b9cae05547254eb5819602f48b193ed10b6019475a941702b6426aa0dc15b20e9505e0339014a7db0d84105486181962184067856f23914dde7468fef02ae3ed29b1d0ef2372171c8e8534b870e497c93ec3af217b1e6441d48618a1640741af90bd24fa2182987c00f003a18343088250a4fb211c340927aa4df06140d950bda17a49bc0f7892aa4df1a6435788f2a17b42f406580bd0d321abc10580651cd13d960ad81611ec91f8618d87e0a17b1a6435790bca24724ac0f788f2a17b032c05e820b00ce403c84b815b10b521de1ca83c4908321dc42045bf8c1e09342df8346a15b01ac03486f78b32177a20fc6f70f52111420f800500e140d62f885f30bb12036166880c8db71b6c12c5033879a10fc20f502f85b60962816c04501de01f2814c4c3086540862d085fca02f034c061820a8fb318bc2d085d88f6b125c30ec3d3090115162a2819488df11bc30e87d90f690f861f086769523151c2b54a4d80aa104c20b8a0189fe118a453c1b5037204240ca487b8d222fca429c85310f625ac0928a9090f704840938a0090a7266c526812316f921064208853024e211a43bc8a710ee049443d48a7824604844534f9990221fb42d64f918d3248f27bec6251ee71a743674f6d89c2104a279c3ed1eda13cc32e86610b62228c19c4f6d8f961f3c3ed8775283d3cfe32f833a9e73196432d94909e2b0fac2d647718ee21f6c2d786570cbe1a94937833a8ee31dc440b833b0cb61a924acc1d528a5255e0da81b3009a02c2494c4770941245e2cc85b8921f1ef43f948c58b7616e402b941a9167026437087bb09251016196813106990fde1fb840500592276009930e91230e1c1d8488380a202d242ec3c105e2190a41fc6811ef920063f388008b03505c3fa446980fe0224046830b047e0afa144c23f069d0a1e2008460812f154c2c04095a20e3cec151912480ff2384462807f012a22442358883051e025c0b7828702e21ac2143c08b01123bc404c85230a4e243c0b9c08f01120094008934b0939025e147901708d605c43588523012d05c606480c7011e0234335869b0d323b9a04bc021002204f44949485018e0314047808b1dfa15341d4858711ad025603f846b118a3db4147889d110e3d6c0478089011a022c489809926ba02544ab8946812b254448980c7018a0224012801110fe3bf44918417075225641f7838b1e7d01fe7b6885d051e245c7ad891310fe251c44e883f011e022403f8011011a008c045935d12a23c5444381b7026e) (ReplayFast.packedGroup 6 0x51da38fc0eb0e3d1ee633d91e68a8f07742a34785807253823b8c2ed28a91d7e1c3925e8eb70d6ca03475786520de236dc601280115160ee85448c7b0b948fa42ada3da0ab2155c5ff055618044a788ad0c0a22641178081010a528c44c457d8b8e1b6a2a0c1850a9914fe262849185d2035a247c4c127590dbe266857c855722b41b785530d02020c04393e3115a1a0441286010c0a22b41b7853f0aa6222c340808701024ee4248848f0a82132c31e875703fe164428589311202223448c89210556157488989248eaf22b4445836f0a7e1804040808709224ee42a0848f099618f43028483027e1d5c2c8820101661d7c42983ef10fa048442a47579262240443e891d111a2154490822f02421dc231ec0870102222c24883e5277215043028083010a1d5c2c885090a02075c95284df22623bdc2f68eec8a7f181431e855311161a040418087010252549ea87b90dc220843dd87d12772124429f854107ca0fbc449888d0eae50b231ec6810c0a18048f687bc86df22b43ad88890c7a020c042889b11b2181430083230f7a1e141b7489b91361814300888b010e02049dc84910a8216243ab8931111a10643ae93d49113222c3408083010e0204300889f113612442c6858903ce1d5c498887d2792068a3dec081010a22243de88f6913f227c44548958bda0dfa31ec88b0d02021c04089050a821814300863d0dc2505434086e10a8216243ab888b0996021c040875d0f76124448089310d0222544138813123524c61f789309237496c490463d8106021c04080850b1a18f42f285e71e2e06ac81b463d923616340fe86050c7a020404286cf0daa19bc1cd831d12960dfc4a18f210c7e3c4a4a5c083010e0dd42f690550c7e40ea48dc083010e246c36786d50cde252c1ba85ed20a5252e040808506fe3c644a1c1ab0b19246e04380850bca179c88b475b915a222c3ad889f913e1502482c88b113f4ee444dc7bb0831225e3378378912b0204042889f0f7a254a3adc8ad0eb616223dec22f05591d7e0438081010a3b1c2f68ece8eb71d5c3ad875f0c0224c23dcc6050c02225a3afc88b0d02021c04083ef28211d6e0418081010a1814300888d123a08bc156875f0e7216340f381ff034621f23abc50b1116021c04085210a4618044988605120a132c1f5848f0f72204c3f385ad0b66195c11786a3113515064458087010202143028601112a252c11782ad0eb61d5c3af831b0fa21ef424883e507de246c2a0850702360cf22a0c083010e135c26f8541128552962908588a7c307fc2c64911830a4a02484d267247a176c2ec84c1275a099c2de49018a4e148c48483ef12010aae0438081010a47b4155863f27c1222e300888b0c062442445d4a50c0a222aa52c085010208bca51c2ad292b1d8434086b69117180c445547b8d361abaa2dc66d2479513633985dea74f166c30085baa743516c2fb538186520dea36dd3a70db54d6651589f507de281297ac0f90b1d4b66222881e8fef4b6475b87f71d754b66a6794bca59334d41f78d04a57316cc40086428a8b045c2a252ad81de4e82940c4df0a9547de0ee8142a33319dc91185a58b4a00b2889c68d222545ee1bf83a8a26306a48f0410f821e4b62894c6030b4e11d42fa5033842e098a3e0c29505811e9630a86c3106a1dec3f783570cbe17223cfc05101591346224848b007a038425483cd20661e9495c879f0f820fc428884d08e17020c08181c50e153e6634785951f3140be19091f69f333e643524e418b8e40ba04dc19f0135001e72080072945413e38087450465001e0038e4100ce11148074e41a95e413c72094dca22b13642774e419c8252bc42d81572971444e94086c09c83444c0038445087653140329115094e390288ac43b000e1114a628065003e003c2098e41017a003ca4a80b0a227001c8899115088a01947588487121944560488f56a22710ec88994c50d75444e00f800f092a44463008412a1eb49a42c245478a8e063a871c1bf01d21b7a865c1bf01c600cc9ac504f82ae216a803c7e50b093d263f287969c3f0d4c460483d837e0b4e07e8148800f01ac8ae80072996537a003d4af29be0b4c00344a789321aea04dc2a701350b4e25382d302ae20f470f83bb295a161c0ab806b00d2016c87291b3226646e416680e7259207349c04e1f85a601ac03490e5236644cc8c082cd01ce5322405c2f5076d129e40584a70d75202e1df843b00d6202c40fd19b089646ca405c0cd017a007c00794a5063a18443078412894f10ec03594c51c3d01be0e594b2800f001c035908e800f01bc25394df000e52bc071803329ca0b4a253c573103d0b4e035806720110a2e0df92f480df001ca6f94af00ce01ac80381bf01fa058407180330876533403793590de615cc389812b09d614aa003d4df295e058407180cb017a01ac03480670036003c0cb819f0332129c87190071e92413c0df80ad031a0a7c1b2800725820ac48659113255a0844169828a800f006c065818d06ca019c035900700d2438c89890f52592001c378917d25aa51eca269112894f01ac033900900d601a487294af032e539c0cf806b1e96032c00d818f29be52bc05e800f015e02b488892c10562112c03584a722f6125c89490cd222a021c405517b88965362253c06b0956129c89484970a8e4662894c06b2359)))) (q (q (ReplayFast.packedGroup 6 0xbd4af055e58d3a1b42af1c35d20395786a4791fd2bbf184c1c09240abbb091c2de55db817e50ba4a7c67b129d200e17a8802a91f0bd4a4755d98a2a2832aebc51b13f5575600a80270281574e1b093eeaba3154c1c088d8ab9f56dcae6c051036d572e1159508ab9319bc933542f86fe50bc1bd55c785ea190a999c22b26655716092924eab87030c2b755c1823606caaafc16d2abd56fe2ef826908c156f628b94bcab77154c36955b9823656de0d981b701e202c2208c01500561042adac04b04f91d36348868f17c90e3e3a6838e8f4b1a543d24851800e2142ad9c08b0032564aa7ed58306f11436a7e850d2b1a345aa7ecd0f29fa353aa9dc68d2a7556c60038902ab5f13342678b5eab5b12f425f94f4ab571a445a155a9897a15baad3cb630a36265aad2c4cf16c5568e5c98555170d56862668b6eab3f0f0c13883c4ab3b0194035845eab3755f41bd959983aa06caacbc67b293d565605881b8ab270dec1be808d2b055646045808d06f9563e262920cab1b147428c89dea03702ec062820b2035562e506851f19915626340924a8af756248c4857b20fd56262bb857520f5561e83e91870af24632ac2c321249d560e1978331005956063488bb4a98b5314abb557f872a0f0aabec1b3036e03c4105557b85d21b42abcc69117d94a4e2b484c50da107ce095929303e555de1ca86d2aaeb1a3476255738d0a0cbc2cf8676aae3146ca7f556f8dde1b02ab6c525286d55ae0fd83c4aad319b427c923ca4fb49f436146078c0e23daab3c5df0bb655962618430aac74f541c3927caac318342038916aabf079c0d9555d8d223b52991c6852645556e3098642aab316642de5249a4920edaaabc02d065e4662480c22f2435225e4808896a9230bd411792fea3e747cc408865f2921519e117946724ae160632d8580aaab06a40c75553880e554630685b8aa9f07b42bf494ba9ca4bfc3b582f123c6252c9ea53c98d024f22aa6c5310a01552e30484070b7155262918588aa8f155469f5545863e493e340924ea4b704840f4925a9e7f0c6c79f55439802324c1c38d76aa8308bca84553f8aaa353a763c67b1d8d54f61908ec4aa771a3c6ae55398a165202a0ac0d3282954de8f886a2aa6b137c280941307a654ce02a84129d8f3b54413865b1d8d54c690a85dca82b030ca0a552f81d22032a96c11b282554ae0f68890aa53137ca93c05700a6141aa92c38723f9548e303864aaa430e9c1bc551f845e54761c392fea9ef0bc4a7b551b89b2351278cc3ef1e31546633f9246aa2f049427855118eea5442a8ac3ef0dcd544e26c86e6a81b0fbca0655118cb60cdaa5ec1252979543e28584629347048c4d1550d8cca199c2ec550b8cde19cc2ec550986421a049994897872a225aa66c51509e540ae81584f68fe753343f954cf8cfe533aa83c189073a4c4c2a555058a163e429fac5950d1e47ca205c5c10b76102c9fa5503862e0f02a80c8a3067953fe0f790f4a9fb144c66446e78cfe1b9aa7dc22f295f52bc8ef54998642526435154f986321942a7bc1e7076d4c2e18c930a933307b40f48998a9eb1a6436754f38cfa4bb256ac22f15a953c6293923ca9df1a3c35254ed809e02d2a75c2f10ca153a62878ed4a9cf08bca72c321066d0f861ef83e0a9c31d1411854df8c261772a0cd4190d6d536626b84f0855b026415654d3870e492aa68c2f10581496e1c3925aa99f202490b83390f9a198427a54cd8f9a13daa65c4e70316152aa64d3c903415316337922ca983362c1c38c0ea97b1a0479c93bca5234a4441d54b984860b0244bc8970da5348e5f083871a4552ce3998790a95f0c84a4c43138626194aa56c1ed03d22882a51c30b00fa09f22f0c5e10d45525604791dd0a02140c1e9812f0059247648e8a74a8f3146428e89e4a8ef034c1d354558a62140a9f3c40927cd512e084813aa82b080c2c64b9d8cf619f45ce5411a736162a20ec0df0839501e1c193da9217001c48554019e920eda9f1c02703290cee190833aa7ab1a541c386c2a7731a4435253b38052005c0a053a582fa06d29a8c6570d4949469289350a7171f343f951f5863e47d29a7c38124fd4cde92986c2a56b1984278525b8ede215a480c395120148fe923882710220c6ca6086a4a467165481751f582da0dea8f6c5992075069e9e481a6a3cf1f3427a51318b2a23ea88bc6930c2a1b0282ac26304fd414e2959204a0771a6c2ec5037824e04944b9489f8a22227a2f0c5e110213c9690786769e430c3c3284f1989b24ecc91f84ee9e2f049c09289609e27215ca2283b689a703b42694f0b81a2082a77bc58524661aa2407c80f0d453b060938ec08f9f1f3c3ba88569ddb14bc2c44ec786360ce24e8c67b0cfe2e0a4aec61528f1254e0e880d6929f491c408925a9297184c32648a5800e22924a1d217067924c612185c0924b0fb4a33492190221a8a48ec1eb13a123fe00388fe9237133c87a491983da0682482c1ef12b924062f886d491ef1a1435d48d98d321b4a456c1ed194d1436286850f19a1227e28689de91370c3c329489983da43d2237c4b308dd0b561229336838f071c16a4893820e4ad23a8c0850ea1026e074809a883f039c20f488d9e4a3c2a445c0ed2895222607393a490fb130c9c547c18c0a1f0204fc03b013d2156a6894d2904b03849a747bd85c2) (ReplayFast.packedGroup 6 0x8ac2d9572384025c6ab90c1211d891cd626c812309e21cd4938571f87825c761719470ae370e641cb80d6ae330e5c36882e325cd5c5e2ae858cac135824b724fb39f663a2c0ab8fecae2b155492f57138bee18f42f157118112023c250570f8116023c2a7485590aa3aeab86c4770a9d5aee045808901760314b5d4627860e189c328570b8cda19bc08c55b3818a031c1d395b2ae1303bc05857078b3a0fec2dc5705a44206e2729c16102aa394ab81c52f0b21162e2b8858aae03174c33b56ff83fe06e2b7ec5530b1526961c289a4adaf560cb6b56d3881a5b4ab7dc4df09c60652b6bd6d700595be60608f0aadef07440ca56e7837206d40849456aa6301540a053edadce32a29f1c02d0302564a87cc1b9036a04b487c5337870a4cdc97250bfa17e3cec15291069caf395c73093ed1c9144e615083aea2430fec2708506a207187c2fb50f9811600b2878c63d2a61427e045808d06fd2536878894d213d434e9f1829ca167440c89082a31e6d429689f91550d7e45627c3c19503693c9e0478f869e37078c1bd4f0d9e1a43e479382a521653c3678682a1054e3c6a786cf0d054642927a8d0d31ea20a9c89c4acf870e0e145674b4d87062d325a7c183169d5bd62b7854cade70b7417185f6ade30b7414e56efaa2635da412c03d10495bb619483489faf076c0ca4f8787a600b272cc0d50539393672c8f871c9a056c7b34e599cd639640b08fd69cd705540ab8e6aadd712c48d443df87be1202a9fd53f1a89440687f8e7d088244023b7c76f066d5a5633a86732d2959be05f966e93a31a044e856e982f606cc0e98118a80b1a54a0256e798b60e0c60c56e5870a0ec2814d0290ca15b8eb308d44905353944149404adc305fc2a556d7825e0604acd4889806a2222b62d6c52dad5b7e1c28c2aab1b0f44b6c558bab1a562aa4bd1b9292e4722b6ec5fb0c460a72b6dc12d00595b66195832d00595b4e1fd81372da55afeb5f957cadaf309c1c58bbeadab13242c256d3880a0d34195802cada304dc1a756afad5e3232b67d1dd005a04bc28156cd8156127ab65c385070e2e8ab64c38518795b1e8a29121075a41ca4e1c3831385575e7408fab02c241b265dccbb1419227e44f95d6983b1a7c33b4bb3983a0e2c5d956c5870e0e145d64d099926155464c4ce999d2132468456c38ef620d2b60c10b021a19dab3ec68d2cf95afe0eb81b2ad7b0c8c1908ba6ad77082c0d856b9870a2572b5bc4cb28392dd605181b4969f139c2a54b3b96760e2c5a74b6b96ea13245b556b58d0a5aca9b5c39126d55ace30286baad6334646698515142d5abe63d851713955ab62608462ad57345c50a851519a15a9e28996a6ad070084b4156a99612145c4c156a78a3e27eab52c17d0ae15a8eb3091f8ad4306142a7569f83ee06a4a17569d818202fc1d3569b83ee1632b4cc0c105c20bacb4856978b1216442af93d8ad2b0f8cac1569387a210d2b48c281105e09eab47d53b0d455a361ad93eeac8b209ca4087e72c895a2eb298346accf0fbcb3356898cfa485ab43c66f24795a161b995f0ad0700440a08848aa3f0bd4a8f44f3824a13cab40c3ed257159fe59b8ca928c23642b3ec69517e959ee1ae83c2acf30e1cb3bd29127a959d634d94f0ace72d8cafe89deace3149c2c8566f818615c2b36c3870ddf1bbc4ae566b870e5182b34c39d02fa0deab33c3ed196932b61f78cacaccb157c36a4cad87da32b2b31c4d91611598626c8d16aaf70e6cabd8378acbf0f9423054a18cf652846ac565d8cfa3dc22c0c5810b5d169633884e12acd168e2d185a4acb706141bd565987f2141ab2bc6610a79203e346880eac4319f411788270fce0c6c19e83370236197cb108506acab1a445f55653846e09140165651845648a2b27c3a72c9b0bbc17585dcac970d6c1a456498d222fbaa31c67b28c62fbab23c67d293d591632b85aeac8703b431f82d10ec557060b695c085530a1415453bd8cfa4ef2b20c517141953fe26694feac7f588c58d556b83de492a3ebc6951aa11566ab580d6817302e43eb8558a99b0494a66563d8fea1fb43cc87ff075e577c321563b8cfa51826b6cbf9070e35b2b1cc5251f2158de46c96050ad158d61908125067158ce33f92c6abef08bcafb543fa87e1b12b18c053267158be0f794d2ac5b196429e562b899a43d295ac511024a209c9279243256958a61c09460ac4f04944a1562586be1ac2b03c2f52c0d588e9238791101558861f285b0ac3f15546a1561d8d2a2fbab0dc555162158663af925329c9585e33e92c6ac2b19f49235613a05a09f265dc55514152f1e2aa8c8493c327845e395fd19754f3e9238f710f224f3a3d9c7b30c8d1c9e39387e8ac230ca409b9438ac1f0bd48ed8795075d556e17a9461248e0e043ff955b2481583609289caac174974b04d4450671581e0f79248ac0b490426288d8ac0700ac27455ff8d02491c3c88f910a1657fc4f25601914616c27e6c1851f9957fe0f78f71279f154c9e788d8abfb0494ac255fb830a566aafcd223082557de1908eb4abeb0d7c80e55f38ca609cc22f538b8e5210e288ac3ef222a4e2c2d9448d89961232af8c1b3036a57be0268140abdb049481555d7abae32e2aecd5d9199157aead4854eabd319b493355e7a3fa0bd46af47958dd21e52484c5991211044e0898150abc3)) (q (ReplayFast.packedGroup 6 0x3c6e0ee8f1aa0cf105c2908412a03f039c07190669de30dfc1a08331028107ce07e81bf03e501160229708973b0154280436987160c9c1b449958c1e5caa2a3c605052a0df41bc8673022a151c2fd45978cfe1a044ca43e78b422e72119d45d203e3bc2005c2a7001600143a586ff0e86027c119859707ce23eaba5c109021a152ab16c61f0f1151760cf8ef0994b3e0451b4bbd994a30941c58bbca5d348dcb7686db04a115f625b857ca17b036c039504fa3b20e0c97447d18aaa478c3e8962d0d81408eb8d86d29f0742f44484f038a4648f277acef5033a06647814ef59dea067c8114f779eee066c7c14ef19dfe0664778501f833a407a7bccf891da6066c7bc5027833e06748134647a8ba191a3a3c03b054e413c04f47058e8e1c12ba4c3450791505ea0b816702b63fb2ba3c02702755d060128412ae7f0bbc8bd447188e20a72b9dc1db06ea4e5ab9bcfc7088a3f0a30ec4bd0c395aa60df815b00e13da60ad8f68ac8b00c4a7155bb8a6a063a93ad275142d561e238923688430d7490243cf879e12bc21055758d222f12aaec18d2a7b004ca6e51118052004c30191109ca70c9c1b54e4783ba06320f0c1e12561233e4678e531c8d16d62da92c4a9bb00a420947a1805600a419992228e0f1e843834ab18c0a4cf253bcab112da07bc53b54db8af6561aa5fd57d03a606caa4cc0470281507e07a820aa8334ac40a880bf002601f29e7c4bb07b210e255bcab703de07b44b34ab7939607ac538497392e6326c4ec81eb14f525ce4b98ab703d228a24b9c1ef03da25ca430c60110c14aa695482d2a79315742a551f38a2e52022c0d1f30cae16028f9d1f30d490bee07282fb00e54cd617690328e1f015c3878250a58b015c128528f86be091c922d5c9068d47ee33e9644a36b12f42405123826e504a875d6a916354046301933c90bb1854a208f810fda0e043ff885c9003190440085ac9f9303d41024fb9a3ba14027c9c47f0a910e360e7838d1eb93e064ae92c528813d9ea3d836123ae09ea7aec0ed09564a3a761c0571e4d3ae67c8850b279d20a634a88289c3f171c8ae42e5811a0b9406b4227853a089c2fa48cf82c2056c7ae48618b3617da40fc22b28311ea631085f68293052449c88ab118224ac42d851d2ab91dce348973f2931052645580071206216c0a48525122a0494ac288c082933e440a4471da1b20d4c8a24425870256ea106c0e500e507c62d0939e829305240f8893d0d1a54e20f8c85b127222ac0a481f1024a083448a41f1927207c4933892b127a22ac49c836111820c84479953d2c15083629295b0829307c4495820d029210943588938884b019c032885b0a3a3eca0a4c773127a21849f888110f8e1a3410680cf019615bc05e806700ca22ac0a497372826245442d8e4d024a081476184f1032e135cba04149800e01ac034806700ca46d487590111d723f24889880f103e12dc21280fd0396055c3d4871d02912186b9d87738ee624ac106893910c25cdca0989150a22216a3b9c20d00ce0194455893910c25cdca09891510b604947b38e4d019602f4034885b041604941dd8fb91c3e3e4a106c93d0036003c0a080cf019615bc495820d2e6e2184455893911821dcc08d91fb297e20ca3b9c8c1119e5372106c0cf019615bc106886109be046c45589390ee65d04b9d83232ae91dce00d800f2669083606780cb0ade046c0f8801b001e22ac106933509be5d041919575247a24e2106c92b019e032c2b7811b041a23ccb9d9245127108362bb84df0a9605b410683232e824f2448c420dac120ce4ba087730e7224620f8d7470d322184b9b866d283e08342a5816d27ee24ac46091230aee07c4479893d11be4b743c087912dc90836ba38699019a032c0f883a710c25cdc891892b0aee142c10694db282624f4420953d1f015d1e891973b12715d16337866d030a4edc9fb512383e2448c47980cd019624e434c83a7118224f41c380071206463c0f880cb017a006c00785250d5605041058f7f10b55d0e2968e4cae8322049fb88deae7f08ac13e553d91e60e1c460541b9fde506c74651238d4207c41b1953d2246216aa9ec68b023622aca9e88c0801312dc1088008ae7b119c2fa573b919e24aab9cc06900d6537aa6ec06900ce43ac1a9901083e324aca6e81f0aadb041407e84f0a9bb233c9e054c386460daa467c51d10b522ee46784cd1175207e2e3911283e355b440f893880e3038c0f8874100e1207e336801f001e218434c941f2e6e207c2a4933d2b3a12543008416903f199403589030d76530ca6e881f25b252c2b9bc92b127a1554493556d800e24e4ab68902ae6b01a4032831705015276200949ca8bb5174352573382aa0ec2b75c15702aa39b29e5ce770b8e3a12939d44123e249ca9d1c6870cee13ec1a6539f8c0a4f2a881c3e508bd026e01c809a91170b44445483d82aa20f2817c5532dd52e762ff9102926302ac9cf49298c1e24c204fc0df013d24263018928903b1a045ce48058d0240ba20ec06308391c460e08710883f1a6c48440098b8e2074720400182b6107c222871d100a002400093a2a84319fca104311861e08fc141430386220c0c06b57318246508ab97c055245e04f2b96c6990d9e0bbc46c572b848652dab94c04700f918e634e86390da15c9e2b0858cac7b0bd4b1e9256ae4b) (q (ReplayFast.packedGroup 6 0x492a850c65928450d9e8a4910706ce4122308c611058d2e06014801702752a5654a8123024a294254aca9502422e02594cb35165213345834fb39f66145c28e8d0e9fd7023c25e946e9e3f3c7c15182a5215e122c8584f1f9e3e0a9c879848b21ed3c7e850848b21453c468548f2b1e220a8478f4f6380be018c7b14fb39a9e144468b4eab9fd63ec40ab8e889cab472431f913c93ff15546a6450f8a1e28520b2cfb313fe3d7c0b28e5493ff057c0ac8e488a1f143cb2089fe8a1f143c4fd4da19822112c75541a79b42069a400c59510013986a0b8e60ae430c84b9057258c262182b66c6050be94cce1909333274d592ea7583aeab5319bc33681370a0e0d341f29724aaab4fdcb508f1b2b5154a6337964aa8eb4ac4b85538383c615ba9b3c605052a17ea87ec90907f2434e01685a90536270a85bc1392a52529a4e1c47726f926ee0e890d32dda0424aaa49a58c225b323dbc4ab039e1e6a397c2ef28e91cb609f8e568e0703a49b3446d934a270c1c3838b137505de0239382800b12ac07084870a7205dc397872d0f6e1c0c2368005013942a685490fd054a42da854c2a7054642a2bd1c0511e4d5e8631d84bf0bf500060718000ae03180c3c456c5892e468aa53c3290699039e01b844b01cd1c2602e8708a7db00d403986f125aa084a9b3c2d125754b461ed85069fbb18141634fc585be098a12bc35304ad3efe2e785d70ced17362e697009f4f005c03e4f9b887a4d9a7c7c5a10be2176a7acc54327413b6e261843889a718fc2694ec9818610e2629c06501ee035a146d2230519039e073807298470a843fc47538c7e1d4a60ac0a3037130466088ea5088a467a608c43d08823aca5dec60b061e5dea119c2331d912eee7c78f9b05423e9a5d4cbbd18ae0e0c60a4ae5982232841c18c5295bf2b7c5dd838b18452b7e1c3838517512b765de8387070a2eaa567cadf159e2b741c18ae48ea703b43a949c3934a270c4ec49b9a0660a0a4d2c9a5137139868398e6102be3f4a76bd6c527d930865dc838b1841059e0af816502ce3d6251ec0e325a128e651c82a505423b6a51cced705463f724c0c9a3141125d64ba8981147a049451c49818242048c56249759302256c09389749da3529c7414ecd9d9a3efa767cecf1f8a12247684ecf8916121476752c9a5923612314c55f0c515dc602b8416a53f0144342868707a65dc281bc3ef19e92a4e028929e94ab0f4c20a4a4f83124e024d3c37f03b60de24b6c96d1526049452749a5934a269a4d1d037134629525a3cb4715b208bc60153f384561f0229dc4d927e614ea5d3c385070e2e9a641c1150319310e5f48c430706320a625cc4b17ee0e0c647540183de50042bf579f8d261a545e6579d8bfe4cf2bcdc1211e255e66025807caf2f111421e8ea6af2b04dc42457938f324bcabc8c4cd0b095e3e17a904eaf131834bc4547d81120234a3e578d8a421642763c1211d8d5e2e21c845caf13101cb8854098a425022bc3c687285543e6290850290f721eca4048e7818e03141d488e69f073e0c3af401990fe0064044802500420044011813d21f20502bc2c01901120094008802321f101fe737807eadeb0324062808f01165bd2bc1c3ef28415e0633f962a9f1b0a941518f8cac1319fca3044699cde11a2a26c35f1f9d4086047808d20414926836815b1fc93e960ab8faa9ce30c8cb044e35895e3e92719c1ed249138c67198e711c620a8471a4e7185460a947384e7b84de177a473c28f1cf5235e06380c500fe0e7a465c66f28992216044808b0362232c44288d711cd3b9e06480c7011e0234773540f89fe105273dd591277601fa147c08d01160df41474e6f811a022ca074e339c6639bc1538e7aaea71a742d0975288171834205577f805600a41994e478a9e391c2a4577d811a023c9ae577b847e0b029a8cd9d26a238a2bbcc4bf26755dde51384cd13ed5dd690c9440921f243c5c1547f81ea20ba4c8c445089651fa4afc991135a049c4af46698cd21ae40468089213e0b0c03f55a5ab4a2e3abb9cb792edf048c52357698d72194aa3fd7731c414d462228e2096ef1a1c34488bf10960494450490f87de2dda33cc0e701ca382a32fc69128fe5392249c493121e16ca2acc65f066d0c0e181855889db5da4276976f024a5dd43428679141e106492387db10224d442d657758d062852bb7c6830d122e443448517132d5da6bb486830d0e5dbc28e8d16aedf1a1c4fd57698d0e343c34389fb2ed21a0c34481631c22379c0ff8362aed31a1c34497692ede145c546812116f15dce70e8057253d09661668258aee3125c20b576f8d061a245c886830d0e345c0938aa2a53f1a14343929e94a72a5c0928a5298830e0c620462b8c561932bb6d71d0c955dae28b8a0eaed31a1c3448cbb932e259c09389fa871f32ec50b425b85b20d4c1c7825aaecf1a541c5927ea78b17fc9e25765a1ba3fc41a991488e1b0744386576386b6540ab8fc3952c0a2364b8f9240aec30d849dd571fae3e55faa68c38323b20ebc14294d0aebf5b04016575b8c5a1684bad575d85e209eabadc69d0bb55d6633e9218aeaf0e541e051f78a9e47dc2a45755845e1602ba9c62d0bb14cfe00a933eaea3132c8d0574f809a02d2ba6c2430c1e16ea20fc41f29e95cae2038500ae3b1314b8e57098c5a53d2a2ec4770a81) (ReplayFast.packedGroup 6 0x3e747ca8fa1095a134ac0dcf8d1da5605e0b6806501ea5c74b7a9811011e075406b9817283e0e5c2b75819a24a3cec3a99106b02f05b4b8e806501ea5bd404786e303aa11fc0ff855d302b0e84ac1942e8ea70a8c3a9916eb0270a8c3fc56f5b02207542a6854f0ce217f4177872f0d9a5bd40ff83a6b023032423e854d0a9e484433885fcae3b03d4032808d12b211f42ad854d0a9e4844338867509be139c27294230bea181437195b7005a526410c9229202d156e2ad854ca5771b44b8e86d2810b021416592bab01f0f04b9183c8b01b19d427084e32ca64f5a3f9c3ef0fe63bba948d29112b9562eac58a1519a2146c6a7580b8cde19cc2ed479f893e1e7c24d58098186034c10158078b2a3c52c01c6930aaa1b123e4c7c907614aae3b684248f5705bc3bfc3830efe394a04fc09f25561eaa91fc67b247d5d0633d949f0a16600a619d6df1865409e8138f0703323bea92ec0112e8110963ef879103de4974212857ea5df12fc2404e4383aa4caa5c2c15d1c852a661c2924a9303268c4c08a9902422e1253dc02102752996318878894af295c52cca6514f60e2c52c4b5383ce5bf2529c4d925dd26864d08a53024604845c149a1940e25c409389a096730e1c1c28b38969b2d345a9406f81c601babf4d0df0ff2443a729c3831ca529961c2838314c94fc609092ef0cc2493a7ecc3232b893e267c496eb1fb1447e8a1911f0c7e452a79ecf3d27e120e641c875e915b36044568abeaf575af419c4a6d92c629b40f78a8095cb475c13182ed10c1203e1c2880e95bf2b7c57256dd822a064ab55c6910d1a2fdab21c5a12fd1095e16c8256947b06fc51e4f9b8cce601a4acc06512b116d62548f9a843b08742da501f81ca407a85ec03121791ea62ff87a885cb01a41725197804a465a057c1af015d58b60d497aaa473180491c55b38bfe58b2a83c5ff2db94b4625696428e17017c385471181d21c42449c013112539ae0ac8e6aa32f0044ad94fe39fc65aaa8cac5652a0d3aa61e892d08f1b1e341694ea3a42a127a74fc63d050112462fa85fb098612424dcc9b90501368633d86811735304609d813f00aa50b224bc05107a6125c20944479b4230442238443087e3a8a6d0cda11d3e11342248ea89d3f46542278e9e9b4336848cb58078cd619ccbd35805826a04bc2d158038cf61b8492387db10221a9432b865b0b5a493c1f2811b0a09600633d882729021f9c32b8f14afff005412280792ffb5f8413e45838fca160abfdc67d2839553e3bd8356907320e4aa757f9862a07ec1e457f78d1e5202a5bc69b296e099c37b57f583de3ae2bf9c4652662118a98ac1d726295fc60f68f82afdf148c281573182de47e2a2fd45f0d495b9633d92c6a9c31854b3c54b9a9c21c02977c67f2e6149262919436a24f19f489352198cfa428a8d8d6150f21449e2ca92191e29442617682809e7b4bbcb724da19b4246c23a5c60f061652e23a1d7e123ae0de236ec22f1d690c968848f3d0546449a08fd2491d01002e1088061054e00ec040874b00161bfc3a186dd262208c4192811f249d5fb60e181c1101d5faebf580d70aca408abf5c56326f55fa631687890bfa181431e57e7830a56da65ec67d0cfe32f2bb6c47723ee139c09e8055009a2422b53cd190a2e285aaecc5fb0bea0ba431d540f8c2a20027f1d6a713be145c65c4653aeda194a44fc89f2bb2343a7edc4ff1fc53b6602a940e94733f6c51c8ed8afcb03e410557e3aefe1ca2baec2532eb948be14d8228a0c7015427f922f028139de8318fdf02b639dabf0c2eb04c55f7e1c1956aa4e30d74bef473182de07a41c192710e62394abefc3470cde1ac2beec52324095f6e0909584afb316547775657acae1b4a3e4c7c906ad5f5e1ca96572aed1c1e1c086d68b8318042e043f18c2618fc04b86d6807b00f41f887070139156634086e10d6e1f6c3ba8558afab08bc3f6876d0ab315642d757d3938619c4b8645838aa6160ab13c6812c4d4ad634092b4afa314649f8430986120f122e9c5d30b9a088c19957cf862a0f22be6c1b50d9a078c17784c52f9715c40c283a88517056c1454a6f8242049453757c98d3a157c31b86ceacaf0f0c1e0971d0da11f4e41987810fa6595c1b5558d80d65632be3c18d032607742a44ea19d46121c75050019dbe40027f1c055276610527edc09114723f6c1538fe2af8b0244151894caf871ca421857c1802a009c09e537585d64dc2208c0c126e9102e013802b0822102c20a57bf826604b42d157bd868a515a4ced499021206d24b6c96d2f7a048c093899caf7b280c0908b7eaf7703c4059495981ea2562bdcc69d0da54cae99586d2af6f30b40f78c1a98db0e0c1c58c6caf6b06d402681b2af67014c02781b69c6b021c71a42098176031410457b18c164e22bd7c109031d5eb6783848921153c1684884891e095eae08481d1031d02be078804d015d5ea61968150af4f1ca421a57a58d12499c19f8676ac835b2c5da47d18aaa1f443ee857eab4b56945c447b58bf60b1425f87b4a4cb17fc302831c87670e0c8ec9265076552ae6828d0b29aa2f72a37c4cb0f65508e30194aaa4a754dc2d9513d80560a741749128a1ef4f942de50f38c0a0a54162462b8c421b42183c3070c5542c6a72925327a90c4e3058312a15f16f4339834ca153102428350a383d2))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc164869d0bbe164c8568949125d0b26034806b0bba184c46082c91279252628595b10d5220443f6806b00ca440c2d64927848e4e9a48ac06700ca059c72881591c8923b69a495b091bf0e0c89c91d891ab04dc28448c78b2a2012308c0ab0c2122d603580652cbe3e62450c22b294d203e123827e856b0ad442d471d8b0e49ba15ad3ff056a1c7449c806700ca003c00d84eb02820594285880f297a2282407c06700ca003c00d84eb0282059428591df10221db4b1a88aa8e3b245415a95b100ce01943538165282e046c46088ab11e601a40328f128d4f14840a443b58e3a3fb215ace77122a203c15a806500ce237ca0d83b51cee3dfc08d8e6127fe14b487d855d0d4e249a407c2b500ca019c46f83b5003639dc0078f7f027a046c730850b11e60334065880f074e047a407c38111aa50cc4078387116a3cf446348d58702235434883830d4e23b44a48f3d8652596a46fce77056a019c0328e6127fe154c2c6852c876b4ffc49c42b5a7fe24e406580bd04063cf40d481e71cee1a2447988c10d221aec7e986a311be206c194921f06f60dfc3cc8381056a0ed42ff94c691bf501c46f4fd38a2e245279ec0cb017a082c0f393ff11e6019c03281652dda0d2428585870cde4cac49c8fd3116a3cf446a4fd391e64ffc06580cd073e24e40328fd314ae0e1c6254fd380ce49647f2838711d939dead880cb017a019c0328e770416080c290813702c939dead893ff11e6019c0328e610a4224e4033892b03de3f4c0328e610a1601a473b88c106a64f6aae6c1372b47141c96dc67506913c4e96d8f12aaa3149c0a454b18a4605229ffc8f3019a032c05e806900ce019480e83a727fe1ad449588c110b6082c0f78e77023e0d4c7e953ff819a032c80e83a7000e4ea445c53d18d22517a9e6c381275301a40339764a733100491c4b7583f62dd296cc67509ce4a9e14d837ea52b0154ae652758c0a4ffca0152738cfa44c28f0c4df23c148ae33b837708e147961ca95912fad43ee34888c0a16b5c6cb2b4c2f985e3adca5891b2987317d42fd82e908e130be96c97971d5930a661c8c29099a30ba61cc4c9099e30e2853d5df075d424e0f092b311b140fe90a86da87ff0ffcaa8500b8cda14949e842178b3e085c2dd44b5a2da457425a900a800340bc75891bf235a424c000900ca017457483b91651fe200047475001a6361d224a9c08b12a53f86ad18b88828f425c7a781471f8d3ea604c8ed29f4b115cb494f0985423c227d0c6cf07513e7e8d291b7087a471a2a1c543097a0f7a1d2c0c51cde0e927ced06b1e56066c81f4f8d890a4a9a7b1d7ad21253d6633e867f1a5d3ca629085089e3b4774283450f9f66143a787c42b2a153b8633b84e789ce13940164edf9dbe4004770848b20151c4604387109cff1b442b84c8381f20ef418e4bbba13a423c2e3906486df133432286131f2253d4285855306dd2d862c881d70b112bee9b384bf273d2a0e28f8a1294fb31a454181ed19b929ae73f863f1d6d296630285a9052617da52bcfa51d01277614a92949063062c08cc4e7023116d62da93a9273114fe046853e8107020c418475383b60dcc641457d81b615f22f4ca5714b229aa2adc55519a512b61ca83788593477c8f293d4841f017c0308fe0838b0194023975e8093075407a84ad040a05b42f48553250212b491592d701ea0754032855b0a9a152c4ac808f08fe11dc33686710cea139c3de80d70e5e17dc16482eb10c218141a4814f0b12499c904850b255a0194297843b08b2178c02489751da601e41074049a55a012442989a112da3c44115927280934ab40328ed31ec60714024820f805a083c8b28f970ea63e8a4d1d16f1c3e437247ed6ed07411d565968b35166e3e0459847518b4e11fc2fe45e9895a03d40ea806502da081410187510ab617a41c880d728ca19d4b87455b88fa156a3a8c39727923bf433697ea8bd305b407a81d5095a4acc10183bd075648ac96b83810752035416482e705de0bacbe98861255a49d435c86050bfe17a42fe847f0eaa19b433a84df1eb20d2447e804904a2083c2ed938b13463b4c7cf8fa901be0a8c3a849a3a6c625b247ecfb512ea23f478e90fb054e429a47ec8fd1e520a8478748fd85460a9485a4755a55a05b407a854b0eaa140c9e680150026012c024834f066619dc34588fd14fa2bec4d189dd30362c7253ecb191472017c4cf8a7d0389267e54a896f024e267a57dc68b2c6527767ca8fa10c7e3e7247ec04900964ab403c88fd13ba2c2453eced31e1a2eec7c684491f3927764ba88531e1a19f496396b091fb277457d88fd16c229f409081c4a79b4ab403e841704f6117421c980b06920944107981922c917a633885e90a9d49d617782e724e948ae96b80f503aa0e040328047040a080c1de84d32e1e153c2a593c9242211f42a98feb0eaa0bac915895924eb4f3435d522ba59603d41019437040a1ae430085e924ea22f422b827b0bba48ac60e5275808e04f4b60868b2c2e5c748b4851724e9585eb0b96e51a315c7633f96f5a58e358ab0bcd3b2c2e34ba93ad27514293c7e5ef89af0a2e2fd2269c4df09ce04f2256c0f503aa01940b6971d2fa66044b7a808f08fe035c39782eb302e4a042a58b4f0ce219d42fb86050dc656dc016949905aa08a20e2ced3010628e47c68f1f038a) (ReplayFast.packedGroup 6 0x35a016c00700593a8600391dc9c733344923881123be2f1248accb9122a57d4b398bc49bbb39bc2ae88509b9b1df49cf4dcba9ce2f3a49ccce7196a219449c8cde9b9315749fc4dc3800e5a5a6e0cce718d651845804d9786521a2434e97c92f865d4a6cac55d27c11e2e310878b0d9e19b4335854b0e6e1ea26c9c689285525f617a8e32908b25f417a8845125626a2661d19f210e33225bbd3970a992dd600380d327b91c1e30987069387240c668493d8aba3bb249cc4cd233d2486a068920926f1a249b749358b425c4a497d303036524ae1c192fe923f08bc2ac491599a232f47f1949e921b157c9f048a7800e07fc45380bf01a6158481149039ed62f12113c2e7044e0f7cac3421da6f208743d448ed800e5f2435d81ff16ea5ed40da971b28920f12468c0272c05150eba9975b0ad6590a1efc66d07be150c9bd48cd800e42d418a980e9193168431685fc9183179c35d48bf87de49ca45dd1a7233a14e482648b587de44c2455c00721fa10244844897816a220c0268506911f5bcc079831c910322041ba970c9103180c23b89c30bf216849a94871a7f2517433888688e3b448c09b871c90a3001c0c2885127ee04cc96c486d99b22f24a488afe90d311dc4e1973b0a992196661966719c5216e00384e71f2600b2428d4a706520614a2e97b3280656da425c55d0ce219ac2a485ef0d4d211e2f386d4908b264c11789e48317001c209970d0316434a420c77d0ced203e29187728efb001c98f47738aba16220f8c62d03e11a9e2ae86ce894f001cb4542b5800e08dcb2985a71dc10a2eae396150ffd0a1e40587952b8d08762d391b483830a14b9241498bfe520a067d5770cda225c2a440cd83c2076494040cb8a62504a05ed2610b0901ae3168f7280d35bdc0dc40678c1a128a032c1d10352080a00fc3f90a01007605781af027604fc086877c8037001c09996da801f3a8471c4007800e0ad4007801f0036007493885271205007e00782b5286e003caa895b0803b003c15a814906ba491400dc2b5001e0d84ad8800f045623b4aa8801b2bea24f200dc2b5001e3f3c49a9735251e24dc42e892e801f033c00780cd003e006c20b801d1d5e4ada02dc52d08c5006e15a800f019a006c00e814106b601a4032880e803b0ad40658773061602f4007805b2b2a016c00e80cf0196129c0dc405b819a56c415a80cb03fe14b49a4401d81960ad4344801d03fe052200ec00f0d121dcc15a830b003a1a14128806900ca016c1dc827e80b702f43b982b50616033c06581b92d8a1a1434483e500ca016c033806b1b2621c4422886528ce211a035cdb11bba0d4c5bb4067801e1a243b982b50616007434282510196065c1d5806900ca375c6cb8de9006a0a2a02dc06b00d2019c032805b1b9a37046d78dcb1b2a372404384af01c600cc0b081c1251a0b646e140cfab3a56c2066d5b1019601ac03280cd043a5734067421d819a56c415a806b00ca0d6c067c6a708c10336ad882b500d60194066835b0d4e118a066d5b107fa10043b982b5061601a4032800f003a22fc3b982b50616003c05e80b101960c5c0338065026e06e4b7f83bd1256033475593a9117503369d4884a81971dcc15a830b019a032c44740cd856a1dcc18b89368197033415a828710a2003c00d813b00ca1dcc034830b019619c4283821d04fd03364288069056a1dcc007801b050e04ec03280bd061602b44208ed3019a2434434827e819b026444040cb9272214415a8773001e006c143813b10b63dfc1de90fb06160bc406780cd0196007c00e886d0cea137c8f0837b053a4e84309945e90db0a1c0338851001e006c09d885b00ca05940a486870d76141c00f800f0c02180c833485192720a1c0a48773056a0c2c035806521f621b4422884b10a2543c423832110a2003c00d813b29f6440c762486d92720ad487d8773077e003c00d8287027623040338065110222acb908121122921a63b982b50616003c00e8251261e23da143c9390ee60ad41ad8287069e01a40358349119608ac3ad867b21f621a41de9149279a232497088cc90d33dfc432977510d115f616d857c850f24e400d800f027a0ad41ad8773062e0bc4468850b27fe247c1438865116a21a4b9c886c923f142c3b982b500d2019c0328e6111820ef4bb248d1a1f65202004c3cd001122fe128827e8ee7501c3b948b18c06522a3b9c8ab116256c43b9806b00ca118c425850b0d4e52f445f4773ab6222c403480652692142c3b948b1ab62501c45888d1064221c4035806508c61a9cae2891ea80f0ad4034806506b60a029ffc9030a3e216a9edd0ad06913d36242848b1e994f4647f834c921704dc4855259826e42b49eb486d90e2212c9e8886ca3b300d4b545139a15a0d326c9c15b02aa364a881c86528122102143c06b00ca0a1a846c441211924560b38b85122912b619484aca15b19d42814fed826e141a7e9cf030a4652d2789c6850c021aea73bc22b274d252629a8480859308fca5342b5856a0b2449a42b591da2524ad888ed1cee0ad24a4c50b2fed242e9eb88ff8cea141a45cc681104d229605881b08c1f183c9c442c991da0ad4164894912160d7c45294b111fe001c45c95fd10a139de49c835f2aa1252615a894902920d7c164893892930b244768527127123ce11f93d6859323b4034806b0a16)) (q (ReplayFast.packedGroup 6 0x229e2ae86a70bca4f7a436c46b0efa07fc9f0855f0ac24e8498186cd036a51249734845826e54a424bc46b2e3221142af855d092d211636786332691125e2b0937886cf040c91d891502060d9c5b1891502061a1c35d84970cda1a74422811b0a1630ac4a28cd0908b07fcb7f8507205a0af415d933f2ffa0f1224bc3670d0e1aec23581ff092e04d427d88452e2e229a422c46b03fe06b405182bd057623b41e292712946157c5e6449783fe1a1c35d96ff0366029c15d83c507325bec28387a120cd0d9e23581ff0d0e1aec09b96ff0366305415e82bb080a242c1e2849724e23f5c2af93de820731846678367122a1a1c57392b7280e2d54081867d108a21b457c84cd2bc22bf257cc9db15f22f040f794e7288a202a436caff179221b4117832107023ad4920862d19b5040e08183672c2224525aacae7122a040c1b3961116a9318ea9a8fcc96ab3364aff8b6895cf31a41b349c58d323c0a4c9c8491b850d9e66789150206264c1b38c6518d62714573975516aa0ca49eb822b27ea319c6cb8c630a3a372a1b3c10313260d9cac58ccb0cfa591c4f58cdf2c0e2c026e5c6a910221fb4194813727ae08ac2d983e518bb14c42844367922a1a1c95b891506ce142c665867d18ba2d8c6e5975515f9317609b92590a12140c02b8f6c86cf0d9c665868118ba372e58088270636372a62ec681293d2d7e09b96ec86cf0d9c48a8ccb0cfa0ca46cb93d70456591cbba8ce4932731844c98b5f18ba562c34086b7293e1e643ba8bcf29ca215c115811b209131765af958b16be264c3408e1e96cf338c66c94792b2d2d7e4c9810319962d7c28589150d02209c18d8b670cda19d484f957b1b852d9e28197410236215c5e74b5f8d0238e24c9c103122a2d8c19488f2820731840818cce908b2d9c4c98b5f2b4e53fa081cccb27ba317408193e5280e3e44285867d27ce50342a9884515fa0bd4117892b28022f22a06c67d27ce23641c0886d2ad62112a03c9150c0a4e229ffc6870a06140409a93f78f42104a9f3cb67167a5f7c4c953e58cfa30b64de8c2d2f6e3ae29eec10318d31a64781891498bb040c48a8687026e1aec9ee8ccb0cfa4f942a996bf0a8a4f9c09b85030a164fdc6348c5d1ef6318a9fbc1370a06142c0b68cc918564fdc7bd8f7103de27a29f3d795026e4f9cb2c919f28714fde5e089db03de1dfa9f2c69911b2299c99553dd826e148cbf792590a12138402b8413093255242a281b6a7b34a5420941038206562c884d59719a1441ea9a93dea093510ca7b86109c3f565c6358ce713d632d4a7f8cde979b088c13197e105da1b5a46ec27f11ba09ea497c5d504f9237607b807c83e70764a5f41c7aefe5f0a081c915125e07cc48393d927ba15742b0812f032a053c09a855f032e0d8c8a48ff12092017c630810311ba030431c807d26be3a3c8ae8b6d22de12dc5e691d705be441c89280e5038d2f36bb290dd1c3e2f325b6c2e3221123762b981971d5e035c83b83ad224a314c0798e8f2c8a3cea1b3d59716d907ce9ec93dd122a24bc2b9819709d60d8c0f083670cda140c2c3907703e603ac8b24367925e4f641b183670da218d49f24367811602341b388dca7cb4f64497891527ba0d8c0f085610abe15cc0cb84eb1d5e035c06c81f39f6e3fc48a4907718c205540f983ad137a264c4d4803f12554f669f293dd0ac24dd41cf80c127b14f964978362a6f31a1c35d884926f23abcb7d81b2a7bb24bc9ee836322923184615838317894f8e904902d03714f76b4d892f06c64f725bac0d116e94f76b4c839ea7b30b84b484a6783b65662497cccb122a1a1c09b97950d7624bc533855d0ac24e5c9bcc5030a0e161c0dc81b309320144a6e819494cf245436986d50cde1a2c30995a927ae1f6c3f688170ffe08fc3528c6b19ce571c580492f922a4de42ae85610d0e1aecbca8137073e030449793970a06141c2c38a67037124bebca8137272e08fc281834d0b0e24ba125d795026e1a1c8f5824b047657e478e5379922a1a1c35d9795026e4e5c28386050d0e1aecbca860322224cfc91b93790d9e19bc33593d71d8617f29bcc6c905de2dd49954cd586c24de2656ccad19a94a4ebe0834c949f0e549499576895b0e541ad84ad2eae55fc527831504094f36ac893af862a4bfa4ddc4ad019f157406744ad872a4e04256832906b65d5cabf9435060a26ea9d4cf712ba2493296cc0f30165001e00392d89e3b001c78e453f800e14fa4a9c00712a542d600390b49dc3001c77044e7800e139a8f2c00723c94e5e003980ca577001c95d537b800e6052248c00709214de6003971ea6df001cc02536b800e595a329c0070ca54c2e003930aa1ef001c87b4feb800e3faa205c00708154d2600393dc8b47001c2d1531f800e5efa184c00706114c3e00397a2851b001c1464ec3800e3b0a397c0070e5d0c0e0038302a61b001c9f252ff800e4c327dcc0071f714a3600394fca4e3001cb8d5261800e5c8a908c00727c5477e0039694a3bb001cb6b4f27800e3c9a8dac00726d5469e00396cea33f001cb6c519d800e5b4a8ccc0072ca5440e0039582a1fb001cac950fb800e555a869c0072929421e003919887ef001c1fb5023800e51c27c9c00728a53dfe00394648f7b001c3de4f73800e4eba757c00727b10b5600382d49d57001c90840d7800e) (q (ReplayFast.packedGroup 6 0xc3c3e04c5d87ea469a619d36108bd30c60fa817f12ad30b6a05955d2501306e26f91f6982b3a8433b4bd1817e030c2b64bcd817e570a5e5c05103712f262ff861f0c952f0634384df0ced2ec644e845e95f304e457c4ba18ade07742a74b9d973a140a329c5890ca616425b4c0572b692d9e2b8858c96ab048c8504b3d87ea00b257fc10903252be6098802c83074b94a2292f28233060c08c4ae7825e00b253ec2012f9d296e084813c949f133445949bb83d2534a4a2c613045642c23e9c38b2e2a15540b787d2922b5d8cb46890383aa4a1c10248ed998e155466448a7af2a4e5a43bc1372f2a21da44dc0ab036921de9cb8502908b253c01e8f6b17a1207617a9792902b18bc31880d68e73103c20a83d31ead18ae31587391761204eb5594808e7318ac6368c1a8cb718bc3ec84bb0f1118ae61983832dbe2f422dacffb1d32056c83e457583b24e022a2c1ed034f02640d344adaa7a3c7210ec6210bfe087431543f18c16226a01ec9152f0e00f2113c9df1996089c01e8cd118c219f40f49247249620441c094ef1dd23332113cbc5044e245401e8ccb0d0e20545b1954115f9089e53f8915026e5e549cb85030a16442210ec227043900f64ef83f1007a1514256867d0d6e1dd443c8b62895b2794bed8b6885930d848f241a19472057c718403d895a0fc4164803d179619f452d89a917922cf40f581210d6e1cec0d0816d0aea2e84aa2922c8aeb0484a4444ad922a27144e143f18592578c4e14395937612b21b3c60327110b2663083951f220d9c1648545103a209c4048b6306361ce42da89eb03d20484925833903420e048fa42c9999e00f41b38ccb14fe19f448192470f2227ac0f483b110160e045809381059205b408d94c886cf31841ca8f9106cd0dae750850286cf00f41ca836b0cb619f41b3865b072a00f41b5891514fe333c33e949f1ec2209c92386570cb21a2c3f387df0b5a30ac66483e51c6607b4926942d0702331c1f897310aea3dba32dc39516ce0dae48a8497007a332c53f867d104e208440992cd06d630c466b816f1ca62f3a1b5c67d10424b34a778f610cb2196cb2a8c2b199a05bcb98836b0aa60e04bdc45b5a47e04844ef449789be504c9e4855d28210e566308915072a332c24b8523007a19f4285884510ee16d44f181e90cfa491c92587910702202c46c854715fd211648a84970a4600f44228cca892f332c285867d1c710e5624b901d072921de53e93a919b916d60f685b4908b142c5408a6d0b6b19f4b2e95d12495151601e8a7e892f00f448a83950a46332c630867d185a15141af84968a8b296c4d48bc903d23ae224bd3e707060c8c410924b249e4b34536819929850d9e6358cdf150a0d9c92643df85ea3e721cac50b007a0e5433e83df18d627ac542836721450f7eaba93bc872b565c6714367986231ac1c18bce849748044dc41bda6fe1b52081d15d1e7645942da9156807b06f47c889150d0e4adc48a8103007a06f412588772afe0e5434386bb18c616441b3813504ee51240da817d149e19b4337869d0a020de4ac591d72d263d4c8db85e71d7643b42be91ce86cf14240dc82bd80a25122125c68704964adc631424b872a07fc0fd81f5049606a4a62922d06fa19bc29f86d08497140c3368a4e837b040c01e83952b22335448a8687256e040c01e83952b22245434386bb04960af40de8877037206d4097813509fe13ec0be877d06ce19bc1bc85310bce59949e64367872a5644abb86d10cee18b42f2935f23bd0af61ca95910d0e1aec0de887701e651244ab91a3026a05f428392ff0cda0aee31986d0849700f4081824b061621da125c103037b07fc298403d82061bac01e40af815e032e0658487090a3cba065d14f09163cca007c00f1c7a12142458e3a815f3cd48af848922a100f648a86870d76180c01e40719fae06542b086d280d301a40db403d922a0d9c065824b032e13ac298958b00e2137c27083df09fa02bc2a18435238e46dc8d291c11ea612141e680e1007902be48a958b0a6204d40d680af016202fc06185691986471c8e0905b1f1a4732038c367122a040c065824b2b1614c409a81370756553499f90d3258a4c748e390132382435415e8197035a02bc816905b21323aec0de815b006a01c2125c5312826140c28484e309c2104c9ec805100d1032e1b38103122a1a1c35d83ab032e032c09a824b0cda4c74298958b2a9a471c809933f21a6470415d82bd9ea6121c65542bb815e40b415e90991d76476486a424b922a0aec26f824a85772454065812f06ce040c24b84fb2b160aec42281b51fae15143694845908a21b6369958f0da121161dd91688577245427d81030d0e1aec1d58197015e40b415e82bb078a4acc75d90d52026476484c4497922a092e12583670a624ffa065c367122a211448a836701960d9c48a8c5d092e06dc0dc953d2ded125e12589150d0e029c9fb424b922a0d9c09b8497049621163369454892f14c4891424b922a04dc24b81b703720744b7b93030496101224bc915020604dc34386bb057a4f0a1b3c103122a07fc1b384970cda2114097971703fe4f842b086cb032a4b9c0da80f312ad21160ff96ff0a0e468c9f09717018202fc0619378892f211434386bb03fe125c0978135114e21b427d859090db11ac3be86bb2e3211c433b977f10d9) (ReplayFast.packedGroup 6 0x32de90a95650bf932ce1ad8cb32afd27ae42289ea99674b04122824706b651ec933866f11620d24207813d005210d46178cab196345948ab848b1e7526a64f489e713da18544d44caf996e32cc658885d195d55fe2978fe322d155ee13080d7078211ecb218764aaef51eca7749bda8da17f24d4c9bd13525d9c4f65575af4217da2bad2b30ae95576174829c8bf317dc2fc808f0ef9555e61789c2aaa30d741e4554da5960d3aaa3c35d2489551602a8cdaaa531b2434f552180aa1052826c5d528d93bfe845904d1e8e406475340db81b6038c77f550fa28e3fbc1a990daa9fb0f443fb54fb8052005c09e54f7a6d20d3a485c68902360d044854205818203441024ce191da177a663c431088d23b6394921d2f85156e4768cc70ab63382a77c28129bb5f841e049038792240c1e04ebf868a141c754866d0ce210d4133956694d729ac75f54d9a2ca3a3c2259156a98f20bc03e8139069d4a9695297cf01593c5e27f83f91e2d428685084a69b03360428d8a32a98b08440058258a97f473c89d863f238d52f67479165088a4572a4fd49f1a9952c657c8348a95b4d7ca3694f4a9474acc0f086d29d173a2c8a9549fac3e35823b2c0d50ec94c260f193092705481e1a3834900a6481a745ce8b0882456a2dfc0c3086d09362df824d28cb51941a747278e4e05aa3f9c5950fe5335e2008cd6a92b59bc2c75489929e33eaa41c51f141d195632a9480a7ef0bb436853a99eda3d829ced3a90a1146561c5895c9e6b3cd434e97c92af6465406b537b8cba13d2986c3e5125146de9ce91b694cf4844533802ca5d34c2c327528d8d3a477e79a86769fdb030cbf94f2986fe269cbd7423b9e524ef411d91389e2f42841a4447388e6153a154d21f0eae08ac1544a6f83d62bba4e4cf1714de27225f4c1511cad2f9609a812f2619299e0c08a6726f52696a548f2713492f8ea9d9480952b2f8c5f28be930062f824cfc99f152a28127b9cb61040533162088f72914b00f466241d3a562076498e80bf03a622924ccc8a71fd924164cc8904847b091c11e519d82a24ac408896e894974d7c2c6491d949652b448e8c94a2a310d41ed8500a14319d49fb4911af2a477a428cee310a11c7638e89108393008c0e449918876264211ed19d04793cd63378f34847b5e5411e4f59af2a4542641c2e1190538d633d8f5898cb1384b2c421984324ba23dac7b50bed2216a428884955f018c71a46558caa428220ec03b0839102e17897c483930054205400583920012455c87f1155096e6328d5a8397072c12d4a75ab224a32525ca7512d607bc5574905920a292aa38d15722ba10f48b2546786b6166412395dd0eb6519602a9368a8bf4c740a8832d06914676bca919ca8bb30f428b89bea8ab0f8c33685dea8a70fb41f58ceca88f269ca904f358cea3cd49e4543980aa105a60aceaf0365194e34e8c148c1318247658652a86719d427184e123320d2aa18d3bd1179505eacb94118d423dac78f4c3587da0fac61a471b8b12602438d40a98152016260ac5a318290dae11b8245068a0daaa06c15720250e9606383a4a80f091402a834ea8031a743b9855d0a5e0ca473790b71782532c2d153ff95f246641a753f786562be4854919ea7cf142c2c8850ea7cb14b48b445af8b2619ccb2885aea7bb18fc8c54e439c861b4a73dce7b08bd4f661ad867509c64f3627084a6a787565c7b086912af214744d753a987ca4ea29dec40307ea2be475090f8a75319ec4138f610fce195c34885ad17dd4e5eb558f60a3e710ac22e4c3186160a0a59ec42b1195242ea6c867691e723cc48584050656100c59e4b558cf62d548f94639873618e2127c0bf186108f609b890b0a0e093c11e537f830a50ba9bcc52110ed4bfe0f1930687ef19cc195832d07ee5772979c04f05730ae4a2348cd86b62332973c5a31781233634e97c911994a4e68a8517142531a63068c68a50f07ac2c252599fca057c740522d887257ca664c69f2d8107961d0820703c9302eaa38d4897b74e043ab817d0532035a5d4ce6119912b7623184650856105a0c4c1890a9d1d3656e8ba88d1f0d8c4dc4659a9021964348868f0e9a302c5ed51f79eda5202605d51518153db63478f6ca3eb35042aa8d4aa3bf0d6c8a84831866220c2819c31705060a0481982eb078147660f183c2a3831d4c0ed91b782860d228a8c1372b9a0d24891c40307ea467a84fd109048a08dc84f5109868e0d3c099919ea13f006c8cf83488c4f0c5ca8183c903aa189c1d44309818202fc06181fb07520c22824c42b08bd3fee19592929f9b0e4c3ab4f8d8aa63e0a497c92f08bd2ef63058bbd047e0c3c8eb9613058d3db63488bf09d73026475c423d847a3a8279ac55d1e693d5eb37858c9e6b1d4c3694f3387f60cac57c4ee983ba15ba75cc1231da5394e038817f0aba4caa71ec76b0eee48c271dd199294d38e606082612d2138ce2d185da9c3f507c6e5c0450371370e061831c9b2f21849ae86330901336eb60813c809f013c02981b88def166437b83d12acd335e29088bd19ae13842718cda9a27049428b85e099bb0c2c95f4cdb849208e40164cd9a8ae54c42de4cd78b7a19c42804cd585ea47ba664c38f22cd330e53b81e903da288a636c1ed2da931a620394312e55319ebb58d109107220c022846498cb344c28b8a1098c7)))) (q (q (ReplayFast.packedGroup 6 0x71442a83172ec609ecbf086270c4a3c3a42ac35b069e0d1c337832b08d2263c10c807b243e2154824936b216a0f2465981af1fba48dc8b550bfaa7e358a824c35b10aa09ec8248347131e0caca6e835b243e09ec344834f068e19bc339832b08d2071410c807b2af607d41e4504986b6215490f8902965f3c4458d96ab0d46204459791132c362c4a597d615165d21561ad83470cde0cac234898f043201ec90f830506160a7485f8219209224441ad8347131e1a241a7866f0ce60cac23481c510aa487c182830b053a09b4933867528be14b48b885fd23fe034c3b283c322364e6c2a7511b8a1e14b4981905ba1da446c809905b0296463a8b8d3cf22130f4c22e50bfa2d642d2824c35b08d208644c78079068e0d3c9b491230cea140410c835b068e19bc9338469131e0d3c18587490d1219cc19581c510aa487c182829d0a1647dc85f8b1a90ab10ac42a498f86b60a0c10c835b068e11a4182898f122244247e5866f24ce10ac02d498f86b60d1c337926706b608644c7852d28ca11924c7c35b060a3f2c1a3832b065a11a410c93ff224641224bcc97712b625e44c389850fa6263a8b5c6730cde18cc36784bd0bf94026417807d008e0d3a802d005087a40227b4cf69089942be31e90d905da17f252bca571fc92c0e1f583ed1605411eaa893072cf540666178f170fed3f2e1a3827f0656098a7dec40f2aad3e263b292252cf53da6a7e84149d773f2ca068eba9e2f13fcb974ecfa30e112c8ba4eb18a723ac2766cf8902c23da2749c7f72682113272dcabb1ae2314439a8d2e93db396c4f68441089645f272dd1731d2611148b84d95a08e396a66fc40f22d5113e7678ecd1f79113666f844f089a112475b444f9d4e113c8d0459f80521052223cebb202642647a9905b02b640621aed47f2a99086610c835b06ba111c1a7421986b60d7410c813325965f3c03e435d9e2e40441ae43a983c65a6a1aec2191e2e0d74857859f251e0ea22cfd2bf03fe0d3c97996fe87530864099812d1e2e167c8578523081e0d749fe92bf05c211ac0ff8d9506860ae40da81db0efa499c80e8fcf0cda4ec41d489bd14fa0b547bf847b07c536561ae93fd257e07fc90f8347267a51240da81db2606365498350af84323c5c1ae859f0a563f7e7ef95cc9e2f167c10c868906b614c40ff846b257e14bc09b95cd0372501c35d8f172891167e210859e8e0b1fdc4f5459f8d124adc2cf82190e0a091c2cf8219274e1c1246acfc505051c1643b840e846b00ec15393110e0a08d22cfd23911a916762de90af0b3e167400d48d59162086491d821911aa3f8c6c9916b99be24e6422893899bf46948e3844b1d7532d66738cb5099a337a10cc35b0431456eb758e5a93d358b49c049358c3e24d24f1d62d0b21276e4f489db099a278a823d00f0896401273cce5b06a639e2752c67509c22be41a64e95a8aa17942ee49ed9d2a10f474b49e5ae7e17f210cc21913ca531c18a80f50791279610c9787043227944f69407208e0d1c1a784692b1a3a92882c8451602338c65a8a850cfa0ab286dd21b1459436695783c0a09b501c04783d3195d411e4f2821913da11a411b9407195e0f44a5e89c29d4b13fc618c7f7138527b64f689e5043230c41a3834f050609fc23486750656270c09c8305195e098c71f8fcc986308dc61894ef18620a0411b824513da279410c8e3908d24f646578ea51f9b168434483e31f7e175c826832908e217f2618c9e51d4a0c541828237048a27b44f282190d1211a49ec8caf0b4e0f8c61889bd2de20ca41ca8c1c9863169c1f1842f01ae140429881f923b216324f6c23f1861279610c86892a8e5f749338fcf251e40747ef86bb0456091411b866d0cd605c4a2f95a32aee32bc0988265060a0c544f692150bda11ec23f8c2f01ae484c2ad89e51f9a506c0c983bd228e3fbc88290470296436a4f6c3e3086e4d7c912885b29b2156ca0d89e493cf159c4fa838f238927964f489e713ca21744f649f593ea289426589f0a0ab07e41e449bda42a26f27f9d21528da1b6a7efd267240a19bc27f83489d67055c7f44ea5a42a555a744d2c125bd38fe90a8c2e996748941e44cafa33e52c24fac4c9099e27d2532d2db0a0913461c7916c84331a241ad821909a20d1c1a7866f0ce6011c66d485584da232a268c21906b6111e139947f07910866344942b10aa0d6c1418a6510aa0d6ca2f822b048e091411b823f04323cec223803d197a32cc45880b51fbe0f04bf08caf015e5de42be8e3f1d123a1474184d11c6d38fe7528e3f09163aca657c03d195d3f7e4f3977513c93b760578caa8afb3f7c82a815f1fd23b742be8ff2a0ab3cdc8ad857d22d53f7e86c815f1fbd3cee207841507a6180c89480290b4e17ec1748f3a888f0d6c42a8a65048a08fc10c8cb3088d086690a843528da3e6c01485fd027a08641e04cb3846e21541ad95770a5d299642a835b050651eca33835b048a08dc11f8a651966270a532c5a1081e10541e9860326fa00a45328f3b853a04f4b764cb3847e08dc122947b1fc614bca3385a110aa0d6ca2f8689088e485465982810bae3cec66d81649e77111c2ea91a5297e4d62659c5a106b6180c9be849d14ca0a7495296ec90ab0d6c185830519663feca328347243e0d3c33996f126d2005c65b905528f614bc7f188551385) (ReplayFast.packedGroup 6 0x862127c16f1e31052e37088090dd21f343218615110101fe9fe92bf03fe4c1c0f1858c80b70d6c312823f02965bb403f805b062e4fbca81824f12290f1e8598b1a80b708641ad814b06920cb4312823f00fe09148cf86732dda08dc1e392370eca118499d84e7078e0d6c0a596ed0eca0864312823f069201fc122919f046e48dc230933b0ce6016c1ec85fc80b70d6c0a596ed12060d6c10c862502960d2411f807f0cde499c139805b2246117a230c42b2a16232c318826521b10f1e1ad814b04320d2433792670c4a08fc03f8245233e0f1c7ac852d08e6118421483c104e65fca230c52d08c20f02239c42b119609a423143c786b6052c10c83490c4a08fc03f8245233e5bb42a883c70af91186139846107ea11ca2bec3c12b3e09cc91297f2878f19cc337842b078d15461ad814b0c4a08fc10c83490cde499c03f86750a5a448c28344e785aa1d447eb95b6878f177c1328269215e0e4e1e9845e861335dc6858d8b222a34ea16ac47526f9052e6c9814a849f0c243b2872f0ca1052e312823f00fe0d0c12282370aa2093c0a584e72aa9052e312823f00fe08dc2a8801b049e169c16a83430e860d6ca2f81370296086434483c7286e499caa894ef072619b40d486bb08b222541f143c78d3e1ca4287852d0ace046c21d83c903ce06a40d786bb06fe179c8b3850f0a5a0e3c2be8724849f189411f807f046e154400d82d502960d0c122835b0d12244412784e71a0a4e6c1e3955126121a7c1f085488e4b42fcb478725103124461ad82190c4a08dc2a8814b05aa08fc03f801b122245c41e092370eca4cec4f4c5a70bf924461ad8551026e189411f807f046e006c16a814b0236091c11582190a1614b4933955129de0f04336866b0d16079c22d845907021d941f1933b08ce44a448889e90a763564605943e8a7735ec6928d65181614ea4f4c67d13ca3dc433e977522e527964f28d2b1a021fcc6bf49e59f02359c69391f50a752446488867d0cfe34b2488d49f1ee235322f9cd2919fe35e43f98d7c8b475104516439388b60a0216ac4690c4a154416a812d043224440a58343048e09141ad86891f9e168c215852d13ca0e4c2f983c10cda0e446b983f313d217741348adc93d3173440a807b050127963128245046e11a42a8812d02960d6c4f489e49a0b57ac2a549e987824c2442d49e584321544488835b1f9e18941228237068611a409682d50a5a168c0a5823f078248dc8f98ec321b203447eb89e48be710ac91195be8aa3052c2348625068608dc122835b0d1227a409e810d021234147aa869f1dfe3b84481837f0be6154498a97489dff159c4f48d050c4a0d0c0a58245027a04247aa850f0a5a0d6c77f850f23ed3d56312823706b655441e0890329de48944ac837e9dff42fc8b34d739ae601ec7bf842d08b935ce14085d708c121f622e887d297d34164f4835b1f9e2ea628793e493d311a4312823706b608649ec813127fe0fd428089e90432149434f813108d218949ec8343048a1a2442049e9826211a4312823706b64ffc10c83f527b2052c12285a308560f8c48189e90262189411b835b27fe08641fa847b24ee46d254ac50b102527a61e389e9262a216a4f4c9e9078d294e69688a91add263e3778abd146234d45298d72896b341c6c48d8d0fe634e223ccd05055a2af2210ca951a4e5c5468e414b88d2189410c8273060a0c54210812d05aa052c1c9814f01ae10a42318625043210a423d891106860d6c29692670cda555490984c70c4a09cc1a1835b0d1223041bf81a909690e4e0be83928297108410c891106b6052ca1b84738a1e45a2127c4e502fe11cc12741f58852118a0a5c4690c4a108416a821912220c54182835b0a5a499c336814b03ea411c06b939b08f2153a0fac1f52dc2078cb3d44d1a93e543c5f9414b86b6189410c8421122214b493392130cd619b4285945f055e11a416a812d04ca0c5418282730236091c11f822b09a2035c214814a89a30d6c933921303ea4124268414b85e240444c7930701ae065423d83e30bfa0f94309814b293e190c95c87ff0f8e13dc688414ba3224054877905d029644724c7c1f52cf6076c4ab48819ae622a469a44218c4a0c541398469046e091c11f824506b608641d592c1131e46646578893021a04244408f8927020ef48da84bb098215445d4842108aa41241c78eff2386405475e905d1eaa426c8e4848525454126747907702b63fc25d4c52d0a1e2ea27c4c881131e0d6c8248fcf1f1210e2824c625055e2204234898f23320424086835b048e08dc1228caf04e6046c11582190d1214b443e904922364f3c9b08550a2375db456e50498a1e14b45d8846507ca41225d8c42d0b424e821c9c3932701220631282730432118c3128469131e4664086823706b609146578273048e086488d93150ace567c98488811761446e312835b08d2263c8cc8109047e091c449827322364e041de84b4a2e747d46ae511b86b6189411b824508d2263c657852d24ce19ac10c8fcf048e09cc1578f8923fe117ca278a4ca0932f8ca10921b1a5d263e312827308d20d0c12282190d1200a409e93d907ea263ca1b86278c4e11824c7c2190c4a0914014813d07ea11a49ec827306861a24292885588be189e21583dd183918961ad82190d12487c1a7834708d219bc339832b131e)) (q (ReplayFast.packedGroup 6 0x314c35882071386562c78696c715d22c6cc008af0855b487c14e8139016a01241d0820715f20f1c2b6850b09fe0c14131863b086e0ab462984d1223e1d3456f862b159e0d6c4b9861506490d6e33e9127123633ca182c0b50092487c10388dd1f9a4854156826d074245247888ace855b506ca38855a849f01241a3834f243e0cac57c83c70742093c2368567071e451a127d4c7069e0124103931d209107d621b8e59137902be46a88dc809301241ad8469015e29f40fa93fd121a49c20fac04906b611a40578a7d119a0e542828247048a0ab48cc823708e6467c1a481f50d1619ac08681092792046c11f822b2bea22c418286c90d9648dc2fe84670b1a079c2c4850b073252044b88a1f140e2704516824f13ed0e66a408e5b1a2e546c27884610f950e5ea8d9424860b0c142af86330da907d69b590b5072e0e642af81f48a0b0ab4024835b08d202bc4668689069e48a4337867306564dac0e283971f950ab6024835b08d202bc53e802b0052005c239813d069219bc2d3802b216a0ab4319847b2d990ab68f2936b216a48dc1564447a56e105a057c4470c4a012405782472bea1a74273c22b09ce355a223c049015e1a2cafa84470a1e5202223c62506b609140578237043211a465783f50d1619b4a9c8500878f11fc60d40af8c4a08fc11b846900920d6c8f2936b246e02bc84f97f9216a0ab6319847b13d102be024835b08d24dac312823f046e479491b824528be1a2410c95f5238202bc282850f0a5a0ab40a5834919b64a942d084472fe50ab610c80492bea1414296850f055a0d6c2348625015e47949b591c1047e0914a2f80b5088e49c418a80492bea0d6c2348625047e47949b58237246e091405a852d0a1e0f1a282c35b0c4a08642348237048a1a2465793d907ea169c33b83430a0d139e33e86e108c31f6ca208d5a855b0d6c10c804908d2189405791e526d647041cc823f046e48dc122945f2bea139c287852d055a5f4c0a58349254a111c23042ad84320124afa84e70a5a143c1ad84690c4a02bc8f2936b238208fc122945f0d1250ac05a887b055a1b342239271062a52fa223c3ab244a111a273c04906b611a49b583990c4a08fc11b91e5246e09143448219195e4f641fa85a70cee0d0c8b585052816142c230c569055b01ac8fb41f58c663e820a5c67305aa467a057c07b04e632cc85a407f9a160ab4560405b902a1772024c93f06b60124144805b14fa0d3c12296ed069201fc05682190cde499c3ad823708d211cc71a945f233e0cb433a822b1162118418480af029607d41c092370eaa28540b28d5f04e642cc78f825b1ac61a5423cc61524fd07d61e0830504e607d20a5c22b02950c2623f8e46815f142c0c98be3015e0e0450a8551291a395a057c50b04560f04acf826503ce02bcbb2830918262174607430594fa0f04acf830503f2035a230c6730cde29f421585d9119620541329054815f34e45198abf1aea1cd462c404988c208dc02d84690092006c1ad92bf03fe4ff4234824514fa22c403f82b9236a06d423d83750b1a5f344f4404980b6118411b846908e60d0c1228247047e08ac1ad8a7d043204f408480af04e60f041e486b5070201241bf91b511620a1444e84e708ba10b40a587551c6a358c6af847910ba340c1568aba8297052c40944e7843211642c3948b0bda179c263404980b6118411b846908e6091c122813d005212d4024805b06b611840578273078211a41e48765046e11cc12382190d6a0e04122813d021a042401484e72f16154671a850b0b0e358c2a5898f1abd139e024846100b608dc234847306b602bc13983c10eca0864122813d005210e422e850b17c5012602d835b08c202bc13983c1079229f423487650e5e08fc11b923708e6091c10c86b504d2091409e8e890092177225dcd63064f59f49634049843211642e18381021a042401486891762168402496c10a961a2c2a984bb1e3e0c9c71a96f4864f5174b53832725e112ee81e8ef92072604c81840af88c2091402d823708d211cc09e8109047e0d6c1a19207048e08ac53e8219015e0dec1bf88b1236a0a1444e86b508be38d421694ef077a412425d8971131a0ab44fb44bb86b61184123805b046e11a42398343240e08fc05788b10432091409e810906fe227435a8a7d06f646d422f84bb085a53bc1de904904561a2427384c30bea38d4142953b0432119428586a310221fb42d78a9f13e60ab44c444e78bd63322057c461048a016c11b846908e604f4084823f06b60d0c05783c1079248dc0ea917b05d60a020a5c25b25265a9c42e8c66815f118402d8469043202bc2c4830525fe567cb569022815f1184182824500b608dc2348473027a04340848247047e0d6c53e814b09ce152c05744e78b0e4bfc1e140af84321ad42858e89027a0bc4014811b0b1a07e406b84b508be12ec24e80ae896b22c420b414b88c2016c0a5821908d20d6c132830514fa567c0fc80d7085a18bc2ee447384324ef49ec88bc88c3016c10c835b0d1248a490f86750cde19cc19588e7286201fc66d807908c20d6c141446186b6487c230814b877a4c1c0f18472815f38d405791f71a16052c25a44738b1a016a230c35b00b6487c47382190d1248a43398675065650c4337807f19b601e4182954514fa0f0c0fc80d708c210b47e5446188be) (q (ReplayFast.packedGroup 6 0xdec06981d51cc210c47f18e8b13d50e9e00c96ed1cde487c11b80af048a3a842808af907a2091c1d38704834b132c0d243f98996260c4f781a512cd0e9e00c921f048a39bc11b8ea1015e5bb457c8247009214041e887f7108a2a141268c6b2432338a188cadb177e0bd460b40af815e14ba125c0d102cb0e544dc40af8032487c12380af02ca27aa057c6892856270c12580192dda13fc1948049015e3c6ca3883a726be0b8471c424b80320ca4b768325243e09141238237003e01241bd8311023e092c1264311adda04c4737858710b658b2126c84518d62f3c1c38cea849700640b2d6ed09fe5362057d6ed09fe51c4b7681311cde487c11b8af9065250d4024868907b21ca49ef869f0bae0d6c1ca82808033007c05780490742031405d82030bd600640648b66815f092c12683490cde1ac41268349049602bc02483a12f520594188424d815e093412394650b81093605794fb04965484902824c862311b47f19144849b270c226824b815e0124344824b047e0a249b4804d049a10447ee86bb061a4992126c289047e4da400b9465049a0c44024852f289a4c7421a94710aa1092e25383f9289a1a24a1580490822092a253c4a7069e0d2433a866f0ce65e941fc44a78d124adc25345ad98865b245d944a78d1250ac1fc944d263a4a3c02480af094e15461d08550894f0fe4947944d263a012428580af074215f408f85ad0026005cae484a68b5b046c9b4822b141e19f4bac81e51012510432e87cd09e2280a2becadf0e9a5d642ca85ad300e0fb461a8bd3070631ba1fcc52f015f042c05743a58afa2a2a057c0af27b602bc00f804902620fe428083a50d9616bc38d87248e6b461c74c844522fd1c9600f80af0b211b2e79993d287f319d49e643a587f24282057c01f0092142c29180af069e0d24ad1822b048e0cb41f281510742565c76b8a5721b502be00f85230a1604c409c84fb09fe02bc3448049074210443be942b2402270c1418343233219dc345869f074a27b4312d4811dad02be344942b015d188e12385c0815f04c405791990686007c29189c309fe13ec09c86890efa19dc34f9471074b19dc1ec85d11f7e17f41578280815f007c1a3852302720cac057919f138613fc27d8469009251c42178283072a2d9a00fc049040e007c05d8e6f074a40242f580190adb521406480c5040e15b4311811f283622dc47288e311dd188e426886310ea213c42187d310bd17aea4280890116395c2368f75108516bea9a8c1a8afb30ec5ee8cfd0e6231da2b4c59503c9156e060826288c303546e143c79d9e3a620cdd009205a03dc7ee401f803e042e302948a803f007c29592050092042c11b8247048a007c79d819b02960d24903852b027a04240148207078e50bc05f80d3105e398466389ea878f007c024810b048a066c0a58349240e04f408681092e1a081c1e384608aa318ac65e811f1351052e194919f227a052a0cdc01f20a6066a282c3a11f3e0f9e315914483cb19f4961419b8216091405a8247046e007c79d8049040e14cc28681e509a214148cf802d069204241f38f3720e641140cd8a6c87cf143429983e7285e02fc069882f198d0f9e2a883e72b66187c8784505840e00a42d3813d2dda23f4182850508fe093a2a8cf6904e640a47cf41e5803e1434299810b048e091411b8f3b12720124103810b048e007c12280b509a2079409e8109068614cc7b483c7846e01248048269018202fcb4e83c7285e0a720f2c50d0a665bb447e850508da0792282c3490cde19d4b7686891cae4024139826901825b1c1da847121662b42268c89302a111ce51694791441007ebc3801e860b17fca8385f4803f042c11b8245195e169c0148ea1048e08ac0248689060a0ca4b768677003e402405f8bcd10b60d6a00fc0290b4e3a8400f847f0312216c2b784c1098a0f8c89487511e2e0a1490290192209007e014820706b603441ca801f0d3626e200fc02902a2562c2988e6113d6007c4f34305805205441228247046e01241d0846903260c14804902d04d20304061829d078e51342d3829d05aa18ec21b89e9209a159c1d094710c56156c65591891e86122c8bb43c7ab1614c482d430588d200a40a88207078e319472b80b5060911a60148308878f0e8401481510b4e081c3448343078e19dc2b3868b209211b41c7907f1c264b1c4b944618742562c2988e61049f11b41274399993a132c63a439581a202fc18e435b831e50ba192c1d925ee0dea182c46d0742081c0c989791eea25844b1896f12d627d417a97fa855b330c4e9410b8092081c344834f068e487c33a866f0ce60e84085936928ca011c15685ff1872499c4e185330a1a4c7490a8e6108da45d474c844122fd0ab608594650b820d3c9b480470092487c1d08207263a14ac44f8e6108da45d483e891d049e5db4a2989db230d093e2b3838f231907964e185330a1a27d48c3410b868e0d3c0858f330b81042e1a3834f0216487c1958af9078e064c09c86730cde19d40248689049e17fc61c847b08ea15ac49a931d0ace079498582ad0182188ca6385f70c7a09e2156c26311b9093e1a3834f0216487c1958af9078e04e402483a10cde19d412780c1017e030c14e814f0ada052c05a82ad071e25e42368f43221a0a9486242ad827202d490f829d00920e8410382ad1cc2) (ReplayFast.packedGroup 6 0x34ea221c4530f621a8a21fcf9f087e4684221919a909f169ca1294211152135c1f1847f195910fe224843f2365213665e8cbf1982229462f966d178520e690d8d888c5734a454b8c811a7620e45f3418989ca1d4414c818901ad144e76b85ad0c56144ca9d94bb0d45210e74e918b088a4602416c3d92a151f2e21595d887132b7c76b85ad0a260fb427b87cb0f9a1f6c40c93e90d4505760ae83891a5d1d96a1087af1a751c6ea1085ac8d9731446c48c9f1b165ae46c245139dae144c2d6427f85063f1413f457d8afa18aa268c47f09ca0f8a1ccc60326fa55742fa438987d20fb4681415d87d60fb4677407f8b8218047938c38803f21fc23493fe8033012400c801f07321ad40ae8329243e5bb419294350456091c1228a5b1c6a0e241bd837f01a63c6c1c082850d9601fc26885af9466263466a89d689a3012435a921f048e38d419494352b2e43acb579461252501fe1949435243e0914b76813d29960a140ea83812516091c08d84d100fe17ac2c7845b209101fe2c786b51c6a357c285822b00fe41243d785af04d21164a6f407f80fe2cda365d21f048a5bb4a7d813d048e24dc2ff8bc9113a48b2268c1d5152a163a0aec39900321ad4085815c85bf3dcc2c8415d9b26007c16f822b048e057450a84d1129e5a9a268d1fb29410c465198a31194a28b20aec2df048e1344024801f04561d8471a83a10d961c6c139826906225abc7f2815d24950c461d083b52256204c18846cb8032007c02482df0456091c3b08e350a161b2c409826908b2491c4198d630f5e184c2ee8d5f12ba356a365c04905be08ac123801f0ec20e8428588131c6a1b2c20892011abe1d943e9cd630f5f59f493f47658c26447a3b0cadf1dae47ec392d6af1e3e0e1cb53471ba4b24512358cadf1dae4fd43a642df80921ac4236801f00320d1c33994652bba38d4a7b8079069e19d4a7d8ffb050609fc17896f1072a0b7c8db8263063a117c06185d52742152c2a9832708da47f44ec46b18092006400f94f700f20d3c98e828304fe0b7c90090488bd7180c2514421840e17aa1ccc71b0d620e641228247047e08dc1158049003e1a2439283292dda0e243a18a5b1e360dec1bf942b240a034c99d8049050a0e04b7694fb0872046c103850b084221c43b0891d1776354a3b0c67d104e1f9ca20867d0d6e1d843b2903728411d966998b0d23aa31fa210c50b29f610e408d8207084224743b28bbb1b0d10860f2867d0cba165492394251066108469b4765ac3a302c6f192c68e4b1c6c1cc8049048e0e8411587248eb70e84392c72522911d5634a869317e11c9656f85690e991c6ea2686b08e0b116446546cb823e481c1a195d68d63007c5d4462783d607a464c4399803e00641a78347073253da2f5c67d123a376a2d7d247104e20cc921895d11010e6603c8049243e0e843378207263a0e64730962508da143c8c743998cde032e933852c803f00640658237048a007c228887f0192031429093db00920e6403d84a78406162a228cea128610e6635a83430a4211441cc446fa21e44b41518f4487331a2457c8ea107ea189a00fcd930092081c0658245048e08dc00c8689003e0e64134846f069204c42538e6f15f23a841fa92050efa117433b842b0d3d129e02480cb048a08dc1d084a71d42452445b88e0894f01241d08019019608fc1238207003e0e64134846f069209cc3a48237094e022c8a485e9159e22dc7ce88e905ea236a253caf907ea1402237c22b06520d0c1d08a6507ca448c90d88848733007c0658247046e0064024846f06920e647378af907ea11921ccc131040e0e841cc8af907ea50b457f81510ace3984236838f141e58548bb904b20fe3a6c7fe883312e6038c01b925f105911be19483430732448c532401f8196091411b801900921a24285852508de0d2409884fb09fe129c22c8269003e39bc35d8af90efa19dc74a869e8aa3169c02d8c1c894f11bc1a484ff09f6006429280cb046e1a242a88e6f094d15b606080ac8aa30064237834909fe13ec0248525019608dc3448399094f215457c446f80320124194846f2246116c1cc446f81960d0c47f40cb868e0cac33a80190092032ca18845181760314101978c81970d1c065921f009219bcb1283a122924f0c76b4399874221fc2b640cb80321494024921f0a16007e1d084a68033007c00c835d019616420d2c51f1636357c67c81a51545032e00c9009017e012403b80cb071253dc12380c32d3a14bca2692670cde0d24a7d8ed907310e9e21e9178873310dca38862b22910e2619496ed01ef296ca1740cb80324024024969d205a01dc05f80bb01ee01b400f86890a460e9c194921f2dda50bc1bc9435045608dc1238af9026213ec27f818f050a0f2c45585a728560ad423f885b220a1a2c34f83e30aa6170c20d9149019632c467c40cb8a161a8c40b87af08a611442a883991ab20e2488980cb224a458431f846e8aa30fac67d8bd5070e31c21d3c0192012007c05d835d074e0d1c1a4823715f204c427d8164894f02bc8a443a78032402433a80bb00ee467c196801f06ba05962c683092cdd02beacb8ed6803302bc90286892856006419480492dda487c122801f015e148c09e8109285e50d4068944d02c902be00c83292dda0c9490f8245048e012405783a7027a53eca908109285e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2054392807b01f60bc48f78b1a8e4b0e043e5461780321d6c737909f0092032c19496ed2d3e487c122943516be513439287c52252185c21597028c2f5a7c2ee8269263a15cc0cb882d0c2d1f16392875b243e091419493d3003250d4737909f2dda2d7c065944d00921a243e283db0b951f16233931d109e3f8c3e2484f8c5e18c475783f3105a21361bd884d02fa01ec40a43f387e6180c23a849a909b15cc417c1970c2f0dec0d68616905b5a74b2780b127491f1631796ab263a08ac29788450f965a7441787c48f9714bc1bd81a902fa18bc2c547258eb600640248b5f289a1c9440947c58702184c39792831cc228244928a2e8f7311bc58d475b80921b0437ec3a12291185e740906d1fca591479645f99d3a42047ff90cb1f7515f63dc96a68a771c9476b43d9874211b48c740cb9b2600640658b5f07b245a4902850e88cf0614272847f0a9d0f660658019065250d4737909f07b244a42d396ed0236487c1228247046e08ac5af80490d12142c296852b0afa1d0c30b969d07ba02c49c393830502214422c846703aa507a233d12907ba4e0cb4e938707021acc23385f922da527c8b9838f1776346437e853b03de328237ec9e50fe607bc63c46b393d21cdc0da45f98d660f8434586c510661bf472a85f88dfb1f1cb0a8a528d67527c8b98f81181517e636188330fda17e48e846178196487c11b8329003239bc84f85a707b22d7c296857d0e8614acb7683251e7a0dec0d486170d66116482446b39e7a159c5af852b1cde427c824807b17b611ee23d84c68c2f159c1c7950f135d15f62be903a87bb0354a3b43d987b25e74065832900921a241ee80e1072517e68b9944118150f76a2683d98032032c5af8ba8872723041bc42918c92402442a40e1a6760bbca3b40cb803201241ec80cb003203841c994f9002e00a40158049225217fc2d385f50bf211fc1ee9435047e0c3c1488f0f04c609ea1eec0b1053a03443e2439381c2032c1c943b5808a5c121c9c5ff0b4e0e4c2fa9435105a2ef21c9c017005200ac2ff85f92de2193a070c0cb22520382158d017263103860658049003203841da83dd072610a415843938c2e03841ee8019076a00ac06583928c2f03841ee8019076a032c024842f056115f621586b2872717d430281f48563005c0148025005617d44f48605053a030406882b0860b03044dc40e1802e00a4012802b0196006402485a701c217d44f48605053a030406880d5056302c43e2856f10b5038600c80cb0b4e0c1481d857d072611fc1e98017005201241d0819702a2185c11f86050bf2475c13d82b101c1185e02483a1032e0114070c6c10ace464c8c0918b22f23d148c88fff00c612dc04080e1104a45cca4f81cd0dfa185c3cd457d80320f4cae6889f0196169c182903b00320f4cae6847f049615f411f819a8afb188c0248029074201142be83a70eb6046c03443a7a3020e9c8c5424b8c46573400b802900560124617827f047e092c3ad81952b711d6e65e884d10121f34427430587a60064182845d00320f4cae6852c8a533d148c5848b22f10c16ae689c30a5210fa065c0490032032c1da83052036427c1e882d4860b0064024830507b3406c84f43058032032c1da802b07ba1dc41ec8305047e0c3c13d43d9819600ac3b8801907b2130c3ad842b23fe0a0422c92048eb7130c21b86b387a2573429586b287b3032c015877107ba005c00c83b509860f6411f86050f9623721ecc0cb00561dc41ed8017005200641da84c30d12218c215869f0eb619248ff872901620f6413d48638032032c1e895cd0a6614348b443d9868601a21dac08f07b2427a16ac6032e2224c484f85a702e344f416a40cb9162032c1da817124ce19bc3359435068e08dc182475b8a92153c2628ee882e30ed402480cb00321d6c0b88863047e513442a845b2409218e92283b490bf313464d8383181105c6ae493852bd21a241f1867702e2427a3adc3b5251e00643ad8fdf081d1d6eae690528c930304061863a8b6719d433983e31dce427a1dac10b009200643ad887701960ed42d9885f00f222143248237048e218c20b44878742121c8958f410546442a324c85f0eb60ed406580450d120d1c43d86750cde19cc3248c38910b012400c875b076a11742d948638b4e0c1242fc04900321d6c1da84630b6721dc286860707ce103c21f43b5809200643ad88770196218c2318079008a01ec22e83e510e221ec115824704d2105c1eb850f00920e841da85b3231d0ed6024801910ee0e8446585df03a60d2434583b50236520442f487b8092006443b850f090e09ec31e8f0c90e30b8c18e448787422b3c8c191871e82121c5824863809200643ad88770a1a0f9c21f8927081d16ce56f8ed70b6647c4b47485fa8422f9a42acb6d0c76370c4dc475b803214c47ac852c884f3fdc2138ff48a0b4604213918481970064047909f07a65734024868901960d1c12383e10eb64814282475b845614b434d875a8d831b04625450588ba10fc4e140cb8196141400c808f2212427a282c019011e427c06583d32b9a012444f850487cf0e841f340cb8cde0064047909f07a6573406547c584163e1a3d8c6950d86553c41a46c1ac820e2cb658c1e8c570bd4b40445388a613dc3e291e32dde1b0c36095431a1215549ea8c0688a734a43158d210aaa) (ReplayFast.packedGroup 6 0x3f8c1e3453380320d7c24a450d87a248542e5970108250ad62d080490d12113461793a309f648542e585d7183617d42fe827d0c0a0b7415a831c892b14bc2264473a4963232224c24d19ce338c635963b16010f660f48f82841f28b451b89b713ae052e33e94d2819738d44f5824d150a428c635403b80320d7c024814b07b240b413b827504de032c01d8533026e266490481b88077065c19a88770a1a43547a9913b21da00ec98882a7042252e2065c5310c56125406589c3074214241f2958b076a463a065c62b074240b4344804700fa4adc05f86492532083c2248ed7231e032c8c5444993860e84a9d855b08e6147c224846d231518ae24a86890652529c202804700fa02fc1ad8531256e2f348834473908a1a9440887ed0ab6147c28c84732936288a2adc20721aa473c7a9913b2132471c04082a712e65fb496844958ab60ca4a53804700fa296caed414b80320d7c02483d904ee09d4137862b02964f5c4cc97951196012cac6414b892a0e84816850d0a66052c86a913b1ea63f741538ace8c57012400c835f07b209dc13a84950ab618ac1a68531215918ae24a82070742011c03e85312b162f3431586b39dae1ac6a6d8d4e8c570e84b558625231d156e4e183a10a1a14cc070918e892b1a2419494a7008e01f405f969d285e0de424a81371e7a14342998bd10d76179ca5f949f2399125608480bf031e296c9c48531179a50b4883849527bd0f6600c835f0ab611bc1ec45e99d9a456c72744d18a7a014403443d980320d7c29880490bd200641af855b040e1a2495b84d1267e4974a9e89c32b160f643fb83d102a22be472645e98ab600641af846f00320d7c298855b00320d7c02488b109a24cfca9e85b307a230c22d9ce6f15f238ea268c44d108a338c33e84d08ab700641af850d0a6622c466f4513af5e50ba268c9eb108a2a146358ceb179e189ca69446f8a6221da1fbce6320f6417c444907887e7295424f43e78b5a2b7c1f683b487c33bcc88743b58e9a3b5c2368adf293654ec28f9536871301ec22d82de86bb1b0471a88130fa50c4609c8450860b04e47dc42d5a6be505421b41f5a6ca07d420742b9a9f6548215ad2011ead0abebd0825d04510a461d0811b07120e9a132d4330a0d093e23797e881c317a42d680e10711092e6818abb1b122cb464f8a2d03d20bd4a3741f5882a19ac0b8419b8cfe59b20cacadf24a63b5a0acc3a1049d052e299850d231d0386091846c819732d48e98d8080331a24a158018818f1ca490e938a80ff0654034401980fe0ca434480191cde427c06580c70d6a099434f922307c21ca4024921f046e1d0cb76969f048a50d41f980e106f20a641bd817d064a0d9422f807b04e6035c2529149041e4584bb290770e224492070d69d01c202c4359411f862226dc51b838713ad031e03f83292dda0064192804901965a7c737909f0ae6119c0638159105e0f741d48b66818f006403f96ed025a487c1228e6f0efa427c2338265065201240658247286a2d7c344838106f20a64063933d256e05642f6840f24ce26e4336831d0b7e0f8a063c07f00322d7cabf407f80920e8413280cb003201fc1a38349045608dc1238245025a04dc063933d0d6a180c0a8840f0d82066c84f921d0866023c05d814b2012047a0cdc01900fe0d2409b80cb018e1ad41a38247267a180c2078237286a09942d381f509a2006403f8349026e032c06386b5068e091c99e8603081e099411b94350b4e07d40ac92050a16092a0acd00906ba3d5a08fc11f035e27b476e40c7803201fc1a48137068e091c115943500920e841328159213e023404480bb018e3d6c18e86b10c561ee20acc12d0d3e04dc1a382471c6a012408d824504561a24012922307c20ad416a862b1012208437087cd23c61f6c36581592882096a0acd4411101052e437887510d63e04433407f803209943398ee7213e005c1958675019601fc11f82470686156c0a5847f02b21ad4bf781f5081e16ca0acc01904ca19cc773909f002e01fc2ad832b065a216c12383430456054402483a103363d643588fab0522185c18881591fc90a4613286731dce006484f8017047e052c1a180cb052206e42c3918e85230ae405880450609066e00c82650ce63b9c84f801700fe156c11f814b06860a443a883b5055e3a7a03fc66f24ce0d3c08d80192da20cb413286731dce427c00b832b0cde19d402483a10d121bf41fb85c100fe3f8c2978ff307ca066c1f385130e691bf600c82650ce63b9c84f832b002e0b941f996d1009218ac76b86fc8c57196429d861784b64a4cb5386150af9156e1a1823f0a7b0cb4034814b2b6e065605880bf03290b9613f88dd0ab64022148c26500920a42132c0490032032c3ad83292dda5a7c5af944d27a638d408d921f048a50d4737909f08ce185c31591290e4a10ac2ee882d04d209941bd837902da05f40d6846308be03ec28583d305ca131c2a984f11aee550c19344f1acc214f43ea924309e2345a392ce351fc614bc20787250f8b09346e0472582ba454a315c0490196513400c875b16be487c194943527a65bb4b4f8e6f213e119c30b82450456184c392862b07e61f14215882c8f8b4c74426462ba63a14bc3158e61292a4022315ca33145a281c4c689d70c5627aa392d69f08ce38d4115838106f60de40be81ad050a)) (q (ReplayFast.packedGroup 6 0x53ec02a84b4874f1a8c40d879925060ebc647439387c25fa2184c1a51a7508d600c835f0002117c232850b007601244098ed7046a358a15cc5a1241e15ac7df85cb0df900ee00c8341068a00043448e6f0076015414882b529f6111a15ac3f515f10a462d0862a8077000401d845e81374a4c6af403b800210ac01d85d70236012400c835f08ca142c2908e35013648d44098cf91ac608d40659783034908d600084650a1600641a0834500920d7c34482351f7e09f41788e3523fa323211ace350236135ca1281a5952e2f9c64089bb140d037eb4e9386813700641a0834500921a249078fbf04fa0e54289403b80320d041a2800106be00ea043c15b1ffd00ee73785a10d12117c232842b0a5a13ec57c8fbf245d000601d8087032e00641af800100920cd404d902d04ee09d41378fdd01be270c0dc81b7294e0d340fb81fd07424c0c03e804b133224241f390c722f244b486f8f45054e0844581823481bf40b4099807d018604cc09b87391fba0ad421b852f087d026e043801906be000402486890136270c42480df057208dc122833f034a299c34f9222846317a40ec81b2834b0e841f2829081bf021c4cc801906be12544e1409b810e00641af800100920d1409b8133025a270c04d95210392103c1eb847522524df432491d704fa2694438409b810e04dc299408780320d7c0008049066a021c4e181a5205a09dc13a826f294e0e8404d83e500965a4c1da807d2302431c70a8f45225a437c3248211001639048c9409b87421b048638e151f763d1489690df22f2010415380df04220b3411887450e021d9c04d924b05f10696024801906be000404381a500760ae412282b92d26270c3fb8689067e1a7c91192b720cd0ae61f289c3294e0e84148c3b52d26210a0d2c00100320d7c02481a5010e00641af8049185e0a44a538ebf09290a461d086c101ef3a748bc844b2315021e00c835f0002012434483450682021c023807d017602fc06181a501ee0ae427e8405049b1df460e40f7886e10fc07b84050efa1a7c9d140f781ee0a42043c01906be0004024824d010d0b76302977a849b1a240d292b7203207d68eb81cb9f3626f2043c01906be00041a2827d0092042c3448087034b27ac422824d19ce31ac6758ce5150a06560f49290810f4adc80c85bf285221c418e80d505ba27a42194001807600641af800104ea09bc043902d032a06e41a6884903ee07f440a980a832b4b2c09b9702810f0064000826f04ea09dc01d835f0092021a0b2cbdd18ee0e1c68541438a52462c89691930c7e341a043d02d1fba16843448087294e0d3433a866f06560cb4c0588cb0c6211c40a1804b1e4e0f449be841282871684ab38025002e0c2403e8f1d2cde3bb2043d02d00da1a2402392cb068201f405d80bf2d3a021c0a1816503ea13fc27e858f2cde306cb86953482cb270cb4e80c3017e065420281a50a1613ec0b280af074d0596061816508610696a16858a832b14bca7d8431087d021e94c811b0b42170c3448365245e50bc0b68a5b2f5e04246708af923c214d4455868b08fe021c1f2850d09fe072c2248393034a06521c9d18f034b069450a41cb908a14140ca8a830a3e0fe44f74195a1da404c84c913b075a072a043caf90b420c141f1841b010e11240ca80cb19f20facba88d5e832b14a467c40878a16211473384431e9a5222000c10b009200641af80870ab621dc285803b114e0f7c424839307ca065c2b986890b4200041d0846d04560914133833f0a1a177433b86310c5e1a2c60a8eaf032a07642fc446d809200641af80011386021c2ad887700760f7c4248393069a1014337832b09a2054435a958d10b6161c1d088430bd211b235ac5a11092005c02895670372098431e8eaf196e1f62000c04900320d7c043855b0076229c1ef884907261a24194871d294e15d411b824504e2099c533850d0bba31941e986310c5e573c757817d105a15c400089c28ab70e4c458840e87bf00641af8087026e04cc29780491ed20ad21ccc32d065619cc424839908ee13421c9c10b07250e8e59680cb0d690e4e00c804906be021c4cc8495056b38d442287c48197530464f40878216021c01d80cb272e00641af804908920e4c1d08ed7056a0e8c2ad8842878f28e40ab8e30856b0d0415a4393803200ec06583291cde15d4043939706be012434482b5294e0e8c122827104ce13e428685dd0c5e0f1c1c940018002210a1e3d69d2c9e1cbc05681db0bd20f7a15ac689027213fc27e850d0fed021e01d80cb00320d7c1e389c3010e0d141a082b48dfb17f4b78827c878f175c1e3462b84be48ba2ebc3291cde168411f87c1273e0a5418689a710290f1e0659397007600641af8049089200642ba83290b420d7c024844d185e3afc90a93a30ba2175cb8085fd04fa4b6414c82f1240216342a980e119f23b7c0078d5f02b6132c84b40e1946e26dc9a589d68197012400c835f272e18ac34480cb01c20e841e392b7081d1ad66c49461193d18ae00c835f272e18aca5382450092032c2978f6887bf25c451989d707be2632315c019057201241af9397092a032a2adc3d1091e505421843a38d12140c3fb866d0cea0e8cbe140878b42141c33684e12ace099c9e840018bd2525c4d78001039e40bc73c80872e6e00cc80f874f05b20b3c86b43c78a5e) (q (ReplayFast.packedGroup 6 0x529c11b824504ea09c413394ed0aea114410380fb0c622304a2340fb8d12168419494a7046e39bc1228ea10cee1774215842d23325c2c418818727420a6407d80d682871b0440983e6804b0094024815f00320d7c309835d1c6a14ec1ef40258092057c00c835f0b420004012850b02b205dc13882670bba176c22a868b29da0e8411587612902050a0bbc00102be009400c835f0a5a056428590210092006c1a6950b1e1e467c22a845900b25eec2c685530d8238d440984ba82b316840248603289e18f42ee845508b217ac447827d048a15b4a354025800201240af83a1003600641af8159110606340bb832d30160544135826f0c7a00942c886c105be079c06c819121d63c7cb57809b0342223411a82f5076627020c8d4bf2256430c9ca910a831b000400c824504ea2b720bbc01b06990566810815f003616840b894232e02513c142863d1f1e17740ac946b233203440c8947482b3000400c835f00920ed430181590e92115c25141598c0609f41ca96f324024ac42c88e4d02b1057e024832902be18c4a2385e72915057e02d850b009200641af801b294e09d42d08e6f0aea22c401294ed04ce00042ee85db085610b422a868b233220c4b85856b030e15c42c681e7290233e4107844f001e055c76f405b8032006ca53803b84ea09144588add0001009671a82070a5a143c7268813146625c451397771132275a00dc10b116200641af803b026e0d042d0800100920094285801b00f609bc022845b08b239ec2ee852d0d16184c02d80e18d8202bea4083e680b739bcb4f93a51029006e01288b1007600641af80490036142c09b8e350236204c76b8c8d1abe51845838b0f2f062cb200dc0010076006c12f80af04c2006413580250a1622c41af81371c6a04cc1a08345023601243448e6f00b6119c296969f105a0dec0b681ad02fa03ec22f881501ae488c1e984c70d16154ca4080e12d46550a070ce3509e20c9c6bb401b804a142c458801906be00ec09b8e3502660d041a2811b00020124344827d05e2037c00d83e5082e488c22a868b0bba184c070815f1dae1d920afc71b074d0386b2d80e12902550ca898d1681c3038471a876481c31a8c94188110f8e13dcb0a8d30803700ec00c835f004a04dc3448001068214b41a2827d0a1622c4024845f0856016c07082b900363b8c2c3978481c30bc409b8341068a16841148297050a422490081b502da05dc2e880e11dae16b4b5586a310221f1c48540e19c6a057cb5580e082ef176c34586c11c6a03840afc6b723fa1e1c1b68c2681c31a8c408881b0f021e641b683af183d016e737829100350096458803b00320d041a2800106be012402d80e100f609dc1378045026604dc344815f082e115c1ea83d3005600942ee85510c620a745b0850f0d82121a0afc3a1026e170c22e842b085a4c740af808b011a416c29d839282bf04dc2d0801b04520a5c06b818d16c2143a070c133026e2b72057c42b0ee2408400d405b916200ec09981370032000402d826f15b9016e000803b1cde00641a283410522006c0998689116204dc1af842b0b42177c33685dd0c5e119c56e807b04ee01142a8817d1e363bc41bd89590b1e143c9e090bf1ea22ca48e2403b80320d041a285a100020d7c344803b00f609dc137805b026222c49568fdd015e142c290845b02ee177435d86131d2a17942f382290b66306c59740af800200641a28341007609bc02d835f1162057c13b92ad1fba168403d8079009202bc36080e108ae17749cb82dd10fe306c15a85f104510b761d086c107120b72070c45d085a50b41d08131272e0b7445e80e10cda38cc30983e787ce362c59b8d9107f358ec65443e78f5e0f8633e8d5685bb081c6a785670af502be1d080af231d057e0988e6f05220ad48f985b280b7006401d826f04ee000403d807906820d142d0835f00921a2466d813d14b61a2c0af92ad1fba016c16e43df8afa1f4a02dc0210236142c0bb85dd00b6184c1ef80af1c6a520493f8d6287bf38d41bd8f1b0702532ca408d6306121b0ca8d943c85bb4ab471a83df07420b7429d90eb1e3e5abc44682352bcd0b7644e82dc87bf2274a17837b1e364b5c2c7850f05bb21f44098d5e82bf1a2400c85a1000200ec03c8cdb0cda296cb868603027a0084345826f04ee01ec1a0834500920d7c0af83e508b6115c2ee805b0c260b742eb87b507421b0414283b5231d0b7652d811b015a0b741d086c1231e43ac44683b485bb0dec78d92d70b1e143ca40845282bf0064000803b00f209bc13b807b06be01240af85d705ba0a141da818d02ee17742f8931a876b0e8471a853b1e3e5abc11a8a1521462a8a11ad45d252615f49ee904e831b0e84360918e82bf02b42f540e1818a129a01dc04900760e8400c8341068a1684000835f0d1208d40988139263a06341fa83fd09fe13f452686771f7e172c345827d20420bc40168229052e296418e9201076a0f7c97a855307ce3b5c07083e11b8e057c6cd43e78d8219ec1f0d1fd258e323a1efc3a1179a4f0c35943b585e20e841da92f50aa6520476b85b501c10ed61d08bcd0c4a5204358418d803216841a082350262012401d83a1068a00041af868908be1194285852109f64e8c7df868b0d764adc13e8605072a06346828625084252046a790bf1abe3dec67c4235846a) (ReplayFast.packedGroup 6 0x448c8cc834c834b4f0c0ca81a523ee083e1948e6f00021a2434e85a102be0a447528676834b065400088b100921a240d2813726f22664bca933f2a7a573c729866f27ae091403f855d10b506960d281df8aba125c42584df08d2152c946852103be4e6cb8b41dfa81630b499f841301a20e541318b68834b47dc34e862d0b4201acaf28561073e4dd417385e328a223220d0c621043a1b3a0cac19118ce518a0c8d4112c8d06362ae884b1b9221a498941878aba532c42d417f908e0de20bdc69d02ef16847924149a61605220b8c5a70d3a18b439485d8800f5d140c280070ced05960f48a3e82bf099cbad415983de07a455a414390be2e9c61041299ada324208fd7371c9d03ee2ff864a81c31df45e040df880a04e475288408197275c3138a78817b3994841844b211902be0f780bc8003364c00040a18cfe49fa00dca311662006c55e4001924e000202dd5190f2100fe33e966c803707a4143400180360004024801906be00fc1d080cb00b63b5c050823f0c0a51f447980e1084203ec09480df015d0386302947d047e101407040df823e050c0ac867d248e037c419895d182505666c28a2d032a2aea0a1c9c1175a3144534867d1375047e6518c9f177e309c30a867d2ecd028608f8d891b2219f4050411f9dae047c6c583f9166d047e050867d0d9631445968c9f103a20ea070c52104760d0409c83110efa296414982ae819700fc00d804900320d7c71a80cb047e181402d80e1023e316c094cca901be306208fced70c0a38d408f8ca7182e037c62c411f9c6a1bba070c6051c6a328c6098c5501bf491c35b87910f0e5342065c01906be38d401f801b0092016c76b967f1c6a0282054cb2d2b8e327a050ced70746038492388270d6e1e4441987e70f0e257459a8ca7182e316446f944080b7006c065403f8002012473783290142016c01f937913324f5c1fa8403046e477201fc01b00320d7c06f80a91b1e34ec6c5859503ca00fc45040e199463634609966b166102a6024801906be028406f80e11c6a0ca4054801b025200fca53822b04ea047c2f481e70ad2328ca698c12807f012400c835f0142037c0708e3500361a2408d803e82532c3c69c8be72cd63202070ce350745037e00d953b00320d7c71a92ec81430ca4024823f052a1f04180944680b7012400c8329015239bc00d800106be0284070805b01be529c1158237048a09d408f8451040e17a2070c049065202a473780e1294e502c41883f52331038626f90b7065239bc00c835f0d1204c412640df814200641af80490002006c02d94a7048a39bc11b84512785016e1948e6f0d1204c409c835b0efa269c14d805a8143012400c83290152006c1af86891c6a0284a53822b04ea032c18480df1b1e15a46c540df8746047c2f481e701be048c01fd2b7007d037e53194d314f1032ea9d8f60815f329c60b88ad29a502a60ec942f03be0dea050c3290036000400c835f00920d1445880a9015e02846b140af823638d405081a5007e0e8a054d7c10e8653ec13e80df06f60de452d829900aa0c74764845e814354ec03c8a5b06f60e0430b948080b73a8460e403f904e00fc3f38d8d2fb2341a01fc821104e478c3f39243007652ac1f7937b1ddd00ee65188b518ed00960f48a408037042c00d80250b42000400c835f00921a2402d803f046e0914133833f0076229c43b86770a16057c345861301c100ee01f801900360094424824504ea016c0cb804906be00ec29685731162074c05086310c5e3abc36083a10bf10286012801906be00fc19f801b1092091401d852d116256dc0e9850b04ce016c00080490bba10ac2169199023205ec2b8858d03ce1b0471a881308e500ee00c803b007f006c012884900020d3401f9123133100fe012801b069a21240008019015200fc1378704807f006c012884901520d34196866f0002016c0cb85c30876012400c835f066a02848cf83cb08563c3c3ec863102a214b4757853d0a6a11fc36083a107ee109c7dd815501fa20f438c87210e261eb40948423007e4302050c01b004a2124054850b069a000402d804900320d7c0a180170cde21242d085db2a1614b4130863d085a115460a8bb100b205fc05080d68153006c1a68001003202a403c826f167a467a054c001004a006c2d0805b01522b7400c834d0b4202a4196832b06be0124057863108ca032c13e85d508c5032e0289201037102be33785a10bb6542c13582610c7a10b42fe8465252a4c3c54893490a1e3c34a5f8b1881530d34196832b02e221241cc802d00f202a202dc025003600040248e6f294e08dc122805b26f226641fa91dc80b71a24024801906be000400d80251cde529c11b8245256e5f9c133822b0b42016c2858a67085617742ef86130d1602bca40954302ca032c88a8d1681f729a44e090a3184d0096085801b000200641af8049004a03ec0ac850b02ee08dc12282670286057e81085dd1d42057a0bbc025000205642858019009203ec00d835f02ee050e309814282ef40841a6912327a1057e22a850682b300640008025009203ec1d088b10b86220c360815904e2099c0af863128d6093a0afd02106d50566024801906be006c01280fb0d820564309939707cd05662d0902102b2097c752850282b352d42ed40fb8002006c01288b1009200643448e6f0652)))) (q (q (ReplayFast.packedGroup 6 0x1200dc5871c850016024835f02f6001404c811b06820d7471a81a3074e02cc00d850f0835006e00d804902f60d7c002809902360d741d380b306820004344893d0aba1aeca65817f027a5ffc6419716803701240bd835f000a026408d835d074e02cc1a0801b000102ce024817b06be02cc04c835d031e001471a8001033a357c0c5971686bb0264138c345274d02661af817b000a02cc02489271c6a068c05480991f6606742968207294e15d413a8e4c813305ec1af8005124e02640d1ce3513ee28c450388b5145902664938005016601241af817b000202a46af80991cde529c2ba8237048a09d41388187034607a446782f51481068e71a8025248e209c35b83810f221f9c39d9381101605b45838b3114822c8c5968b0f21d63c640d18489293502660bd835f1abe02cc002892701310ae671a83a2813301240bd835f015238d40c580992e2e0002054caf514f231dc75c8c80800b00141a2811b016601241af817b274e02a410383e101960c2415c8d5e861326344fb89710a8a289a15cc1592c7d06761ae8d5e8197081c06540a9800a0d149d3813902620d0402480010d1202a443f884b0aba1dcc0ef885b0a420b54917803d04de4062054c6890002001435d8345274e04e4098834101660d7c0bd8049031e39bc794877d053617b457c8ea108a202a40c9c2b90b12278c9db418f82362bfc1bc8433013228b41b6867d004902661fe867d074607a45514005800a02620c5c1e7074502664938098816b0f842f48a33131a27dcbbb88b312e10266024835f02f602cc10380b50712341c59a8abf115a026478340b5840e19f448e8de4800b249c00080490d120014a05941310fe137c2ae81df0a424f7c85b847f031500160bd835f124e02cc0248005146626344eb89f7145a25c417a867d013247f4795836d04e2529a002c35f02f6357c00089270166012405a8e6f0652529c1b5800504ea148416a811f007902d634480010d76108c33e817b06be01240c9834d0cde5b7421340b3a9da4b643a480b3016a09f4060801504c50016493800106be0124344834d0d7608dc122827504e2064c737857506d63c7422885e905aa419c2c39111007a488c1e9949702fe54a41ce8a6b031e055c7728fd1201a403c07f819d0009064e1338275048a08dc000835f02f601242088193294617a4721858705be02ec1b541938cda141c87c911108260544793819313d217a430986c903ce0c22208c08d28d63c7422880d1082244440a785e8884f109c219caf514f231dc6498c2702de026477d4427804a491c1d183810ffe0eb46db442380920d7c0bd824b193e2544671852107fa0daca5344218cda4f2220dcd5f02b2492c1c0837b19f205b4b1594c9156910160f3962d27f6492a1fecabb03d235c455d8c510f56303a1dac3fb076a28521fdd017241a390a1fcc1d50da50ed60a8850f2e85032e0658af486bb0ed4012429d82da143c2968a151c9a079c0d5820b01820a74786835d19190fde72993c887cf2c1c5988b0f0fe62cb206fc6b721ea1e644058b288037006c6af40a9a94e0ca4737868901bd006e08d83a71c6a491c3ff802507020dec084818f1e361b54309801b0152200c8988b0707de2c3a012d461004a492a1c4cc8d0d6e491c3cc87ff16360e248ed43e387f6188a1e5c29d246e034406a863507950f7e424853c8077327c01d8c80876b0ed41d143cb9cfe1b5a1bccabf18b228cc1bc8ca6876b05641b6420f8bce083a1d9ce3507460e9e64f96af194631dc3f98c8087471adc925879910162b8c1c18ada8733221c43988eb11a623e43988946819729e463b80cb034d0e4e57a8ae3131a2b6c520873116450e26bbb815910150de660b87311ae90db64e08383136d0d76571877f15b50096012898c86130c2457a8ae315b629043d58b2286130c24683828718ed0c2618482871abd0c2653c8bbf184e324c04c830886b7500c0d690f2866b1594b70417b821605ea193c9f513b505ee493817a861305bc7754307b0363e2a182c4c50b190abe0d2823700021a2415742e78bfe0c1ca3542dd8bfe1884780813902621df42fa80490f1611f42b292e8855f17fc31081a10c9e19acb7887a882933c040a4425b9cde119c84f416583de0592070c87f01c1093e32b81e4849b16542e441958c2a571a0bdc1950d421a24000824f1cde0ca490f822b02f62d7c84f817104b60004344824f065239bc0ca817b213e05c45af88b10cb105ee0ca824f243e091411b96ed065239bc9e180010d120abc285817b02620c441828653049905ee157824f065200040ca921f046e4f0c7378245030e5bb411586a10d1253ec0bd825b98ce096c7b692e0855f093c1948001032a487c11b8049278639bc12281872dda3ca434482af02622be41888ea10d76194c3be85ed22d20ae627f82d507c50abe000824f032a487c11b93c31cde09140c396ed11620ca434494fb02f61962148c55d1dfa2d3c84f802b002e216a0efc18d03bd093e0248001275208ee34e862d0b42176c316869d00d64dd4368420fab0e1b420cacd93032906960008f01009205263c585650ac605220cac195000222c40d2850b10ee4f0c3b9823b1cde0ca4107836b22723ca414d8311060a093601e83e52906147c7cc8a108477142c3b98543275108d6028807e843b5e544cc813707ea) (ReplayFast.packedGroup 6 0x1172059c045289209e2048c17b045657d471a86e101221f6c96494411aad024671a80cd1aad00ee1a4834f048a0f7a012c01f000a0124b6881372b9a3d64bca823d000208fc1a4953d09a202cc80e801f000a3d64237401f800a0064002901d1b26007c0128005243e091411b8e6f030e00ec024817b000a007c90f8247191a38d419494352dda046ca76850f0122357c2f9815901bd00eeafa804902f6001400f8329286a487c12396ed023653b401d8091040e09140988325046e39bc65780250d1250ac070885b08fe1b1c2b1818906d601ec824403b800a007c90f82472dda091411b8e6f004a01243b9845105aa13fca388226804b064c002901d0d12007c002921f065250d4b76942b00760914123817b009238d408d8a5b074e0dec6af8381004900ee01d817b000a007c1949435243e091c02496ed046e046c1228e6f0d12114475082b50a02142ca76809128560f8420d8c8c8077007c19480052dda3ca4142921f286a046c123822b02f60124344818f285638d40a4803b019a1b8441c8b2d0eba47520c7c18f0327001400c418f8d12007c1948005243e091473782371d425bb4098877d0cee32bc794824702f60124a15836b0d7617b40c9401f800a007c00c414982ba219209ecf052109042e002901c819b202437087cd0fb616c432e859509ea34d2065c4bf0d9d02a64918955122622fc4a84099899e132c5434091840e068a00fc099000a02441a1832b065a007c0654091800a0a2400f80a9203a0242054c005069d007e04c832d065619d4002801f000a407434496b3015201240bd809902360e64195834302720014ba78393033a02d619582e4815305ec04c832b0cde001414483cb0152139c1a740a987c6365a04cc005203a02d40248099124e02a40a4811b000a50d40bd8049074e357c066824509a6296c90393c9040e143c2968a1502b20f9c73082f504e641a2066c17b000a046c066850f03a50336be0855d2e96032e09e804704fd02d604c8005286a05ec0248689124e02d408d974f026204e4070869905ba077c10380cb16360c24551818f19f102d64938099000a50d41a5901d2816504c26f8469048a104c22d804920ce081c1f2817b034a033405a4099815202644938005023605ec024901d1c6a355c0858d17074a2024a8d83ef23cd0266054813902620014a1a86890132480c34c84fb0a4619dc3be80c511ae58da04cc92701520014a1a8689034208ac11b8099009205ec08d839907265d3c10e819d8622067210ec03d04960db495e83a4834300141a3419d840e032c0ce8308815300141a58247045650d480e81a1012353b4123822b009205ec15780911c6a357c41387e701522a8c0f482b88343001410e409983420b9c04c421d82f6355c06381e507ca16544aa826482330e0c057410b93ee28c445f8a06807738d401d40a98b4628c2048c0a913ad01fe77a8f771da50016002807f068a0d04085835b00024f14002809100fe05ec1af8345274e04dc287811b009228541d385f303de357c2f98e3501bd02460008005021637740bd835f000a01fc09b80911c6a042c1a0811b00920e9c0bf840527cd042e085800500fe04dc1a2811b06be05ec08c850f274e074e6ab8cf92f06345a0d3ce350a1e28546af83a70be653fc67c4119800a01fc000804902325c5c2ae81a90842390a08cc001278a04620bfc3971a2d04660bd835f000a01fc09b811b009202441d38d5f1c6a0ecc0f393e707ce0e5ca308c4117cd0246138807f82160014024807f02fe024419495fa8123001403f804902fe07cc1af817b03a609d419f81190122069a0e9c00500fe01240bf81f300020d7c0bd834d0cea0cac1968335012255f470f8a150a5a143c72697e5053905fe03f8005000201240bf94a701660d320bfc00500fe00042ae8b4f109208dc122885a816715745a786750cde0fda03fc005016609140e9817b06be091c13a822b00fe05fc0d3c52d0a1e3aec50a417f82f60d7c002899907ca031e90d8d56816701240bd835f0002001403f94a7069a19bc1968091076a0fec6e5409186be0874237407f9b260d7c03f94a7048e024471a800510920914adb8181233209d411b822b0aea0ca4000868902f601240d3877d02fe0a3422f93cf0166031a146c001000a01fc42494a7048a56dc0c091990d12091c0bd835f0122069c0bf877d1c6a09d411b822b0aea0ca402483d3051a02ce0598757050a17a42d7418b9eca392a0bfc3292cd207f40bf839b1efe18cc214855f08f505fe19486890d761d5c0bf82990b0e264a048c005109201fca5382452b6e06048cc8275048e08dc11585750652000434486bb06be05ec10e899910ee0f941e9828d07ae5e1c01e80b302fe161c0dc85e9012228cc4fb8a2d0996124a059c3752a5217f203fc005109200041af804906f208dc123824504ea56dc03f80290166105c0c5803d0a5e3a4a0c5c18b08ca161c22f84391db603540de4379800a2124000835f00920d34337832d00e201a4adb81b32b9e011400b801b0b3a266423284351f790dae1b58d5e86db27dc518912714590dae01e85312b16474c8e341a78a5e069a1aec2632fc24fda002c10b0009069e01e840f1fc605748d241a38612275a0cec3a5040e2a8c0c7c159034d062e619858c81673a84a1884ac813319ac3d440059b26)) (q (ReplayFast.packedGroup 6 0x180c3cf437f84565d721bcc1e31f250dd633d86b72a223d821b6d251244d0d5e34a83572d86497a1b5c321070e582a1afc1250a221094189c76d0f8e0c4a0c1c18306bd0d6e73b865e8307060c7898cca862f180499e431386721984a8b430183d25e6a176c6212a45060e1768ccd0b5600f4669979f060230ac189835b199e0c5c11793370306184ca75431785da33342d5803d19a65e7c1808c2b06260d6c667831715f90d6e1c2868108f10c5e2d5803d19a60c0461583130c163c845e2861321624f54115883310761e043cc94d0862731844e1830118560c8c17685ab007a334cbcf8681199a0c4c66786151d6a08bc1b08afd269e4eea189c317045e0c4a18bc30118560c8c972876b0eee0c5a189c31315f90c5e17685ab007a334cbcf8361062e574ca819033178a03d41c092792d210c062d5803d19a60dac63083010bfe2f141c3835b15fa08bc4a5435b98c6251479043018b5600f4669836b18c20bb46668ccf0c2a0a2c57e830105da33342d5803d19a618543e0822b06b50dae2d5803d19a60bb4666821b19a20d84bce8ccf10ba08ac1178afd06021f02176c2ed13850d7e0008b6285db0d7c66582ed007a334c33e861328f63184923883327aa2f121afc36b19a2265457e835f199e2f141768613000251ec5b18c612b8e1ffc3b694e5045616642dd860d00020dac668869b247a556483189df0dee097c4ca8b63178a1a1417689072c6a21e465c8a7f081a4484ab495cf005a04542e6436b978a19ec00093a7103e2d8a1afc61f05db270c0db8ccb05da334c2d0800116c651ec81d8c61242a1e24ad98bc50c0a333ca8f8afc86b742c45e242ed883e00f20dbd03f23d901a6336923d0cda3c0c80b835b09c219d4338868709f21494ab397c30bb24cf4176866d1e06405c33a86872f86081c27184df036e01a40e8941f185e00f42f3944686b7516c27c92388077004401d434f933a06e2099ca77026607ac64b401fa826140c28484e3003d0d369b7850686973a1c74685391cb90d260008362868f500c339936686030a543028301061655d43399446868708bc9b941c7838e10c21a0c68112850cfe0ea81d711b10cd680b86491e1618ea0b3ce4d02ce0cd473581631ca10cd60b38b851c890cb69bf857086572adc50642a985525f0a14ec1b9053a06da192c0130b3d0c46170924086133e1473481571fa90b9e21b843501863e9a172cf311c6e110479742dd80ba018c74242d5a6be51b436740e181c242e215ccaf124da2c9215ac02700260942157c99f130218544b642a98982163204cca8101322aca0a3c147201d0a760e897e485071d2496c94ed05050a6e2a98b4f1fc10a5e0f48a9c852319fc3408b7c851b3c9c24f4289845e589a13ccab70b0909ce769981b054e3e52138cb811d51099694c81f284b72e04632424f826a4a54283424b881e30ba0f2c22f03c9091e40a85da83cb19f40f240c7814e031a122cc5d1f7108760559443043a06d211fc0dd0e7d08f610d86a100020d8c70892b6846f06041bf41e5904e3cfc0f24235a5360f0a113c43109824f82065cfeb0195087608495308437591c085850b2476086c28e961510221a9434889ae843755e4a79420fa44e5704a6141a7834e48420efc1dd16e9074e8c085c721bd069e14d8a74834b014c99c813a821705fc115810a82ef0cbc0bb41a38d0e137c42591de83434a5c918419d90321464803419380022e4a0c8c0011685063e33d94f30cae23ea0c3c297045105fe9d38131030e05fc9d3923f0236591c285939c831300045c7418780024e9c0c88853247e2df44cd85170ca905fe000817bab563d820bbc5a9245d05c680586ac82b300042e941498002086a09cc45b27c504ce1d58cc2803b013400e4131ac923d82096d36715f61202085c24f1ec1040e451925681c339cc22090ba81bf400c24686132e7903363388be50a0d031e009813500d102d60ff8956816727bc28f8caa801708440058e408153145c5aa40959d7a056c80a4091839a1e3202acc2f08be00f2024c8d10445006e04a8102800f18d431980d6800b2fd434b8d5a80030004afa80050002006c1948e6f0d12012402a931f0266001c344801b000a000434e8329009239bc02a931f0cee04b409b84e900360ca4002868902e10156493817b000a000434e8049012202a402a850f00360ca434485a10c5a19dca1184d71a2e355ca8a8cf880ab001434e80a92f8253ec00d8e6f0d4e1574a0094cb1e6a00b48cc807b2e2e015407c892e8153006c1948e6f000a42dc09892e68123006c19480490122001434480010d3a53ec0bb40918d12001400d8e6f0652000402481390262194c14d8f2880930014000801b2dda057ca53401f80d208d4ae7401b80020014024823a800b22c40024019a70e1b52002c0050032042c00f801b06520014a1a921f2dda05ec123811b16be012412d8d93074e05fc71a90eb1abe0bd4370875d2c520aa2038d6ad2fe500ee05d807c804b52f401e401b800a0064344942b124e006c012817b009200ec08d95f5034d00ee4938025000a05ec1a7822b2bea355c67c8d1707de031a00dc0050032007c00282910d121aec302803b025a04cc08d8601004a05ec0248091068e19d433786730656083c038835d016606d400d8e432406157c05a80a91d5e18d42fe856b0c3a) (q (ReplayFast.packedGroup 6 0x40ea8b7a859300045058b87286e142c25984f3045e2c420eac1d5059230fa263c4c71415134617a97d505161e4485344c78976351c80e8361098e13446a18d470d3234f46428beb064213c4269815710da0e04b0544f18966133c6a3869909cf528c80744d1898e351c6a1836109a20fec269c4b31a7a321426781ef212d134626384b31a8634f42678eb6898f27146a344bf9f22351a25acb9916425d546b744b38966351c25a8d44897700045c344b5896a12ec34c86af190a00045c3869929e23434505869906be34f225dc4b5000227845b244b5ac72060a259d6551ec10c4e092831285470a8c15282a71bfd0a8e6f582a31bd9102e4a6840b054a42aa1a2d5f1027d09eebde83452c61075668d832306ca086c690836128f6347475a86dd04562c2c18597612876075480e92a104f500960968024889b11340c14499893206d40dc8109074d04b646184b310224ee409644b38dca04b6096893a89630bd41f0436b824a0daa256c1251a1d129e9e789a2893b500c14a833106fa0e7423a449782363f4a155c123132d04b6000868305561aea063c67109c6137c2708293025a031c016449580022d5a249d54117e1123622f81828913004453d4309af562e2215bc2b706f903be96580ef00f9062e0c58308852700ac30285a905261222104d01b041112262fb92ef0bf511f6016901b0275040e08194e688e7146c2679286888f257c2238a5d024a290a226c7f72d261132138c271086110a63de92ba883b01f40258506883752f40c143f988e65e42188c56107f25c9a171c2e306210fee19f941e82cb05944ad897b03da261a0b2c16514de28ea02bc05702910f2e09294ce871b133433f942723fa1ba41e54363864220ac42b42f7ae0e469a0c7c599031d07e692388330f22209c3bd83872a4a0ec417b81f8868754041a143078f4e1092177c3d5060d0b2e0888150800b3db4002424b80f63fb2121c861050a47520fcc32127aa1d7ca8492310972070c40640df8dd21eec3ed8f1507d6164c06f41c186161d2c1218f66837b055c80741a38d36180432d8428831f1a6c37b85bc831b46c440541398d4a204440b87590dd203e68ea81c12b8d033e6ca815701973f1c2258fc081030fac0c74025a9361fb43ff87eb23c618544ae940f222e53541c68642803300642ae806a80335c5c77e855d003200940fe81a927921534336841b01961072012c01900021574ba58c110aba02043368549279e006401280012e96033c1b1813f074e148406cd4710305020600c8001034604fa012c80f07f5006e4c68acd024a2c3a00cc01b0032157436a86d30cda4f240e88efd000d006600d855d0da619b49e481d90daa15242f893cf11b2000400c80f9019e03640fe80f501e20d8c012843b294a00f47698fb11f2e3e8c7248f5f1f6a3ebc04084ab05960734384403d9342042c429401b803203e42ae801b018207f42c480f508fa203c29394ad007a0634125401b83aa033c77e855d00361cbc17784bf09120e7a00dc1d501f2033c353866d27921cdc0de80d505d6080c246855d019e53d40008363050215742c494f50002033c1b186a70cda15249e78139003506f62ae86a70cda4f240678efd037a035a07cc0cf1dfa03e40fc946903aa1ef424986a72e8a080a249c1d5019e157425f84898a82080a0fcc0f90aba1b4c36a866d05c6152425f81f88033033c2ae8607091203e4b5a887100311226067855d091215342a4866d0da61cdc9ae44898aba122406786d50d4e19b49e4873710c112360d58cc4837b0354c0481850379122677e855d097e18d4757818d0b3617940fc858901ea11f440785271189121e4e48a4488fb0004067868e83f33bf42ae89530e5e4c4c9e440cf9dfa1574067971703f2498410080d70c6a1b52067d71701a6157406781ff08fa2dda240d3f3066d11ee9918d5688eb001c6e644738f4e1f7a237c681101111b62cd949c88d31e84a9944678d363c0a086c527286d014e20094090a42014c086446588ca12c425c91ae88cb46ac25991ba88af0fa40c144538742060c3608842877f0efc1a44451a63a044c8ce444983aa08147e489b8819b554c20397890199111e0918121168106c681697290361110e0f197ca886701141a741ada05a0d3a026c04d021206b409d44298b3216e49d694b6884f015c20985252ee10946015801704a1039607293ec88474f2c74840879d3a021c840442184563ad220fd5cb274d1076757841b8aba1a9c17786d2882b14b42878e2a882343a48e585c723650666225818282eb2e842b340ff81fe066438a8174815b004c198940301590fde083804707ed10161908e3d10ad0ff6800849c821b04fc09d810d0a010fee000813e87ef00040a0408580ba070c25580850dea4bea077c0ef03690f9e34c94f526e21b421f1cdbf0d750f8634b83870c2a49f21efc18524e9082e19f820a87af0ebc3ca864487a70bd4a8e42ad8d3614ba099c13305590f2e1c086d30da2154c3099255075a19121e3ce7729c90ed64d989ab099a26d21d9c9f9146a133451443a789fe54c2031c2cd054e020403184a90ec6132c20e425da00a403a110c25d0442511a148c67d05210e9613393a6860f13e420a4273878e09cc18343a3802a5d1a1ccc00117210e5e350821b06c50e4e60b821b18190e2629a8566870b) (ReplayFast.packedGroup 6 0x27404f86850d0e00c4166932d07560f1417e839307021d9c19086f525a64e3c0398003006600dc12c833b0d2e1dac3bb835925fa37546d88ddf276604fc13d821d2ee100c61a286791bee4cb46eb834507560f14334803100e61be437d87690f860bf4445871f016e37f46fc84d51d561b342b98bcc80631a143438689005e00cc01b8031006a36d46fa8da51bd2050409f804d04f6226c44e414d868a367433c8157013a027c34286830426099c1d583bb07260bec14f814d1be60b3c17e87670dea42f4039803305a105363428689059a0bf43b386f525a64e3c85e8073000600cc16c8db31b760ad41a9814d1b5d0bee1a2867905fe1d9c37a92d3217a01cc001803305a20b646dd835302a636ba16cc6870d1204fc99081af1b3e095c6d542d18d0e1a246d2820d1b69099e341834904270d1404f8280823b084403086850d061a1c344811d16e6505c487411d8d061a1c23a8125023a15420abc1571b3908360d7813e82af38a44c880e7813e0e5a04ec3451c16366433c809f1be2027423d40ab8d0e1a2409f409d81561bcc37f86f100ba0d1404e8db902ae37149598e0505b214f40f08e0c813b0d1434286870d124ecc09f819701ce36a40188825013a381c241943881cf1a1c344813f068a57bc0d781071bb2056c6e240ab868a1a14343868901ce381c106938f217a01cc6f68da9006636e4701827b276604fc0559438841b0d140738e070d0a1a1c35c843b088a103c7048a931d45027e04f8e2881cb0d147078def0542380204fc09f23ae03941a28d9d0cf2027c7078def1c02083421d839928b238ba106c34501ca36746f78679271e1bc496a83451c1e37bc1098e0081cb027c33386b923ae4cd42fb409f9b3a0d1407283bf0b861ae4714809f1c5e17547109351091a3844133846e813f199c3328613013e1762072c3bf1b3a03942ea8e291c5e027e04f8def04ce384204fc63f05a21a14343820d0876112c70e840f1526120c04f8dac841b00d434186890c7e2e3c16886850d0e0bec11794171b1103966ce825f077e170c34286891c4254349a8848d258a37bc01a820d0de21e8c1e78e230be20394700448da6a21232237c2c71bde4a7c01a820d1c464c143df43bf868a383a151c345054636a46d182a11b4d0e5e1a2827c864b1a1434186870d1228541cb8c66851b14bc71541c983061a1434386b91c52367421e8e1d081e0c940e4804b05190d167088277077e11ec34386b90d12379c6ce846f02c237441f181d9068911ee343868308eb505c50a4345820e0d121dfce110d060efa20ac6830d0e1052237c15b04ee36721ccce291b3a060c9a8932f089638721a3d52b29662462186d2470d6e20cc298424d8cfa1adc3ba924710661de43498595100a4f5442b8387280a492ca9281010c3618640aa852c839f1854349882724fe58547b7956f0fde1ffc0e7824d0c860b6429942c5824a156a145c61505150a56340966d0259092643c87e108e5090619792a6814f09249d34089852a181404482c513ba0c3412080a7068e023c24e40a7852a181404482c504822774186808b0731022604480a3014e12741ccc18102fa11d207cc47b0732199495b846f01f21a7427780050ad604c4baa88bf160915ae33296b288df11bc277c601272511be34c846f00325b8c34e8d5b0d162fd44638d5681f31a6468b856d09de181c000868b0ad631ec9d3822b0d4a204440b87590dd20dd456280f9171d15b6277866b2e9913be237801900021a644e8869d0d1611ec6ad96e317062f9c9198d2e88f71a2c7b0446f88de15b4000869913a24efa237c46f0aea11ec34c8bf488f70e6434c856d1a2e15ec34c83212bda2852237c3990d3215b4b71847b1a2e15ec27787cd08dd15ee67c83e507de48e46ab447b8d325b8c1cc869d1ab61a2c5fa88c708f50e6634c83988aeb19ac33694230d8e4fe22b6c6990a1d0126024835c894f129c36d440b929a102c7848f22837b3f1c0de8eb68ad715ac30088f70ad50a3e1e283c3051e4eba2b5c21b026115a600281d383a6464a2b2d36300090e9e1d38be8800b00045c6849315622fc419084931ab6001476a924f09da5aca298d3d50ebe12e41c383210f321dd437683af0762539491880e9038614c2249c5651aa600045c68493162d159600085651719159e6a589331a8200646ae875f070e22449ea84b9075e03a40e182d101711596340933317e1158e137818e8abb5e447a4880a8ab7493c330942483f3237ca72412d825a07e2006c12d0019154609686d88a8b04b439e4543825a54ba2a0c12d0e0514f609687b68a7704b43a740b9825a02e2299c12d1eb914c6096880c8a5b04b48714513825a1b7a286c12d0f3514266148c448a0b395c50a44f7ab5e2daa121c4cd291e1b849d386130eba08ac12144f587ba4e0a279c55517d913c635e93c503a9134e11788af29c907ae26981eb03d23242269c9cd03da28620edc1db03ba2362188c6291d964c04188930a89a307a454d44c78dd6351a0eac1d500022e6425984c71a3e0fb45ff8321143a0b2628a95ec83ab07542638ab100020b2456482f5000212cc33e8683256e5adc5b842c99a8e0b2458884b307da58f46a342c980022dec2688b0a83ab131c55884b30002075463e8b5915da0fb411792570fea1dd4a728bb683ab16ac6a382c90d32))))) (q (q (q (ReplayFast.packedGroup 6 0xec2018c031141501761f6818280874ccc5db4031810a000404d8183006201740bf80530085017604f805d012e00c4b2a809d15522a3c28b80b6813b027c04e8031013612ccade925b17c1027e0188001149202a45bd4097821600c60188c8517d6033c54d81e90136060c042809f2cea12cc000925b070e025a067ca9b03d2027c04d84b301ca496c06780e797f6181c5ff40e58136060c0428527096600045a28f8d0b11033e04d84b31536496c54d81210156079456b40ab80065aca04fc09b096600040188aad19262e6c92d8c008137027c6a280ab01360484b2a851f0bc208ac0bf40b79cee178204dc001013e2e6cb2a851f01361a8a055c09f155a5954000851f1daa292204fca9b013e12ec0558beb24b612fa055c0ab0062134464240ab89760214291805d000204fc2858d0d06261c8c0b4816b028a01b45f5832120560f940674097a5222e5a042c001010a025c303809f015629245c48b9503da19f42788d4729a62d12055c09f010a025c30380ab0d7a13c434c84b31552359450d8bfb0a364aac43c40ab95362fac01881eb1a8e027c92d838f1f05028e126830c813f00c44e6809d80622edc53980012fb62d6204bc0850062025c6488c93008600c40008b5914e63b0463d846d274e060c1158519295e2eda04bc0971a79026e6d08822812f3514021808505da351c2cd809708da060cbe888190fca552c28c8a9b18da33c204bc08505da351c3468097013653a4547409b85da00046d08ec11a46493204bc001149207b46d0808500862d1417694d31a8d02166a18031190a00045c38085012e2a6c34081ed0136351c25984cf013a3514a8290f481371a040f6829515322e9204bc085143200045c48aa70d02048490b8308810b00c40008085013e025c6488b891ad2026c6b28a1901460c0204dc0970136027c6b48031192200045c4829503a9025e042809f013612ec01880972b0a04844e640978d0207b4931926907020e1c6a384b31a8623642678096813f02145fc8001168a00c45db8bff03da1a0404f8bfb249a209c4be961507020c6c56b8791278e0edc18f82f10901027e34096b512fa2b5a04dc08501362ffc7b58d74813700c404d8c931ed62eda04dc0011b42026c04f83871ed649346b540a3ad6a0bd458f409f800236845fc8c0112fa042c56b96b517f5026e259809b17f230040f6809d899e146477b409b8966351c04e832101363dac6b88d6b03da133c3d982f105ea2c8c0f887c10842356a04ec00117362e2434886a503da133c0ce409b86b6026c3c8876d078d026e6b581ed2d6a202c591408594be0004524803114e62aac14a8aab000229240188a730d022a9c25984cf2ae225a2041c50b0ab501ee00191ea80bb04840928a8e80630174018407381f2479202ecbeb008600041ad8b868087042c69f40319a8a50dc0188523097601065f58d0d2bfa282a01ec3ed059100c6018818300022e1c5f58d3d1536282c124893f1a8500c6a1b8525097634342858a9b27e2282a00dcd3f0c0e350a004c10b1911000e00d83450d061a1c35c864f0006026c71780311c1d000e01e8e2b0006384413a800308b2116c21d801b1c5e000c7108e1d1bde09bc0048dfa807b1a0c343828c803b01ec0b5401b8006384413a8073000600f41a286b908b6007402e86830d0e1a247078def0082006c07285f1054e126c0228dac808301cc001803d068a1ae400e86831c22116c22c826f1bf6388470e83cd008201747148def0d0e1a244d0843b058252a42f8811d090a388a01ec01d09da38aa00ec01d1c56384401e868900061a1ca4c810900e60fdc137834508b2116c70e8e0f1bde38a46fd8dd11ba6388402180ed059a08441e684a90e1501ee1898722803b142c0398003068a1a0c34386b90d1200741638083027e0d3c03d850f21d607dc151853f0b11020e35c8345003a0b1c3418687010643aa00ec50b00e61a0c34386b90d120f8c00e93e681070d146d98db9054e3b4a039c07300ba000c34186870d1206b44d080ab007901ce0c1805d1c22000c03683450d0a199c34186870d721a2407a8275259601f401d902d00960b1c01e801b13420a8c37185f103a21244250815d0392386a02ec687282d00f635c83e2806f20f438b8784806b038c29d400380060d14bb440318c7e38a2001cd9d0062000c34186871bce058423a40038062084c00183451b3a19e40ab809d013e1a0c343868901ce00d46fb8de11b7a515c0838dcf0ff60d441aa815b142a265c1928ec4806b1a1434386b90d1218fc6f383e31bf638bc09f945704f65a0cb7381070566028c6e88e0129ae056c0428e171d5638b2018ce290426055c0c1809f068a199c33286870d721a2401a85db0bbe10b420a827d006e0f8c09f968303ee07f43978030806f1a1434186870d120d240ff803c806b0274001863f04260d146ce867902ae027c13e86870d721a246fd8e2f006a1bc485e80731b5a00cc10683e2806b0b3402e80351c5a12ac29e80830a1a385c6e981cd021e374201ad29d0d72075c9a984c51c2e00c41f1803300e61be43b481d7059a1a1434186870d120d2401e83ab03f60be429f829f1c020ad410a92f904ae3742018c3450d0a1a0c34386b90d1204fc13d81af2d060b0c17483030691000e1a2809f050205343418689171e0d146ce867902ae) (ReplayFast.packedGroup 6 0x1a64369805501bf4b5c2c64007867e001a065c699009204a41b8827d23d24902063cc2f0305026e0658e4e80931a64000815c8087149c0c18017007b4d5461740098012031a012c22f068500260008b5700863224004891f15d5002602481830012321c2678043191200045ab802518e219f4a0e855910120bc411587e50c2229c423989ca8013272c0048049030600045ab804319122ed4190809b000a119c01e8c7a81372ed40008b57004a31c4021809b191101260008b57004a31c40218c8900120124b3a8005176a026eafb807b15d50126643802518e20d9c63d800116ae4ad44e54025892a00240248c8700863224478809b2cea149c0028f91176a48f464795f70cda009445f83e5117a31ea04dc1830086322433e809a8093010c644867d00022d5c02481830137026c37040498092323c0218c8900022d5c0048f910a4a037a024c4950086322433e86e10136060c02480df98f60fbc1e589ca81371f6c04d80df0c0a2baa024c043191258543ef84cd001214940ce8bb52b0a046ca09801b1396058c9054043803e31ec0008b572c1a012200fc6012711002664689cb00123224000804316ad0026ac086a1047a31c40048c7b2d5e2482004c6a10012007a021c0432b024e9c11593991a2631ea063c10b1915007e64686a9031a2042004c00911ea142c28f851d0306321c66b8c8900022d5c09b80c7173a091400f829307be307a09bcaeb0a3e060c47a851d190e335cbaa8c88803f0d94285801f01562baa00fc009053e5d545ab8137003d067629286811ef63e445da8c8f2b0a54b45e3418d80021e9c5ab417facea0012029c0190035012691c83e5299d0026a0b8a710012014c643851d0091014e53880490a3e4e9c0c1800100a501260008ec716ad000e001804880af000c02b417180065f8a0b5c00308d105a600182a882bb000c0e34159800621020abc0032f4d053600188ec8293000c0a44145800648aa09cc003038904a600197c2823b000c0ac410f80063efa083c0030f4103e6001847081db000cb6040e9800643ea073c003210d03860018222819f000ca3940b3800619da054c3a10d8215a2053cad517dd028e5c881211545020600186ba80873c4c02181830102010c11e80b32b2d010e0218bee813f000ca93814880871a440c194832901010600186bb03fe1262018c601042e2b9200dc01b006234f404f804103061324021836122c900c6505803100860d8466e809f09065fe405a81ff098e1af4235804103be08d40c093fd276250dc2288523043206b40c18e57074e4eccaf794571da2089c17283e9220203841528b0a813f010c8088cf0808300045c38043013e05c4020409f80022e1c021801b286e149469f8a0b1a1a0a245588b1080373214000801b170d021634080a28037033c35e80a7053e02142b980e9003602a404f80e6803703b4074801b141602140f780cf00860c8434a838701ca1f2411582531a7e05c40c740ed81d2006c04280a70d022fec073956104862f5a074ca0b010a07bc05380cf051208bc0728be12f0e06345ff401b941602140f780a7019e006c144822f01ca2f840538a0b003602140f780cf045e0394bc380ec8037282c04281ef014e0a7c06780e9070e22443c791e30926257400d40e9941602140f780a7019e039c5fe8615050d021605380cf008603a4083808517f2039c291932517fa03e430a87fd050e478c0f396fd222d021608380e9014e033c021810f023a148c042849710ad04766b28d670c0e12c46b4410f819e029c08380e9021e35943038d691cee0f4a087c4670085041e07481070c0e34fa083c043023a041cb3a81830252043c5f04129820e282c07480a7019e0e1c09496350eda1e441d782f5003504a60218d1b264a068c7e74107814e033c0838d1f1a3a12c45f0411d819e02a45fc4107820e2faa087ca0b024a14542ad4107941603a406796350ed61db48f1879127aa159c30a801a81f3039c0ca8bfc81d3029c0678a0b008608bc07481070216043c08e94cd0306149c07c80ec823b029c0678d1f05163472087c10b020e010c053822f019e282cb3a8183299a347c1e98be08217000ca1541078086029c11780cf0a4603e40218523264a48f45fe866d0b2a5fbc280811b07ca580419e40f9810a539a076c0a7019e2ffc1458bfc81d3029c11780cf01d235a41e98bf881d3029c505822f2c4e5e1c68740e586420e1c3b740cf9e26010c6a384f11a7d02a619083870152033c4fe87a70ef21e44419940524620ebc1d8875f059a155c2bb852d2ada03f43e740cf870e02de340956a81530e1c4a08d0f143258d4092876b0eda10148f1879127aa1d7c1d783b105b6070c25c80e90171027e34083ab1a8e027ca3082951a4604a495a89b0813f2b5c585898506d62c7a021c0032856010a04ec003256d010e6a280010086027405584b4813b35144a7809f1a8a000404e84b301522d640558ac905ea595432384cb047a2dc2054cd45013e5d54053c0ab1621027e69f8043800202746a2867b013e010c5ac409f813e029c9d3822b06ea3512053c0011689027e6a28601014e5df4b5a80010d22505c9d3822b0472027c09c865f1591027e0188d45274e08ac5cc94af0a160bda04ecf131a7e086c6a2409b87d6495a04bc4cb030502161c3876b0eda478c3c8875f16a6)) (q (ReplayFast.packedGroup 6 0x6361218e8e82f719cc33785db0986232a0b3c185003504c60e895ba81bf41648e48539237d036e84a90910a724092058c2210c810106789804081471b3c369861307020f5a022c2a123f901060c680df01460114117804129c9026e0c28169049e061404d824115ce56da051c0ab0261026e1088213042d017e80d818502d2085c120824f0426477202ec25922bd014e0c2821a809f0424add4041ad12037a003c007000201040c6958502f50116000817a800f49241b080010082001c357866b1f6e04fc66c97f92646042402f4007821a4924001947b06c200040208573008a065c0ff846b035a4afc9fe97f9000e0ea4228930700be103c9d781812762072c252830505ba013c7d6906f1d063f9c768915921fe57bc0df80db0135013e000804f0282515caf78015005e5f8486e80531cfa108c7398e37054a1fe2029c23520e2538c7f4404f9c9208d47d74045a4920d840008041008704fc7db4041927e010400080a3035e111c001947b12da0d8402182af133e01141c093bb12ea4cf41e082f10c861ffc3f6876d009e1804429404fa936539c02e8b78808b010400080a3008a06bca3d896d0086267c0018981055e1a4c223836104021b0c41b86e90c860bc43d282532d21011602080a3008a0d84a3d8003000226044b6869327de0f241e182af133e0bc41c092850d85011602080a3000206ba021c0010082028c08681ae808307fc2c6811b03fe06cc05596ff01460774000804327fa0f14147836104ee03cc91d84c10a5e117c02091a28087046c0ff81b3008607140ec80ab2dfe02740228167038e000405189d10aa605b4297804f00a606748fc404f808a046c0d9804f0722110c06184c12346117a027c04525124b8c05882eb009e09f20e3c1ff0366010c0ec80ab2dfe0ee40e3809d0089010e00080ab2dfe0d84a1b810d2ff2001c81680b12346010a051c25d24920004051425d84ba163213dcebd1d62397a12ec1e104b9099e84b908f044e39b212ec11b04ce09ec81696ff04b909ee08d92490bd20712133c52124760972051c1c503fe028a12ed2490002028c0e24259a2c614e48214257800202144cb425186c240ca126c1690a0509260008b5a8487089c8b2423d8a5e0ab4933423983ae46f211bc16901ed01d621d8074830710f40c142358882060a113c4450305088e28a81828443133c0c1421f8a6a15c210ec53509d1006e2a5801a8437153400d42178a9e006a10ac4770035084e23f801a830b061400d421189ca006a106c21f0441082e00183fa816b000c105405f815602d2006c05f001907c6b94850683d70fac0c140bd817a060a0f4c45d087e060a0efd7290a0e14aa070c0e106b90756264818283930cc411b40df81be355a051c0df0145071e06f8504838b037c50a41af81be26820cec0df2cc1063606f8bf482f7037c5c841319636037e06f8f13026105ce5a7801a82d3137c00d4163a816006a08fc34d0165037e05580de81ef152400d40eba502006a06fc5ab000205ec2c08f6b014d001ea1b8183249207fc02081ad000d033e3759318819746a4257846481370b5c2a24067a48e1adc41f87910f0e237a031d26f003500f617a838c803345548a785392081001e2c685230876000c00c94d9185e0004355921526aa13041ed93b3013617a44cb816902ba001c4c08447007a03dc1c38361139100f60f18753268d006621d92f9005200f2003c3292d424eccb5281b280073e4429381830032001c6178019247202ac7c885270006001c031935f0abe4d54000921504a2032c46440638006001c00c8f910a4e060c617935f203a09acbad40078006157c2b08f910a4e00ec00382e318a5001e0038f910a4e4074001935f04de5d6a003cf910a4e407413a902d0032060c0678063000e3e4429180ab0a4e060c5818019160a0fa42e08d1080c7018c00c91a080c73e4429180ab0a4e060c00c902d203a09d406780030b0e019c00380df225e407413a902d03063d1c864919b01d64074137909321c209740df806281bf2c0c21e8f4b219a44cc2458747042209bc87240cf814a033c21e8f4b219a0a9c89940cfa25e3d1c15390c8814b44dc86882a71e9d019e84b908b087a423a00ccf910a4e001c2918317081d001e0558007018200641c280cf00323e4429381830156180c251849b0e9238fa00cc0071f22148c29380030b0e157c0c18001003206b4617935f0c72012200ccf910006161c00084990101001e7c885230a4e05cc00185870abe158400080d7000e006424c933c8033180c05240079f22000429180070a4e05cc00185610abe035c05590930c06161c0c1801900ce38fc24d4067827e0f94247811f0bd2214c4ba8901132d0066816807707e6128a003cf910006161c29381830a4602ac34c8607000e123c80e86af2126006413a93a68033000409f811f0bd2267c4ba89970b2e556c4e440078c1a3e440018527030602ac03389170e924d7c6174003800648e4001901d1f221a6430386d3015616346419209074a09f42db808080073e44b9686990da6148c293901d000618a47be94ad0622103c02a803b2692037a001c6990da63e44293852301560064003858d1906482409b9709000504de5b4827d05de0522003cf9129ea148c00081370b1a07f4b418006826f3e4434c8527026e5c2416a4137a03a) (q (ReplayFast.packedGroup 6 0x56c0d68e9683c7001c5bc867f0b1a079c9258008839301040039165132e2de4041822304221aac35e83a12d3a0f748cb81c90b1a4d2439782eb03fe04a4b2681e283ff001c35e83dd301610dc0f1c4110009072600383a107ba5a740f1858706f207fc0e496848423010435e91870b122d84b4381fe8107010435e8527247a19bc041858916c2462c0ffc00707420f7419641ed859a2aba0a3c00706550296052814683cb08846744195a6ae0872098c007053a3f7202fc00700bd02c6b499150807f00fc5c98131039e052c02080031712265cad38b8f0082000c5c4869904424fac05787e307021ba436886130082000c0588b88829758e40204131807e4f145c9403f8082079409885230c12010400381310a4607942338c6900122e3c0028b8b007e2d0a098c1e50262001c5c4800903da06543038b8b02962d0a0cac00700122e245c795a52b4e16143ef87e32c2a1ba45c584072ac224a40028195158d07ee003980903ae087a0f2c1fb0262079400380410a46164416f80f50899079609881e483f70104098846703cb001c5c495a716de075413c87e90f32001c004952b1685073e00380088263001c0048191026200045c481cf0aa652920e7c3d9132d07067e980408263010429297f10aa61554075824d02da046c1a340838082001c293967504960b7a00bd343242a10c400b83db244204c407b407397be27ec003804118f600045bc925b10f234643b6869900063e44687850b0849006668a93c51a31001e020836100820a4ca1b850b03f60b1404181fb04a2038c03982930d020eac0028a1712ce21640938007141e07940e7400780820a4c0fd800700e6259c09386af0cd6000400c813f03820ffc4c182831f5227ba0fdc01913f600640398a8d00320004039813f052604847db4197a04e3de2071d01d008101ce02086eb0082020c0cb80e300e602740f38293286e142c1fc8cfa832f038c03981ff1aa1038e00c807303fe0a4c0718d0f17da57f450640e380823f3c3aa808301c601cc0ff809d03f650dc28582110aa6065a108c04104fe038c0398fcf010607fc04e81fb286e142c10c819722c61a4c10842198082038c03981ff09e6086213fc0411f9e020c071807303fe02740fd94370a161a540cb85530aaa08660c295e90035065e0f3857f287e1f741c091e3222e065c8b18211899a33d20cbc211071206141bd8675042d020e00c893f1a2a24fc0418a12821b0c8c1908bae8107010414981250105038e02092671f9e24fc149800501c604344d78fd917450436190810d2b8a285a086c681248e57f441989bf232a284a071c68b00320a4c3408d151a322f7c61e838b08f101d6a498d1880e7001c039943b013a5fe44ab407387920c2c02082a10302061400c807303b23f3c086809d032e00041d5843300ea395c10c945704fd01d61c482871d1a41d47f780e300ea1d0451e42a187860f241708041203a4b8a14fc9a300090a4e49f800100322de404e8b6f05260f941f7923917150a4e0208001171e51ec00280410002001c0868b89013a2dbc2668361203a2e4ca078f1317150946a3d8040800f010400c9437000e14aa10cc001003257520d2c4ad1711040e2aa8a9c803301041b0804115620062067cfcf0081006600c80cf127e2c62067c019008250dc2929249040a2c4a00cc041286e069427f80190a4a086492480cf127e040c2038fb7052609445c484f722c90946090825085272e3c0908aa08207033c020893f286e149410c81a509fe0f9400c92491f6e040c1288121040a2e22128ca9d040b08848b24103840a2ae4530810314a108160908b8e819f01040d280cf080e50dc2928219132e0f944808a0e82df009c15a827e819f0104a1b8525003206949248293244a482406786eb04a20c9c4b38041034a50dc904801924920814a3d9267137219bc1de870d06f603ac4df828702de415a128c04128f60942149c041286e149410c89970d0200640d283e52492574c4b38a13141a293c4f74213960a075404b8b26834b01041b0829307920104357866d286e149418a81f100821abc33685070082084c1b0947b003250dc2928219074609fc99e860103490a4e020836128f60064a1b85252492489421b80d884270104a3d836100324924185943b08924eea0e5d0c921a2060c8664131a42a10c406f8029026106a60c582872391006602083610031017602e8ea703063ab206fc27b1176066406f405d8332089c8cd4019813a010414992670cda141c09a93931f9e4074a1b852500320f0c1e49449036a4ec40e580d88033010414992670cda141c80e94370a4a492496582130712010429280d9242a06a400c805c852701041b08041286e14947e797f92f320a3eb49841a851b06e424c82bc851706141bd4083810650da00ec12500390a26b49913f0332450a143c259142d0a060d4820684bb35245f68d51007e353212cc5551419090e99581af265246f2120cad9052a2caa11ad2050081087690a8236842b078c10f421382d206a40fd80eb042e08467f580d124d5071692387ff24f6071432285530e0e47f2107c215093d019e340806684034d14aaf924a83bb045c10e41c7af8e085a0e2c681104e208487a831b259a079c1d6820e835f46f415d838880bb13ec0d4805d01ed06761138eb31f5d006600c81990695) (ReplayFast.packedGroup 6 0x41b425b82db0066058401a4031819e08d400e941901c6054401392b101a6034422c82630c760a7a00ec1cf019e001400e80e30c0e00e411a800100622e4c5fb8d511ac208141618a172bfa3462018c01d0c0e00040508bf3171e03643098031094d036619083872ac642c41bf87b081430284102801d01c6181c01c8d4d17da18541c39149071a45ba050c01d0c0e00e411a850b0586028406c8d0f141a35345f683131066535206cc01d046a0b0c30380d913f62f7c68a81ef29c1036600e8607000203640cf8a1281b3028406c92b5135d0366340966c8143000400e823505861a4c3038b8f03222de430a83870141020e12e81ce803b03640e780f7000200e4041801d17120694ac2401d803a03dc0008083052258ba07bc0011686020c01c8bed256a2f7a06cc01d135e283c12b81ce8107020c0e789af0072020c06c82350586033c00e86bd0002265c1c3813f2292001412c834b267605a407b820d134503660418a0f053a19b40418001132e0fc4b108982810708d4161801d0d7a033c01c8001041e0c040e4843701063f6c06c4083a2ca08d41618301086e1af4041819d031a0cd411e9209071e429211ed37714ae1afc748418d846a0b0c21b829d125a19b418c850707ca5e640c682a0841f033c11a82c320920b9c8b2915d046a0b0c0c18ff120ee455c0aa84ff1f6d0076071801c83eb4f14ad281f50442025c6a48bed19e61654269807b162507d69e28d4d17e635540ea859509a633dc03d8b188327001c301820e803b00e400e81931aa208146b04193807200740c981f5046a14ac5fb8d590b2a134cbd88b1c803b00040718b9301c6285c0e78039046a0b0c00080e30a162fdc68c8d5106420494a49829d03de582c337801d07020d24145806d040e1cb20fac0cf0009067e5f9836b171d04fe19083872c324d2c1bf835680bb284c09689ae80870a4402184cd00ba0ecc1548997025a0ed202ec4cd05222dbc67d805d256a2f4a02ec12d039d010e5c78d6117e60a4418681ce807308f40fa8235059e000c01c82e7086e0d2c1448e80807308d413f800100ba010c0fa80391976000411a827f00ba04fc001872d14ae0c0c1ba4039846a09fc000805d0086111c001898103ea0b3c0cf90dd00720a3c7f8403980ba08d413f82cf000615cc01c8fe8833f40b400091d704d209b420582bf12e900e6816806d22823cc4181803906ea0a848388155033e06fc4b28457047d0a3e4b68cbb0b8e0554b3b81ce8087000411a827f00ba010a0fac001046a09fc02e813f00063edc4c08447070e0d0c1bc82ab058101761a7828f047a08d4167805d01b20b3c525405d869e08d48b281fd047a0b3c02e843703ea0354b48832301010d3e11a82cf205a09fc000839124120d3a1c8c235059e08f417380d8847b08d413f82cf04790e3e0c1915c851f08d413f82cf047a0a3a106c2b3041a5f821c6c34b267508561a5821485434534bcc8e8483930c0c0f140f7a42a4d7c07b411781a656ea08ac117022a02ca015c1c9169a0a8200ac02b004600540d3438b869215a204cc09903aa088454442bb807e0aea0f2c1e51aa10e160028801141d090e2608439266213842804007800e090a1bcc007090d0106bfa80408493001c124400380060102024c04900810b8e17180408153001c0544133800e04ca0edc1db00810dd6003936c86e3001c27a436f800e5be21b0c00708f9082600382088417001c10580408347068c020418f831e01020b2c00702c90d76213804086b7001c22940698082001c03440b58082001c05a420d800e08321acc00707ce01020dbc1b700810d56003934c866b001c19a42b9800e0ae219fc33f00810996003826486a7001cbf24351800e5aea0f9c00703e508ee003823a869b001c1ca434b800e0f720a1c00702850d2600386c0868f001c4384345a95a01021a1c00713910cf6003891c8677424c0204331800e6022196c00724010196003806486570dbc0204329a96e0102192d54900810c8e0039264863f001c56f431d800e1d3218bc007159d0c5678180408623001ca0f430b800e2ada184c00723b90c1600391968607001cb4e4301800e405a17fd67100810bf600396be85f753c402042f9ac0a010217bd5ad00810bbe003959a85db001c80d42ebaad20102174c0072af90b96003942e85c353d402042dfa076010216ec8d900810b667c8804085af4c9c02042d58f3a0102168d24100810b3e2938040859b48f402042c98d560102163c69b00810b1634c80408587149402042c1800e31ea15ec00718e50aee0038a448567001c1d042b1800e3252157c00706390ab6003839e8407001c1014207800e081a154c007138d0a9e00389d4854b001c4e742a3800e2d6a150c00716b90a7693380408527001c5794283800e2bba140c007177109fe291804084f3001c612406fa1d2425c807806f231505fe0bf804084a327fc6b0424d9ab215546a4424ba64a0102111d5850ab626b210ec00708c1086602082750ac501ce03989648107001c1584009800e00240008083070e2d0a041c0010106001c4cb800916f2144405742118e4e16120ffc0070501078e0039390810700040418b888393001c59c8b3a810706440038083070e0022041c083027e2de47e3976f132d020e4cb8b790106088c10881c903c607842c38ff920f6)))) (q (q (ReplayFast.packedGroup 6 0x113403a808b2e520304061892d0c7602a2006c00d0286024c006814304fe00ac006814304fe01540e0400d80b2009400686070002073c5f68d51171202146a440598002024c5f68b89001a181c5e48d49000a165426983f1162500360e78d5117da1f5c0068001171231146a680a100c201643618613036e02ac6a49491162502866a68d5117da073c00296b900b22832006d39905ae001404d80931a922fb46a8867d0fae003493f409b858600ae00a802b0a01009613f80130b12090c0e081e9004a0152049c27f0b2102461c4909b1ec6005a032cf1102c901865e486810b860172022c61301f6003430a8bf2801b073c0068001070e18543098b8f0c0e17fc32682f1075e46c45c5400d839e02140e7841f070e019419086810c32186c349804506ca026c2e282550142501445c831b0fe2539442b822d00c24d2c1d787910e6600340aa80b4801b073408292a905a6144c006872b0e32136c26e81790e2604ac0488093276902d61c3958880c3186404d88b906360184050940506421a0442b8387249606fc97592a90a810286340929681370c8434081a0808b0e1c03283210c2a184c02292310ef6026c3c9964b189d01161c383210c32186c34985c5008a1e0c3c0831b0ef61e44a0283b125d60282022c6930c36186403280610b8a02d462383870d0201141b440b586421a0419b80e510525864a8e876b03860bcc9668663020a144c0f780b90a6e4b7462340a1870e0c8434087830f020c6c3f8879110ae04041d8852d075d026e3bc877b0eda1e043c981f880cb184c30a806516325ad46aa40658c0e3c8458a4059864220cc41a883b0eda1dec3cc83392e665012029c5110349005600a8503005719b41664017802e33ca012c0150a0619b417d401587ea004c00a843926c20c94180401587ea13f408d840308020f94009805900d201d4045820b01ea0004032809b00a604bc012832506c2078c00a80a902160cd2012c55303ae0e2410a821f05aa0bec04090fd098a4874337865104520a14302801303ce028401281d3016a2eac13c8f8318ad009618e831f004a00aa05ac1d306da2e7c5a4978f0545028600981e7062e074c5998293159639c4570409b81d6085c0eb84bd262e3fac10182d505f6434c33781868037086400d408f8652006a045c26f003501e6164801a80eb09dc00d406b84d6006a034c27500350166500805580264b2c2264053840e07ec192402d88be031a00bc55519f5004e08682c70026081c18a82fb005a005a021cfc71c9e089c7e1401780360b1c1258013040e0bec1988587002e031c137935a802702ac0094039a2f2462c0cc8e9c8027006c12582c700260bec2c3803900aa07f40fb83150b42205407b80430bb209bc13092151d5e17f4029842f01be07740a240558116023c01d80328087168400082c7102a03dc2ec863d02e232da01cc013058e0bec18a810d005b0274207402980724722013c035018d004e04e801304960c0429580ab005202d411d80270176026a014c01b0026092c2958bc90b420c041b78001021a0b1c014815d0bb24e3413780c709f254f408e402983ce092c285810d0602004c5e4852b005202ac2d082c7060a026c016816d03fe06ac0348507275a176430987d103ca389c87a402d8496004c295938906024c5c0e485a106f60df433a85e7049e0b7c9108034805302ac0008b891aa200a4016838718062d1c2ac402d85060af4158822f03d6486a014c00117121a0492581ce804f0cfc8de806a804357f45f640138156027412582c30602000408682c7005a008400982b5113a009c105842900aa09f42e78110804f00a40098021004e0004086824b05860a44180850b03ce072498b921102e6010c03a8f70805b1684016404380020b0c14880a1171231140a18fd901c500b6125810d03ce020401684550bfe000416182910a16170cba98042805b006c01680790496000408682c30522142c0f38bc9019e02d4bad862d00d6057c078825305a2154c02c838102363dc4000850b01422e2479c836317d9033e00082c30522142c2e180438086000406780a0805b092c040800105da0b0c0a095b70bfe092c0e8831106a606ac0b682c3000205040a9836f021a142c16385c3005a0f9422a841707aa1c3cba98107028a03640c2402d821a092c16180010522142c2e181e708be10ac016825f2eb609f40e4822b034e040c021c04321e9044607681152b6d036606c82732cc61b9c58440d9aa260362086c01b0346092a081cb8902864b3c62240f7858e168412340e3a4960a9203ac555050e0a6c086807481b30b044cb8597135a28240968a04819f2e2406782a52bfa0a02067cb890cfe033c06c8241164d036606c8a251b0658d4a22889081b3202c14a879114521db4b1a40cf980a588c56c40ad8c6e13041704031800600c2050c2cf0586343a018c1af05b900760e7814706160a5a00dc23501420074958803102a200a400980bf018a054c959931d03c2044c0ec82cf278a45241a4916d034e02b4119801b02062a92050c031019e181c00e800128324ac40a8816f01a20c3c4dc403984f6089c8d691b90a72414201ad215275a00ce06f821a806300740a881110052009c95881bb01a603440a992b3263a0cec0ec8031053a0b1c131863b08720dec86e89a3063a452c7408fab2282) (ReplayFast.packedGroup 6 0x324069834b034e013c1724039807e08dc9e780390586118a01cc03f046e4f3c01c403f806600fc161807080ab0b0c01fd35f006d00e60198037802a01fa019c05f000d00560068007002600cc01b801504fe0b0c1808437018e13fc01c8167030a0bf201cc007006e005413f8209001a0c0403c93890066004c01c842901c209f40448601013d00e601b8015058609fc0198013060210dc11c802b018e13fc0f9809d2f0e005c1438251012e06f200ac00d002900de0068037002b1404281801500a900de13f82068067003401982c3002a1402019c0f5001a4b2c20e400d800e19b433a82eb062a0b3416184fb001a004c103815705de05f4188802c8023241415d400d806e00440b4866d062a00341c482cd0586138c1758675005a48540948117006500de00881690cda0c540068389059a13ec161809d2f0e07cc0d480238bd20c9a008c66d059a13ec161902d0372008c33682cd0586004404585a501a2034c0068075125a18ec0b48315071219d409484e106ce252406581bb05d601a481680990396024487491370822150a011c01101a619b416682c305d600340b484e106ce252418a902d09f6000426b803f032e1a040b691f9002e0a1c090844e802319b416682c3205a13ec0dc91e1001a19d41728006801b19b416684fb05860c541758671278a528c0118011205a01a404580750bbe00dc0dc800d23c2030c17b819700fa00bc1fe8099201e425c87491b31e9e44dc7e380a5237e03f40df80dd026609540f640378cea001c0ed839d06f50036336808b00d200340b4800700620e6c06b817700ee3a82011c66d059a0b0c33a8345015a04a2008c66d059a0b0c17580c6801b19b416684fb05860c5427182eb0cea008c00880bb018a00ec1a8814d040600da003c00d0006016410382c5000200e4003939902ba01841338069274d01860068003003a016602c8007273200349e280030c1e03340e7806700c2142403681d5044233da036c08717b2025c6024067839e001c00693c50c1e033402c939900060b140338c452d7a01b40438ad91366301417a80972c1e0e0436886130c8a1ffc403876d0f324bac40540879626353417a8e77125501b60018cf280cf073c003800d278a183c06682d90a1601649cc82c500ce33dc110806d13562b4c0f782f51016028c2c1879680db4f1467b822100da26fc4bf83832c1d01b619081ef186e0e0c73b876e80cf073c003800d278a183c16c850b00b24e6416281d500da019c18389b480cf021c4df80671315021e0578383189101b6340806d008226fc033898280db1a04020897708321e9c17a86e90fbe0caa030c00d058a139a02cc00d0002001c9cc93c50006265cad280590c1e03340e793c500020b642858003171207bc0308b4b167e1574561406185b2142c0008b510002000c08c8b8880b3000401f8a46809313fc2f4403981aa034c15682f8800f003401c80072ea600340568048800f00e40068001058a0d1416c8059000e018403680c70156082c03a902d00d200ec0dc84fb025e04d40ac8333044a4f1400191a100df3c44109406d801a4f14001806105b20cec00082c502d6041c175835d082603845b4804b00a20b8c098832d055e17a41aa832700de3ada030c00d278a000c162806100f60bac204806d0292038413e82e3055e0d340798192800f003401c83450006001c030806d040e01fe00e826680db003400182c5205a5e6405f819280c300341a280c7205a17aa003c00d05b200e41a2800300020b1403084ff09f612245c083a3018e04e40ef8047018202fca258359000e17bc10b4061801a00e400082c500c205a40b180e1020e54f4209933f038e2da419982e3016617bc1ac406180720034001820700b20cec1a282c5000e02fc0ed80612f324eac2f4819712cd01869e28003040e031c816807f0132468202cc00d00720d149e28003058a0f94063820b205a17ac02c8007017e076c0d89729032e026400e909680b30f9400682c500060b6401c8345018e05a40ef80c102c6046c81685eb00d201d4036850b015603e402c8f1100064f1459282b91312084c108405983d63c4458240398296003201bc01d017900960b49215004a08da015d1c91d7a089c8dc4029871200a413d8161050d0096260921502e90036159800d0ae60094009834906024c5c04d8437005646442aa80eb03a20c441ad402b801a00041a481cf142e02dc5c94025804a003401582d70aa64e6415981cf069200dc3aa86c5106600e4b0a8a0e807307bc8404037839e4e646ac867d2ad6285a015c02505860034159834929b50096012800d0ae600ac1c48bcd02d200dcbcc81de806f009403c802b06b600040b8935480570094159802b09f213ec0898349007240b47a2852921023ffc01b8fba8057016403083490b860034159808700ea40b4034808b0055021e050826680c3009403c8001001a15cc1599215046e057406180d325620d2403097990ae6021c143919080c3077c01c4059804a01e4000805902e210d202cc025001a0acc02c850700c2099c1a480a1a31615e48c8406180f20acc03a979901160304061892d271a0e2a015d12d0056431a02cc079001a15cc15984ff005a01d40ef8069205a022c06080c3125a4e341a481d3225a072c015d0df1e8a3854a624025859a19b416385030162)) (q (ReplayFast.packedGroup 6 0x69416c850b001f0b14183400b85b2142c00089970016003c2ad812712cd002e16c850b0016046c00380010446265a005c1cf013a001c50982d9001600444df80010b2e265c2858003058a00544d983b5038900561c182008023000c0318185067e0ba2005c09d0015003e0038072801b19fc020400b8016284c0e780031a9a001c00082c50d7a00641af8b8e8017073c00380030002002c6878b890042000c506400b800e002c16c850b058a00344fd89ef007a544c9868982801b001c0f78001058a0034340835f2c5633b2006c00716f25e045b7400b800e000c00082910016265c5c48041039d002e0e7800705b2142c00580010522000c006804113f61364a8a89ee801b001c687802109b254544f8400b800e000c0008d1100162e2451095fd1805002e0008b8b039e001c68882c506be283a003c00b05ae0004007800701a609c4006800f00160b1c18a82d7006d003600380bf002e002c16b800d0839001e00582d7002200ec00582c7001a005c00d800721520004007825b220616840594011803a003400b801b0a0e002c163956100f6015c007831505ae0054133833d0022059411790d1219a089c73a401d801a005c00d850700160b1cab0800700f642a416682d70002003c12d978726860324061821d22065e6408781368037005c00582d7058e0034003850700364d0c1e880c9003a1bdc2069103021d007600582c7059a0b5c00680170a0e006c9a180c32f32003c05683d1032a123c90a9787062a0054003836509d654f4209814f2b7600bc00e80db1f8e062c07f828720b9007600b800b058e0c5416b80150045006e006800f003602ac44b401b801a005c283800f00160b1c16b8315002a006cb5a953d24ba007403f401b801a005c283800b058e0c5416b8015000e009400d808d003e54f400e97530b421f6414c90350086099c2b78145005208da012c00d002e141c00582c7013e16dc047401b801a005c283800b05ae0b1c00a80252a7a497400e85a104ce177c035801a804b003c00582c705ae0c5400a818f00d63c44045816504cd007600582c7001a012c073800b0116232a00dc00f00160b1c18a8064802f003c00582c7059a000427f80172896011c016801700160b5c000800f170248542189355046e034c0274011801e002c1638001062a004200bc00b058e005c2d080ec802f002c16382cd05ae000400784ff0276011c00b82710059005e00780010276011c00582d70002003c16382cd170213fc18a802d242a02b49aa80df0049003e00a800f036604bc00b400f80160b1c1668315000e003c069826505ae0bb40198015001a060400e817b06e6022c01881af002e141c0dc805101d210bc0158049050d005e00582c7059a0004003801d001e05ec045832f062a04d427f8361085e00b2007c00b058e0c540198007001e005c0c0817d003a0dcc0184017801e002c16b8007058e0c54019809d27120b3400a81b32f6a06d407784ff005a00d48de80bf073a0adc4ab400f80160b5c163831500660b3400a8389001e06ccbda80ef09fe009a007c00b058e0c540198389000e000400a800d03b2060400e83770072141c026803f0036003c04a909a801f002c16b82c7062a00b490a8033013a5e1c00a801704a2003c76f809702b604f200dc00b058e0b5c18a803307120274bc3801b00aa005c126825103d6025c8d0405580160b1c18a807500d20afc16b808b013a5e1c2e1806f223244d48678c2321cd00fe00582c705ae000418a803307125e1c04e85c3050e265c1938e25039e017450b403980160b1c16682d7000e060400e867303b20c540198389002a4eb427f85df011617a4143802a803b002c16382cd062a0bb400a800d023e13fc5e580e680170054049803900ea00fc00e803900aa01a48168059086e000400a9097211e41ac8308f071bca060c845979901160304832892d0016531484e863b274e07d202cc05500720034061979903e10156161800d0a0614041fa8b9d00aa001c01f8001289643f202ac03900ea24b400682c30a020b641a583710072022c7d2933b0aca0b0c16c834b26760d9c01f8371001a140c5ce80390a020004a2580eb01163e949cc8005002e104412884cd010500fe01c800705da00fc025805505860914034808b02ed015601c803f1f4a00cc04e9787002a40b4bcc81b9011602fc06184ff237a0b64324800526c6104400b809704a100fe00382ed0066003401c85010a0e01e416181df008e03bc08480bf007e00c41b98158807f003428082c30072077c05f8033018646f404582e72f0e19242b28039001a1404161850700660bb402380ef021201a487b809d00bd00e60038039007e016403c805502ae4854b49843528da4d7c06f837713d1017e0028017049a07ac939405580b200fc01c8015000e00b427f8055071200ac14385e925660b2c0ec837a80ab00b402c8079007e5e1c000800d000e0384033805f00aa02fc1ce806105a2151c1a3813680cf00fc02c802d09fe00541338079001a001c20691212ae6007400382ed0611015602c8079001a038401680010072017c8de80c300aa018627f801527120a340dc8af704f9017e01f978700b201e4a51802d09fe00542f483e505c2284c309809d064e0e1202cc44d007f00e4006800705860b3416c8501173a140c33783f52fe6) (q (ReplayFast.packedGroup 4 0x40028997000e00260e78295135d001e00180050002265c51a89b51456021415340058002001c0068005024a000c68c8007000a00340928d15000e0024002800d024a0b040078155001650143bd8793075e0bd400380ab1611003e003800d000a049416095890013001c002800d024a0b041c38007024a2f7a002cb4300062e4c0028387039d001600780050022079c00181cf17262e3c948817e800b004400980031712072419a81cf00122e4c02280048013001c5c78e1928c22b1c5c9807b2b420022008c0071686003400180111712005c00a9772802f001c0298b78802b001c08d81cf03de2e4c5bc86950cfe50fc2aa8063290e2d42008c2ff001f001c007800d02362de40918a47000e06b4118400f80062e4c5a18013171e003c022824901560052007c01303ce003cb3c8248801f079c94881ce801b02ac00081cf001a2d0c0038011001e00341c38b792c122b1a00ac007002a0bd4562819b15950056003838707c20ebc02d8b7e802300340018b92801f0624006c0ab2b0a02041a08601014d002e0038bde80070b64285800b001a004400180070ab60b02001c0070006003c0108d0e8023002c0e780070002000c5bc867f00822e22006c0070022002c0018001034a073c0038001001a2de2008c0070016049416080030002) (ReplayFast.packedGroup 1 0x42c0028003142e002400280070002265c20f89b4801300040028009132d001e0028003142e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34808 : (runProg 6 (evenMask 217) (s34808,get4 s34808 0) p34808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h52 h54 h61 h64 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34808 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,Z7266,(R u1 Z5 1)⟩,⟨Z804,(R Z4862 u76 76),Z804,Z804⟩,⟨Z1752,(R Z5486 u91 91),Z1752,Z1752⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6486 u52 52) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4086 u43 43) u107 107),(R (R Z7459 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4995,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,Z5615,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4475,(R Z7645 u28 28),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),Z5256,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u110 110),Z5737,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩,⟨⟨Z631,(R Z4774 u76 76),(R (R Z7780 u52 52) u116 116),Z631⟩,⟨Z1553,Z5379,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z5850,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3591,Z7073,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,Z7298,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4883 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5514,Z1788,Z1788⟩,⟨(R u117 Z2853 117),(R (R Z6646 u52 52) u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z284,(R Z4254 u91 91),Z7504,Z284⟩,⟨Z1077,(R (R Z5026 u43 43) u107 107),Z1077,Z1077⟩,⟨(R Z1975 u110 110),Z5642,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩,⟨⟨Z452,Z4583,(R Z7693 u28 28),Z452⟩,⟨(R u57 Z1239 57),Z5289,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2279,Z5766,Z2279,Z2279⟩,⟨Z3430,Z6981,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4797 u76 76),(R (R (R Z7810 u52 52) u104 104) u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1601 u91 91),(R Z5419 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6041,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3641,Z7117,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u76 76),(R Z7354 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4935,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,Z5549,Z1822,Z1822⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6729 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7532,(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5056,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5669,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6884,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4621,(R Z7734 u28 28),(R Z490 u76 76)⟩,⟨Z1317,(R Z5317 u91 91),Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5791 u43 43) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3471,Z7005,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4824 u76 76),(R (R Z7838 u52 52) u116 116),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5443 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),Z6174,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R (R Z7150 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u76 76),(R (R Z7409 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z4963 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1868 u116 116),(R (R Z5589 u43 43) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2947 57),(R Z6783 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4388 u43 43) u107 107),(R (R Z7610 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5230,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5692,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6911,Z3323,Z3323⟩⟩,⟨⟨Z557,(R Z4738 u76 76),(R (R (R Z7757 u28 28) u52 52) u116 116),Z557⟩,⟨(R u84 Z1438 84),Z5353,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2437,(R (R Z5815 u43 43) u107 107),Z2437,Z2437⟩,⟨Z3534,Z7044,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R Z4841 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5465 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R Z6330 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3760,(R (R Z7225 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R (R Z7276 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z808,(R Z4867 u76 76),Z808,Z808⟩,⟨Z1756,(R Z5493 u91 91),Z1756,Z1756⟩,⟨(R u126 Z2812 126),Z6506,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,Z7465,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z5009,Z1028,Z1028⟩,⟨Z1931,(R (R Z5619 u43 43) u107 107),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4491,(R Z7651 u28 28),(R u65 Z418 65)⟩,⟨Z1217,(R (R Z5268 u43 43) u107 107),Z1217,Z1217⟩,⟨(R Z2188 u110 110),Z5751,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3382,(R Z6949 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z641,(R Z4778 u76 76),(R Z7788 u104 104),Z641⟩,⟨Z1562,(R (R Z5383 u43 43) u107 107),Z1562,Z1562⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5860,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3609,(R (R Z7080 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7308,(R u65 Z32 65)⟩,⟨Z859,(R Z4888 u76 76),Z859,Z859⟩,⟨Z1792,Z5521,Z1792,Z1792⟩,⟨Z2859,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z291,Z4276,(R (R Z7510 u52 52) u116 116),Z291⟩,⟨(R (R Z1098 u30 30) u54 54),Z5030,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5652,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6864 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4592 u43 43) u107 107),Z7698,Z461⟩,⟨(R u121 Z1268 121),Z5296,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u107 107),Z5772,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3443,Z6989,Z3443,Z3443⟩⟩,⟨⟨Z679,(R (R Z4801 u76 76) u91 91),(R Z7818 u104 104),Z679⟩,⟨(R Z1605 u91 91),(R Z5425 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6058,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,Z7125,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3988 u76 76),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z4944,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1829,(R (R Z5556 u43 43) u107 107),Z1829,Z1829⟩,⟨Z2908,(R Z6738 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),(R Z4346 u91 91),(R (R Z7544 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1129,Z5200,Z1129,Z1129⟩,⟨Z2041,(R (R Z5673 u43 43) u107 107),Z2041,Z2041⟩,⟨Z3255,(R Z6891 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z515 u43 43),Z4646,(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z515 u43 43)⟩,⟨(R Z1337 u94 94),(R Z5322 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5796 u43 43) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3498,(R Z7017 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4828 u76 76),(R (R (R Z7846 u52 52) u104 104) u116 116),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5447 u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6198,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,Z7167,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),Z7440,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4977,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1873,Z5595,Z1873,Z1873⟩,⟨(R u121 Z2953 121),(R Z6788 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4412,(R (R (R Z7625 u52 52) u104 104) u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5236,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),Z5706,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3335,Z6918,Z3335,Z3335⟩⟩,⟨⟨(R Z569 u28 28),(R Z4743 u76 76),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z569 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5357,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z5820,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,(R (R Z7051 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z770,(R Z4846 u76 76),Z770,Z770⟩,⟨Z1723,(R Z5472 u91 91),Z1723,Z1723⟩,⟨(R u117 Z2751 117),Z6350,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3764,(R Z7250 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7287,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z5498 u91 91),Z1760,Z1760⟩,⟨(R u126 Z2818 126),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R (R Z4220 u43 43) u107 107),(R Z7474 u104 104),Z247⟩,⟨(R u117 Z1053 117),Z5015,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5625,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z6847 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4531,Z7667,(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5277 u43 43) u107 107),Z1222,Z1222⟩,⟨Z2255,(R (R Z5755 u43 43) u107 107),Z2255,Z2255⟩,⟨Z3388,(R (R Z6957 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z649,(R (R Z4784 u76 76) u91 91),(R (R Z7794 u52 52) u116 116),Z649⟩,⟨Z1581,(R (R Z5388 u43 43) u107 107),Z1581,Z1581⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5872,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3615,Z7095,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z7328,(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R Z4896 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u107 107),Z5530,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2864 117),Z6717,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z296,Z4306,(R Z7517 u104 104),Z296⟩,⟨Z1105,Z5037,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5658,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u128 128),(R (R Z6872 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z476,(R (R Z4599 u43 43) u107 107),(R Z7713 u104 104),Z476⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5778,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3451,(R Z6994 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4805 u76 76) u91 91),(R Z7823 u104 104),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5431 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),Z6110,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3658,(R (R Z7132 u28 28) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u76 76),(R (R Z7381 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z915,Z4949,Z915,Z915⟩,⟨(R Z1842 u52 52),Z5575,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6749,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4362 u91 91),(R (R (R Z7559 u52 52) u104 104) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5209 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R (R Z5678 u43 43) u107 107),Z2052,Z2052⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6896 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4688,(R (R Z7743 u28 28) u104 104),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1355,(R (R Z5331 u43 43) u107 107),Z1355,Z1355⟩,⟨(R Z2347 u125 125),(R (R Z5801 u43 43) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7031,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R Z4832 u76 76),(R (R Z7852 u52 52) u116 116),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5453 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R (R Z6226 u52 52) u116 116),Z2656,Z2656⟩,⟨Z3733,(R (R Z7186 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u76 76),(R Z7446 u28 28),Z163⟩,⟨(R u84 Z1007 84),(R (R Z4982 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),(R (R Z5599 u43 43) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2961 121),Z6795,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4433 u43 43) u107 107),(R Z7633 u28 28),(R u71 Z362 71)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R Z2159 u46 46),(R (R Z5717 u43 43) u107 107),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4749 u76 76),Z7769,Z615⟩,⟨Z1484,Z5365,Z1484,Z1484⟩,⟨(R Z2453 u107 107),Z5826,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩,⟨⟨Z779,(R Z4852 u76 76),Z779,Z779⟩,⟨Z1734,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1734,Z1734⟩,⟨(R u117 Z2761 117),Z6406,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3780,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,Z7294,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4876 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,(R Z5508 u91 91),Z1764,Z1764⟩,⟨Z2842,Z6597,Z2842,Z2842⟩⟩,⟨⟨Z267,Z4243,(R (R Z7484 u52 52) u116 116),Z267⟩,⟨(R u117 Z1064 117),Z5020,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨(R u121 Z3045 121),Z6852,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4559,(R Z7679 u104 104),Z436⟩,⟨(R u84 Z1227 84),(R (R Z5282 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,(R (R Z5760 u43 43) u107 107),Z2259,Z2259⟩,⟨Z3424,(R Z6977 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z4792 u76 76),Z7800,Z653⟩,⟨Z1589,Z5394,Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z5986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7109,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7339,(R u1 Z40 1)⟩,⟨(R u84 Z894 84),Z4921,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),Z5539,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2869,Z6723,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z317 7),(R Z4322 u91 91),(R Z7523 u28 28),(R u7 Z317 7)⟩,⟨Z1114,Z5044,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R Z5663 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z6878,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z486,(R (R Z4614 u43 43) u107 107),Z7727,Z486⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5313 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,Z5786,Z2310,Z2310⟩,⟨Z3456,(R Z6998 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4812 u76 76) u91 91),(R (R Z7830 u52 52) u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨Z1637,(R Z5436 u91 91),Z1637,Z1637⟩,⟨(R Z2607 u116 116),Z6126,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3674,Z7141,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4013 u43 43) u76 76) u107 107),(R (R (R Z7390 u52 52) u104 104) u116 116),Z87⟩,⟨(R Z940 u20 20),(R Z4953 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,Z5584,Z1853,Z1853⟩,⟨(R u57 Z2940 57),Z6760,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4371,(R Z7593 u28 28),Z334⟩,⟨(R u7 Z1146 7),(R Z5215 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5687,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6905,Z3317,Z3317⟩⟩,⟨⟨Z550,Z4732,(R Z7747 u28 28),Z550⟩,⟨(R Z1364 u28 28),Z5344,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u43 43),(R (R Z5806 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3528,Z7038,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R Z4837 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5457 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6306,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3756,(R (R Z7200 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4060,Z7454,(R u84 Z183 84)⟩,⟨(R u84 Z1017 84),Z4989,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1908,Z5607,Z1908,Z1908⟩,⟨Z2965,(R (R Z6816 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z368 71),Z4464,Z7639,(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5247,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,(R (R Z5723 u43 43) u107 107),Z2164,Z2164⟩,⟨Z3357,Z6928,Z3357,Z3357⟩⟩,⟨⟨Z625,(R Z4770 u76 76),(R (R Z7774 u52 52) u116 116),Z625⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5373 u43 43) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2463,Z5841,Z2463,Z2463⟩,⟨Z3574,(R (R Z7066 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z794,(R Z4858 u76 76),Z794,Z794⟩,⟨Z1743,(R Z5481 u91 91),Z1743,Z1743⟩,⟨(R (R u117 Z2769 117) u125 125),Z6438,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3823,(R Z7260 u104 104),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7267 u104 104),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R Z4863 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1753,(R Z5488 u91 91),Z1753,Z1753⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6494 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4088 u43 43) u107 107),Z7461,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4999,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1924,Z5616,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4478 u43 43) u107 107),(R Z7648 u28 28),(R u1 Z398 1)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R Z2185 u110 110),Z5741,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3376,Z6938,Z3376,Z3376⟩⟩,⟨⟨Z632,(R (R (R Z4775 u43 43) u76 76) u107 107),Z7783,Z632⟩,⟨Z1554,Z5380,Z1554,Z1554⟩,⟨(R Z2479 u64 64),Z5851,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3593,Z7074,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7299,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4884 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),Z5515,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2855 117),(R (R Z6666 u52 52) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z287,(R Z4256 u91 91),(R Z7507 u104 104),Z287⟩,⟨Z1079,(R (R Z5027 u43 43) u107 107),Z1079,Z1079⟩,⟨(R (R Z1976 u104 104) u110 110),Z5645,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6858 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z453,Z4584,(R Z7694 u28 28),Z453⟩,⟨(R u57 Z1242 57),Z5290,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2280,Z5767,Z2280,Z2280⟩,⟨Z3433,(R Z6982 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4798 u76 76),Z7812,(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1602 u91 91),(R (R (R Z5422 u43 43) u91 91) u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2547 121),Z6046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7118 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u76 76),(R (R Z7357 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4937 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1823,Z5550,Z1823,Z1823⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6731,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4335 u43 43) u91 91) u107 107),Z7535,(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R Z5193 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5670,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6885,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4623,(R (R Z7736 u28 28) u104 104),(R Z492 u76 76)⟩,⟨Z1322,(R (R (R Z5318 u43 43) u91 91) u107 107),Z1322,Z1322⟩,⟨Z2332,(R (R Z5793 u43 43) u107 107),Z2332,Z2332⟩,⟨Z3489,Z7006,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R Z4825 u76 76),(R (R Z7840 u52 52) u116 116),(R u7 Z714 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5444 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2613,Z6182,Z2613,Z2613⟩,⟨Z3696,(R (R Z7156 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u76 76),(R Z7413 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z4964 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5591,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6784,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4392,(R Z7613 u104 104),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5233,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5696,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,(R Z6912 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z559,(R Z4739 u76 76),(R (R Z7760 u28 28) u104 104),Z559⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5354 u43 43) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2441,(R (R Z5816 u43 43) u107 107),Z2441,Z2441⟩,⟨Z3545,Z7046,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z4842 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z5466 u91 91),Z1706,Z1706⟩,⟨Z2665,Z6337,Z2665,Z2665⟩,⟨Z3761,Z7227,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R Z7278 u104 104),(R u1 Z17 1)⟩,⟨(R Z809 u76 76),(R (R (R Z4868 u43 43) u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1757,(R Z5494 u91 91),Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R Z6514 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4211,(R (R Z7466 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5010,Z1044,Z1044⟩,⟨Z1937,(R (R Z5622 u43 43) u107 107),Z1937,Z1937⟩,⟨Z3018,(R Z6844 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4506,Z7656,(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5269,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,Z5752,Z2242,Z2242⟩,⟨Z3384,Z6950,Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z4781 u76 76),(R (R (R Z7789 u52 52) u104 104) u116 116),Z644⟩,⟨Z1566,(R (R Z5384 u43 43) u107 107),Z1566,Z1566⟩,⟨(R (R Z2503 u110 110) u128 128),Z5862,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3611,Z7083,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7309,(R u65 Z33 65)⟩,⟨Z864,(R Z4891 u76 76),Z864,Z864⟩,⟨Z1794,(R (R Z5523 u43 43) u107 107),Z1794,Z1794⟩,⟨Z2860,(R (R Z6694 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z293,(R (R Z4278 u43 43) u107 107),(R Z7512 u28 28),Z293⟩,⟨(R (R Z1100 u30 30) u54 54),Z5033,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z5654 u43 43) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3107,Z6865,Z3107,Z3107⟩⟩,⟨⟨Z462,(R (R Z4594 u43 43) u107 107),Z7701,Z462⟩,⟨(R u121 Z1270 121),Z5297,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5773,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3445,(R (R Z6990 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z680,(R (R Z4802 u76 76) u91 91),Z7820,Z680⟩,⟨Z1606,(R Z5426 u91 91),Z1606,Z1606⟩,⟨Z2560,Z6066,Z2560,Z2560⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3990 u76 76) u91 91),Z7367,(R u65 Z65 65)⟩,⟨Z907,Z4945,Z907,Z907⟩,⟨Z1831,(R (R Z5558 u43 43) u107 107),Z1831,Z1831⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6743 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4348 u91 91),(R Z7547 u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R (R Z5674 u43 43) u107 107),Z2042,Z2042⟩,⟨Z3256,Z6892,Z3256,Z3256⟩⟩,⟨⟨(R Z519 u43 43),Z4651,(R Z7740 u28 28),(R Z519 u43 43)⟩,⟨Z1338,(R Z5324 u91 91),Z1338,Z1338⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5797 u43 43) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3500,(R (R Z7020 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4829 u43 43) u76 76) u107 107),(R (R (R Z7848 u52 52) u104 104) u116 116),(R u7 Z722 7)⟩,⟨Z1659,(R Z5448 u91 91),Z1659,Z1659⟩,⟨Z2651,Z6206,Z2651,Z2651⟩,⟨Z3712,(R (R Z7168 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4032 u76 76),(R (R Z7442 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z4978,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1876,Z5596,Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4416,Z7627,(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5238 u43 43) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨Z3337,Z6919,Z3337,Z3337⟩⟩,⟨⟨(R Z572 u28 28),(R Z4745 u76 76),(R Z7765 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5360,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2450 u107 107),Z5821,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩,⟨⟨Z771,(R Z4847 u76 76),Z771,Z771⟩,⟨Z1724,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1724,Z1724⟩,⟨(R u117 Z2752 117),Z6354,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R (R Z7252 u28 28) u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R (R Z7288 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z5501 u91 91),Z1761,Z1761⟩,⟨Z2825,Z6589,Z2825,Z2825⟩⟩,⟨⟨Z261,Z4223,(R (R Z7477 u52 52) u116 116),Z261⟩,⟨(R u117 Z1056 117),Z5016,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5630,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z6848,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R Z7668 u104 104),(R u65 Z428 65)⟩,⟨Z1223,(R (R Z5278 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2256,(R (R Z5756 u43 43) u107 107),Z2256,Z2256⟩,⟨Z3413,Z6971,Z3413,Z3413⟩⟩,⟨⟨Z650,(R Z4787 u76 76),(R (R Z7796 u52 52) u116 116),Z650⟩,⟨Z1582,(R (R Z5389 u43 43) u107 107),Z1582,Z1582⟩,⟨Z2507,Z5958,Z2507,Z2507⟩,⟨Z3616,Z7103,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z7332,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z4901 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u117 Z2865 117),Z6719,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z297,Z4308,Z7518,Z297⟩,⟨Z1108,Z5039,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5660,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3121 u116 116),(R Z6874 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z483,(R (R Z4601 u43 43) u107 107),(R (R Z7716 u52 52) u116 116),Z483⟩,⟨(R Z1282 u91 91),Z5306,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2294 u76 76),Z5780,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3452,(R Z6995 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4806 u76 76) u91 91),(R (R (R Z7825 u52 52) u104 104) u116 116),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5433 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6114,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3663,(R Z7133 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4010 u76 76),(R Z7383 u104 104),(R u65 Z69 65)⟩,⟨Z917,Z4950,Z917,Z917⟩,⟨(R Z1843 u52 52),Z5576,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6753,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4364 u91 91),Z7561,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5211 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R (R Z5679 u43 43) u107 107),Z2053,Z2053⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6899 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4691,(R Z7744 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1358,Z5339,Z1358,Z1358⟩,⟨Z2401,(R (R Z5802 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3519,(R (R Z7032 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R Z4833 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5454 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R (R Z6286 u52 52) u116 116),Z2657,Z2657⟩,⟨Z3735,(R Z7192 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4044 u76 76),(R Z7449 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),Z4983,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,Z5601,Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z6796 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4434 u43 43) u107 107),Z7635,(R u71 Z363 71)⟩,⟨Z1196,Z5242,Z1196,Z1196⟩,⟨Z2160,(R (R Z5718 u43 43) u107 107),Z2160,Z2160⟩,⟨Z3352,Z6923,Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4750 u76 76),(R Z7771 u104 104),Z618⟩,⟨Z1485,Z5367,Z1485,Z1485⟩,⟨Z2454,Z5830,Z2454,Z2454⟩,⟨Z3569,(R Z7058 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z780,(R Z4853 u76 76),Z780,Z780⟩,⟨Z1739,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1739,Z1739⟩,⟨(R u117 Z2764 117),Z6414,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3782,(R Z7256 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z7295,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4877 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨Z2843,Z6602,Z2843,Z2843⟩⟩,⟨⟨Z268,Z4247,(R (R Z7486 u52 52) u116 116),Z268⟩,⟨(R u117 Z1067 117),(R (R Z5021 u43 43) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5637,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),Z6853,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4563,(R (R Z7683 u52 52) u116 116),Z440⟩,⟨Z1228,(R (R Z5283 u43 43) u107 107),Z1228,Z1228⟩,⟨Z2260,Z5762,Z2260,Z2260⟩,⟨Z3425,Z6978,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z4793 u76 76),(R (R Z7801 u52 52) u116 116),Z654⟩,⟨Z1594,Z5395,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5993,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,Z7110,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7347,(R u1 Z41 1)⟩,⟨Z895,Z4924,Z895,Z895⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2876,Z6725,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z318 71),(R Z4326 u91 91),(R Z7524 u28 28),(R u71 Z318 71)⟩,⟨Z1118,Z5045,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5664,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z6879 u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4615 u43 43) u107 107),(R (R Z7728 u52 52) u116 116),(R Z487 u76 76)⟩,⟨(R Z1312 u28 28),(R Z5314 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5788,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z4813 u76 76),Z7831,Z705⟩,⟨Z1638,(R Z5437 u91 91),Z1638,Z1638⟩,⟨(R Z2608 u116 116),Z6134,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3675,(R (R Z7143 u52 52) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R Z7393 u52 52) u116 116),Z88⟩,⟨(R Z942 u20 20),(R Z4954 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1859,Z5586,Z1859,Z1859⟩,⟨(R u57 Z2941 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4372,(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5220 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),Z5688,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,Z6906,Z3318,Z3318⟩⟩,⟨⟨Z551,(R Z4734 u76 76),(R Z7750 u28 28),Z551⟩,⟨(R u84 Z1431 84),Z5347,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,(R (R Z5809 u43 43) u107 107),Z2429,Z2429⟩,⟨Z3530,Z7041,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R Z4838 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5459 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6313,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3757,Z7203,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4082,(R Z7456 u104 104),(R u84 Z186 84)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4990,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u117 Z1909 117),(R (R Z5608 u43 43) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6818,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),Z4468,Z7640,(R Z386 u104 104)⟩,⟨(R Z1205 u20 20),Z5248,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2166,(R (R Z5724 u43 43) u107 107),Z2166,Z2166⟩,⟨Z3359,(R (R Z6930 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z626,(R Z4771 u76 76),Z7776,Z626⟩,⟨(R (R Z1496 u94 94) u125 125),Z5374,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2472,Z5842,Z2472,Z2472⟩,⟨Z3575,Z7068,Z3575,Z3575⟩⟩,⟨⟨Z798,(R (R (R Z4859 u43 43) u76 76) u107 107),Z798,Z798⟩,⟨Z1746,(R Z5482 u91 91),Z1746,Z1746⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6442 u52 52) u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3824,Z7261,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R (R Z7270 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),(R Z4865 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1754,(R Z5491 u91 91),Z1754,Z1754⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6498,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4100,(R Z7463 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z1925,(R (R Z5617 u43 43) u107 107),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4479 u43 43) u107 107),(R Z7649 u28 28),(R u1 Z402 1)⟩,⟨(R u84 Z1213 84),(R (R Z5259 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2186,Z5745,Z2186,Z2186⟩,⟨Z3378,(R Z6941 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z635,(R Z4776 u76 76),(R (R Z7785 u52 52) u116 116),Z635⟩,⟨Z1557,Z5381,Z1557,Z1557⟩,⟨(R (R Z2480 u46 46) u64 64),Z5855,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3594,(R Z7077 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7302 u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4886 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),Z5516,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2856,(R Z6677 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z288,Z4266,Z7508,Z288⟩,⟨Z1082,(R (R Z5028 u43 43) u107 107),Z1082,Z1082⟩,⟨Z1977,Z5646,Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6859,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z456,Z4587,(R (R (R Z7695 u28 28) u52 52) u116 116),Z456⟩,⟨(R u57 Z1245 57),Z5292,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2282,Z5768,Z2282,Z2282⟩,⟨Z3437,Z6983,Z3437,Z3437⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4799 u76 76) u91 91),(R (R Z7813 u52 52) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1603,(R Z5423 u91 91),Z1603,Z1603⟩,⟨(R u121 Z2548 121),Z6050,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7119,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3982 u76 76),(R Z7358 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z4939,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,(R (R Z5552 u43 43) u107 107),Z1825,Z1825⟩,⟨(R (R Z2902 u54 54) u64 64),Z6733,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4336 u43 43) u91 91) u107 107),Z7536,(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z5198,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5671,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6887,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4628,(R Z7737 u28 28),Z493⟩,⟨Z1328,(R Z5319 u91 91),Z1328,Z1328⟩,⟨Z2334,(R (R Z5794 u43 43) u107 107),Z2334,Z2334⟩,⟨Z3491,(R (R Z7007 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4826 u76 76),(R Z7843 u104 104),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5445 u43 43) u91 91) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2626,Z6190,Z2626,Z2626⟩,⟨Z3707,(R Z7158 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u76 76),(R (R Z7421 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R Z4965 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5592,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),Z6785,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4396,(R (R Z7616 u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5234,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3331,(R (R Z6915 u52 52) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z561,(R Z4741 u76 76),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z561⟩,⟨Z1447,Z5355,Z1447,Z1447⟩,⟨Z2443,Z5817,Z2443,Z2443⟩,⟨Z3546,(R Z7048 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z754,(R Z4843 u76 76),Z754,Z754⟩,⟨Z1712,(R Z5468 u91 91),Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R (R Z6341 u52 52) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3762,(R Z7248 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R (R Z7281 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4869 u43 43) u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1758,(R Z5496 u91 91),Z1758,Z1758⟩,⟨(R u126 Z2815 126),Z6522,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4215,(R Z7469 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5012 u43 43) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5623 u43 43) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z6845 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4518 u43 43) u107 107),Z7657,(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z5272,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2253,(R (R Z5753 u43 43) u107 107),Z2253,Z2253⟩,⟨Z3385,Z6955,Z3385,Z3385⟩⟩,⟨⟨Z646,(R Z4782 u76 76),Z7791,Z646⟩,⟨Z1571,(R (R Z5385 u43 43) u107 107),Z1571,Z1571⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5866,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R Z7310 u28 28),(R u65 Z34 65)⟩,⟨Z881,(R Z4892 u76 76),Z881,Z881⟩,⟨Z1797,Z5525,Z1797,Z1797⟩,⟨(R u117 Z2862 117),(R (R Z6702 u52 52) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z294,(R (R Z4279 u43 43) u107 107),Z7513,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),Z5034,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5655,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6867 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4596 u43 43) u107 107),(R (R Z7703 u52 52) u116 116),Z472⟩,⟨(R u121 Z1271 121),Z5301,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5776,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3446,(R Z6992 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z683,(R (R Z4803 u76 76) u91 91),(R (R Z7821 u52 52) u116 116),Z683⟩,⟨Z1614,(R Z5429 u91 91),Z1614,Z1614⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6094 u52 52) u116 116),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3651,(R Z7129 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3992 u76 76) u91 91),(R (R Z7375 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z908,Z4946,Z908,Z908⟩,⟨Z1833,Z5571,Z1833,Z1833⟩,⟨(R (R Z2926 u116 116) u128 128),Z6744,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4350 u91 91),(R (R Z7550 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5206,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R (R Z5675 u43 43) u107 107),Z2044,Z2044⟩,⟨Z3257,Z6893,Z3257,Z3257⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4668,(R Z7741 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1339 u94 94),(R Z5326 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5799 u43 43) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3501,(R (R Z7025 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4830 u76 76),(R (R Z7849 u52 52) u116 116),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5449 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6210,Z2652,Z2652⟩,⟨Z3713,Z7173,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4038 u76 76),(R Z7444 u28 28),Z141⟩,⟨(R u84 Z1002 84),Z4979,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,Z5597,Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4418,(R (R Z7628 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R (R Z5708 u43 43) u107 107),Z2151,Z2151⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z4746 u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5361,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2451,Z5822,Z2451,Z2451⟩,⟨Z3564,Z7055,Z3564,Z3564⟩⟩,⟨⟨Z774,(R Z4848 u76 76),Z774,Z774⟩,⟨Z1726,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1726,Z1726⟩,⟨(R u117 Z2755 117),Z6358,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3776,(R Z7253 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R (R Z7290 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5502 u91 91),Z1762,Z1762⟩,⟨Z2830,(R (R Z6593 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z263,Z4227,(R Z7480 u104 104),Z263⟩,⟨(R u117 Z1058 117),Z5018,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1956,Z5632,Z1956,Z1956⟩,⟨(R u57 Z3031 57),Z6849,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4554 u43 43) u107 107),(R (R Z7671 u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R (R Z5279 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2257,(R (R Z5758 u43 43) u107 107),Z2257,Z2257⟩,⟨Z3415,(R Z6972 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z651,(R Z4789 u76 76),(R Z7798 u104 104),Z651⟩,⟨Z1583,Z5391,Z1583,Z1583⟩,⟨(R u57 Z2509 57),Z5962,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,Z7107,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7334,(R u1 Z38 1)⟩,⟨Z889,(R Z4902 u76 76),Z889,Z889⟩,⟨(R Z1815 u107 107),Z5532,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2866 117),Z6720,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z298,(R Z4314 u91 91),Z7519,Z298⟩,⟨Z1109,Z5040,Z1109,Z1109⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6875 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4602 u43 43) u107 107),(R Z7724 u104 104),Z484⟩,⟨Z1288,Z5310,Z1288,Z1288⟩,⟨Z2295,Z5781,Z2295,Z2295⟩,⟨Z3454,(R (R Z6996 u28 28) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4810 u76 76) u91 91),Z7827,(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5434 u43 43) u91 91) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2596,Z6118,Z2596,Z2596⟩,⟨Z3668,(R Z7134 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4011 u76 76),Z7387,(R u65 Z70 65)⟩,⟨Z932,Z4951,Z932,Z932⟩,⟨Z1846,Z5579,Z1846,Z1846⟩,⟨(R u57 Z2933 57),(R Z6754 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4366 u91 91),(R (R Z7562 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z5681,Z2055,Z2055⟩,⟨(R (R Z3261 u125 125) u128 128),Z6901,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z547,Z4704,(R Z7745 u28 28),Z547⟩,⟨Z1361,Z5340,Z1361,Z1361⟩,⟨Z2404,(R (R Z5804 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3521,(R (R Z7034 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z4835 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6294,Z2658,Z2658⟩,⟨Z3737,(R Z7197 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4048 u76 76),(R Z7450 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),Z4985,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1903 117),Z5602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2963 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4436 u43 43) u107 107),Z7636,(R u71 Z365 71)⟩,⟨Z1197,Z5245,Z1197,Z1197⟩,⟨(R Z2161 u46 46),(R (R Z5720 u43 43) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,Z6924,Z3353,Z3353⟩⟩,⟨⟨Z620,(R Z4768 u76 76),Z7772,Z620⟩,⟨Z1487,Z5370,Z1487,Z1487⟩,⟨Z2459,Z5835,Z2459,Z2459⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩,⟨⟨Z787,(R Z4856 u76 76),Z787,Z787⟩,⟨Z1740,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1740,Z1740⟩,⟨(R (R u117 Z2766 117) u125 125),Z6418,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3783,Z7258,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7296,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4880 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5511,Z1771,Z1771⟩,⟨(R Z2848 u53 53),(R (R Z6622 u52 52) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z269,Z4248,(R (R Z7488 u52 52) u116 116),Z269⟩,⟨Z1070,(R (R Z5022 u43 43) u107 107),Z1070,Z1070⟩,⟨(R (R Z1972 u104 104) u110 110),Z5640,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3055 121),(R (R Z6854 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z443,Z4567,(R (R Z7685 u52 52) u116 116),Z443⟩,⟨Z1232,(R (R Z5284 u43 43) u107 107),Z1232,Z1232⟩,⟨Z2261,Z5763,Z2261,Z2261⟩,⟨Z3427,Z6979,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z4794 u76 76),(R (R Z7806 u52 52) u116 116),Z657⟩,⟨Z1595,Z5406,Z1595,Z1595⟩,⟨(R u121 Z2541 121),(R (R Z6022 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7113 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3895 u76 76),Z7349,(R u1 Z42 1)⟩,⟨Z899,Z4927,Z899,Z899⟩,⟨Z1819,(R (R Z5542 u43 43) u107 107),Z1819,Z1819⟩,⟨Z2878,(R Z6726 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4328 u91 91),(R Z7525 u28 28),(R u71 Z319 71)⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5666,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,(R (R Z6881 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4618 u43 43) u107 107),(R (R Z7730 u52 52) u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5315 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5789 u43 43) u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3469,(R Z7000 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R Z4814 u76 76),(R Z7834 u104 104),(R u7 Z707 7)⟩,⟨Z1640,(R Z5438 u91 91),Z1640,Z1640⟩,⟨(R Z2610 u116 116),(R Z6150 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3677,Z7146,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R Z7395 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z4956 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5587,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z6769 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4376,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5221 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z5690,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,(R Z6907 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z553,(R Z4735 u76 76),(R (R (R Z7752 u28 28) u52 52) u116 116),Z553⟩,⟨Z1433,Z5351,Z1433,Z1433⟩,⟨Z2430,(R (R Z5810 u43 43) u107 107),Z2430,Z2430⟩,⟨Z3531,Z7042,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R Z4839 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5462 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z6314,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3758,Z7204,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4083,Z7457,(R Z189 u76 76)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4992,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1911 117),Z5609,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4473,(R (R Z7641 u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R (R Z5249 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,Z5730,Z2171,Z2171⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩,⟨⟨Z628,(R Z4772 u76 76),(R Z7777 u104 104),Z628⟩,⟨(R (R Z1497 u94 94) u125 125),Z5376,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5845,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3579,Z7070,Z3579,Z3579⟩⟩,⟨⟨Z799,(R Z4860 u76 76),Z799,Z799⟩,⟨Z1749,(R Z5483 u91 91),Z1749,Z1749⟩,⟨(R (R u117 Z2771 117) u125 125),Z6446,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3826,Z7262,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R Z7273 u104 104),(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R Z4866 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1755,(R Z5492 u91 91),Z1755,Z1755⟩,⟨(R u126 Z2809 126),Z6502,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,Z7464,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5005,Z1025,Z1025⟩,⟨Z1928,(R (R Z5618 u43 43) u107 107),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4480 u43 43) u107 107),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5266,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2187 u110 110),Z5750,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3380,(R (R Z6944 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z637,(R Z4777 u76 76),(R Z7787 u104 104),Z637⟩,⟨Z1560,(R (R Z5382 u43 43) u107 107),Z1560,Z1560⟩,⟨Z2487,Z5856,Z2487,Z2487⟩,⟨Z3596,Z7078,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R (R Z7305 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4887 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),Z5519,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2858,(R (R (R Z6681 u52 52) u104 104) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z290,Z4274,Z7509,Z290⟩,⟨Z1088,Z5029,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5650,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6861 u52 52) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4590 u43 43) u107 107),(R Z7696 u28 28),Z459⟩,⟨(R u57 Z1248 57),Z5295,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,Z5769,Z2285,Z2285⟩,⟨Z3439,Z6988,Z3439,Z3439⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4800 u76 76) u91 91),(R (R Z7815 u52 52) u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),(R Z5424 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6054,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,Z7120,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u76 76),(R Z7359 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R (R Z4943 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,(R (R Z5553 u43 43) u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6737,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4338 u91 91),(R (R Z7537 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R (R Z5199 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2024 u104 104),(R (R Z5672 u43 43) u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩⟩,⟨⟨Z514,Z4644,(R Z7738 u28 28),Z514⟩,⟨(R Z1336 u94 94),(R Z5320 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2336,(R (R Z5795 u43 43) u107 107),Z2336,Z2336⟩,⟨Z3495,(R (R Z7014 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R Z4827 u76 76),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u7 Z719 7)⟩,⟨(R Z1657 u128 128),(R Z5446 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2632,Z6197,Z2632,Z2632⟩,⟨Z3708,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4028 u76 76),(R Z7439 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z4966,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6786,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4400,(R Z7624 u104 104),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5235,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5705,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,Z6917,Z3333,Z3333⟩⟩,⟨⟨Z564,(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z7763 u28 28),Z564⟩,⟨Z1461,Z5356,Z1461,Z1461⟩,⟨(R Z2448 u107 107),Z5818,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3547,Z7049,Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4844 u76 76),Z758,Z758⟩,⟨Z1718,(R Z5471 u91 91),Z1718,Z1718⟩,⟨(R u117 Z2749 117),(R (R Z6342 u52 52) u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3763,(R Z7249 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R (R Z7285 u52 52) u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z811,(R (R (R Z4870 u43 43) u76 76) u107 107),Z811,Z811⟩,⟨Z1759,(R Z5497 u91 91),Z1759,Z1759⟩,⟨(R u126 Z2816 126),(R (R Z6526 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4218 u43 43) u107 107),(R (R Z7472 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),Z5013,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5624 u43 43) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4520 u43 43) u107 107),(R (R Z7658 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5275,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2254,(R (R Z5754 u43 43) u107 107),Z2254,Z2254⟩,⟨Z3386,Z6956,Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z4783 u76 76),(R (R Z7792 u52 52) u116 116),Z647⟩,⟨Z1574,(R (R Z5387 u43 43) u107 107),Z1574,Z1574⟩,⟨(R (R Z2505 u104 104) u128 128),Z5868,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3614,Z7087,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z7320,Z35⟩,⟨Z882,(R Z4893 u76 76),Z882,Z882⟩,⟨Z1803,Z5529,Z1803,Z1803⟩,⟨(R u117 Z2863 117),(R (R Z6710 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z295,Z4284,Z7514,Z295⟩,⟨Z1103,Z5036,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5657,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6869 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4598 u43 43) u107 107),(R (R Z7710 u52 52) u116 116),Z473⟩,⟨(R u121 Z1279 121),Z5302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5777,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3449,(R Z6993 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z689,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),Z7822,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5430 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6102,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3656,(R Z7130 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u76 76),(R Z7378 u104 104),(R u65 Z67 65)⟩,⟨Z910,Z4947,Z910,Z910⟩,⟨Z1836,Z5574,Z1836,Z1836⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6746 u52 52) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4358 u91 91),(R Z7558 u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5208 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,(R (R Z5677 u43 43) u107 107),Z2047,Z2047⟩,⟨(R (R Z3258 u125 125) u128 128),Z6895,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4683,(R Z7742 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1340 u94 94),Z5327,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5800 u43 43) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3505,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4831 u76 76),(R (R Z7851 u52 52) u116 116),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5452 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z6214 u104 104),Z2655,Z2655⟩,⟨Z3715,Z7176,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4040 u76 76),(R Z7445 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z4981,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1894 u53 53),Z5598,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2957 121),Z6794,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4420,(R (R Z7630 u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u46 46),Z5715,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z6921,Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4748 u76 76),(R (R (R Z7768 u28 28) u52 52) u116 116),Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5364 u43 43) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),Z5825,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩,⟨⟨Z777,(R (R (R Z4850 u43 43) u76 76) u107 107),Z777,Z777⟩,⟨Z1729,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1729,Z1729⟩,⟨(R u117 Z2757 117),(R (R Z6394 u52 52) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3778,(R Z7254 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7293,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4875 u43 43) u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,(R Z5506 u91 91),Z1763,Z1763⟩,⟨Z2832,(R (R Z6594 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z266,Z4231,(R (R (R Z7481 u52 52) u104 104) u116 116),Z266⟩,⟨(R u117 Z1062 117),Z5019,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z6851 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4556 u43 43) u107 107),(R Z7673 u104 104),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R (R Z5280 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2258,(R (R Z5759 u43 43) u107 107),Z2258,Z2258⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R (R Z4790 u43 43) u76 76) u107 107),Z7799,Z652⟩,⟨Z1588,Z5392,Z1588,Z1588⟩,⟨(R u57 Z2515 57),Z5978,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,(R Z7108 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,Z7337,(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R Z4903 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),(R (R Z5533 u43 43) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2868,(R Z6721 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R Z4320 u91 91),(R (R Z7520 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1112,Z5041,Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5662,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z6876 u52 52) u104 104) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4610 u43 43) u107 107),(R (R (R Z7725 u52 52) u104 104) u116 116),Z485⟩,⟨(R (R Z1310 u28 28) u30 30),Z5312,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2308,Z5782,Z2308,Z2308⟩,⟨Z3455,(R Z6997 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4811 u76 76) u91 91),(R (R Z7828 u52 52) u116 116),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5435 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6122,Z2605,Z2605⟩,⟨Z3670,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u76 76),(R Z7389 u104 104),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z4952 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨(R u57 Z2939 57),(R Z6759 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4368 u91 91),(R (R Z7586 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5214 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R Z3263 u125 125),Z6903,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z548,Z4724,(R (R (R Z7746 u28 28) u52 52) u116 116),Z548⟩,⟨(R Z1363 u28 28),(R (R Z5343 u43 43) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R (R Z5805 u43 43) u107 107),Z2409,Z2409⟩,⟨Z3527,Z7037,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z740 71),(R Z4836 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5456 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6298,Z2659,Z2659⟩,⟨Z3754,Z7198,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4058,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z1013 84),Z4986,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1905 117),Z5606,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6808 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R Z7638 u104 104),(R u71 Z366 71)⟩,⟨Z1202,Z5246,Z1202,Z1202⟩,⟨(R Z2162 u46 46),(R (R Z5722 u43 43) u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩,⟨⟨Z621,(R (R Z4769 u76 76) u91 91),Z7773,Z621⟩,⟨Z1490,Z5371,Z1490,Z1490⟩,⟨Z2461,Z5837,Z2461,Z2461⟩,⟨Z3572,Z7060,Z3572,Z3572⟩⟩,⟨⟨Z788,(R Z4857 u76 76),Z788,Z788⟩,⟨Z1741,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1741,Z1741⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6430 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3787,Z7259,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7297 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4881 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),(R (R Z5512 u43 43) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2852 117),(R Z6634 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z270,Z4251,(R Z7502 u28 28),Z270⟩,⟨Z1076,(R (R Z5023 u43 43) u107 107),Z1076,Z1076⟩,⟨(R (R Z1974 u104 104) u110 110),Z5641,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6856,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z446,Z4582,(R Z7688 u28 28),Z446⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨Z2262,Z5765,Z2262,Z2262⟩,⟨Z3428,(R (R Z6980 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z663,(R Z4796 u76 76),(R Z7808 u104 104),Z663⟩,⟨(R Z1600 u91 91),Z5409,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2542 121),Z6034,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7115,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,(R (R Z7351 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4930,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,Z5543,Z1820,Z1820⟩,⟨Z2888,Z6727,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),(R Z4330 u91 91),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5054,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5667,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R (R Z6883 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4620 u43 43) u107 107),(R Z7733 u28 28),(R Z489 u76 76)⟩,⟨Z1316,(R Z5316 u91 91),Z1316,Z1316⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5790 u43 43) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3470,Z7001,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4817 u43 43) u76 76) u107 107),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u7 Z710 7)⟩,⟨Z1649,(R Z5441 u91 91),Z1649,Z1649⟩,⟨Z2611,(R (R Z6162 u52 52) u116 116),Z2611,Z2611⟩,⟨Z3689,(R Z7147 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4020 u76 76),Z7402,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z4958 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5588,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4386 u43 43) u107 107),(R (R Z7603 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5222,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5691,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z6909,Z3322,Z3322⟩⟩,⟨⟨Z555,(R (R Z4736 u76 76) u91 91),(R (R Z7754 u28 28) u104 104),Z555⟩,⟨(R u84 Z1435 84),Z5352,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2435,(R (R Z5814 u43 43) u107 107),Z2435,Z2435⟩,⟨Z3533,(R Z7043 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4840 u43 43) u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),Z6318,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,Z4084,Z7458,Z194⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4993 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 Z1914 117),Z5612,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6837 u52 52) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R Z7644 u28 28),(R u1 Z392 1)⟩,⟨(R Z1208 u20 20),Z5251,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨Z3373,(R Z6936 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z629,(R Z4773 u76 76),Z7778,Z629⟩,⟨(R (R Z1498 u94 94) u125 125),Z5377,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5846,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3589,(R Z7072 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z800,(R Z4861 u76 76),Z800,Z800⟩,⟨Z1750,(R Z5485 u91 91),Z1750,Z1750⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6450,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3827,(R (R Z7263 u52 52) u116 116),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34808 ok34808)
