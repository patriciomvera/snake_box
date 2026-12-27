import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s37446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301926952) (lf 909828290939273254) (lf 57349)) (node (lf 1008911880251736208) (lf 116559775973460) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1630279) (lf 15033172054) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091))) (node (node (lf 9731907717) (lf 116557292945492) (lf 1071964475802632260) (lf 9731907717)) (node (lf 103915460059301) (lf 14630469684) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 1130511267736879112) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388927) (lf 7453277314084833198088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 8486367050803601473564) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 134702523662358) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 909828289194442764) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 12885426216) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117051) (lf 9371981922920320254016) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 882787995705966614) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597573) (lf 9328836660) (lf 7969903258232626429990) (lf 1597573)) (node (lf 1351717) (lf 125359359361120) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 138003205521488) (lf 1859763) (lf 1859763))) (node (node (lf 702640716170477700) (lf 1035951068658057312) (lf 7453367415764194721854) (lf 702640716170477700)) (node (lf 7449485359) (lf 837769592020877366) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 8191210127429340741640) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 10469687324) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 9150539925943575281722) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1103472078994309146) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 7453160227091591118868) (lf 3424565) (lf 3424565))) (node (node (lf 156132597514252) (lf 1117012562409111592) (lf 156132597514252) (lf 156132597514252)) (node (lf 9371810785588751483038) (lf 8265123239698251857992) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789637) (lf 1130514568553513002) (lf 15369789637) (lf 15369789637)) (node (lf 3244399) (lf 972878684917268506) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 125356540485686) (lf 7969903260431649685546) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1116992771199516724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125705) (lf 9150621011627589025888) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 17046790270) (lf 8191327254005001420868) (lf 1302673)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 137998105182220) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 10134659209) (lf 136349911810076) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 1144039662160953402) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 1130525562596212762) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7453340371076686266388) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 1409076) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 1008922871206690900) (lf 12953526449) (lf 12953526449)) (node (lf 15503777959) (lf 138000521101360) (lf 15503777959) (lf 15503777959)) (node (lf 3473785) (lf 7453232293481722200100) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 1008911878707740736) (lf 7969903263730184568880) (lf 1105927)) (node (lf 1400875) (lf 13422362676) (lf 1400875) (lf 1400875)) (node (lf 5436432397) (lf 1130484879457419272) (lf 5436432397) (lf 5436432397)) (node (lf 1121531563521802424) (lf 7305649318299359805448) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 1116987276057837596) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 138001058529300) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195163) (lf 8781316788803793485836) (lf 3195163) (lf 3195163))) (node (node (lf 1777849) (lf 837769590141796392) (lf 1777849) (lf 1777849)) (node (lf 12953559197) (lf 9371900858127027437632) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 1130514568150859812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457353) (lf 7453232285785140805654) (lf 3457353) (lf 3457353))) (node (node (lf 1302685) (lf 1144016571477246010) (lf 1302685) (lf 1302685)) (node (lf 8338874188302428700867) (lf 15302557780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136354878750920) (lf 138003608961118) (lf 136354878750920) (lf 136354878750920)) (node (lf 85771235524636) (lf 7453376408669798318116) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548869) (lf 136348502523944) (lf 1071957877524906022) (lf 548869)) (node (lf 3422855203) (lf 1117009267364134996) (lf 3422855203) (lf 3422855203)) (node (lf 47834057990211) (lf 1867862) (lf 47834057990211) (lf 47834057990211)) (node (lf 2056437) (lf 134703462613062) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 119855827861590) (lf 999907981276201030) (lf 221195)) (node (lf 97318390243469) (lf 1117015860944044084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 1148555360443678910) (lf 882806691161735176) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013756563) (lf 1026930676672823324) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 9150449853951027707962) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 1103490770423824406) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162411) (lf 7453367388276404027404) (lf 3162411) (lf 3162411))) (node (node (lf 102815008776339) (lf 125357747929128) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117039) (lf 954873077937373256) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556769360) (lf 137999850012710) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244383) (lf 972859988790345750) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1204363) (lf 425991) (lf 999890383050244134) (lf 1204363)) (node (lf 94569074278532) (lf 1144037462198173792) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1144039664308437082) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007269) (lf 138004682096720) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 1117015862219309152) (lf 891817185193279550) (lf 139275)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 1130493675819008012) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1026940572277620764) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 12482953274) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 1130500273828397082) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031))) (node (node (lf 10537361549) (lf 1117015860944044072) (lf 10537361549) (lf 10537361549)) (node (lf 175926223028272) (lf 9371927884122838220872) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 8191210137324945391642) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 909828291610361904) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1144016568389681204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 9372063005305799114848) (lf 13490495625) (lf 13490495625)) (node (lf 17114783975) (lf 828744803935240200) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433739) (lf 954848888546983964) (lf 999907975236288582) (lf 1433739)) (node (lf 1369121227842846736) (lf 1008906378532274230) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 117112149942421) (lf 1103512759985618956) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455))) (node (node (lf 1515671) (lf 102266124582952) (lf 1515671) (lf 1515671)) (node (lf 105015911276715) (lf 139650460008506) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 1103475378200330276) (lf 15101304989) (lf 15101304989)) (node (lf 3506497) (lf 891794095449096212) (lf 3506497) (lf 3506497))) (node (node (lf 6375596055) (lf 1008906383632629814) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1117009263874195540) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 1130534360165761072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3219847) (lf 7305703376888051138596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 954873081494143048) (lf 882809992917844030) (lf 581639)) (node (lf 10994520702000933650442) (lf 1008922871206674484) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436383245) (lf 1130488177992351752) (lf 5436383245) (lf 5436383245)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413))) (node (node (lf 9731940489) (lf 7379517370382741323804) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 1117018064128245814) (lf 12550856883) (lf 12550856883)) (node (lf 65426780905495) (lf 1103492969312894996) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375389) (lf 6272586616372495335436) (lf 3375389) (lf 3375389))) (node (node (lf 32437673631771) (lf 1035927976698888232) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244535) (lf 1116998268757917760) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 1103503965503078436) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178833) (lf 7453277321781414592534) (lf 3178833) (lf 3178833))) (node (node (lf 1843359) (lf 1008911881190768704) (lf 1843359) (lf 1843359)) (node (lf 117111478853827) (lf 9371981933915436531796) (lf 117111478853827) (lf 117111478853827)) (node (lf 13503584176538181550126) (lf 1130512370872401982) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 10469212171) (lf 8781559996377811468324) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 286739) (lf 136350985674872) (lf 8191210143922015158310) (lf 286739)) (node (lf 12013838499) (lf 126455380754518) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1117019159478976598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 1103512763877933126) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 1138774) (lf 999910180299456586) (lf 1269899)) (node (lf 792728653582860428) (lf 136354743648308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1130522262853320712) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 972878683709308936) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122323) (lf 9371846795140289593372) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 8043681238323460374586) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 134700241387542) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 7969885229540465754124) (lf 3309867) (lf 3309867))) (node (node (lf 8043492070650799079562) (lf 1008922871206674472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866551) (lf 9150539933640156676168) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305049) (lf 1103512761730449446) (lf 15101305049) (lf 15101305049)) (node (lf 3408225) (lf 7453232287984164061210) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 136348770959412) (lf 972878685991010346) (lf 1597587)) (node (lf 1026915284114751620) (lf 139653278957694) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 136354072559706) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 7010393326728413020168) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1867787) (lf 972881979022901310) (lf 253963)) (node (lf 11879702695) (lf 8265006136212335362102) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 8191246156226359771144) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044238822162438) (lf 123155772080156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 1026940574290886714) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 1103489671180615706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 7453277320681902964756) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186389) (lf 139653278580776) (lf 103914386186389) (lf 103914386186389)) (node (lf 21475369008) (lf 15302459464) (lf 21475369008) (lf 21475369008)) (node (lf 13208400242012121219142) (lf 138001058758704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473779) (lf 909811792493494298) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 981886979388424203) (lf 7305766433879904206896) (lf 13221568645)) (node (lf 1035927981531652230) (lf 1008911876090232884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107521091) (lf 17047519358) (lf 6107521091) (lf 6107521091)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 10469310492) (lf 1071975465952673872) (lf 1695879)) (node (lf 11879702701) (lf 1116992771199778870) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 1103466581033435156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227925) (lf 828743704692031500) (lf 3227925) (lf 3227925))) (node (node (lf 14564139159) (lf 15302230056) (lf 14564139159) (lf 14564139159)) (node (lf 9224227824150620029082) (lf 8043681241621995257920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 134702523777060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 7969903248337021779988) (lf 3162439) (lf 3162439))) (node (node (lf 1564831) (lf 900822191598796858) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 119860995244116) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 134703463465030) (lf 16711999717) (lf 16711999717)) (node (lf 3408255) (lf 882806693040783396) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1630343) (lf 1008916276754251848) (lf 972881985465417790) (lf 1630343)) (node (lf 6862972516324592599178) (lf 119852807929908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1130494775062216712) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 747672310303211528) (lf 1810621) (lf 1810621))) (node (node (lf 11879456905) (lf 9150404801462079504412) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 9371981917422762115126) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1103466581167652886) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 7453232280287582666764) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 864793387331960872) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 9371927879724791709760) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699612367) (lf 1130496976098770982) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391829) (lf 972878684648833046) (lf 3391829) (lf 3391829))) (node (node (lf 1843357) (lf 1116998272247857216) (lf 1843357) (lf 1843357)) (node (lf 125907571875973) (lf 1008926169741606998) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114718383) (lf 1103500668712976446) (lf 17114718383) (lf 17114718383)) (node (lf 9060122664) (lf 7453250308979743342630) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 1106053) (lf 109960491499572) (lf 891803991053746214) (lf 1106053)) (node (lf 15235080355) (lf 1035947772606201946) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1144050653250650198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056419) (lf 1103500669518282826) (lf 2056419) (lf 2056419))) (node (node (lf 9887580933094851559428) (lf 1117012563415990362) (lf 130854232637520) (lf 9887580933094851559428)) (node (lf 1433647) (lf 16643981364) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 1130534357481406472) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 7305766411889671651336) (lf 3252619) (lf 3252619))) (node (node (lf 10182981046450943836164) (lf 9150539909450900865052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 9150485882748046737466) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 1103503964563554326) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244337) (lf 8781559983183671934988) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 123151745466408) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 1035937872303800392) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913024035) (lf 138001058709546) (lf 6913024035) (lf 6913024035)) (node (lf 3359079) (lf 882806692369694746) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 8781505956480817807402) (lf 872488965)) (node (lf 30239724216359) (lf 1144050656337707128) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 15302656096) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523800663) (lf 630578719991365640) (lf 8523800663) (lf 8523800663))) (node (node (lf 647199) (lf 16643981323) (lf 8191246189211708604484) (lf 647199)) (node (lf 12819226795) (lf 9150449851752004452406) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1103490769752735756) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 8191264170624869285896) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 1117018062383415324) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1026943872825819194) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 134700509823002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211583) (lf 909828289731313684) (lf 3211583) (lf 3211583))) (node (node (lf 14832345229) (lf 17046683688) (lf 14832345229) (lf 14832345229)) (node (lf 12953575601) (lf 136352864600136) (lf 12953575601) (lf 12953575601)) (node (lf 15504007335) (lf 1130512369932877872) (lf 15504007335) (lf 15504007335)) (node (lf 3375481) (lf 8191327230915257237530) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 7453367408067613327408) (lf 11074183301)) (node (lf 26940786663433) (lf 954873077803057204) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860392116362) (lf 139654620758136) (lf 119860392116362) (lf 119860392116362)) (node (lf 25233924184) (lf 7453178234893030866952) (lf 25233924184) (lf 25233924184))) (node (node (lf 7600842271574581133446) (lf 954857689472204828) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 9150566945342316298294) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 1130494775867523092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 12416360585) (lf 109955995041832) (lf 12416360585) (lf 12416360585)) (node (lf 12953559227) (lf 9371846814931498893376) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 1103489671851704356) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293511) (lf 7453178242589612261398) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 125356809224250) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 123159530176596) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 16443179088) (lf 2040037) (lf 2040037)) (node (lf 9060024331) (lf 972878685588357156) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9740205138888510980100) (lf 13422911560) (lf 909834889216999492) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 704564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640414) (lf 7969759126551875895304) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812111379) (lf 9150422815860589019164) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 7379562422871689527354) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 1103473178237517846) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 792710505600253964) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1116994970222805032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 9150593972437638709312) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479582) (lf 138001058676774) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3359063) (lf 7453340372176197894166) (lf 3359063) (lf 3359063))) (node (node (lf 1581201) (lf 1008916279237279816) (lf 1581201) (lf 1581201)) (node (lf 1026930679425286276) (lf 1117012562409111638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1949872) (lf 1130534361105285182) (lf 1949872) (lf 1949872)) (node (lf 116557292929064) (lf 7969786164642314584102) (lf 116557292929064) (lf 116557292929064)))))) (node (node (node (node (node (lf 90117) (lf 126452897726504) (lf 101166210482214) (lf 90117)) (node (lf 1335331) (lf 981901278542774356) (lf 1335331) (lf 1335331)) (node (lf 43435608825923) (lf 1117015860944044118) (lf 43435608825923) (lf 43435608825923)) (node (lf 679987) (lf 1103512763743715396) (lf 679987) (lf 679987))) (node (node (lf 900799099506311300) (lf 116557561380948) (lf 909835988728627270) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1117012562409111604) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 140204310257855) (lf 792708306576998408) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1026926280639512634) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 138001058545686) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424553) (lf 101164465651724) (lf 3424553) (lf 3424553))) (node (node (lf 102814874558611) (lf 1116998268757737512) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372719) (lf 136352327729216) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 1103492970520854566) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359067) (lf 7969885235038023893014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 119852807651339) (lf 8191264187117543702566) (lf 1204359)) (node (lf 1315073083908046852) (lf 1035951071141085280) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535120453701) (lf 9371954915616207143002) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 134705073340496) (lf 1728691) (lf 1728691))) (node (node (lf 774698310208405636) (lf 15033171979) (lf 882809985938522174) (lf 774698310208405636)) (node (lf 3154468903) (lf 8043618185729653817398) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1103466580496564236) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 1116978477548617756) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 9371900854828492554298) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 1130493676758532122) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 8191029990041315360788) (lf 3473717) (lf 3473717))) (node (node (lf 1279038238836817932) (lf 1144034160575987752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371810785588483047582) (lf 1026940575230410824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789605) (lf 138000118448170) (lf 15369789605) (lf 15369789605)) (node (lf 3285391) (lf 999900282681540634) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 125356539822091) (lf 8191264189316566958122) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 102260353220660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 9371981940512506298464) (lf 13490512009) (lf 13490512009)) (node (lf 17114800375) (lf 7453151213295266594824) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433745) (lf 819740897712603164) (lf 909835981749305414) (lf 1433745)) (node (lf 1450033) (lf 1026937275487518774) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 1103500665357533196) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 8781623031379431981064) (lf 3211535) (lf 3211535))) (node (node (lf 12416376981) (lf 139648446742556) (lf 12416376981) (lf 12416376981)) (node (lf 1414162721943142426) (lf 126456320278586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 1130534358689366042) (lf 14832853205) (lf 14832853205)) (node (lf 3375425) (lf 855765298430066708) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 136350985551924) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118384) (lf 125358553350228) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143526599) (lf 1130522265537675312) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506553) (lf 7969741127546529169444) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 12885426187) (lf 972874282441506864) (lf 73735)) (node (lf 10994520702000933650442) (lf 1117002666804314164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 614469) (lf 1103464381204840456) (lf 614469) (lf 614469)) (node (lf 2089211) (lf 7453223270889304653832) (lf 2089211) (lf 2089211))) (node (node (lf 3288473609) (lf 125354794975260) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 9150593966940080570422) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1103486372243030036) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 7231799293808627335180) (lf 3244315) (lf 3244315))) (node (node (lf 14564139145) (lf 954863182198259752) (lf 14564139145) (lf 14564139145)) (node (lf 12684992669) (lf 981890277923536960) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 134701180911652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 747680006884605974) (lf 3195211) (lf 3195211))) (node (node (lf 12953313437) (lf 900825490133680192) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 1117018066141511764) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 134706147819630) (lf 1957999) (lf 1957999)) (node (lf 837755296490422283) (lf 891802891542118436) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 155659) (lf 136348770959400) (lf 7231979452087373643814) (lf 155659)) (node (lf 2886000675) (lf 119858310889558) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 136354743648342) (lf 56630151012419) (lf 56630151012419)) (node (lf 2007267) (lf 138001997496390) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 123154362794070) (lf 1071965575314260038) (lf 352267)) (node (lf 103915728511117) (lf 1144037459110920244) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 134699301863432) (lf 16040714443) (lf 16040714443)) (node (lf 1148555360443547838) (lf 891813890416492552) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161240211) (lf 8486403079600620503068) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 9371810782835944980538) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 1130512368188047382) (lf 15101272277) (lf 15101272277)) (node (lf 3195179) (lf 882782498147827724) (lf 3195179) (lf 3195179))) (node (node (lf 120409073901723) (lf 13422362664) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117023) (lf 8265096218100487585864) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025212121) (lf 1103500667102363686) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277151) (lf 8191327228716233981974) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 1105972) (lf 8191327237512327004198) (lf 1335435)) (node (lf 125355869642914) (lf 126459139424358) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 1130534362850115672) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 1144037459715145824) (lf 7969885257028256448574) (lf 253969)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1103473177566429196) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 8191237149027105013768) (lf 3383707) (lf 3383707))) (node (node (lf 47832447049751) (lf 9150566931048665137180) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 1116994970223034426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 134702523695130) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408183) (lf 7231871355800711905300) (lf 3408183) (lf 3408183))) (node (node (lf 12684861595) (lf 126459138850856) (lf 12684861595) (lf 12684861595)) (node (lf 21475369022) (lf 123158724870216) (lf 21475369022) (lf 21475369022)) (node (lf 61029808365639) (lf 1103512761998884906) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359091) (lf 7453367395972985421850) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 101166881570864) (lf 9463472261)) (node (lf 819750800901554310) (lf 900825483422728244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270217) (lf 15436906598) (lf 14564270217) (lf 14564270217)) (node (lf 17114783927) (lf 7305586267904576503816) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695883) (lf 1008892084880736284) (lf 8191327255104513048646) (lf 1695883)) (node (lf 1369129474381430800) (lf 125356540084278) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510599237829) (lf 1130534357749841932) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 1777815) (lf 116559775957032) (lf 1777815) (lf 1777815)) (node (lf 105015911211163) (lf 9372062984415078187066) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 1130496975964553252) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 7969885233938512265236) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 125356540788790) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1144030862041071700) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 134702926594110) (lf 135805189808295) (lf 135805189808295)) (node (lf 3416479) (lf 7453277329477995986980) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 109960223178824) (lf 891817192172601406) (lf 1122439)) (node (lf 96218878664867) (lf 14227767348) (lf 96218878664867) (lf 96218878664867)) (node (lf 663565) (lf 1103472077786349576) (lf 663565) (lf 663565)) (node (lf 2056381) (lf 7231871349203642138632) (lf 2056381) (lf 2056381))) (node (node (lf 1187981) (lf 1026920781068025884) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 1144039661892517942) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 134700107169812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391773) (lf 7453178237092054122508) (lf 3391773) (lf 3391773))) (node (node (lf 50029859676187) (lf 12214255656) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956091) (lf 8265123235300205346880) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 1130525563267301412) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244369) (lf 891813891356016662) (lf 3244369) (lf 3244369))) (node (node (lf 15101075615) (lf 125357211877440) (lf 15101075615) (lf 15101075615)) (node (lf 125907571876035) (lf 136353669906516) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503584176538181550126) (lf 1103492972131467326) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1116978478555529244) (lf 972867685371740196) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548883) (lf 100059182432267) (lf 7305793449980110340134) (lf 548883)) (node (lf 15235063971) (lf 1409110) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1144040757645852758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 1130534361642156102) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 136348502523990) (lf 1071967774337515594) (lf 1400971)) (node (lf 846773498580123788) (lf 139653278580788) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1071978770998051014) (lf 1103503963624030216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 954848888681562140) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 8265042167208377647162) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 137998776270870) (lf 15101272265) (lf 15101272265)) (node (lf 3326251) (lf 8191246158425383026700) (lf 3326251) (lf 3326251))) (node (node (lf 8043618172539944263818) (lf 125358553333800) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866543) (lf 9371900862525073948744) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709958095064) (lf 1130534359494672422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440993) (lf 8191102050933888303130) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 139647305891892) (lf 999900283755282474) (lf 1597603)) (node (lf 125355869642884) (lf 15436447846) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 139652607492186) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 7231754255613330292744) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1867915) (lf 8191327250706466537534) (lf 385035)) (node (lf 12819243183) (lf 1026926280371077174) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 134702523580428) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 8781541966586139164680) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291965446) (lf 9371954881531346681884) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 119859250413626) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1103490770692259866) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 792714903646765076) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230797) (lf 1117019159478976552) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575613) (lf 1117018065336205384) (lf 12953575613) (lf 12953575613)) (node (lf 13208400238163494748198) (lf 1130507971886301232) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506547) (lf 8191264180520473935898) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000375941) (lf 981886982677020730) (lf 7453340386469849055280) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 125357210992692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 136354877866086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 206716307161176) (lf 8191029983444245594120) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433759) (lf 1116978477548240924) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8265123229802647207990) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406036) (lf 1130488178797658132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 1220745) (lf 126455380754472) (lf 1220745) (lf 1220745)) (node (lf 9224227824150619963546) (lf 8265042170506912530496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 138001058660388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 972858889278717972) (lf 3211591) (lf 3211591))) (node (node (lf 1826975) (lf 102266124812346) (lf 1826975) (lf 1826975)) (node (lf 14161584323) (lf 9150566961834990714964) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 138001998348358) (lf 2040039) (lf 2040039)) (node (lf 3441023) (lf 891813892295540772) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122313) (lf 125357748445256) (lf 999903583229689918) (lf 1122313)) (node (lf 783720904639398026) (lf 123151745466420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1130496974085505032) (lf 5436465227) (lf 5436465227)) (node (lf 137455329837244) (lf 7969741112153366380552) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1450129) (lf 7379535384781250838556) (lf 1450129) (lf 1450129)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 8191102043237306908684) (lf 3195173) (lf 3195173))) (node (node (lf 50029859659795) (lf 900822184887795752) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216705591) (lf 1026943873228472384) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 1103478676869480486) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424597) (lf 999900282413105174) (lf 3424597) (lf 3424597))) (node (node (lf 12953297041) (lf 954873083708735560) (lf 12953297041) (lf 12953297041)) (node (lf 125908377182341) (lf 125358956036182) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773452463) (lf 1130522266477199422) (lf 140203773452463) (lf 140203773452463)) (node (lf 100064618266664) (lf 828759099599880230) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 1138821) (lf 116557561364532) (lf 7969885243834116915238) (lf 1138821)) (node (lf 12013887651) (lf 14631141466) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1026943874973302874) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 1144034161180262490) (lf 999917876880851032) (lf 95118293082253)) (node (lf 3288719403) (lf 17046683700) (lf 3288719403) (lf 3288719403)) (node (lf 5436416017) (lf 1103463281961631756) (lf 5436416017) (lf 5436416017)) (node (lf 3260675) (lf 7453340364479616499720) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 981870486714236956) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 9371846811632964010042) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 972854491232206860) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 15301525544) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 13422477384) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 891813891624452122) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 100064618528822) (lf 882798990822244394) (lf 1409359877)) (node (lf 56628003282983) (lf 900819985864507444) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 1117018066946818144) (lf 13490512069) (lf 13490512069)) (node (lf 8523800631) (lf 7969624018563054534664) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 16644137080) (lf 7969903274725300846660) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 9371810780636921724982) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1130512367516958732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 8781559980984648679432) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 1144039660147687452) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 137999044706330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244351) (lf 101165002522644) (lf 3244351) (lf 3244351))) (node (node (lf 121506572181645) (lf 1144050653250650152) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 139651399532616) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 1103492971191943216) (lf 16040911047) (lf 16040911047)) (node (lf 3408249) (lf 8781650062872800903194) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 1144016568389681163) (lf 882802289357127728) (lf 13221666949)) (node (lf 26940786647049) (lf 1008916274136809524) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 1103458883646619656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130777) (lf 693629114774667272) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187857) (lf 125355869569052) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 9371927874227233570870) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 1103475377126588436) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293463) (lf 666609716033650700) (lf 3293463) (lf 3293463))) (node (node (lf 14564139157) (lf 15301247016) (lf 14564139157) (lf 14564139157)) (node (lf 12685107373) (lf 8265096213702441074752) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 1103490771363348516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 8191048005539336503318) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 1035930180420157498) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 1876169) (lf 16845832272) (lf 1876169) (lf 1876169)) (node (lf 100064618266635) (lf 1071957877390688292) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 79791760605864921497911300) (lf 1117002667811340360) (lf 107764488208452) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 136347495612468) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 138001058430984) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563640382) (lf 828759097586614280) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812127763) (lf 9371783744745506291740) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 7822284280641524072506) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882121) (lf 1130494776001740822) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 855785093665898508) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1144016568389681192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608588390430) (lf 15302393920) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161129118) (lf 1130507971215212582) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424599) (lf 7969849206241004863510) (lf 3424599) (lf 3424599))) (node (node (lf 1843345) (lf 13423181896) (lf 1843345) (lf 1843345)) (node (lf 8412670170696942895236) (lf 1144034160575987798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974947) (lf 1103490773510832196) (lf 974947) (lf 974947)) (node (lf 9060401192) (lf 855785095410728998) (lf 9060401192) (lf 9060401192)))))) (node (node (node (node (node (lf 155653) (lf 1105960) (lf 972878685722574886) (lf 155653)) (node (lf 2617548835) (lf 125358554054740) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1144037459110920278) (lf 56630151028807) (lf 56630151028807)) (node (lf 1666396739890462770) (lf 1130534361507938372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1138699) (lf 1008922874092453972) (lf 108863999836230) (lf 1138699)) (node (lf 103915460059277) (lf 1144034160575987764) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 1130512367248523272) (lf 7449862223) (lf 7449862223)) (node (lf 140203773386943) (lf 7969786148149640167432) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161687) (lf 8486367067296275890234) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691792317210438565960) (lf 1130507970141470742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3457321) (lf 972878683977744396) (lf 3457321) (lf 3457321))) (node (node (lf 120407060603027) (lf 954873077803057192) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 139650862661696) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 1130514568285077542) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391835) (lf 8191246163922941165590) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 119856096297012) (lf 8781559997477323096102) (lf 1335431)) (node (lf 125905692565667) (lf 15033794656) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 15302606938) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 138003608223824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907479523466) (lf 15033524320) (lf 7969876249829001691198) (lf 774704907479523466)) (node (lf 4228243499) (lf 1026922981836144694) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 1130488178260787212) (lf 5704933443) (lf 5704933443)) (node (lf 3449251) (lf 7453367386077380771848) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 1144000075715493916) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 981886979388653626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 1130494776270176282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 7453178241490100633620) (lf 3506485) (lf 3506485))) (node (node (lf 156132597465100) (lf 125359358738472) (lf 156132597465100) (lf 156132597465100)) (node (lf 9371806279240076607646) (lf 119860189937736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369543845) (lf 1103500667370799146) (lf 15369543845) (lf 15369543845)) (node (lf 3309935) (lf 1071957876719599642) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 12214255623) (lf 8781559999676346351658) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 125356808290356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 136354475212896) (lf 14564270277) (lf 14564270277)) (node (lf 16712130791) (lf 666607517010395144) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 837755296490520604) (lf 7969903275824812474438) (lf 1695889)) (node (lf 35737416572945) (lf 116560447045686) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530437) (lf 1103503963892465676) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 14563860629) (lf 9372062967922403770396) (lf 14563860629) (lf 14563860629)) (node (lf 105016045559979) (lf 9371981919621785370682) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 1103473179177041956) (lf 14832853149) (lf 14832853149)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 139649520484404) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1035944469373567060) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 1103503966308384816) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539321) (lf 7453250307880231714852) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 12886040640) (lf 999895880608383024) (lf 188423)) (node (lf 1342097980609806346) (lf 1144024264971190324) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5033730061) (lf 1130485978969063432) (lf 5033730061) (lf 5033730061)) (node (lf 2056411) (lf 738665111048454152) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 10469408796) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 1035953270835429430) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470487) (lf 1103489670777962516) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083))) (node (node (lf 972878684649324680) (lf 1008906378532012072) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864795044787617948) (lf 1008911876090413120) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105785658223678075989245982) (lf 137999715794980) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342667) (lf 8191102048734865047574) (lf 3342667) (lf 3342667))) (node (node (lf 15100797085) (lf 105564659695680) (lf 15100797085) (lf 15100797085)) (node (lf 5704818755) (lf 1144039663905783892) (lf 5704818755) (lf 5704818755)) (node (lf 1648378493358686254) (lf 138004682702958) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 900805696709787676) (lf 7969885242734605287460) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 286731) (lf 102266124582923) (lf 7453340380972290916390) (lf 286731)) (node (lf 11208532131) (lf 123156845822038) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 139653278580822) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007251) (lf 1103500669249847366) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 123154631229526) (lf 111063023091786) (lf 614411)) (node (lf 103915460010125) (lf 126459138850868) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 137997836746760) (lf 14966972615) (lf 14966972615)) (node (lf 1148555359906676926) (lf 909828288926007304) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 7822320309438543102010) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026697) (lf 1103492969447112726) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244331) (lf 7969876222341210996748) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 1117002666804314152) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 1026937276695478344) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321437) (lf 1103503965637296166) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 425995) (lf 7453277332776530870314) (lf 1597579)) (node (lf 1026915284114751620) (lf 1867948) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 9150621008329054142554) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 1130534363252768862) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 126459139121254) (lf 8191246185913173721150) (lf 385041)) (node (lf 7449600047) (lf 9371783759039157452854) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1130494775330652172) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 891787498379329544) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 1026943870812553244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1144016568389910586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 138001058578458) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424567) (lf 7453232284685629177876) (lf 3424567) (lf 3424567))) (node (node (lf 14832345243) (lf 1867816) (lf 14832345243) (lf 14832345243)) (node (lf 175926223028272) (lf 9150593976835685220424) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 1130534359763107882) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391859) (lf 7453376403172240179226) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 1116992772475125814) (lf 972878686393663536) (lf 10000343173)) (node (lf 1035923583015338118) (lf 954868679756480564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 1144040764491153510) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781943) (lf 7453160220494521352200) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 125354794876956) (lf 972888576092667978) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1035927976699150390) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307415701) (lf 1103464382010146836) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 12416376969) (lf 11543429160) (lf 12416376969) (lf 12416376969)) (node (lf 102816351084699) (lf 7822320312737077985344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 1103478676735262756) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 12215222326) (lf 1302683) (lf 1302683)) (node (lf 97322144410151951708749891) (lf 8265123246295321624660) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870067985174806694) (lf 138001461477438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 7969786163542802956324) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 981894678989979720) (lf 909831590682116158) (lf 1237127)) (node (lf 102816082665643) (lf 1117009263874179124) (lf 102816082665643) (lf 102816082665643)) (node (lf 565261) (lf 1130493675550572552) (lf 565261) (lf 565261)) (node (lf 2007261) (lf 7305658325498614562824) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 8486322014807327686684) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1103500665894404116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440925) (lf 828753600296828940) (lf 3440925) (lf 3440925))) (node (node (lf 32437539397651) (lf 1116992771199516712) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956087) (lf 119859653066816) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 1103512761596231716) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342673) (lf 909828289865531414) (lf 3342673) (lf 3342673))) (node (node (lf 1286289) (lf 1035933478955040832) (lf 1286289) (lf 1286289)) (node (lf 125908377182403) (lf 139652204838996) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718439) (lf 1130514569895690302) (lf 17114718439) (lf 17114718439)) (node (lf 1116978478823964700) (lf 8191327236412815376420) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548899) (lf 102258474123275) (lf 882796791798988838) (lf 548899)) (node (lf 11476983971) (lf 139649520484438) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 16643981398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 134703731048522) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 136348770959446) (lf 118759604551760) (lf 1663115)) (node (lf 846771849111306380) (lf 15435874356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465225) (lf 1130525561388253192) (lf 5436465225) (lf 5436465225)) (node (lf 3195139) (lf 1071957875511640072) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122309) (lf 8043735265026314502172) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505339063) (lf 8486403096093294919738) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 1103500666028621846) (lf 16711950553) (lf 16711950553)) (node (lf 3178801) (lf 909804095912099852) (lf 3178801) (lf 3178801))) (node (node (lf 8043618171440365453450) (lf 14227767336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866527) (lf 981894675970048072) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683)) (node (lf 3490145) (lf 7453250302382673575962) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 837769590141796363) (lf 1071957877793341482) (lf 7158066364012550996100)) (node (lf 1368103) (lf 16644407416) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 9372063002007264231514) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 385031) (lf 139653278580747) (lf 891820483728162884) (lf 385031)) (node (lf 16040468655) (lf 8486367065097252634678) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 1130507969470382092) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 909801896888844296) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 1035953269090598940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 9150566947541339553850) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1130512368456482842) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 882806691967041556) (lf 3440955) (lf 3440955))) (node (node (lf 10537312397) (lf 1144040757645852712) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 9150620998433449492552) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012120989734) (lf 1103489672657010736) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539315) (lf 8781559990880253329434) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074117765) (lf 12482723847) (lf 855780691592855600) (lf 11074117765)) (node (lf 26940786663461) (lf 1035933474257109044) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 139653412798566) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924214) (lf 828747002958528520) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 1144000075715117084) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 1026940574022451254) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 1103472078591655956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 1515669) (lf 1409064) (lf 1515669) (lf 1515669)) (node (lf 9224218816401005428890) (lf 109964048269376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 1103486373316771876) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 8191327227616722354196) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 981886984891613242) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9371927890719907987540) (lf 15235326147) (lf 15235326147)) (node (lf 1892553) (lf 134703731900490) (lf 1892553) (lf 1892553)) (node (lf 3506559) (lf 909828290805055524) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40134926016521) (lf 1035937874518523976) (lf 1071961177267748926) (lf 40134926016521)) (node (lf 837765199746654346) (lf 15301525556) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 1103478674856214536) (lf 5436465223) (lf 5436465223)) (node (lf 2089087) (lf 7305676339897124077576) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 837755298369716252) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 139650191573046) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882133) (lf 1103472078725873686) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 7453250294686092181516) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 981886979388424232) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705583) (lf 8486511185782886891584) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479630) (lf 1130500274633703462) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490133) (lf 1071957876451164182) (lf 3490133) (lf 3490133))) (node (node (lf 15100780689) (lf 109962706206792) (lf 15100780689) (lf 15100780689)) (node (lf 1026937276696404162) (lf 1035947767908483158) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1144045712428351662) (lf 1130525565012131902) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 100059182333963) (lf 7305703377987562766374) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 1204357) (lf 9060401204) (lf 8191246172719034187814) (lf 1204357)) (node (lf 15235113123) (lf 1117012565899018330) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 8486511200076538052698) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056371) (lf 1130534361910591562) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 1144034161448697946) (lf 1071975470918910040) (lf 95118293049477)) (node (lf 3288719399) (lf 7084387493895012302902) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1130484879725854732) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3285391) (lf 855758701360300040) (lf 3285391) (lf 3285391))) (node (node (lf 14295408787) (lf 125354795253788) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 8265096210403906191418) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1103512760656707606) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 8191327223218675843084) (lf 3375413) (lf 3375413))) (node (node (lf 1279038238836817932) (lf 136347495612456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371810785588751548590) (lf 1117002666804428872) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603)) (node (lf 3162479) (lf 909828290133966874) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483101701) (lf 981884780365135883) (lf 7453376411968333201450) (lf 2483101701)) (node (lf 56628540153895) (lf 125356539822132) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 1144039664711090272) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 17046757502) (lf 972885277557784644) (lf 1187979)) (node (lf 12819226791) (lf 900819986804178998) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 1103492968776024076) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 972852292208951304) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 126454307012636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 9150593969139103825978) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1103500666297057306) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 999900282278887444) (lf 3277119) (lf 3277119))) (node (node (lf 8117414155484147122316) (lf 119858310889524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 9372062992111659581512) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 1130514568956166192) (lf 16040911015) (lf 16040911015)) (node (lf 3424633) (lf 828753601907441700) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 1144016569262653498) (lf 7969876242132420296752) (lf 13221798021)) (node (lf 1333091880732508196) (lf 125357747929140) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436432453) (lf 1130480481410842632) (lf 5436432453) (lf 5436432453)) (node (lf 16712130745) (lf 7969687068957837836296) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 1035922482765021212) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1026943872557383734) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1130500273425743892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231))) (node (node (lf 1515657) (lf 426024) (lf 1515657) (lf 1515657)) (node (lf 12685107357) (lf 116561118134336) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451407) (lf 1130512369127571492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408201) (lf 7453223278585886048278) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 12483657786) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 9371954912317672259668) (lf 14161633475) (lf 14161633475)) (node (lf 16711983305) (lf 134704671424600) (lf 16711983305) (lf 16711983305)) (node (lf 9060401163) (lf 7453340379872779288612) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 9740205152082650513412) (lf 1117002668079775816) (lf 972885284000301124) (lf 9740205152082650513412)) (node (lf 103915728511147) (lf 139646433148980) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1130507969201946632) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563509310) (lf 7231916385199915925512) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3422740499) (lf 7379562406379015110684) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 864793388808405050) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1130496975025029142) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 981890277923356712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251522628260181950494) (lf 1144039662563606592) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621381278) (lf 1103489671985922086) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3490135) (lf 8191210135125922136086) (lf 3490135) (lf 3490135))) (node (node (lf 1843393) (lf 1117002670294368328) (lf 1843393) (lf 1843393)) (node (lf 1026937276495052932) (lf 125359358738518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974931) (lf 1103492972534120516) (lf 974931) (lf 974931)) (node (lf 123154362794024) (lf 882806693175001126) (lf 123154362794024) (lf 123154362794024)))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 999900283486847014) (lf 286725)) (node (lf 2885984291) (lf 14228488276) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 126459138850902) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 1117009265149542484) (lf 972886383511928902) (lf 106507)) (node (lf 103915728511141) (lf 15033172020) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 1148555360443678942) (lf 855785093397463048) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 1103489670912180246) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3522857) (lf 7453340366678639755276) (lf 3522857) (lf 3522857))) (node (node (lf 120409073885339) (lf 109956934729768) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117047) (lf 9372062987713613070400) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818520) (lf 134701315129382) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440987) (lf 909809593470238742) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 972868784883367974) (lf 1597575)) (node (lf 125905692565637) (lf 1117015864433901664) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1117018066544164954) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 134706147213392) (lf 2040053) (lf 2040053))) (node (node (lf 774704907278172292) (lf 1117015861950873696) (lf 7453376422963449479230) (lf 774704907278172292)) (node (lf 7449468971) (lf 8486340043499488362550) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1103472078054785036) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 882780299124572168) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 8265123215508996046876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 125356808519738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 1130496975293464602) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522869) (lf 7453223277486374420500) (lf 3522869) (lf 3522869))) (node (node (lf 10537361557) (lf 15033172008) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 9150566955237920948296) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 1130522265135022122) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342703) (lf 7453340374375221149722) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 891813893100847152) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 12482723892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502109321) (lf 139653010145376) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130743) (lf 7969660047360073564168) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 900805692213231644) (lf 972886377069412422) (lf 1302667)) (node (lf 11215908654132681310224) (lf 9150539923744552026166) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330785989) (lf 1130525561656688652) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 1237129) (lf 100067101294632) (lf 1237129) (lf 1237129)) (node (lf 105016045559963) (lf 136351925076026) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 882786896194338836) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 981884785868357686) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 14227783764) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 1130525564072607792) (lf 135805726941383) (lf 135805726941383)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 954873081225707592) (lf 8191327243009885143088) (lf 319495)) (node (lf 1342104577880973322) (lf 116554004594740) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 663621) (lf 1103466580228128776) (lf 663621) (lf 663621)) (node (lf 2056379) (lf 7969732104954111623176) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 7084369465202851627036) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 15302311990) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1103490770289606676) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 675616915288408076) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 125356539822120) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 12885606464) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1103500666968145956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391821) (lf 7453250300183650320406) (lf 3391821) (lf 3391821))) (node (node (lf 1581215) (lf 981890283426496576) (lf 1581215) (lf 1581215)) (node (lf 5704851525) (lf 126458065109076) (lf 5704851525) (lf 5704851525)) (node (lf 1648386740299874350) (lf 1130511271360757822) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 85770967367708) (lf 909817290051633188) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 548875) (lf 1409163) (lf 855775194034716710) (lf 548875)) (node (lf 11476967587) (lf 15302230102) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 15435874390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 1130525565549002822) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 126452897726550) (lf 972888582535184458) (lf 1155211)) (node (lf 846773498580123812) (lf 1867828) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 1103500665089097736) (lf 16040714439) (lf 16040714439)) (node (lf 9408965512754617893054) (lf 101164197216264) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1220629) (lf 9150485866255372320796) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 900822185827434554) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 1130514567211335702) (lf 14564368585) (lf 14564368585)) (node (lf 3260715) (lf 7453376395475658784780) (lf 3260715) (lf 3260715))) (node (node (lf 6862900449933387776138) (lf 116554004594728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 116561655005256) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321433) (lf 1130525563401519142) (lf 15101321433) (lf 15101321433)) (node (lf 3342687) (lf 828753601236353050) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 1138740) (lf 909828291207708714) (lf 1335443)) (node (lf 125355399856260) (lf 136354744074360) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 9371981937213971415130) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523817079) (lf 5460866824533992112136) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 1867911) (lf 909831583702794302) (lf 647185)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1103475376589717516) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7969885227341442498568) (lf 3211529) (lf 3211529))) (node (node (lf 10256777031044682629126) (lf 8486511165991677591580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 8265123232001670463546) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 1130507970409906202) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522871) (lf 7453250299084138692628) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 136354743648296) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 9371954905720602493000) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 134702523875376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 8191246166121964421146) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 954865381221548043) (lf 7231979457584931782704) (lf 11074084997)) (node (lf 1035927981061849222) (lf 981890277923356724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 16644866168) (lf 1663051) (lf 1663051)) (node (lf 1144050661371723958) (lf 675614716265152520) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1433735) (lf 1035913683047612444) (lf 999917870841004112) (lf 1433735)) (node (lf 1369129474381381648) (lf 12214517814) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 6493920523659648335884) (lf 3195157) (lf 3195157))) (node (node (lf 14563860617) (lf 123156845821992) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150620029098) (lf 900825484362317888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3457347) (lf 909808493958610964) (lf 3457347) (lf 3457347))) (node (node (lf 1302679) (lf 1116992774689718326) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 1026940576035717204) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 134703329247300) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 855785095276511268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 981894679258415176) (lf 104465953325118) (lf 1368199)) (node (lf 102815948431523) (lf 1144030862041055284) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061718728716) (lf 1103473177297993736) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2007229) (lf 7453232278088559411208) (lf 2007229) (lf 2007229))) (node (node (lf 1187977) (lf 100066027552796) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 9150620988537844842550) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1130534358286712852) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7010510422517748121612) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 1144014369366392872) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148527) (lf 9150566950839874437184) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 1130534359360454692) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375445) (lf 101165136740374) (lf 3375445) (lf 3375445))) (node (node (lf 1581213) (lf 12886310976) (lf 1581213) (lf 1581213)) (node (lf 125908377215173) (lf 9372062998708729348180) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114718415) (lf 138001460625470) (lf 17114718415) (lf 17114718415)) (node (lf 11543863336) (lf 828755801064947750) (lf 11543863336) (lf 11543863336))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263909990452) (lf 7969876236634862157862) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 125358956707930) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 17046683734) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023603) (lf 138002265931850) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 139647037456470) (lf 122058139484240) (lf 1155085)) (node (lf 846773498580074636) (lf 1144040757645852724) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750412361) (lf 1103512759717183496) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 7231979435594699227144) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931262867980292) (lf 116558702215196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1130522263792844822) (lf 16711885001) (lf 16711885001)) (node (lf 3211569) (lf 7969903243938975268876) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539877081226) (lf 1117009263874179112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551833775) (lf 1008916274136924232) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913024067) (lf 134702523826218) (lf 6913024067) (lf 6913024067)) (node (lf 3514795) (lf 7453277323980437848090) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 7453340383171314171946) (lf 1089541)) (node (lf 56627600613411) (lf 17047060606) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101460473106039095364) (lf 1035953273654001760) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523800679) (lf 7453115184498247565320) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 15435874315) (lf 7969885260326791331908) (lf 385055)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1103489670241091596) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 7969903241739952013320) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 15302098972) (lf 10671546515) (lf 10671546515)) (node (lf 136352328261814) (lf 9371927876426256826426) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675210) (lf 1130514567479771162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522875) (lf 891813891221798932) (lf 3522875) (lf 3522875))) (node (node (lf 12684861581) (lf 16643981352) (lf 12684861581) (lf 12684861581)) (node (lf 12953575609) (lf 9371981927318366765128) (lf 12953575609) (lf 12953575609)) (node (lf 15504007367) (lf 1103490772168654896) (lf 15504007367) (lf 15504007367)) (node (lf 3252619) (lf 972862187813601306) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 8191210149419573297200) (lf 13221601413)) (node (lf 22542605918217) (lf 12885426228) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593516682) (lf 9372063008604333998182) (lf 119860593516682) (lf 119860593516682)) (node (lf 206716307161176) (lf 7305604282303086018568) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 819749700650844188) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1103473178103300116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 1777813) (lf 136350985551912) (lf 1777813) (lf 1777813)) (node (lf 9224227823600260169882) (lf 9150485886046581620800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001951) (lf 1130507971080994852) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 7010456384819777716246) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 1008908582655885370) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1026943874570649684) (lf 13624729795) (lf 13624729795)) (node (lf 16711999689) (lf 138002266783818) (lf 16711999689) (lf 16711999689)) (node (lf 3539327) (lf 101166076264484) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740061023700435124228) (lf 13422878792) (lf 891820490707484740) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 126450683002932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376005711) (lf 1130500272620437512) (lf 6376005711) (lf 6376005711)) (node (lf 69826438225983) (lf 7453250292487068925960) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 9372062982216054931510) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348809) (lf 1130493676490096662) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 7453277316283856453644) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 12482723880) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705567) (lf 123158187999296) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 134702523793446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539285) (lf 7305766419586253045782) (lf 3539285) (lf 3539285))) (node (node (lf 15101075613) (lf 981894681473007688) (lf 15101075613) (lf 15101075613)) (node (lf 954873085387358340) (lf 14630469718) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958065) (lf 1103512763341062206) (lf 1958065) (lf 1958065)) (node (lf 109960223064104) (lf 7453277330577507614758) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 1335429) (lf 5771788299) (lf 909818389563260966) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1144034163663290458) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 123159932829786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 134704670638160) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 125359359058016) (lf 7305793463174249873470) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 7379535399074901999670) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1103464381473275916) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7969849198544423469064) (lf 3293443) (lf 3293443))) (node (node (lf 10537312389) (lf 1035913683047989276) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1130534358420930582) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 8781650055176219508748) (lf 3391797) (lf 3391797))) (node (node (lf 156132597514260) (lf 14630469672) (lf 156132597514260) (lf 156132597514260)) (node (lf 9371810785588751548574) (lf 1144024264971305032) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1035953273856082082) (lf 1130512369530224682) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211631) (lf 101165405175834) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630585349) (lf 1008906381149601846) (lf 909820588586516522) (lf 4630585349)) (node (lf 56628540203047) (lf 12214255668) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 126458870415456) (lf 14564270279) (lf 14564270279)) (node (lf 7986798647) (lf 7010429355525432049672) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 17046683659) (lf 999906875724660804) (lf 1187975)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 134699570298892) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293453) (lf 999873890375827464) (lf 3293453) (lf 3293453))) (node (node (lf 1237141) (lf 9371981903129110954012) (lf 1237141) (lf 1237141)) (node (lf 1414164371814629418) (lf 15302344762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 1130522264061280282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309887) (lf 7305766418486741418004) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 15302230068) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 981901273039814740) (lf 12953559217) (lf 12953559217)) (node (lf 16577781927) (lf 134701986218032) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 105562176667712) (lf 7453376415266868084784) (lf 7231862348606289805445)) (node (lf 1333091880732508168) (lf 1035937872303685684) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 663627) (lf 1103463281693196296) (lf 663627) (lf 663627)) (node (lf 16711884985) (lf 828752500516749320) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288473613) (lf 11544002588) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 8486511180285328752694) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 134702523645972) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 1777801) (lf 136347495333928) (lf 1777801) (lf 1777801)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 1103492970386636836) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424585) (lf 828753600967917590) (lf 3424585) (lf 3424585))) (node (node (lf 14966841503) (lf 1116994973712973882) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1035953272848695380) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 134705074077790) (lf 2040009) (lf 2040009)) (node (lf 85770966990876) (lf 7453367401470543560740) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 9740205152083120300038) (lf 1144024265575612488) (lf 999906881764573252) (lf 9740205152083120300038)) (node (lf 97318390292621) (lf 125358956036148) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1103489669972656136) (lf 7449731147) (lf 7449731147)) (node (lf 140204310388959) (lf 7305703361494888349704) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 1026926278626246684) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 8043645209526441345082) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 891813890684928012) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 125357210992680) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405495) (lf 126456722931776) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144036915530023070) (lf 1103490771497566246) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178841) (lf 7453367393773962166294) (lf 3178841) (lf 3178841))) (node (node (lf 15101075601) (lf 1144024268058640456) (lf 15101075601) (lf 15101075601)) (node (lf 1026937276696404100) (lf 1035951066443415638) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974899) (lf 134703328395332) (lf 974899) (lf 974899)) (node (lf 15301148679) (lf 891813892429758502) (lf 15301148679) (lf 15301148679)))))))
set_option maxRecDepth 524288 in
private def p37446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459e8b386548147023c05147178e161c5c164523b807601da91cc6670cc6187430881d1236e0ca41d252379b0a16bc70352358f921aea8ccd199059148ce70592291c4948c602a809ea45f051c639522d84ca1be637c922b8f921c2a8fed1fd0df5484e0339212a453123490752278d821f1c35c5225811e012c04f51f588fe120c70346a38eb602ec35186ca8d431bdc37f86930d421ab43ac91f4a4471a64910c6c50175487e05d86c10d8a1a4c34c86ad0eaa47d68fa807aa43b1edc3aa521b850609d290cc6f72425485e03380691b0148561018278a34346846f052138416090a908c66508ad483e33286630afd483603386670482467c1018d95057209e2905c3cb0a3a114a8cec091233948268888e0ea40f03d407d91b51a4d481603b80050259480e23882ca8e2f1f2438b469d8d3a02ea900c7b70dad47fe36b91fd8f6e1b1234ec69d0d8d47ee07182caa3f3139c5fb42cb81761b24165871b8d421c6a8fbc1c1038a346a8fac009082147ce044808b1a4d47c607380e31919464e04781b5232547be3e386d2a3db012c8f5c5d5010547a603b91e78176465e8cb86aca3cb139c09a51df857a01bc188824aa3bb1e8c37251d79b62096c63d517b8cce198c1da831107390e7e1cf91c31b911a7634e86d902590e7e1cf917b0cd60b0c14782b9236e37928d5c29d00ce199c33180bb23361b141d38699073a1bec17e8240873f07441cf51a5811e02828cad1ab0ded460e8ca8e28873f475c8bd82891b92477464c91a5230609641cf8d92a307475c8f08d43234a0bf48ee8c9900c645ec1448dc9050636b414d91df0d261b4c37b919f1b260c7c68f918323c7070409651dfa34a475c8bd82891b92477464c80e300c60a0c6d6829b0cce198c30e86110d5a1c5403b91df058e00ec1d38cef0742055415e8328a3c306a48df51a58cce198c8d2839ca3bf018c09f8077007633ba8eec15d1bc9476e163910f048147663e386f6a3af45ec8ead1c323a1474e3e486e0a3a319ac3338293052e024c15c91cca39f0a5c8e6c20f04f1472e244857ea3931f1c3a851c78dc247163e486c2a38707443338663056647061dc83a0a37f199c33291bd8122064a8ddc0c105b546e634986ad00ed46de333866303a20edc1d051b3841646ca8dac1d7230146ce0338259025a09048d8c6d90f461bf28d7c12d00ee46b636991ab8f8e1ab28d4c7c90d9d45ee8d58de5076a37240e8895522f6199c331822b1ade09546c991a906220e928d5c1d10cce198c1d091a992aa45ec15e82b31b26372412a822b1add08ce0498232a30703d407d9182a1fb025487e51a78d421bfa8d2c3b71bc9468e37f80bb0d421b228cec6670cca4672119c2b904e908ae115801f04654686333866306260edc1ce519f841609028cec103032d466e163919981761c548cbc7c70d81465633280e7058e1c5434986c1017611cc23a918ea327014c04f51918cca120423e918f9c26444470e518d80de0af48c5c20d04954626317867b21cf439c329517ba2f6176451a518780e20f3c20d5185804200cc11451839a864606333866522ff02440cb517b86ce45ea8bec48d0afd45ee33190e9146d45e627d8a14a1d318bc874439f862237921cec39f01a60e728bbc6670cc60b042fa917581aa0e82397c5ed0d111aa6354872e8d570d0439886ab0f7219528a3d1470e6145ce10b82190c4945c6321916f8a22189c19a86608d4f1a9c3e1516d8c62194a8b5c171033d45a6317867ca2cf1eec38fc7cb0e3d45963c986a58d4a1ef432951638bf20b0c32991618f7a1a943a383a8a2bf18f420384eaa2bb191c8adc627066619828acc6470c4e0cc433047438d561d0a8abc58709421e4c3b984bea2ab083c02a822ca2a718ec33e51518e861ca63e78728a29f16148a6c7710f961e428a5c7bd0d4a1e4c2c347218e420eac3528746a2931f348a3c7cf0e39451624c85848f5f1ebc30251438dda1dce3df8772a283198c3218688a27f1dbc3e78782a27b1e0c3e787b8a27703cc16d513989d61dbc3bcc7cf0ef144de333835106a60bbc139512fa25e189289ac6ed22671efc390513185b20b4c06c512f805e00c42cf512d843a0aec139512b86c219ca894c2b704e5449e32991258b0a448e3de87bf0f25448631d836d060d447e279911d894212f288dc01d00620fda108c211041e443288cc351221a445e049820f057209ca140c20f050209c288ac48d21f5444e1c08350a223025424383d708b5443e37b87c70e290d56333835b06a944363338354a21703040628576a21312340ee8576a20f198c1af8672a20b01c420b40018012001400084750852138c207812f0eae440e3d186d8a203032c0688034842708441098624a1ff01c42438416a1fb122422d4f558c8615d27a6c49101b13c8e7aa8f2309c63d3287dc1d30aed43e605f80cd040143de31386430cc143d60698200a1e7198c3338b48a1e301ac0788082a1df01ac2248082a1db1d443e387688af3322428e8c948aeb15e406a8574a1d70aec13a50e98caa19ec873c7b921cb1f3c3e650e382160642870c5030cb1195e31a8656a1bf12b42578034a1bb195c2ff82f4a1b70b9c1b4833e84a7085415b8252a1b31544253851ea1af13dc24c90d2969f2d3c27c84fb16a52d3e5a7850316c943565b48b7909ee2d5a869c407086d) (ReplayFast.packedGroup 6 0xdac1d447438da6024411081cd23c2460401791d70cce01cc4b58305233a465c4e089dd0e860cbc4f751d78cd6199c14b829523a30abc13c51978c3a184419391c323ad1d0e1b58742999f199c667474385c2451c1a0825b0e851cce3e5873299a71e8c38746d38da6334c0aa8d2c9a7f0f3c20b4d358e2231a63c686be918303b414482da8da70c1417e896b021e34b40a4815d02c233cc6348d3f00ca00ec4608d2f038e496436987c70d5a34d403c8db181ca34ea69ac4351a75230618891c31181340e04780ed051248c2670c7bd0e8d333e10a82b704f1230669282591a5122f62c0857490931c4400b878d0d3d211668d86771a3d1cc6158824a8d571ea4382825c86ef1ea4382430586ee0c143558731117a49cc93d866b108a334c8ce81cd23024784667802f0606338466c83c104960adc42448458cc61cc43558373118249cc93d86650cce340c4224849852649e2422c7310d560dcc182927324f634b433486090cc6186c0f7894302c22a6c269811317d90dde18287310d5649cc93d86650cc6199c4228af510922b5c425837506ee36c40f781e703fa064c5708cd30aa600ec6a0857b08e2123469d8d3501ca10ac8c5c0bb232e01e26d8cdb10d56198c57a884b0cca2b5c939927b0cce31a40e6819303ee2b842a98575192936c642583050d5649cc93d86690c121994333861b03de079c0af88ef0326134c6698a3f02262b12182c6650cce0c140489268860b1aac939927b027e33cc0878d2d066a0c1245ec663117a0dcc42343058e62198c1828af5147e2bcc1708db105ed0c1639886ab0cc60b9c1b9830515363164879d16705ed1cc68c586ab24e649ec33286630e6235040fe85748e6319943338b330e6243ca8c5c66710ae19948c581cd0325462e355927303de49ea6d8c7270e9a1f1494146a78d4e1dd23e6c2b123151aae3558db11a5e1994333885724b647440c986690c12186c3e68df309a62c7c94081f116754a0633384f116511f3633286671b9a2ccc87986630f9a2cec2a985751be91f3628a87cd066d4746332866716664744879525b8cca199c59990f3020246048e8c1d90e6237d26d8c66712d6198c1ce928103ae0e9415e82b324b647446bc8db104aa354a92dc6630cce1aac1ce87cd8cca199c59990f3066a2d1c94187b90f9e1f348b487318ab62ca2355d28524b61aac39883b7156d1cc63558a3f0d560b841a087310e6e1f3c3a687b90fae4a249438af2a513198c9418af4a50f198c57a86090c22198428a8acf24e22b82942cdcd0d5628fc92d86ab156e198c57a82e106821cc43e787b925060cd457952838c5e19528e8cd2d03a2470c8da91e1005e00748e88228a4cf1f443c2c7cb0f091aae355863b05ce25ac93383410e6a1cdc3df874d0e5a1f5c183823d25064a1433e5283a2a64a0c2e886651856156c60752838cca30942ad8c08a4cf18ec32a87bb0f961ccc93346ab85ce198c9418c590c6a1aaa941c2e724b6198c5c2896b0cce0d0439887cf0e3a0cd46e68d2d03ae0e9415e82b3153635e46d8927584aa0bd292dc66324b60b9c1a087310e6e1f3c3a687b90fae4a0c94392750bb2314293ac2e706821cd43df872d0e621f3c38e896b24ea448412a823d05ea174c54a52878cc631648a992858cc631643328c310ab63052941c6350ca9496e3318af50cca2b5c92d8af307561d2c3a687d722d2156c5675265a4021c3292dc5d915cd25ae333897712d6260433189b906d60eac932874492d725ac92d8d2f25030edc696525b8cca201c3338d03839a07bc0c9496b9a0604a433389770cc626e430e861106ce0dcc4b5832f064d1ef63df87bc9a2f1b2405d4d0392ba340c0a4866712ee0b849408d0305ee043c403866519e607340c9866712ee198c4dc86690c12186c0b081ef03e2345c2698981134e26541b584ff1a0a496c4db52819a06198c4dc866712ee0b8438e87cf0e620d041b5898124ce0cbc4b54d039a06467469647718f961dc2932c7cb0e66499293fc2e105ed4996333926512ed49de13c8d9aa4e70e9c333927724e643ca93dc66724f549f6331866713ba28dc1b589eea45b082c916919ea4f749dc58352798cc6199c93c89dca42b019c333919f048248546935279946e0dcc4e652778cc649dc1b48373170949de3318af506d62ada93ad2670e870ea43a18730a4e70db455452718c72155433e526f85c20bd2936cded08fe37e2935c1d7074949a60e68101032d46760ea919ca4cf0b9c1b98340a32703ac8c9526586820b844ae52638f9e1f348b446cf8d9e1f2435745798af231a22afc1750abe3502903c29b053a35c28f2c0651b52367c90381c923c949861e58016a493120423e9248a4bf198c33381db06260e92912c0e9244949762de85f4a4b7198c333833506660e72901c663240617d28a3c2e1228d496609680fb01ee334a92bc265249702ec8e2870a8e131f1c38446998cca36848888d9e8d27019c15080bb0d8a1a6437d86c10d261c5492551ab81260ae43338279040646aa925c6670cc6492c8cf52558176494e8fe919ea4a31edc37d524f81c6037c62e4c6d84aa0964636524d8f6e1ac291dc06704b248ea925c2fd073a0e9c16652499b0a44446c0524780ca02ec8ff8134a48b039c05d514785ea451c1a0524381aa0e92920c665247f025422b523d85ea)) (q (ReplayFast.packedGroup 6 0x18c331866715420cec1bd8247048216a410182050bea09e46a78d4b1b5a32c433b8d0303c62aea1bdc1bf0cca1bfc37d878d0f6e1b6c39d813506f615542ad8aaf03d62b4a558c1bf06060aa439f91ae953b199c6f08dc707822abc6348a9c92c30b2c01b897d060604a430e861106ce0cb439f88370552018c0718ab11616074c71680890552199c6918da906762582691c1bf01aa034c06386650cce09e4019845b233611fc70d4b0b80c60aa4181873f01c62ac441b8089037e460c33b848525292ac606a80d30cc617d42d488e7a21e091a41bc2a9039a06fc06980c71616485437b86fb0f8e1edc38a873b06f619dc6a185f71a52038c166473f86060aa40e681bf01aa018c12c825711ce2c2c6968d291a460f0413b8db1106e1cfc69348e784ae096418181d311ce4abc6f083c11b8d239e069866315420cec6a78d2f07822abc55d81710aa6239c0f28ab09a5f366413b8d52954319943338aa1154525f61658129039a034c0e992b3256e34bc044897d04b2095c6e68db307824aea4bec1cd256e34bc16592770252034c0e992b3006e018c95a8dcd258225f46fc85f7251e038c958497d839a34bc93b80630cca0aac4be82430dfe1e343ac92bd1bda14745b6497d8cca16bc6f491111bda14744be52c1839a34bc0449277037e018c1e0928f01c60a749588df9090a466a958c29d01aa034c33185f50b52090c887d10f059900de09481cd01a64ac40e98037247234ba01bc08925620e9c165812901a64acc01b825904ae48e495dc1bf01a6018c93b8db31aae09dc46085f71b3632d46fc82a301ba121492b403781a604a495892b30596035406386650cce4adc95a8037053a0a8c95d928e806f49dc07d8089037e035406980cd00c619943318def01ca11dc05d86c10d861b143e387c90f6e1ab434a86e10df6090c2d485f51bf216bc6f491111bda14740bd8199006e0f1400492bf8832108403d40378182031c0318037002d4af606a80c70cca444422d8de9078a139c24084148f5b1f2c3d68604a56b49dc0df8063257a4ad412052bd81aa034c06386650cce0a741518db32577366c13c927b006632d422d8def257311846f652b78252034c91c52b58dfe1e3436d8742a56748e46fa52b1825218743088367065a49ca634c0890552034c06380630cce0cec0b88da904f249ec1018cc70482037401c809918d21bfa957c089055206fc069806304b2095c6e38d6b04ee23042fb8da9198e38b4712820b0676037494bc4792493492c13151fb84161c8a6a0c581093934963db86d70e852c2e0e98d409543198c3338aad0ab62a82165c129039a035406980c70cca187430886630cce349491c81d3065a35ec6c782cb15fa14746c2911108b6360401984e704f235c419d8aa106da2cb257ec6650cc6199c94b836906da2cda165c1d31b1e49240698129247235ec30e8611065a07346928089037e035406380630cca199c57e8d7104f209d4019845b1b0a147455782d51aea038c14f82ca955f19943318667155e2dc41b98afe95fb074c6c780d3025248e46bd81cd1a4a19943318667067647ec5858aff0ab62bf28fdc0d3025248e46bd82a503a6363c92491fb1aea4ab61e08d78a3f707346928089037e018c8fd52ab80c6095c01e807686f30cec1bc52a9a49a1c6201bc0370072028465a527781a6031c3338203041649da953c5a90be94a966d682771add484606a80c724214a8e152829b1b654a8606a80d30cc611ec23f8e0f1c5a4a7e2e485f4a4931994924529d855a36b294dc5a904994a6633b85e8a40b0354069866324b946be03192050f1a1bfc1208011000e46ba902c0630d6a1b6c9025191890a46428fed1fd048d4a5e33286630cce2b6c1b58aa2a52b02ec1bd86c70f461cf2949d27b19414a46332847d0902343c8888d0aa51f36cc1818cfea51b03ec0e0808b06760c0c0bc8743251748043715289a4e62c1a943c3c708ea471600b80bb238a1a52942c78d0e21353e3338d4f1b2a473604991cc8e7f082c39f837906f60cec33b85f71a851cfe331873b0e7e1edc3c686fb0d92092405d85a9090a464415a85f4a5034a046a14277841e09da940c33b1b5949f610782928eb71d043ad527b811e199c13f8274a4f31e343735227a44e02ea934c0550506496e1078228a4b31b0c05d51c7867602ec8e38178a463365419d8db2a3bf024c66751d599c20ec213bc667012609ec13b51b585aa0a4a8c0c20d23bd25ae03180dd013201e492686bc8e8703ec09647238676098a383c4a70aa21482382c06f0f991c0e15983a08d57022c13142358d564a0a0c9c6d30e460c148da896b0e861c140c9919d012219ac30e86110cce07348c091e100464754193832d046a333c14982c307820ac412685d304ba1c1c381874d0f7e1f143a392831706465c5a3472383261b4c04881cd2302478401791d68d571aac3e041938da61d0c391809112d60c143328667039a064c6a981ef246249f46ab5231a3860c446a782591a8d1c8e36983050e4608a48dad19d0c3a1844017820d236a0cb2391c0910cca199c00e81cd032d1c163318a9b0da607348f086630cce2d243a1919d012225ac1828a3705c219ac30e8611228e0bd41b38723065a1ea411a8ccf0e0a0a4c161825c8e871b4c048866304421d0c0e6918123c200bc8eb8a36a32f) (q (ReplayFast.packedGroup 6 0x199c238848f0916381c6f692c31c2e0e9494980e505fa03ec2739247053646da930c51d038a02243329261247e00dc33186671bda385c6d083a101ca11dc0498ccf04ea361416a8dbd04b246aa930c0890cce032c238848b1bda385c6d080e5199e09e46c2820f1ac2095c8d591b7a38636f2131c665256a46dc15292610a3a07140bb808900c6198c9498e1701ca11dc05d86c10d861b143e387c90f6e1da438587550df6098c2fa85a92576381c8c18d850606082c12442639c2e11dc0688262a4c305dc33291b7054a4ad428e81c50112018c3318e1701ca11dc05d86c10d8a1f1c3db87690eaa49842fa85a9257616ec70352bb88ee0394031842b093a154420952618112147470b80e5038a018c23b80bb0d8a1edc3aa86c30f921c2c0368263891e381c215926104c54a6e0028078a4c3018c10180150416104494d8d84a36f14740e28089236e4b0495d8698a36f199c70b8da108ee024c6678279255e080c10792be82ef05d40bb92bd236e0b049308df4a36f49846fa91b71bc14b2601380d8a57b199495a92bd0a3a37b416091b71bad4b1e92f8de0a4ab38940448473258e36a41519254a58f389423980892356371c93d92c588c2331a930c0890cce0cec6d48093199e0aec96082791b1e386c101820f055235ac12b803d1c4a018c33180e508e6258405d85a90d8617d43e4848f0d2a498470752c39bda0b0492f8dd6a57b14740ba80890cce0cec95e8d530126333c15d82790406083c95f92c18cce024c15d827900661994245845aa57f018c3318e071c2e36146b0848f01ca11dc15482570bea16a44b052bd867605d495dc4810a3a022433292b5255f018c3338da11c2e024c66782bb01ca4aba95ac0950916115a957c2790856361410782a91ac2349e05d8257007a2c2e362924d00f500de0c98d270cca199c59981d11616039401b833b1bdd00de01b8b0b01ca4a868ef8da2a42b460c705520586762cca8fcce2d09ce347a8fad1f91a09349e58580d503a6039406386651c4a14748fa484980c600f4103884904d12c2e0c98b0b039a00dc8ef91f3037e035406980632542073c0e881d3242a481405d86c30f921b843858763256a460c33292b522224aec95780fb02fe0cec6938deca567347c9598df8a57719943318d9b1b5236b495bc67718654ad66858d9f1bd24ace07d833b02fd4ac60048078a55f34146878db108a51b2e36580baa5432c2c0e6803723be47cc0df80d501a6018c0e881d3237248546a99205253f02ec36187c90e164a7619d8266a527346c28e8d0ea42b485415282a71bd2460c6fc5215a3be366c6cf91832421482e210841699634844658520581aa034c33292052322383c9508d2ca40b460c70784771c15463e332918ea37319946f48df5222214746f64d538d3214746d44b0b83262c2c6a9866503a246e490a8d0509ce37b428e8bf69963366c1538df89617354c9028b0b039a00dc8ef91f3037e018c09481db1962366c6fc82a701761b0c3e48763242a482c6f65215839a00dc8ef91f3240a06fc0318d53161637e46cd82a70176035406980cd018e1994904c45b24120f446f34d53a40a2c2c0e6803723be47cc0df8063242202ec36186c50d8e1f243db87a30dc21c2c3aa878b0326073c0e98845252648540bc8d53252b0044131521583a6073c01b91df039a035406380630cca4a0419d92151b4633f46d48da10856139c22d83c5081d21168f986650cc6199c94a8b3702fe03ec4225295a5020cec67e8da90cee139c2b25293839a00dc8ef91f3240a06fc0318b0b242202ec0c981d3039e1b0c3e4870b02e2354c0e6803723be47cc1334d538cc6199c6d68cfd1aa636a2948c5cf045d4a3e03180bb0d8a1edc3aa86c30f921c2c21383c7082249de2d4824d0406098a91cc01f0499487e2738d0ea42b06fc0e781d319fa36a427386770a3a1592908c2a52539482636287b70eaa0f140198063084e4a6c20852059616120c24081d31c5947d622b8e16a373074c0e88df4917b22f424e51a3a2f637828c1c663253d36c6152833b002a09a26a9c4e70cee2cb26a5d2411c0d350e031921e9a5f00f412d80769a5b444470d4d2981761b0c3e4870b04cd349e229801504c9348e273924699e747d4709847b1c3932c66fa81dd1a0931a636080ba9617481401b4abba5460a7c6cd4037839e00da558d1b90d812a862dd8db8953b2a7415582ad1af52a766c982a91bf125f69048e1a906f1ab495f473f8cca198c6cd8da10cee147461742cb8cc6199c33b833b169100de0e98037039a06fc06980c700c6199c6798cfb1a3602241659291106e33f413c8033041e33dc12b873f1a3e0aac4be896101c603749498cfe92fb035406685a90b5e107c685473f806e073467981d31a36031c06a866701a620dc67e827919f6083c67b825725220b2c04481bf00c6198c2fa85a912fa2584154873e92c3468c1214837806e074c68d929119f60b2c0e68cf3011206fc06a80d300c6198c15188371a3e17d42d4896104861bfc3c686c9017625f60728d1292c309642fb8cfe906f00dc0e98d1b039a33cc06986650cc64844687851d186619dc39fd2391a090b2e06980c70cce080c105827919f900de30e861102520b2c01b897d06ce0c0c196873f106e258455880dd03a60c0c54e80fb06060aa406a80d3018e) (ReplayFast.packedGroup 6 0x18c15680bb0d861f243858d8f0e7a47ec6d4473d8596363c0b58e2d08fe02240e18063055a02ec39e8dc704b20ab48cc473d81261b0c3e486950d821f1c35c82cb0112018c33382af24f609e466382030072114604c845102df05bc00b42cb82d60b2c8dc8b2d0e7a37e407292231bdd37e60b585f902d6464404481c523720b2c596873d073e0a9c03180bb0d8a1edc3aa86c10f8e1da48bd8665222237e404a8063257545ee6f7917b1bb54aee332842b093a154495e473d838a022419d873d056217e239ec73d01ca38a433b92bf0cc6199c5a2897b00ea175458d473d854a464403180bb0d921e343d286c70f461cf403792bb0cee0df417e92c70bd14aee8c8806301761b1c3d1873d0d8a1edc3aa806f0cca44447098e2925960df417e92bb258f16a412852bb80c602ec36287b70eaa1b043e3876925752cb616592d1165a4b1c966c0e301ca37bc8e18dc0a58f05ac2fc816b232202240e291b9165a0e7c153806301761b143db86fb0eaa1994165911125a64b6404481c5054e018c05d92cd258d4b663329111006e198c33392cb25ab37a41d083b51ba54b4e9698e0aa59b4b346fc52c7806e198c3338d7b258e0e82966c6c90f1a1e9415392cca5a70a9c01b80630cc6199c6c48def041616bc1d282fd049137e68e18de8965b05ac30886650596444430c85cd2372071404486630cce0cec15292d50cee2d1459680e51bf12cb633b919100c602ec36086c70f8e1e8c3b4873d06fa19dc33186670c22199488886190b9a2d148c892d30b5e2cb46c452d38cc6199c9698d80965b198c333842b165a127296ad2d501ca38a296acd93054a184433291110c3217348c8806301761b1436387b70f461d5439e92d4a5af0f4422c52d58cca4444709919125aa4b2c71452c9a592116a965c06308564b2a96ac6630cce2d141be92d3847a25ea965c0950cca156c95ec40f24bf0f1422c51b982d64b2c8dc91df1b36488e8e185f8a37305ac965839f059602548c881c501121994911925f01ae0a6415c82af08b646e46bd8db307a216bc0718259257a379a92fd22324be0b2a963c3b51af1497e33280950cce4b1a6fccd890b5e382a1cfc39f1bf1488e9658665059644440b59191038a02240318dad1ae2366c15592d3259e488c92f52d385964b4604a866525a1497e36b80370cc6199c1d282fd23ca33f492f8d98a5970b2c04a866525964b4606b8456965b154459652cb859605ac96792cb2423477c8c88089038a018c90880bb0d921e343d28dad0cee17a495fc5a900de025433292bf04994b3e07180dd01ca368c6e0927b19814b2e0b586650596025433392cb258e19dc0b59191011207141b38a9d00c602ec364878d0f4a354c6b892cd8b5e17a2965c0950cca199c6d692c784f24afe01984589a530cb442ec149064920de05d86c90f1a1e942f446d98292375a165c16b0a3a38748c881c50112385c07286d9106e36841658ded057a0acc6c28dbd04b21a4a41bc2af0bf11b6628e8e1701ca05ac70e9191038a022401b80630cc6199c36c88371b420a9c05d86c30d8a1f243db870b0dae1bec694806f10ba37b41d282fd257d217670e86630cce0cec33b885d01b203cc2fc4d29854e00dc33186671b0a34a46f683a507420bf45584d299b0a082c153872381121c8a41bc0630cce024c66782791b0a00940198203041e0aac6b080bb04ae00f436089610f8e16a441b92368db3147470b80e502d638748c881c5011200dc03186630cce124c20086d91b420a9c05d86c50f6e1bec16591b9074a0e8417e8ab11b0a0c446eb4ab180c6467c12c8dd7076a36f2165c51d0596387236cc0cb02d6147470e9191038a02240318667199e09e46c2820f0556358405d8257007a2ac20b5c665256a05aa131d24d0e1905ae1318e1b0112018c71280e508e605ac14c82b5057e0b046e38d8f1bea09640e1919882d7098c70d8e2508e6039401b80630cc6199c694816b1b521b6405b81c323ee37d41d283a123860bf418f83a71b8e363c92ac259221d1b6633185f50b52098c70d80370cce36c46fa83a50db249540bbc47300c60f2c0bb4db18cc617d42d4847301ca022403182a501761b0c36287c90f6e1c2c3aa8db1236e49562dd8e0ea36f018c0bbc42b082105ae1318e2501ca05dc044803700c619ac3338093199e09d413c8d8f004a083c06c8d6b05ae095c6e38297053a466404d816b118934a61318e1b1c4a032c2478e0f079610ac8db8df524aa36a469492c723ed443e887919e9a53199c01b86630742098c70d80e502ee02240318d290536371c961c3b51bc134a62398d288db30bf470d847301ca022403187550eae1edc3d186c50db202ec1518d8f257f0c7c3a19292a4ab00dc3318667074a0bf471280e50112018c66782791b1e080c1078d6b04ae00f403d86ad0f8e1a4400b817324a946de131848f1c1e10ac065847301ca05dc04480630386349c6d482a51a51349e0318667199e09e46c7820f0552349c6b5426384c60afc15a829901ae032428e81c50112199422b91b696172c2c05d52bd884e350a930c25912c146de0318e171b7a36140728477236709648cc42638cca46dc91f8663236e17d413192610a3a07146f692c3252603ec8e180370cc6199c1d282fd1b7a16f414d91b31b0946de13192610a3a071404480370cc6)))) (q (q (ReplayFast.packedGroup 6 0x5ac0448167006e018c332861d0c22070c05d86c30d8a1b1c3e487b70f461b843aa878b19ee03cc67d809508b6009c01880d9055e211442e813c99f71b143db87550d861f243b18611080218642e6847502d6022467d91b721da114c91b4cad9ae21cf465650ed82d610ac33286671c5a387493b84dd067638ac22e8b11088a381267dc6650cc60f2c2068e1b1c3a19dc6174cf78802103c20983c50796376c91b8e1c99b310ac23a840102d6022403186650c3218443318cd91bea35ec0e285f7073e2a742e685af017630bc36086c50f8e1edc3b48755093a15542094cef996a1cf46cd4cd9885611d4200808900c6070c2fb8a9d092602ec36086c50f8e1edc356875521da33dc09f8079001200ec8db8cef0b5e336267bc0890386018c05d86c70f461e2c36187c90dc2035c065816b02ce199c42291f91a4e09dc13c84e719ee080c94e8cfaa1db1b143db8755019610ac23a80630cca4af2550c0630d861b143e487b70dc21d54207816f838605ac0448013079605fc19d92ae82d705bc966816a91cf02ec8ff812e82eb00dc03186630cce0b041d083a50bea0e9c17e85a90b762a846c0825911cd05ae0b586650cc600dc0ba857e9bf30c7c1d24ddb8cca25de04a845a917b43b424e417582d612442fc80370cc6035c333816f02d6123496a816b092217e401b866301ae199c0b781751bde0e841da8dda82eb05d42158667162e176c59f417588e202240b7816b09220e7c4bb82a700c605d405d86c10f8e1da421586650cc622f24bbc16b092217e40b7816b0912035c065803712ee11846fc873d2386366a6fcc16f238632d24bbc6630cce36846f6827505aa0e820b7c16b006e05bc07289770a9e48ca660c48d1c1525de0b780dd01ca330404780e31b82483c19d80db006e25dc6fc925d80de0ac406c497782d612244bb4df98bee37e4714520f99821cf46d14e219b5a1cf4665497782de039406e80e3015e05ac03186690c12199433186670c36385c6e08cc107961cf46d1833b1b921f243a98977081e2c5c2ba85df0b1e2d1c71084e309ea344c58f813f09a525de333807512ed37e620086190c22199c6fc8d8882df05ac01b86650cc605bc238857ea3070afc8c14d6f8cc635ba165c1c301120b2a8e5c06325613726385833b054a02241334d6f857e49720b7c16f054a02240e18063253d34be2488e2882df05ac0b786650cc600dc8e5416f82d600dc37b8dc91ade0ab40e1816b011200dc03186650cc602ec36087c70ed205bc8ef927b08a3477c332866308a132a601b920e88a3368c21588bc82df35bc15681c302d6486c0b7845102d6070c0448ca9006e1994331917d1b0132a61568063017600dc332866322fa1b043e38715055a36e412c82c888a30ab404481c300c602ec36287b70df61b043e386ad080211446c292371b7a0964121800700ed11460448063017600dc332866308a235d465480d70afd32a604986c10f8e1ab4031866704f2083c6978d4688a3024c03180bb0d8a1edc3aa80370cca198c33385af02ee15fc06b82791b82080c930416f8126022403180bb02d600dc33382af04ee1cf413c820302de48a470386c30f921a5436087c70d7202240318d5d197600f4228416f8112018c05d86c30f921a5436087c70d7232a401e929d1b0a32b41e5816ea53b018c2d7825712c132a636187c90d2a1b043e386b90112018c6b08ca9079600e40b7c16f0131486e15680890386018c05d86c50f6e1d5401b86650cc636846b8921b24f745f46cf521b8b5e05dc6d14d6f82d61bdc01b8d6f1b9348a46794d6f9b5a024c6678d9306ce2a740e18089006e018c332866301761b043e386ad24ee372412c8d6f22fa384a6b7cd6f085638a26b7c093006e018c33286630cce01ec01c803d0afe332c6b780d7243549de36087c70d5a36b40498ccf1b264aac952525f860646ba911d2231c0e11cc705522388f611d470b51a3853e0aa46ba51a18cc60aec2dd85f4965b018c3338d811b3e36e404982bb04f2096410182428def199433180370abd1a4e33286630abf12442bf42cb81f60c0c923416b8cca05ac165855f2222383c37b91a3237237d434991a123ed1a4e7168693054e120c044806304162cb42d7927b12c146e68d1808903860cec2fc8665222246e47168e0f09060a9c03180bb0d821f1c35686c50f6e1d54911806f0d861f2438582b11c4a497c93b91b6a4bf0254332925ea44738b4707848300c6363c2d792b108211bde0b582cb1c5a19942af91111c1e120c04a80891b52333c6c782ab0b5e4a7437b8df50386488a94ec2cb1b52038c96782af1b8d488e04a8ccf1b1e46e433291111c1e488c6a1927b84b2371a8dcc665222246e470752238cca44447078095055e349c8dcc42b1c49157e165855f23470394712517b9b1e38b430c86110cce383c6fcc5cd1ad716bc5a1473d855e49ea2afc16b059638b470d847f0e7a37d42af86939b1e468c2fc455f82d60b2c71686f71b5202240b386630cce2cb46e3825913721a4c2af8976965b00dc331866705664b0c1d046f7806e018c33186670126333c15c8d8f04f20e941d082ab0406083c17e83a71ad6095c12086f70f8e1c5416391c31b8d1cf60b582cb1c5a11fc044806303860ab405d86c30f921c2c39e91df253a36a239ec16b059638b423f80890386) (ReplayFast.packedGroup 6 0x122c21583750112018c95180bb0d821f1c3b4849d12fa35ec8d98db291370dd404480631b2a366c6b88417853e46ca1bac41723be0ac41ba8471196a350c90a889b073e11fc67b489ba32205ac01b88532452226a6a1ccb51a5f11c423d8cf7a482385a65ac47108ea11e4239918f2306352a654c6650cc6199c19d8677166d22762478e0a86eb470c1ba4451892238921bac375082e477c0b586650cce37bc9028da286eb00dc332866308a20dd48e184578afe33021bad1c308a2105c01b837508ae22746fa92291bd122768ef816b006e1994331857f10a7199433392051b51115e1ba86650bee214c67b437588a2105c8ef816b0112018c1ba8457196202ec36187c90ec6227434c92411bd9227636187c90ec6105c8ef80370cca198c2bf816b011236a48dc86991c35115e20b82b123be32a46fa816b0cca199c6d48db10676115c70d437588a2105c15891df00de05ac04480630cca0dd465880bb0d861f243b188530d3237b404a920890a7114420b82b123be01bc0b58167006e1994331866701e60364429889d0cee4a021bac451082e0ac4037803706ea03cc06c808f012a4ae465a4375882e0ac422886630bea16a4037816b011200dc03186650cce03cc06c809510a622740b783750175115e429845688a3470c2284cfb891e374a665c40f00260f2c09a8d0e965f30cc60f855517ed2c9633286630cce2cdc5978555164911462288ccb038633042468de8999711443328ccb19ef37a4888845f1bd9332e20b91df0bee32c40448063017611440b586650cce332c67b92051b5212346cf4cf78cca198c95b4451882e00dc22881c3038233dc6824451882e477c2fb8cb102d6022403180bb19f61b0c3e4876308a237d424486991bd9114620b91df0bee32c4044806301761b0c3e4870b0dc233ec0b584511a5b0cec94a817e88a3477c6d486c10f8e1da42284cfb8bee105c0b5803719f634b467bccf71b9934b633291f499f70224200854f0926032c20b82b100de05ac33286630cce33ec19d8b37251e19dc96b8e0499f7105c158921099ef01bc18b8731005e04f2660c1c3038a37d24bec16b0cca198c3338aa10676155459b416f8d8a1edc3aa86c30f921b840bb91b702de37b220bd1c3082d21768fe80ba88b70a8c8cf4417882e37bc0b580370cca198c22d84710afe217244dc66508e248fc679485d88e219942fb91911c5a120c23f8d2d1135116e22d8417195205ac33286190c2212342488d2f198236242e688458b5e30aa3c5c2d504e9116e0e1841702d6022403186650cc6199c2fb8a9d01761b043e386ad1c4a36247148677166e0cec6d182772556359220bc41708b611c4654445b88b635ec20b80370cca198c2bf816b0112123424884891bd20e7c6f685af079605dc22987530f921d8a22dc45b08ea11e423985f7231d116e20b80370cca198c22d857e8d93024c15780d888b7070c20b816b0112018c246849109122a7405d86c30f921d8c22d8d811b0a1a661e5845288b702240e1806301761b0c3e4870b0912123422d842b0d31116e04481c300c602ec36187c90e161244246848908b61a664228e0688b702240e1806301761b0c3e486e10d821f1c356816b19ee02240e1806301761b143db875524ee486c2d782771a8605dc12b8d60882f05ac04480630cca116c3648563082e37d46bd8de9038a01c48888ded0bee2a7405d86c10d861f1c3e486ad0ec6114c1e2920b10b9158e332847708e625f220bc6c908b605ac01b85f7153a226c33291110112070c03180bb0d861f243b1816b0cc6199c2b18435082e1e2c19d8b370d32070c044816b0d861f2437092b3029638aa3c5c6c70f461e2c0e1816b19f649da20bc42100e20f1420b45638d861f2437086c10f8e1ab40e1816b0112018c2b18cf78676336694d817e8d33114c6ae45638cca444403886c70f461e2c0e1816b006e198c93b8cf70cee158c5d4858319b21a646d3843908ba367244dc6650cc6199c7078e130cee2cdc44d833b1b3e33661578667012609d44d1c2d701b11b2622d816b0112018c33284710d9237d46f481c52222123c6f68a9d01761b0c3e4870b0ec6114c00a89a304ca366a4d1c4610e7a32d242ec665222237b403183c500120f2403d8de704ae355c21d85a500ba0fe2364c47108b605ac04480630cca198c33381c310ba2a7405d86c30d8e1f243d187630f16268c8888cd919961b2467d833b08a62cdc6aec6771c3533ee67b86770932158a67bce1b1b521cf496246c988b6018c0b5885d08e202240e18a9d0176332c4d186c30f921b8467b8cd908421b243c687a50d8a1edc37d80d1078a004c00a817f083616a412483730bd133de33286631b1e4adc6c94cd98cca444436187c90ec605ac3318cd919964adc238816b011233da665c6c30f921b840e180c5019605ac044918f24ee0cec22e846102fa3814665819900ae028267bc4531c35336636087c70d5a472a4d1c16b0cca198c3338e0f1b02384c33b8b370676367c13b8d5d04ae268a42ec1c308e20224245848f1c0e360415480bb0d861f243858845855202242308cbb0e7a47ec6cf445b82d6022403186650c321844331840108ea10ac66c85f7153a173422d8df51af60e7c0e285af017630bc36086c50f8e1edc3b48755093a155467b445b99b217dc54e842b08ea)) (q (ReplayFast.packedGroup 6 0x19943338751108a2ccc3a886650cc615fc3aa48458c3a1844196848d0ec71d5442982cf19520f046f247558a3a4a4c1818d8e8ea30cec37b4715806e1c5439fcc7d02ba373238ac4170bee1b4c30e86110d460cb419d86f70c2218642e686670e2a49cc6bc83c1160d1c5633383031a1635ac68f46f78cce2aa2360c33b0c3a184419686c10a3a45ea20bc5f70da6187430886a3065a19943318d9b1ae233f46d68303082e10048be86e18cca198c6d48d530d8b19dc56d44178c3218446cf85cd082e2bb2360c2cf03fa19943338aa3164a363c1818d1a82fb1874308832d006e19943338c7118ca31f42bc817c8d471a8c2fb86d3028e00dc33286190c22199c6388c7d19320cec5998579245217346b58c848d4700dc91745639b5a18643088d9f0b9a105c39f44578a3a3782229c4911add11462de824c8327022c9234037806e064a20bcdad0b5e35c21cfc0f301b10dd68e486ac828b018c04686a302ed00de01b80e301ca37048e1814482df35ec1cf86650c3218442e688451bd105ae0a4832c828b05ac01b80e301ba039433286671b8237bc902920e806f05bc0a280370cca0dd470591111c2e11f4919437582de051469742cf95fa2aba0bac47125824684911416f86ea17e40b782cf028a00dc331866705820e940ba829b082e0bf40448d89063e35bc689889d08a203ec0e08d22882f0b3c0ba829b006e198c0b7866705820e9417e83a1074e018c92a417582de0b041678145006e198c33383a505fa0e841d380631b46024c66782791b12080c12c829d23b505be0a28def082e05140ba808900c60b3c1ba816f23be2aec05d86c30f921c2c370816b1a59105e0a292a102df0dd40b785f882eb070c6f7416f82de0b3c0a2816b0cca199c6c481751bdd05be16781450cce36246d18def0552024c15d82790386080c0b742cf828a0dd46e04145828a11d423c84730ac61bdc8c7417d86760c0c551417584b225d20a2c375028a17e20b7c08900c602ec36287b70df605ac12c919b04820bf457e4145828a00dc331866702de0b041d281751ade0c4467d417586ea05f41678175240e0a748d08d80859f00dc331866705820e9417e808900c612442478d811c1e096414e81c5235602ec9298d9e82fb36e424791a1230605d43b18d9482df05140b586650cce05bc8ef8d6f091e37a49028d9e82df05140b780370cca198c0be8457028a05bc0448063059e35ec12c829d23310b3e0b586650cce48141ba808900c605140b7829f01761b143db86fb02fa105c6cf82cf00e216ec210843108320f3c6ce44178cc60aec8d085f50b522cb20bec08900c612442478cc11b02105c6f4416f86ea05ac33286671b72123c8d09231166505161ba85f9028a10ac0b586650cc605bc16085f50baa173c5d1416f828a35bc01b86650cc6115c21583750112018c0b792a301761b0436187c70f921ab4370817d08a60cec6bd825900fd114e0b5808900c633620bec08900c60dd495180bb0d861f2437086c10f8e1ab4130816b246233620b7c37502fa05bc8d1829d1af505be0be814508560224031866301760b3c96082bb254e05ba167c08900c602ec36287b70df61b0c3e486e10d821f1c38a86ad02d635c46cd825900f60014003817f04820da4166417d86ea36cc6ca92c108a505161ba85f9028a035c01b86630cce12440be8cc11bf247da0bec48b092205148ef80d708560dd40b5803700c61994331866702fa0e9417e8311063e1d44167829b11362fda167c42b0112018c05d86c50f6e1d5436b8ccb1bc20b3c90f489b9b8e139c67f4751880236a46d08cfd0796479427386dd0eb6103a0bec48b0922051406280d701a2032c215837502d60224031889b254602ec36086c302de1f1c3e485a90ed21b8491c849d0ea2386c6fa84610676331c0be897d833202823a8c6c50f6e1d54215816b00c61994331858312fa37cc6f683cb08ba103c3a88de69137122c248814523be10ac1ba816b0112018c33286631b3636a46ca8da1053e02ec3608aa10f8e13743b48da708ba12746ce87518aaa11145d4414586ea17e406b8375006e018c33186670922051405b81c51982363c6e383a1074a09641d382fd0ea2443c6d4475181ae032c33382790406476a0a2c49101ae0dd4044803700c6198c333889b074a0bf40a28d8f1b8e096414e80bb24a633da0a2c375028a09843a892070ec70a8c6ba4751828a00dc33180d70cce226c1d282fd0742122c044806301761b143db86fb059e2ac46c242cf8112018c05d86c30f921d8c0b58698828b199c06b80370cc6226c1d083a70916032c21583750112018c65a82790406083c67b8145053a351c01e825b00f61ac43db8719059d051606b83750112018c6ba8dbd1a9e0f2c01e825700f61ab43e387510d22103c00b84e709ba03e467f8dc3028a337267bc0d70cce00dc33183a1074e122c03180bb0d8a1edc3aa86fb19ee480c8cd85a904b205dc6c24cf7806e198c06b8667074a0bf40658d751a9e095c9064cb580c636546b8829d04b2466a44dc49101ae032c215837502d6022433286671136363c6e38df504b2349c6d48975867625d244dc48b01ae032c21583750112018c3338cb5113609e410784531af636cc6ab829d04b200f4585445386ea05ac044806323464abc05d83cb0d861f243b18452996b) (q (ReplayFast.packedGroup 6 0xa74044820b04b2038c38b82648db31cec36c87159f2239647cb8eeb1f2a019c1548259010e48b236cc73b0112070c38a81c301120aa436c902d1ed20cec10580fb02fe1cfe37282688df3074c2be46d98552070c37f86f901f61b6473b873d81c646ba36cc2a900ce070c044833b0db11be6154806701123d9c19d919f0df2099a37fc2a90386022412c8e770dfe393239dc73b1f220c0c7ac473b8112070c36f87159fee3fc47b0829f0dff0cec07d817f0def099c372ccd30dc91b7e04482a906063da47268f6704b2038c19d820b0e2e09a235dc2a900ce070c1bc86bb233d1b668cf817f24f21bfa369c67107851aee37d87b70e751a8e82482591d19182680083031ed915e62aa8a0a860b1d043b242cfa386010a0cbc7c70dbd010e021819702ce1874308919d064e0c120cbc197008600dc0ae8c8918fa02340e691bf034e06648f0919d006e31dc632924f18ba318414f8065038e010404c86bb0f921b0c36c8c8c832f0b3c158806f0086024401b86650cce07348f080f3032e00bc00e824d23d61a8a229c03107f9105e33391d0859f010c8ce861d0c220cb40b3830484ef00dc63d40438da6010c6e6841700871c5430e8611008609dc0ae8147064e0b3a13bc04304ee1bda021c715067609dc02191df0cd6199433385f908a627541478457841a115a229c03708a615e222bc2bf08a301bc22842778086477c30e86110bee32c438a8277028e057419382cf008617dc8ef8cb10e2a09dc335873f08ae0a5402580f3011e07bc050445781e60ac4037861d0c220b6c3b183c1003e1cf439842778676070c8ef91f3006e322464c827703a6372491487c90d861e7c22b8037191a038462e86671932215c23f80f3056201bc33486090c3617942d4824d003e00cc24d845d01422c5c64081b50bb6111426983fc8e7f057439f4763878203cc158806f0c3a18440a3832723d609423aac1cf01b11d4601983fc8e7f01bc30e86110f9a1cf60a383268e2b010c01b91df18e605746cc46e1841a08ba363c1390219158e06080c50afd115e3338cf310aa02ea021c0430da505be04990ea8087010c0b74417806e057463e437b857617d20bac06b009e020a021c175008617e2167c66706764a2213bc03718e615e46548c9482fb024c3358667239e09d20bac03702fa05d438a417d8cd6010c0be80930576199c13a8279041e0a5c0758203004a468c30e86110cc603540e785f5065a16a413b91ed03a6073c01b8c710af232546368c6500ce2bf412180fb06060dea0bac66b008605f404982bb0cce09d413c820f052e03ac01291a3038602240ba80d90922123c90b8563082e057422b82ce882f199c15d809304f2083c01b8c7123e231b48cc4277804a007c01b91eb18ed05f60e1861d0c22198c20b80d301aa17d42d4817d1b0a36840e781d3065a343c13b8e1a82fb198c20b80d501a617d406080cd039e074c36386e123da05f2370c0c1019a00dc8f68c728d8f010c37086c6882f00dc20b8715991205746eb46f78cd605741e146e18676010c3358667052627722b1c03718ee158c6e346c79b521474167803702ba31ca362c6c701751a4e0a6832c882f010c20b869302ba35e2349c043082e1a4c36246d988e64912362c0672346070c362833b0416158c71284730112371c07392488d8b36a42b1c51d02ba0b3e335861d0c220c941e182ce882f468c0e18089006e31c46468c7318ee019c07384730676082c92440438da6010c0b7c0370e7d010e0b7804301a6031c01b861d0c22199c2fb841719123614362832d1a1e0c0c36c85631b411b6670e86630cce0cec556867703a6386a362c6d9082f010c0e984168d83019c94644178c3a184420b832d0bee05bc200804301a6031c33386c104f22ac401b86650cc631c46328c990af2325418186c48d831b0419d87630ded1b066d68d7119fa0c0c3704563956209e213bc30301f60aa403386650cc6199c19d820b15462ab4124855b0eaa1bfa0b7c04304ee37b42fb816f0a3a074c6fa42778c22010c2fb86190b9a034c063861d0cc6199c13b8d851c3a48dc0e7832d1a1e0c0c5538af106760dac6d0878b156909de02181d30c3a184420b832d0bee18642e686c104ee1cf44ba889b1542147442992ad059d105e0e7804284ef158c6d44043882e1cf40218d37194a118469d40438cce105c04982af04f200dc38a8c7d1562105c130871519de09dc6ab80431af6019c2fb926d1bda022454e866701260abc13c82031bd20f2c3a88d0501f6070400b86950f921b0c05d80e11bdd1d4601b875118f91c56333841701260abc13c873d0e2a2114558c0f1004a007c557c44301051d4620b80930cce0abc3a882788e2b17dc20b861d0c3218442e68715065a2abc6c28d0f1c3a48dc1818aec955f1cf430886190b9a09844ba8aa1155e214e181885295431cf41308aed15422abe65684611b112a862d78e0b08c232ea4bace2908c2388244ec49301b11c563088667082e024c1578279005e009439e861d0e2a211244dd2c51c49214e68984611941211601b86a38d4632223a8c02f004a18743088715829a0c9409e46a3806e32342308c5c882f00dc35185f70da6105c38a873f0c3a184419686650cc6199c19d87511b0a343c70e8303155a19dc8be8e1a8eab1e3436d81348ea30cec30e8611065a) (ReplayFast.packedGroup 6 0x211208bcd851b0625d4737811704b63f04550c9d5153b06dc505c1b90ce5275602a80a0822f40044ba8e6f01c602ec4be811710923cb208bcfc100aa03ac1b381491ec2045c0cc91a4822f00ec07c81c100ee1ab435791ef235204b4097811705be190417a83070e521c724bec0e30536081c38bc71704c925d60ae900092d7054c0aa86a28f93066c3e44961a3ce1bea44dc4a307ce12f242ec1551e5d21567ce815d1cb1214e0aa86d89093014c3e7c1b501411f2e91582648f9303e413346fd88b61bf4881884486470c8c30b832a8f8f055480047bf890a4a623dbc06712c11ed6033885c8f67022c424414588f60512350c0690d41099e15282668d33023434c42cb85520b2a3d8c08712d51ebe33391188f532d3c86a47a780e22aba3d2c475236d1e8e333911280f7018c03d407780c601da03ec06300f901e6031807880ff018c03f4179811205e2120c06704810996045826482f702240bd417f811205fa208c069082102660438098881f01a4207441580d21052209c0690825091603382448493019c124424380ce090a123c067048d04d60328134825f0194097413180ca04c2099c065026504b6032812c8f3b1efc3d7477b8f7e1dea3afc7bf0ebd1cb63df872c8ecf1f2c3b346eb8f961baa34bc7b70d2d1b463db86d08f2f1f1c63446918f8e1a423a6c7c70f391d2e3a6874a8e6f1d3439b47278e9a1c9a378c74d0de11e563cb87948efb1e5c3be47758f2e1dd2377c7970ddd0f363d483cc8f371ea43cd47618f521d8234fc7cf0d3d1e663e787988e831d043d3478f8e821e3a3b6c7410ed91e363c687a48deb1e3437a47818f461e0234ac7c90d291bce3e486f28c0b1ed430247ab8f6618123a7c7b10c091a7e3d58604879b1d3c1e640178d3e005a34dc69b002d1a5e34b80168d2b1a5400b46918d22005a22dc06708b5211607d806523c51cc603787308e5f198c39747cd812644b23c1c09322510a0604982808ec7017487740a7811e029a125c06f0495115604a845488b3025422c424f80de093a126c06f04990946037825084f3024c13c4271812609c2139c09304e509d604982748d1f198c347468d8cc61a32344c6630d110d4633383508d0f198c343468b8cc61a2a269c62b09a514e633285388a77199429d453d8cca14f229bc6650a6d10660388418827b01b409e409f811e027a052c08f0149169e31485a689b318ac26c44d58c561352268c62b09a1135e31584d6810701ac04146618c4e19821abc66706ad0d4e3338352869f199c1a747438122438a0c8c0910321063e048818e832b02440ca453f8cca14fa20dc07108351076038841c859f113c16744178126105a39fc3d721fd1cf602790f084a701bc129473b806e324239cc03719191c5601b8c888e2300dc642470b806e3202134c03718b902ee05d82690dff052483646e98b360f82358c70d0f6e1ac437d46d99c86066c71b4269817609a40a4904884d302ec1348149205d09a6045829f0db202ec374820b029204fc37f87b70e1a09a419d8f9c8dff1ac47468f390df7038c91d46f786be0a3a374c0bb0292400236cc1470175099e04581c306761cfc0bc40bb8176099c2acc15d20d9099e1338f971fee40b47b4808906760aa410586e884cf156436c82668dd309a438686d78f6e1b5c3614267853e3fc47c88f611de2022c0e1833b01f6099c388878d0dce05e40cd81531e5915662ac86d98db21b7e0ae902e8db31b640ae8f9c8db3082c045829f067609a438687b70dae1b0c0ae8f6c8d87070c03383030e8515667c88ff1009603a4047897d1ec203ec03281c30676022c0bc86e30f6e1b5c3a1815d0c1102ee05d873a8143023c07580a0883f0f3c2d283f886f3019c1bc841f0d5a16a43e3921886f301dc03f803f084234fc85042c582aa3d0205dc6d9058a3fdc7f88e6f1f223d84045833b038603ec1bc817f02f2146c071806301160a7c04b855d0e1a1c2c3db87c90d621b5c36185590176408c238812f094e43ec28f858f0f06408480f87cf086a1ba403c803b034915660718063053e15622aec08b04cd1566386870b0f6e1f2436b86c30ab204ba1bcc33b01160a7c37b42c585520b1430483031eb23da47268f6701120cec10582690e1a1edc35880e302aa0de21bec089033206d40bc80f91e410de691d8f20858b0aa41628e591f2e3d640718259038e46ba162c2a900ce02240e186df0676082c134870d0e161c443db87c90f1a1b5c37d86c30e721b9c8cf837906fa1bfc16287431ed10b1628d867503860224154806704b20b142ae46ff838602240bf86ff01f63da236fc1c305521cf481646d98e761b6430486df1fee3fc47378f911de20a7c045833b01c600e413387110f1a1afc04c819b02aa3cb236fc3030dbe3d6236cc73b0e2a1cec36c808903861d8c7fb8ff11cde3d8414f833b00c6099c692870c8ec7070c044806705521d8c740902d1ed23bdc19d820b01f6037401c82690e1a1c2c3db87c90d2e1bec3618017049202ec1e2840b0b5211c43cfd05f0f1701c420f47638552019c0e180890a361d8c19d820b04d21c3438587b70f921bec3618739233e0de41be8259058a19d42aece4d017615742388eb90ecb074c2bf47638552070c39ecf671cee096439e45598ab202ea2aec2a90aba156c165473ba01a414c7d390371d36))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c30491af060603ec2048fdd198e1c5c7834409854646bc181820b0116019c01e92ab0d5a47bc8ec87970d2204bc9098471078a10242d4878b214d2ac66818ee48abb0a245588fdc8ab30c4c05085590aba215235fc4771f611576079855d0d7e31a672681491d1925d6915847924b11afe74686bf10a7214c37246bf83820a8c105808b00ce1b940cc925703a2023c159847119fa03622aec55d02ba0a8c105815304ca4a1435f8c691e711f1e0cd81531e7115760a3855c8eab0e841d1835d199d1b960e883b905660a8c10581c101f61b922aec1d1056605747b682a30416019c0e08f0100d6022c04780d908e2495a2acc0a101e62154189855d04161f1c2ac8e9b0f921b043aa46a3856a0b6a2acc55904161f2436086a28f8f025c151820b03361f1c74d86d906761aac38692010d8604fc72647c78ab20a8c105833b0d561c3490086c30d47051c0a98f208abb1574189820b0d463a6c13386c101f21d56726813f1c8515762ae83130546082c04580670d463a6c71b833b0386023c355870d2456480492c86c308e2393435cc06d0ea91a8e18982a3041609943869201028e057483686c31ed918260e181c11ef115760cc83130546082c03380a1056a022c2ae86b918e23a6c3518eba8abb02848578eb51e2a157419d814702ba0a2c191860906a62aa235cc08b1e0e3c64351c33b03864a5a2aeceb5244a3c5220fc05d083d0c4e0508ff10aba02847f889750d463bc41898cd88abb0a9c2fb902486273e4473787c701ba07441dc82b30072026435e86b924021c242ae833907360c4c80047c783361f1c7964cd99f2240340e18ff106760a944ba8e6f0d463bc406e803900c6022466c80790aba48ac92c8495203d3366806833b054a1ab4384855c8d4736146c18a9d12ea39bc0508d031f8240047f8820701da023c7c88089203e039466c900d056605247b085f702c2070407d902520420a9c3518cfd8032469266ccd031f82081c152833b0d561c349268d031f8200f403c901f086a336267dc1df073533de67b86ad00ee0014003826699ef0cec15281970e12337400886aa99e7014c8d24cef81da331e02a8cc699bb0cec0e1817899b305848104cd38746333e174910c99970d8c14a4cc78512028a658c1df19611a8e03282650e1a48ac9009259025e11c426f86a301b133061e3840e8d47077c81140a181421a8c8244cbb8b521062351c0a10d4640ba65ac321063618923a7c48d0f150f361e6874e99630b047a64cad891a1072351c0a10d463e72654c3cf0177123488240a1814202ec7fb902d1f2e3bdc0ae8e81195205547984ca98546082c557c19b155b00e406e8aac8e2f00e406e86b184160a8c557433f85c20cfa08bc1431db1037e17e839a8177045c05080bb1f2a3bac10580df02ba396412c87168177045c05080bb0d463bd40ae8e7704b2037c14e86b1194b05247b346b1807201dc35683b703a2022403381c115461e5c17e903f08f211dc8228b4f2085045e7c881171fe1028605d815d0e2a1ac47fb80a11d012a8617a871f0e8a0ea24b0c5bb0f1502867cb902d1b7603ac0a488491ed23cc401d80a104ae3f2c02a8c5d141646923cfc12f0d37440c34d40a18112070407d83b703a20a8c1058067014201f435691ef23b22c94348812f2426035c1e2840d0b521e7a050cdbb153a02840b0805720c210cc82c46b182ba02ec3588ff11cee25844248f2e92c340fc0718f9501120a74033808f01d62a840a48f6703822582550caa108ea01c481e4ca1851a19ca64cc6850be932561e7910498e70f3c1fb497d80660fe2358cc7302ba1ac412c86a31cb11ac6639815d0d6225f472c4c918c4e19ca646c12f23de1b32639c1171f2131962738134954311dc55081df20852a86238847901b20b04822496b897604623b1cc7307351a8e08b86b10d460964105896b0ec51f2e1e7878a8ec70a6c3b18f011e72037c0cd804115591d8e14d8265250a1afc3e580e70ec51f2e0ae8c648ec7057475a46a38f9603ac12a820b00ce0a6c04586a31faa012c0a9814701061d8c79c8f6d0886423483c80f90382420c0738047250d1f2e12c825502ba1c546438aa11cc51b96372833907360bf442287cb0da93226012822898ef01dc01c8f00964b082c8ec870904821aac17e833907351ac63588b2501c6045c105829b18ee05547808c8580722aba63bcb2518ee045a640c5a90f151b960bc86e50d5531f602a91a48d632c9435881168463084c1184c7b891e1f3e1e784188d631ac402a87cf18ef25f4105829b1e7231dc37d497d82aa0584105829b12fa31de356870904c925f607186fb00fe3d4421a8f4e8d6325f47ea815501c6082c14d8ab104ca1ac47934c7385821a1a636c3c708212c965928c6d01ce3ad2638c04b234931b6073815d2119319671b86d918ca390a634c04103360262632c041013131861e7843b07f5317602a80eb051a2e8e0db809e969f1a1416083a2965b012c07580a2964b045c105871785361c5a57ec5a507f52b6e19c83a707352aee04c86bd249a01da558c207007a2abe132826300ed2ab604c8d3504c9045e08b8ef101be25d47378039200205240aa81611ec23cb481081c101f6066c04c87b10d7a1b44900811909e604ba189c2fd062621147b04aa78e960eaa1eac3d507a61892551c077235a) (ReplayFast.packedGroup 6 0x1d0a302c0f10b8f014487745c3838e0c0c096455d8b4a0fe41fe84450a86134a2acc18f237a042c29b44a9809e112c04144a58d5a01ea24ac0570145107e2e185c70c49102633a857e87b7095c22d4313851619ca131c54b0ce5045e1ed83d90c49028604582a5238d01f608b807d014239dc072903e8473465412140ad86061b0c8d8824081431b7c03ec117047203947d88117047203740728f151092045c11c80e506260284131807d04ae107a03ec0e5015a42341dc82b303a22c943568f4f01f200ec204807c88170f541fb4409884205240e883b90566082c20f8f870dfa0bf41cd833902c21aac3d990cd0e1a0f1421692512186484c2d4841a84c7045c11c826306250b161df867284c702b4072820b215e0cec355870d24021b0c7c38149211908e642a81170626028411c8263058a054c746814310a63932162c263058a055474642c581b606d4638426384c60b1436c86e518d10b160ae81471e021f1c3728f6c84c702ac05680db04c6390c7468c870e2a07441dc80f90566082c0a48e4d0dca066410081611d6e0b6c14582650ce61c342c692011d72137c097426381b6057463881990dca051c7b642398626045c05682630472051c7464239841608e2131c14902ba082c74d8e4d06761b0c93286aa84730994386906d0dae3db208bc3130142045c13182c5047240ba1e6c5ef0d0d0df615980f308150de6251851e84732174652837d04ae3f141da82b311823bd481f8f9503360de404480670382211411c83cc880b0844117437d90ba0ed41598f9506fa3bd40cd840486fb3e541da82b306fa1016652803b00ee1ab40cb80f903822a8c0bc82fd0672100e0e8839a86fb03b4047803b00ee1ab48f780f9076a0acc0cc81491ece0704551812f03a20bf410083a302c2410426f84e3208640f42b6807101b10b1608b902f022e3e5481b81c306260aa4131808900ce028416282571f8a33bc77a840306fa1b0c0a18f6686fb00e488186b30d8a0df403c44039f8a33bc77a8f951e5e066c1bc86c319490f3601c87b101321254913437d892a40fa1bcc0390daa48d404c42c5a06e0b147ca4371840a4aac8ca8240858b0aa40e1925f1949098e08b86df1ced045e18980a104160a8c2ac82c5022e0dc4775837904ae3e34775803906fa0994131807886f300e43584371822e0acc1b882571f1a3e741da88c086e3045c7ce82b305460ed44608f8d25560dc435681bf16490dc615982a30116019c95586ad0f2e2c9435f81df1f65045e15980370546082c1b881bf038a070408b825706f20f346ea8fd521223c0407983b905b60a1c55686730332163410043cd86e2070408b825706f2052410582a31dca0f34556819b1e410de62028378822f102408b8371037e0acc15183b90805102608b837108120de220fccef1fcd10260df82b305464aac35683b91649045e1b881c1037e0acc15183b5164a1ab49558077007200ec20281171dc910161da82b3118205247ae43718546082c0338371080a022c204925688170ee416d44098bee423423c9092880b022c132870d2456493492c840500722ab403c8495033605547a744058bee3c5423c8f1888072c943568c7687cb01b40ed80d886e30acc15183b903a20f943568b2504ae0dc21f2c3b905664aac1b8437999de3f521b8c2a30416022c03388c10bee09947f389751fd10b161628fa706e2071c7ac81491f390dc62ac82c501420c4c1b8837886fb3ec4210842b08623eb420f8faa86f33e9c7ce8eeb00720a8c045806702aa0de403c86ad0f2e17dc7d884791f690de67ce8eeb00723c941bc84210546082c0458067060603dc09686d50db6440c34a91a70d8a0f14201824908e232ec7d643719f4e03b41be83e506e21ab495580771f1a00ec68181b51e490dc6151820b23b21c2422d83710d550eee1dd867286fb3e74076837d07cb095c6638f8c86fb3e9c151925f06f305247ac42c5814203cc16281c30dfe182219ec43500f21adc3b6849c858b1564189833d04ae0a8c10580a106f20df48368f07155e0b121bec3130546082c19d86ab0e1a480436180a10ab20cf412b837906fa04fc1e6c1551ed90df61be814915623c021becee50f923c821bcc7170546082c19d86ab0e1a1c3c90091dd0d860de401b837d033206e40db8cdd01f206d4674867286fb340c0a48fd486f30cec7ae837d1a050cf62ac83130546082c050840902520de40e1833d190a3c1a19ec1c30546082c04580670aba464c7a080f9007601dc35686af23b21c2434891a908b6484c35585970c7e0cf40b48119094a1814354830886f30284189855908120a8c105808b00ce0de41f286ab06760cf4783803900ee1ab435791d90f2e46a422d92130c7e0f3409f8f40879b065c1e643e58546022c033870d24564934928925900ee01fc9098471007e00e421084050b523c243e78f0e86f30284189855908120f94151855d00da0a8c105808b00ce464c7a080f9007601dc35691d90f2e1a449098471078a102c1bc90a687cb0a8c105808b00ce0cec67b86ab03321c349158d03249a494492c92ab00ee01fc9098471007e108420285a91fbe1f3c7f043cd81f2066c348817b0232165c20584a907ca0f32558c7c91e711026151820b08123de419d8cf70d560664386924d255601dc7ae803915611c5e6638fdc8813)) (q (ReplayFast.packedGroup 6 0x20ec44b903700e201bc0368e531eca3e1421683330bbe1fdc400c8390ba62002750c335206d394e038883b09c64322550c5df0fed225e038806d00d63b0472984e31d6120ee81b80cf019a40a48088897066a0ccc1d18ea11075225e81b90292022225c198888f8ff620ec11e85d3111d225e0369029112e40dc06780cd10be2a8419983a310760db47be4aa190be40dc814901106030ccc3fd883b103a096412b830306022a82808c897019e033403783350666217c1d1883b06da4042814c06f20521fec321903f0d0e09642fb9064a07f01ac75f5037865601ac8168e93065640b481b503d885a138c435503780da01c484d90891ee610b427185df10d540be447883b047a1fea816c0d1019a1984321857ca04b09248d881349d4301b40358e5306063a82195c32b019a03442be865f212d408e1b6915320430ea480fc74b0fad40363398ff78a960fda7f8c27b05b53f9e2a286729f8f01bc036839105d20cb2793c25904ae3f1a43ac839100308f443a432b8a2e144432f90971fce190c2e985d910023f8479388ad004e00641fd823d065621ca793c07100d63a2c12b8fd2865716bc038806f00da01ac79384070d0a0cac41d4fe980e201ac7458259208d3f9e03790029fc30064012822e9fbf176411746c38cde1b0a350c6a104853f768a883aa9fab187c311821e9f9709e41398fc585d23f061ad83509f6b0f1c212840e9f67081415582429f63152c2684fad891e10627d5c5c11c1d37e615e8df8993303140618c989f530f444bb4fa78c961a227cec53122fd3e5e28e817e9f2b01940e48d169f230f7c3124f8d8a6644427c0c2a304913de6083813c9edb06bc6b24f698a36066419c8171237a396a7b3c0e901053d8613287130e82179275cceb90bc93d766428658836306c46b24f5b8c4a122c1ef84549b0b0d646c24f5980de093401580d89eaf199c1ac86729ea317b432486869cef17f42ff8e769e9b192c1c3868a9e8317fc32a4f3983a236b21f8c5530a3d0fae1f583f10069114e00e84529e630db41d54f2f8a1634ea796c057014d3c9e8408e95084e422a792c5110cc108e611c807a9e4311747fe472f8c921cba773c0950122151429d4ee39e423b9c22e8ee29e4311842328f809e3312641f390be9e2b14543304f0f8a9e178c34647ab8f561dd425e4f098aee1a3274dc5411d353c1e714880e9df3023c00d8093005608bc14a4ef78a121342714c35f1c513bc616f82f69d77023c048854b024206f223fc47f106d3ae63c68d169d6f1eec38f926e9d37025404885690a753a0625184be9cb3025404885431cb139de25f8e6f85ee398e39387769cb312ac29e4e4d803600ac1144e43811e024c14a46c38d860a52716c2951c57006c015822e9c53023c04991b48d53194c35487c49c4b154c2904e21856e085412646018562383a2fdc5fb0c0213aa70ec21b043a189270dd0d909f215443c28e178f22161a709c08b0536345a707c20d0499382e03382050d21381e07983c105b538162d784129beb03ec473447d811a11f43cb4df383ae0d2c0c74def81e637b60e880d89bd303cc6f3c1d301b1379683e84312129378679d84311e69375e247841c9ba70abc1394dcd855e09ec10782709b93411c83581d105660ee41cd4dc781f6070403292592442491c34a9251081a09226e1c3ab0e8a1d1c38f87bd21b9370693187b89b7b118422e8ed49b73499c2904db381d63b6a0bcc1c101f605e26d8c2b3073525ae15982da808f011c4b54dad81260ae406c46cf886612ec36780789b5303dc07d8ec68d9f1b3c08c4da78b1a06e41004da38d2a1aba473c06511cd368607b819b1b3f07040bc928b025d367602e8d9b8b4a08ba6ccc05d0069365614d820704c9364e0ea81030279355e2438d569b1f075c1a582b90735362607680a29b0b0dfc174834e9b0316ac2754d7b847a3fea6bac4a109e212fa3b9c4a10ee535c62aa92710b0e1f563ca87d48ee713c493884bf0ee61f4a6b7c5470ce535ae2a384d09acb04040c74d618dd61e426aec4ab09a1355e1eb84188c37134430d86729aa719943394d4f8c4e0ffe1b1867287eb0fd401083fe9a9701741ff4d478c3219ca6a1c05707a20fda69fc2df06da0ea493a91209a77150c25584d29a6f12ac26b4d35830e06f2697c55509f2161a696c3ef09b10c2616f836d0611349e1f38773097934962a791689a471e1c3de86549a3f153c29c4d1b89ea344e67e84be9a1f0d9c1a84d038a8a340a685c7710aaa34163c885849a07061c29c4cff85ba0bda291c5530a4533f63ba87c30ca533de317865299bb0ae41d04cd98b3a166c01a4cc7895614da4d1c2d1134532ee1ad8672994b17c406c4c8599c20eaa0fac1f503ca036263bc50b0b2531a609084d28347044c0d14b2585aa17e2558c2e106852abe15d8975841e09ca42ec6a50dd9215604480870341214e38386a50f0d1f3e25185248f930ae41a5926a8f8f019c3ac921d234e488400682428f67023c07580d88e2f0074114470f879e10e488246ff80ae469237ec059045d1b9637e81c10dc91bf637e8f5703923ea237ec1c70386072c7ad46e5838a070c7be46df81ca03740718ef88db310441ba807a8daf12340e686090a6207d42bb46c38c5208ba35fc03f084e10441ba80788d6302442b6856901b2008c0c846098a62) (q (ReplayFast.packedGroup 6 0x11dc750904719120a7437d8e530d593a8640282851c8201b40388f6b01ee108472b908501ca218484481c908ee39d46e8806b0e22033c06680bf077208040cc8ea1025a0bf41cd835d1d663cee26586729d67009c00c83fb0bb21462750c285100a01c42108e41007601b47b5908501ca03dc0378fff0daa440c8d486b302324aac25b8afd1fa539d603680711ed601bc7ff8061064641ac15483030fb61a72430c80500e201b47b58e57210a13bc0378fff0a9e0cac24c88a71cea21841b38303064620fa430c071208e41ac1dc8861075f0ebc67086589ceb0a140388805210a1264037903f1ffd395e720806d100a01ac0878164900b20141424c8d817e009c00c91a507ee06646464e4b840a088a402c161084201c401380191d42392c1fc85a52082095c4024e4b9c9610d421990b49c9742dc21890c69c6b071c81b4c8d896e0462644c07100de3fa47ff4c5d86d6420a550c2571f9112ee00c8c88850b01c40358e411d160a1425d46d18116082c34a46bd8cea0e8a25dc07100d643b403580710842009c00c86bd096e12ec1fb8ea28d7b01ac038810f0fd61af471a80bf0032469403580710d7a38d4035807119061c4454e46bd80d601c40368e4b01ee1af472b81c1191a226235ec04100d601c40368e4b01ee033401181910332046436686d123de1af409780ab01311fae2778d3b11010a16720806b00e201b47258e8b021e108401380191e763ab487f8eaf09be13ec279842f1d623a8c88987eb1d320a1472b90e310b334ec1fb428580d601c40368e4b01ee01bc73685c30daa46a442c922b055202fc00c88991c6a317404f82851cc239d41028722913301040cd811890b301ac038806d1c9603dc0cc81b70232010471a47eba2520ef4035807100da392c07b80cf019a018488c8e57011244b41cd83a105fa15a455086851d661fac23c81b70d3a038471a47eb866622643f5817110b144b6035807100da392c07b80bf00320ce41ad80a31c6a01040cd817902321b443715119819a008c88c512980d601c40368e4b019a008c0e381c11d32395c88cc1ab068e063a889d10f00e201ac64187110ce5443e01380190a8e0fda87fc06b00e2058474550ef8c3e135a79dc06b00e23a2c0368e4b1e7643b60b08eae9e77137c27b84fb0656229a189c0cf017e0eec18982da9c833cec0b08e40a1d706a48d250e3819a008c8bf90d586ba0642865c72705f53cee72090cb02ae3cea865d0cb00d6390421581571c79432e720807102ae3cda7a9c0270032132c1fb4f4b8c66194a7a4c3e70d4f1a9c25e4e41a0da05547204e4581c6096414e879711ce1ab40028076911f224c199888e9c8301c47208e451e9610d47a44e45885a10ac7a94e4180e201ac7228e40a0db01c483690cb085a43362159094a197421c861c435210942be2188dfaa14f082c3db50a18e2a3802849c2a32425422e12b8370a1073704941506d80e201ac7458e9108523a3a832d251048541868b38ef08e2b009c00c862b0c520fea167c2cf0e293ad675a84651c71417e0c382e906a141662fd85b0a0a7009c00c83f6a093095c7eb50458e3e3bc2750c07100de406c7509018a0833f9421a8fe2a07f09643fe4e478ca61a7c3dc4e459c8e10a4722489f8b42227a81ec6750af940de154925ea05f3fac12b9026a05b1c7c17d501d807247a27fad0851fc3109c83d4afd804e006457e4fbf8b4a3f827c1c6290ce5394e3ec87969beb18bc33c4aa180de01c40358e6d05560aa475986851d3122b61b5916890e712ac2a1815b09ad219e068802708a9200e0e08df4900301bc0358e7300c23b0c81f82ab106d1f763dd871f05e9125e3ee88e686570cac24b865f10e61444210807100d6009c00c880110063a2a400c42100d6009c00c842b0846200241dc7f71d1520e68a684c28db3005400386d8900710ac21885d907f641da400cf651d111fde215843120ed1fce038806b1d8210ac865449790020cac038806b10ce40b419988390ff61fcc2ec84970bbe20ec757449781ca1fec3fe87d900e201bc03680610032009411788ad0bbe1fdc24b842b1f06174c0958803203608fe95586ad047e1e5a456c0711fca10ac550483980e201bc00c802510e620e4215901b0bb2095c1178fe4907301bc0358e730bb2174c41c48738bb2177c439486790020cac038806f00d600640128ec12056432c2158aa104ae3f7c7f64801915a45742ef8867065601c40358027003217644008429086a10bc1fc8ea290cf394c4334f658bb20fea729c5df1ca51afe1e386be90cf177c4334f639f7e096c7fa486786563a8406880cd00e201bc4338f651ffe3d8c80e4f6581a20334037806d10d6138c7af8f651ec715dc0aa8d3a9d4301c4037806b085210d4736432ba06e0ccc19588ad1082177c038806f00da01ac7388f63207a4062729ce5310e213cc4454e5389e213f443548ad8ffa2a8443ac4f70ff5210642085d31ca613dc81748418ba6177c43a4839908208f4456432ba06e0ccc41c832b1d424102821c25504ae3a12820c06f204e006401285d9045e174c03590411fd6095c75e50418fe64044401503f80e201ac76185af1d5d40a695482c8a0230334038806d1f12431c18185af21622d3c8684f8586ce0cb2729c83f047a228241cc32b1072433a41dc5d30fee101c40148398656) (ReplayFast.packedGroup 6 0x1c3a44cc4ab112f048426b48938c2e0d3a447c1870f05222e106824a91130ba419248758c7219e240fc525094e207a430c3871f4d217e1588250908300bc00e822e907f03ac5d148118782080236cc20d049d1a8636c86a09013082c7c0480180b2049a3fec54709a51fe631e86330c72315a3f9c64d08351ebe886827b0f5d1fc652e8b8d022624223b9c1130ee51bee01c86fa8fd7042c7ce47df81d231c2116c27b0b4a083c11647db8a821e0e2558538865718bc19547158b763eb2388c2150f051bee06e8aba8deb3d8c12c8aa08af71224299857a87ff15241ff46bd83b60e8a358c6130c16186430f917302570ac4126409f811203ec0e091c4804b04ac012809f00da1ac4216842b1f111ac6036806b1ca210a472744e984b20a748f4449b8d5a01da24bc4231d7d0ef625184bc86e31eec068c4a301a10cae8738678862714cc0c84281868a0a02180c2290b4d0a1617e8d8e84e317a41da86bc804b0094095c161050903463b884bc80c31fe43ef81130fe100de25a8624804b390407b8285013e10840378025085a109c21590a100c2409c85e910f03fa07c401b906301c61bec12c829d0d5a47bc8ec8fbf1fd60dc410282fd0486201480890ce806f00dc06780cd00de008c18986731c0e3c6c1ad8287031e40bc7db819b0fbd01867208025013e109c01d842d01ee0a1421080cd017e01bc013801900c2034427388050daa224c8d483350402217c0cc8119060212dc7b2901681a3027c0308421004a10b421390a1085600dc142832b01a242f4138812b0ce509c603790270782418c12c88088257033405f802700323fdc10040d1819a02fc1de820106c62042030c09f004a10ac2168427217a01bc8138e41021e108406880cd00c2139c27490cf0ca615dc3e18d3b0f2a2bf47f582570b0a1ff2030c025013e10ac216888b0cb21f0c3ca8588804b027c037806b004a10a42718e7100c2222c28182851116224c199884110e9018604f8025085201ac0378e7109c60a14447809f004a10a472084e3021e14043f580cd017e01ac0118019111207c43f381911ed2396c6d091a51c710096142809f1c8210840358ebd084611d47548715004a443c095849700c2071c1388e9e80c303dc0358061025a1a7436a8087000646a46468e3a892f01ac647873b01c2039c71d83131d0909c61428271062a00940358ebd019a008c0e481c1092e1fcc72e8fc70ad245fa24bc42100d6027c75e84231d52390408780d1019a07243f990531a7615fa138c12b084201ac04f8ebd08463aa4012910f050a390407b8475092e033c06680bf0fb60e6c1d181f104e219d42c986b11d0a2d3c72e81c1093504ae210806b013e3af42118ea9004a443c1428e4101ee11d424b806f1ce6033c06680bf05fa0c0c74f839b074619d42c98b4f02561ac472e808904e2070424d8e8484e31084035809f1d7a108c7548025221e0a1472080f708ea125c06780bf05b60d6c138449b81ce2002095c1f1004b0a1404f87151c8203dc0358ebd08ea125c06880cf019a02fc030820103321bd43888e9f0936009417e839b067204ac36288e723ba139c44b817921f6061c72e412b80d63af4012812b0932222a012c285013e01ac75e8e4101ee11d424b849b019a02fc10086f5004a1c54647873b00c21a740e08e5d035a19ca38ac06f00d639cc14e82ab1d0a17dc761471180d6033405f849704021bd40378e7300c20aa418181c709361a7237ac087011238ec0d48e5c892f01bc0358e7300c20f041db8e851d3e0a740738303038e1a7419787da84e301ac64780df8e7619ca012c19908ea01bc0358e7301ee033c0668061004a06dc0d5836306ba38ec72e8271010e010407081c11cf20a8c10580a11b8e037c74f428580d60a142108e4100da392407b906d1d1e027c23a84231d121bd40e484e7092e39ec38886d5235231e413b802700320fdc1fc84b7099616941628e5f008a04640cc850b21f1125e035806d1c9201bc734829d01ce125a37ac28500d6027c74784231d1241b40378e6900e201b4749858f09320cac45386f5107e0c8c1b3908311561a143418e95065216bc31085cd11411bd619588a700d63a4c0368e4900de39a403883030dea3a1a388c28500d6027c74784231d1241b4720806d1c9203dc0378e6900e2170c74388051d26163c24c832b114e1bd684188ab0d0a1a0c74a85af1142227c2e64285850a038c04f842b20960a1406e809f085601ac13b8421017e01c400c906d1fea37647818f530ce60a2c5d142238dea088a142c09f085601c403782851fea400c9558fbf1fad0a1635691ef0d5e027c2158e4100da0a148368f6f01ee1c442c78805212d1c46720809f085601b47b780f720da108438a91a900760334013802300320fdc64684b709963c0c08c8899033243e43888f9e900b0724273812e850b027c213842b20f5027e0388285100a027c3fb90848e233d5c0c7409f80e22014142806f1ffe0064012908501ca027c35692ab1b363f4a04fc805050a390403680711ed603dc72b908501ca21842c79089039211dc73a83670b2237440358711017e00648f78197025a0bf46448dc9067219cc88c835d06b63e6c04f817903363bfa644c07100de3ffc0308259053a394a430c285100a01c4720806d1ed64214072806f1ffe018443090890392)))) (q (q (ReplayFast.packedGroup 6 0x1d9e7a9835b127a1d9c52b8b83170a044c8f547678ece316454c81130de22bcc1748e5b06aa059c72084671ac11d9e1ad84ff0ece0d6c3148a9b232632ec51f852d199d385e06180d705a211541498021234924f616a8f81051e0a4c22a8055006646940618b25252217d2378c36d20d90eb6378874b06b60d541a7816706ce06841d6809705860a4a3b9cc3904a63d4c1ad8c4f126e2dec27f8a8f0ecf47841618fe90a570884147446f84de09b41748fcb071e40fa129cf5306b6385c31491e304a63d6c7cb8cbb0a5614b47db83671e363edc2378a991282044c850446f9f6e0d9c8ed8f5106b6113c7028773126224f448184ff0c62194c3dd87c50e3e1d9c3b8874b07520b0c2374773a3b63edc1b38e050ee60b0c77b811323c20ea457090450e8938165438a571d8628fa67fc3670d191dce3148f8108aa0f7c7df86171f821a042fc42539c2e17641298beb0ee6479c5ae477397da18bc70282c31f39094e70b862923c609bc1368f5323ca33fc4a081131976173c2968c530ee62e0c16a90531f022bcc12984550bb600c401083d1136e2ee4093823d07ce3caa3b9cc4518b243fc3b94cff9c2e479431491e304de09b47a9835b197614b467f91e7126213fc4a1862f1206194c3dd87c50e3e1d9c3b8874b23560b0c1d4836706da3f2c47751ab889e11be2ed846e99ff33fc16a91aa99ff044c8d582c319fe2ddc5c291eb89fe18bc6f74cff82264784623862f0caa1eec3e2871f0e9633fc1b383a8a3c3044c27f8e7723c146ae7c084550bb60f7c1e8912d0b4e08847f4c1131cee46aa237c931121a0f9c24c846f1fd2025c301829704420bd28f2c62923c62a6454391e514ae479e16a8e04a3cb2a6c31791e51c0b3e0470251e5858647828f1c5411975478627f918ea3bf12cc0c68538a3bb0cbc1e14f978cce0e047cb868b0a5a1e8e30b87a29c2f3d4c1ad8e171eb62a3c8e78be09eb7199c31386431c72324434383490a563d6a8edc39123a3192c3454e179c2e2f828dcc4ef09f22f642a085929c2f2a3c7a9835b0cce474464885411c2e30242788c389c2f30246288c39094215548dc8e16a2af15548ab51d1951e3d4c8e7517da2fa30ea8e7cc4f238f302468d8936a3870f7422a51bf87ae121c22a50a5a16242ac21190a4a3731dc425f8113126d3d4e2a281871ea52a9e55387d699a70644669489391261a2a8dbc2e9071e0d3a8dac629197521c601288708fbb0b7c3ee51b382c20ca28d6c2c10bf146ae8168652a34718ac65dc667197542868508b82a3430474363519f81aa0e8a70dc7bb0f0a386a8b2d1650b0d386e5b690d916cd1cd670d8c088d4b1cd431786a4a33b0d7c648519b8a0613ec6004ea186d23a8243fc02510fd21ee012887aa3270db47504877804a21da682c7851a09464616183b0a31f4754329518389f22f0a8bec4f1181545ee30182f4a2bb18ec1b6867aa29b078406c468f8722192c34751438d16192c51f4e759cea1f4a89ec4f50a022e6a896c4ff225314045d5511389fe443e27a8c00a1ff0d9c1b68fcb15e543e68a4867a83ab075408181909bdf194c3dd871f0ee237ba876ce63097d439e11083e30b4d438e3ee865890bb21740cf4cff99fe3f02850c36707222bcc836c7211de1414e1bf8fcaa0831eec32c503f8c4e199c3128fc10c8e0e8a6f0cde11c792efe2a98555177d2e2627c8503171140b681687baa05f128c1f84d2389460fc43178d229def2ddc5c18b671206128477b5011897a13ac21185849fef156c8114ff58c860f32724ce4909813fa625e84c1173a044c4984f899f120f327e4c55b17fd3f1e2a990829f7f199c31283490d153ede34586171f813e761d88ce10ca9346e2508d1a9bcb379474847cf96ee2d745c18b6d16fe2e743e7913d22d93e6e010822e9f2f1a2c7c4c6070ce53e0624585f89b8337043294f6b8aaa161a7b4c20f0b4d3d9e0898d749a37044c68d4f6599fa12f27b1c7750f8645b27a9c5390c1a199465d4d1b8c66346a78dcbd916ba2fac5e383ab0c6613e435287469def13fc08984bf0eee1d2c39383ab1de22ada761c4ff1d413ace3bb87271de11dce4a0877318293a8664286569cf3089c2d34e758f7a4a0a17bd13305ed39760e680d89cb713c460a4e57865e0c8a729c36b228d39462aa8a789c9f44d417d4e499cc60bea720c113033e450c2614d61822616246b0819e9c77085415b82789c73190c3454e078202049a5cec4fd09fe13c45ce4e058bf20aec2e785f49bf307341004def897e180c17b4dc989fe13c453d4dc7866e37726d3c4fd09fe298a2aec05d0ab902860e180a0815b0aa4056414581ca0512408c0f310211b4603386d09b4307147cb4d9f890638126cdc1d31b4d32361598dee991303ec6cf4723854a1c8a34cc47b0d311ec601c87b098e3151c77b49098a8a2422447c543111d08b602e822c8af707642bd431383b20c4a62bc1db1bf12e8e1b69152969f077c5a747a781e21e9a3d1c3590f452e363328667032a00c48de80d512ee075c02147eb83b21faa358c5b90d610a0615c828095fb012c7b3460983b21822450d1a500ae228255dd23f08aa12ac1e884d69563007c0108aa184e6035c22a4a5d8b5e1a82484c1870a7522ae0c385390c464432453c08901162ac2450c02100a634dc22c489f89220aec06c470f891a) (ReplayFast.packedGroup 6 0xba41c8834e8f0f13c48ab473587a2116217bc027208a0bdc22c83df07ba48fc2458787164a217439a8c4f1fea3c2c7c082c31f2e314239ac85d05ee113c39a8c3890bb1e1c17b8459247e009c450885c957742fc86484271d7d22861e883df0b4e03541e68f810c2e09ec81f485da47e122c592845907a20f7c2d380311f222172447c10f09de40b432c485d86b6035406b862b0cce098c669478785ee1e1a39ac73518491bb609084d885ef009c2a18c77004e150c33382f70dda0d6464846ed804e18ac2a186ec85ef009c2a1862b1eae0bdc6878a8e8ddb3d6c65d8a2c85ef009c7a490ed189e0d6c2a184ab0a72477c447862b0cce30e417b84ef09f234ec268805b07a211540629101114209bc14a829304260b0c5b3862d1f390bde49b81670a860bdc0878abb018a37e217bc19f10ba0bdc37650ed804e3d2451650a1844e089401a506d89f2140c5cd505386da49c2822c54718ed40fe018862b0a5a0d5465d854b032140ee07685f8a05f156c2a98c02a023152c44b4f8985d23e24080910c9fbf44341a882b904e53ede318863318253da62a184ab09a234ec1e8805b07f13d6e65d8ab085ef17fc17b4f498e8e2ac2687cd0f156127e64fc84fb14193c66174838d069d343e01387478a86468a347c50f09a501662a184ab00ba016426b4235a2d2059c6874027846a281c013823517a211641e883df247e122c535844f164a2f842ec85cf0b4e2fac5f382210c6219543dd871f0f0a37bc17a8ac50c061a3c28f8bed0e8e154c5ec4f0b8c4e199c17486470c491a9e35382729c3748fc22c848b164a14b2691d1610ca930ae8928cf68f9f0ba41ab4747a0223d6a11ac027089e08d47a88c2b1a4618a47ad835b197648fc22c80d509160f347fa8f8100620f7c1e8868d0c2e18b416185db0b4e0d9c13d87af1e16059c3a387ce9a4708d40138d23046a30ac013923f079a181c316848b0d1a0d9c516923f089e32ec7c08e1b0a92473c5474e1b85861d1c5c18b771c3619523a3c3a90e8a1d1c3c287bd0caa311460a90d918613c2e338854903224432693c4a309422fe2691cff5247d30ae0138381256a1a32556c1b3052911be12585cc846b009c556903f004e2ab423782351f6e07dc46f4235955a08d4313846f1976152449b4aad846a1764013823508b20f442ef8c51184a30e45d885531e3108d60138235207e11bc11a899f83e224da11ac027046a1e1e7ef8a2c8d4f16747b44235804e11bc2278d23247e11647c083df07a2173c16185db0b4e1cf43538221051209ec3c38c31183e267c6158ba5046a0f9c24c823704763a9c81d8aad1e15348e013844f184a31446278d2318711e1e2518787188a2eac8968f4925051e1e251902f1a462e743c38d2717711a9e6198c5918aa2eec251912d0d4d40fe7ef90118c520d6c65d8549247e116406b80d509163e0401883df07a22c94669827b0b4d3fde1b38dc28d4f0f9c353916c9c8f0b7c7234fe98ab62ff27dfcf81247d11be013846f1f7e3f7e29684589f7f11bc5164fb7912648fa237c199004e0d6c91f845901ae0354245803107be0f445928cd308de169c7c8c27b1f0111be013819906b61164018923f01ae03542458b2519a606441ef83dd18a23e447c082c3189e11bc7cbcc2516f630247fb8ae69f2306648e38a8e9f130ba488691b70321334e0c88cd29eb714b4449897699a7334c1a94e6f9cde130a7a9c5550cf116c620384fb0b613cae27984a121d93c6e11e895c8b63194c3e0879b0b613b0e8c18bd68efb1e543be87750c723b0a77bc50109fe241a761c4a10aaa404273bc2e90c9a0ca272dceb31ae9390625087dda1da3bc232bc7dd0cad1d9e33387669c2f190c3434ab18a5a2ac26b0d11d14f108763188654804f08740138a06814f0154053421d843a22ac0138d6111bd37be16f82f4915715141ae88aa9ac3009c4e08d610a5a11542ec8a350c52044c4498f570a82176c8968a729ac3009c5164d3f87ba3e42558c89308a92a8627a84ff17f914b601980210a59224e06b80c511251d9e1ae81870a721834339421d804e1d9c10e8a2c927b0d64174837f06a1224e16d8f808ecf00bc0188aa0843b2ac410e80330a5b0f7c1e88300843b1154880821d041e14ae2d385db07ed0eb627f8253822629ca013c35b0cce02547a98253075a32442968353221a0bbc174852b0ece3fd422a80270042268c7ef828e8ecf385c49e83a28a57030406a8455004246947ef8294875b1d9c1ad8f5304a6385c33383ad11263e5c1b383951a7e3c6a1d6c76706b63d4c129893d14d62fb45f5891716ba18bc2958653075a1f12295d1b9178d0eb6393874b06b60eb41d882dd058614ac17a476786b63d4c1298e170cce1d9c44991db1f2e0d9c1ca8d3f1ac237bc0898941120623bc889865705be1eec3e2871f0e960bd41d482211c0b0b0c1474defa142444c5394d619c0a2a6269fc0950a823e2422a802713461ecc1494ccf89fe29ca3b3cf530ece333c49891e30c5224da667cd3f0a82478c3148a8f0226333c6274d3f988a2a1c089910f14e5333e53984ef0b2529ce73b8dee8ee713d4539476786b63d4c129893d0b021dcc3b388e51282250c48188d109fe18bc32987bb0f721f1438f87290e96333c69f88ee999f250427f862f0ca61ee4872835b05d20d3c1b392711241)) (q (ReplayFast.packedGroup 6 0x17f6871900d1516481c2fe486b949a2dac94187bb0e3e49bc583437196c20dc462c485390d6214c43649d793ae282e333862906ba282a4d9c5af1365227619b83151f9615d40c0889c9e4f26344cb84fd13512d4e4c684991351275e2e789d6967b19347b98624961347fc5844b2b967a15545954b0f96a60dac5874a8594de0ef45424e7b9cf6397c7938fbca06712ac57d4d898a062c325f7c0a31453030c06083a093b7287c2fc49d780ae2fbc6c48a2893a727444ed89d721ae274a7b9c2eb1ee5033e03780cf23ed3dd67ba8672945328a42fc4fa393fa289c27e8a0898bb27bc62e89dc93ff27fc51c4f65946e27bc8068a3494532fbc02b80a3143f030c06285f4942b28a450f8551142939ee7b28e7a97df16945f74f7385da00d2360d033200e3dcc7d186c120e53e9615f824c9eeb45dc0214b5396c62d4a722cfa5206a402483a86c11ee9350e0338e448bfb31648f68b931a8617f425e4d438ca6438c3e18a650f2a45125f7c3630c522fbc6a183d10a96354c22c4b0996120dcc55c4bc1893216225dfcbbf1781457e8028fd904ae3a425f7c36317de0a3c57e862921bb0b3c505500da506420c3e1836b0f2a2cec806858497df09fc02b8bef0bf14036841836b09322c5a7b2c25b04aa39a25f7c36317de17dc1474bef8c520aec1bd827901aa122c0198cdd008640325e6c4a70ab6457a53dca8914da2a0c5318a7b1ec92dae5b58b7897271ddc3ba87270f86437454590e114c92dbe5e68b6f17252d869038bbd07ce2fba5accb5907ce2d82903d0e323da47ae1f38a6486e319648f5837123d9481674886fb1e092d7e3118324961f2c442ad8b0e96b72d6c5ab8b5f09fa2de25adcb5b0a0213fc5a94bcd977a2fbc27e8c4896df140427f8bae96d72dbc5b54b71970e2e045b08b7106e245b253dca830ab629ea5e0cbc10ab62f3273dcff31e4e39ea528cb6314a1480e17983d4a3ff0db41b58aaaa3fb2c8459a8b3d1eca2c625b7cb6f0aa62de28fdc72d0fa507b60f68082a29b07b48a651f9a3f22a1257dc5450a6d2be657c8aff1eca2bea8f9ceb7250545268a4915ca11308f48904b6b96de2d7c7b28b5696cb2f4c5278ba694a32d4c5b58b7516ca156c2039088949f12648f94a4d94a2292c5278a4d0aa63d928fcca8b14ca29bc8878f64988326a411e8c40a3ef01b406683a106453ede32a92831f6d47d63188c12a1d30dac87451f387ce13f485e51f18a9219ca73ace751be947b68718a6ea3d7438c54251e781360a4a8f2c4b108a945e627d8a1293ff45e44ff51e389f629e2500cbbb09f6305a4f9c9f30a0213d44fa49f3940213ec4f9513da27a2e3c8f0c4fb178d477e0a9844ca39f18dc60845218c7214828e3c7d322b946e60f880d0a36f407c33d51ab872617c434451a38ada1a3281fc393207e0d3a8c9c54b09a535c61b38d708a431de487284a70ab613b433e81291f0908d62ad87bb0f721e1487282350a4137063178dc090a713e4429479d85be18ec3ce4e478c6a391a6dcc639094e156c6dc867ca30738e48948576a2c302549644aa7954e49c22bcc5530af1455e5d19149a29237ba8a7c1210a22134a5b1c55316c544b615d9140a25345042488e3881a303445165125822e1e2a85dc3e71e1b42f485d84611e191f3633387cc90a718cc42950e781ae0aec78450c9891248fa822d1a90ea53f1e27e8d0b223d3d961f3849909fa453c1de4f5ba24a14f2068c5d901a13d06062857c81a33d040684f49870241127a0c5451e91389624484549b4f0f9c88f4cfd841e374a068c5db01a10c862a7868a81a327040688321144a28d450d84ff139a18d467e4bdb8c6a2f6a67ec4a305be194c3dd871f0ee21eb417a83bd0b2a439a5edccfd077903464e080d11469280e00f803307ed03461ae80d113cf22840c0839123b63e9c09ac5ef0aed034609a83e3064228dc9418a2514361eec27f80d0826b0ba409a832106ba007c7ef8167146e4a0c3dd8785144a286c2518e2486433d6c50343018aa6279a177c3e7175d0b967a082f4826b0d74174915717b60d7417491571406173c7ad83010b4e00cc110845905de44b4101803305fa15d428c841b225218b419083150ca61eec3b890e31ee2423c84d908720fa180c1728065039202341e484e7097e04d408a869a9407280c5edc59d0b3621dc8644a039eb60d742d382ef06ce2f645018fc7146d2f2630185ff1ec92e4e5ee850317250bbe92d822905de0d3a5cec2df0c6a0c1a5adcb9d16b5296652c8a63151213f45364a599792369c2818a589793296c2808a68973b140c5a64b8997b62e745c48bc8a25300bc25a8f90980742fc1a74bdb97b644a46014bdb97822f6c27d8b8aa2af02440158fde98072eb42798c0297932f2427b8b90a26f12242458e16a24b12242be510fa21e2a142a88a7ca21f15542a98a70a1ff0d441a98093217d43b6344849121f543261ae90bf006a060c7ef50bf85de0bc401a504586a60d44049861720891e8e3d19020a08b0e0489b8353207f0aec344502d81ae15da3e6c34f0f9a1892810c3810d153e5e1e884549f2318a433382ef0b3a1892682c5511a0a43627adc54b1e930d7431486670ce52d8e2aa8b6290eb156c43a4f0b8ab637d275fd15d06da4082687c55509f20caa669c221247931de109822891430ba41c8835090bb) (q (ReplayFast.packedGroup 6 0x66428c8b890b4a0dc614a82971c42181408fce911fb2481412b9004803315242a2804306c6009400c811f05de08841b892830f761c7c2fe8a5924de275a2fec1ef0a8a152408f802500860d8c00c82ef04420dc42fe82250d8e0b0c5b1437196de0dc2363cafb052517f65ad8a4d19ee1eec38f926f16022bfc2a98af885df0a5414b85a705a2167413c411f803215242a280250d8e2dbc08f859b0b4e088428c8575182e2e4c32c82f705de1f0c3ca8f0d150a060e2a88586823f07bc2a486c716de15142fe887f066e0ba400c804306c6009408f889d0442060c8fc8ff706a11b1e021836303de0cdc00c85490d8e278c2cd85a704422e242a482e9035a0d441b38dc31791278e363862f008607bc19b82e9003215242a2866906c6009431489e3044227b42d18625096a060c1a8836717922e246e149ed85d20d8c4f649e385d20d8c14a82970b4e047c71082c30c2601b47c28d228d8f07bc2a4854516b61b1a44ec36305d2351c850811e8d8f33dc3e18795113a2dda08fc36305d2351c14a85a704de187c08f80350306046c363411f823e057402f437186e2410200cc01900860d8c01289e3006616944e94b63a3aa33da4f1c01900860d8c01289e28033446c0f78545008618a44ff80188ff31fe48fa49ff866e0ba4334836307aa27b618a81ad06a127a616b89da80330fdc22c801f0032089c2a285a10fe712d43f949e387ee007c11389d3852a0a5c1688278913b2d8c2c347f3808600941b1829705ae0a5413681ef066e0ba46a385490a8a19a431486250bee1fcc44e40438b9e010a376c36b21f249ba021c1f100861bb44ff489b8c62459a376c04309de226c4e986ed13c5274e0688a3503de0f8c02192830f821f143b0874b0f52274c1d549e390e228d2021ca37146a07bc0218629112633dc3e2874b13de27844ee489985c206aa449c66706ba47c2021ca370b9e28d444980d1008607bc44d889913d1224e51a804307c603440f7889313da40cc2a7900d13c527b606889e998ba279650d85531449278e67b87c10ec2278a449c1ef11263e5a4e9c36b13a5278e4f189ed13d2435c4f24d478122024c8864043808628d25f7c8970bf12f76834907f0cee4202180c1df06a106ae1b58340808728dc5f78bdd03de0344180889b0086178c195854f035614ea021c0430bf12fbe31481ef113603446a9830097bb010c5b2cf8114dd2cde0aa81bc945302f406482da808707bc0688a29112e29bc0218bd5113618a4180867303562cda13ac2af04e92cde2be853a94df14b422a489781ae2cda438c89714490c0651b88710601226e2a58b6503de15242a28a370602226c438c871146a403433b8a6e97ab034c8dd4a29945225aa5b2c54901a12cde06282da94df29bc5124717805e1c5a58ecf1d218211a48674a8597520f9c5ea4a6f8af20caa4ebc9d71626140458e49d789fe36224e2c4590b360f442d3489b944a225c7d14871944a21c451a489789fe281a438c5792105214e00f80330a551b0607b812e8c370b5414b41b7857209e2012c02515fa06e40db43718e3e1dc41b8926f150a47ac537437196462cdc44d8b1a836f0d8431486730cca09dc70d83b7008506be1ee8976819f40bc5b28c20804b275c06783710a9618a4333835d23e22dc404e808f035e49a411288970c4612ac86f910d004a21ec0b3885310e1033e0f8837113ae06dc06781af8a9618a46a385a6819f0dc42a589d7011e015430d82251bb6033c0d784d7095e437c066917e819f275c1b8861b1bb60a241128055036e173c04786290d820e747b2854b0242058426b80cf21bd1b062a586c124d201542a5808f138a21ec52849c58a96023c7db87c50e96271443f8a51a1be225a4e2c54b0242135c25690df00de2942360cfbf1ee9186e0d4862913ae0dc402a85cf036e2fbc4e28c59138a01541148ddb041a49a40cc85750c360584505814b0d81271602a82291bb6152c0198bdd041a49a47228221138a3eda30dc54b0c35391694187c50e9629460cc857508363d940b0814b1c8a1b0433b83ab14a13d962a586ec9bb7152c44c4bdd8bee3dd43398f811bb5282e8178bf90aaa30821b8ca0b06e11c8639082f49793420c2a782f7121221b25dfce91209a09648024b718cce18a41ae91f101a12dae3fc91ce82a30c940a8832c96c30af41264b59858217d25a5c48d08312cae1968336861318ec184480389ce200a583cb4b06d22bda1b8cb0700aa0dc42e780a3161f03b44ed430196b63d9418089e8960f275c2d381b90c3218a40db867293c30dac1d549c58f761c7c4e2926f13c117f65ac8b7085df308c5ee82ef07790dc64eb85cf0c520d8c2fe83710a9247c430c86650b4e11641448f750bf10dc61b8859d0bfa02740478b07030a21dc01a4b0786e2168c2fe837108b216741b18afd0c522c1c86e828e960f09fc57dc27915170aec2fc41858a8a06121b8cb8913ae169c1b1862906e221ae3328fe6830b12cc0c2886b14f7389429e437184420dc2435c54515f614e422a8185220117f60f88b890c52275c2cd85a7044206e41b18d5306e30dc453d86590bfa1f14435874b201a2efc5e48a8b075529ee62c8a7b05c22cac8fe4a8b87ce2c3a2fed1f905c22d221b8c37110d617f453d82f50e3a43945a38c4506d649c460a45fda1c617f4436d10f150d) (ReplayFast.packedGroup 6 0x5a60b4816d2389486e049809105d20d5290cc5410a79485e049809107221f3a90ac0c9019617d2909c02d00360fe2907c0930122483a908c09301220d6c1a9520f86b20d4a906c03300620bca905c35b241609bc601520b806a063487f4e7987e639e2904c29501da46928dbc36b236e2782903c66f0126023c149880ea40b052c1935203885638328fbcd111a12341c07286be85cb1ef41724881a3ee18a43138c0b110218a455051ff8a6643ea8fec0e501c636fa595c6070c1e189c64683c124ba2caa122c20504ae0912440c1f1110247da8fcc63522ce37ba8fbc6290c562f0a5ebc6290c562f5a8fac05d23e31d4411751ed964a03421bac3751ec947ae0728a58910318a44408a74919700b446549e38c6a278a8ebc12902c9232e314862b00360ff2440c1131239207608988ca8fcf18ac44087e7022620728eacbab233631128e7c1d3039a1e8a86dc34d0c121f32702c36921b60ea41308e04a383026c14b42638c560d8c13151bb87ba14bc4bb4fe387020f0a732ce65085a3f8a4bec01f12f94176218905c859f1244167430183b20c026a9c23d1aa546d63148a9ca1c7438c12d82c6a34312ac174818d234146b60f383871f4e07e4340517f8c5619942a186729beb154c6fa51278c66154489351778a8215240c8516b8ce20a4a5edc4ff17b544e602d84d0970344745afc4a122712c1630a8b5e956b2e045828373156929762418a5ca2c70aec13c4b638c7e08f45b1514f83da1a2a798d01f1e6144d6010808298ef013c63b50e3807a438a887c03d00f11bf6128824d063245ca04cc039013103ee07d812e8427084c37e4fa989123ea287cc21508a143be28d8190858f4aa416350e384b601da86ec3cb08f61042867c03900f1430600e90c086830b9c1a04ee98116022477450c180620fe2850c0330062480a840c215056e092a839c48707ae1e2a00ac00f002a1eda833c6b10c02169a820c3d11c493fde5f6850b188d1a6e1858ff700ca1a6a81fc5410ad214e281ac2bf04a140ce2b38592a05f038c814807aa01b187c29c853d07be38927fbc3070616071c0974ebb8cca3aea5adc4f516b633da7f3c51d1f1d3f2e0e6818e9f6b07448e04b0b80c62c2a7d1c093011e0a443f74f858b821f2a7bac4811f693d9623d83cb081d1b3e01d86ce9e2b0ecc3394c65839231923c1c5430f053c3611e85b48ebb1dc43ae4ebb8a8a3242722d27f1cc635d2190c3670641376e071807a894b095c2524aa381ba00e45514dcda03e27826e1c46922390d4630b86150a7219c41a84d9b830e0d741a84c698a9631a26c4c3031f151c1e0b887069abb044c778468f8a9604843474d5385ce0c1a6a3c4a109d532962a5912a990b140c8a5916c98bb45748fd9120979301c40378fff09ce401a5c9c6210c260ca25b7c2e10d3d2dae73485af1d15129601e8e0b09492d8e1738369060d2d6e3dd877122392cde87785a6963b17247d24b078a96453a580c6631f052bfe0758d9a95f3150c6ae4a858c8e0ccc78a423f80ce08fa3dfc2ad0f7d11fe046847e8d3b019434e4a59886200fc03c47d58b0a1f5433e45f38c9217cc3444a51880e421a526c11324fd27fe02d83f6909745ac89a927e908f1a2415d903f06a604240c845fd8bfa212c42389ff0d0e1a2c1e6887f858221fa4ffc56d0bfa212c42389ff0d1232342fc49ff8ade212c42381fb0d0117f62fe86150c0e1924576864315e627343318cbb155219cc1b18a3f11de27fc44d927e93ff043c0898ac513db142c3fe49e3990a1952340c5ef194917f60fe8547158a163455b85fd13c60f341b3862d0d02190c5678af309ea458a2fec58d0bfa212c423868d03d207ec2f780d893c716342fe884b108e21fe0e8887b83f603622fec5fd0d8f0acc8d645fd8be21a321b8c56d07990b3e15a8de883db0e2c1c480d8837b024404a853c81bf426c2739086819f18843098326808718bc5b540258946130200cc877008600941b180cf01be0bbc11280191d76089c2a58a50823f0da439040df80860d8c00c80250a960fb431485a5052e19cc302866508b20b3a067c0190a9617f200cc5cf00860d8c01280cf05260a5c10786c701be010c0128363019e0a5c11382931c4200640cc8629112614645c481bd030e31642ba8a0b20ce40ac78e837103da3b0206fc5490a8a010c0128363019e0a5c11382931c4200640cc8c590a322e242ba8a0b20ce40ac78e83711d82276c04140cf80860d8c012811f019e21ec0f8873d00860d8c06f487b8c5232ec17740cf8a9200642a28c59023e009428c8b890aea033c58e411f8b4a010c1b180250c52047c65d89e2823f047c021802506c6168442989d28fe72c1c5c3411f8086151443f802506c60a5413785491c42446c00c887b03de066431485a10c0a14645c4811f13fe1fca4ebcffb04ae3a1a06fc6290a322e2406f41bd833206f459b8153177e481200cc1f1004a010c1b1801913ae278c11286290a322e2436382930e7a037a363cdcd0d8d278e1778295012618a42d0885323ae19ca4ebc0190bfb46d4021437184b21bea00cc04306c600940cc8549003217f428c8b891e0a0dc411286c70e7a3a443d885a51bc90dc61b882ee913b167442945fd803215242a280250bfa21fc28c8b891e0a423c232907c90ff432401345fd808600642a48363004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170470484272465046e06e811a8263189c31484210bc217dc08180e5085604c42158431084218a4315846107ea37f439f8dfa826316a46648cb90b8232ac08dc257255646547d941038206046c09884310b8504c608d8103026e09ec361847d0c5218ac23780e500c632dc22e8a59197a1ab435b876d10ce4724657808b199204c48df8479054e331465c849d0f2e0f1c2ab840e90cf122c22a447d8236040c09b827b0d8602b4336862b0c1a11f4230846910ce37f208dc103026e09ec36186290c5611bc63381030b86046c65f4c67820632fc081813704f61b0c0568c67194f38542328dfe98cf19b4315860d10cf009c0cc87b0804f1154712845901aa009c3a8c18f0a7104de6b18103194e00e409b80dd05aa01e435b876d0f620664314862b05ae11842348d5f1ab20f443a883fd1ab6016c23a8cd5093a066c2c08df91a411d4621d92308de711dc368c583067904de314862b0842358c21886f28207040c63382890c5218ac368809d18c204da368c10318ce0a243688057026f35648df81368da30b5c8d241038bee040a122c053024d040e63382891ab610ac3a8827f1a920b5c1688867048a357c1e586290c560fd408186ff0baa06a40da824d1a4233546a2803b01f201e436886ae848b015c314862b0489219e144827f1a9235b41538c671ab610ac23a87510116023c1688d59007e11746af886719ea12246f44cf58c0e1a1c6b48cf51aaa32347da82f7092533d603181cb2315319e1448d628ea30a240728d628de70fd46ac45c3884248c46ff842b245d11f6314862b08df01741fe43fb80b6049a122c3d107f904de22e8d5e8263389422e8cbc8237109c70491bf08ca3852081c6290c56007c3a840b78c5219bc16b89a30d92023c71640ad815a055405b40ad816e04c416a82d70c5221046a8803d015a008c01489a308e2046c0ab82011bba03fe2c0833d1bb102b606a80b701fe04046958629108235440988023005200bc1688c8d1a02181c30783271b96092c6bb8257040a02b205bc13718ce052c07a8629108204c463380230052268c64b8031003a18ac05b8d6319aa33d401d8103084210fc03c8d5b0d5a47bc4028d6909120ff46af845d1ab1040e23886290c4e18ac1fd8d590862091452c40b78c1e183408682d501ea18a40988c6705a2008c01489a3192e040c018801d005e18ac23e86f307f602da122c6b70eda350428c40b788e218a431385f70bc2347405b86ad221e4aac52c842b1afa17046fd40b78c4e18a42f085a908e247bc3a682450b8602dc24385c11b0611746be40b78b52182c303846f05fa04b405b81c9038e17a46e08dab085642ba6d5c6290c4e2eca2e1c5a91c06364435f85c11c2109168ec91ef04ae170c1228fb321260bf46fb8d8f1b5534762d48d1d1a0e47dc52c85c10d5a33e48ec82571f651bce098803d08e203d4018801d005e18a431582d1084210fc03c86ad0d5e47bc1fe85f70baa09343798d1d1a1233e42d791f68de71bcc6bf8d7d100a11746c684891b051bce379803d04ae392a23ec131007a03d463382d1004600a44d18c97006200740178d111b8e1ab48f7847d087e38244028e230912175470a824d011a0f2c7058d8688fb11c403186290c4e18ac1fd8dff0bee178471385a90d7e3824243848d0b8238547118d8703920aac23e4dc7826200c400e86290c4e18ac88792ab0842361c1fd85e10b8237fc6b3c4271c11325e07281611bb1319e081813100e618a442080f505aa359c01e87a705fa04e40b28d1518b604b488186b318ce01e40728e1e98cf04c4018801d0c5218ac21083fb1c0210c470f4c5b85fa02dc05581c7211637c41888d8a8f4f189c6e3410382620b5c16882d5020504de307860d026e0734086410389de18a44208023005219b43d385810b2637a4246848908e2040c0a484a519aa33ac01e833c894b00ec440833d1c12138c688433d81ca0cf2081c4ef00e618a442080f5005e059409c8103049634ac6ec8d511ba237546bb808901ca10d41e584a48f4f189c3158b890842183c30687a7021a05243ab8cde8f4f37e40cc81a90f62326c3abcbd7110104c600e802f05ae0b4409880830bee1e9c2ea844b049a05740a3875697af18a43138c5b17ae30ee27a8c3a98b718a4313862b09e213e45f147578c52378c6ee8d011ba235dc27185af180d114e247878a8263322c315862908a646cc16a82d705a231fc91c813918c6008c014802f0c0e183c2fb8c9708f204c42ea824d065a0ca4646816102aa11346478c5f091a220426f8c92826348e409c8c6305fa03d431486270bc216a491d8c83078e10443ab910308d22114098880518b6319c2718c93035237e42c78c8ea47704e401180290cda181c30786270c5617041968329191a05842468c8f0b262e228d9c2d5003a48e409c80310c52181c30786270c5610841fd85e118fe108c2178c83191e17048d952398c4e0cdc63c52379c42180414a523387ea37fa361c03300421b0a918c6290c560fd2917ccb71bf646fc2308dfca45b0a9c2f352298026103a913c109031d4896078922380a2020a90fc5271f51221600f803307f5220e44184f509fe2232441c88309f222128e2c4a109ea12fa798c095012602441a983570ce2188c29e45098a8e14246964ccb811e024c6654ba39e622e8a0b6c2a50d39) (ReplayFast.packedGroup 6 0x3b3a64bc5a91db60adc766808b05623b3c15f8ee100ca0a6407384791d7132260e38065060631e4910924724a200441244c79801600348124c67857a1b0c7654c5f85360b2262dc47308ea3b648398ed695b70ed45a746ab8536438c56d86aa936b139c4da4bd783923b140a38b09961238ba5e4c34b1c752c0e26e8b02854b022c152922096fb11d45a2c47308f23b5c76c8ee10b7641ca5a0c2571da20c5c7654b2b87aa366258ec5f71dc11d3614c829b053a0a847668ecb21f23b822f3c29d01ce12442458edf1db2023423a80690f42179c90e922103921d32584c7a11d9e039c12d803d00f61ad438d86ad23922ad4770849109163b7c76c8f6509ce13747628b0382963b7255acecf04b6039c15082c880df01bc24e4ab381de36cc71787a104b600f43fd49b5827a3b12429d105018a020a2f3cf650e9a138c2f347fb81ca01ea3d0c42b0852179c717474d828e3b121e3c6c31d960834073874d0ed21e8490e878d090601a4215849d00de16a47108e0f1d9a0af47098ed3038e3b1412783171da101be21584830f4a05dc20983c71db2155c0378ede8b9b0a9c7b04245855e0b6c311827b0ff638ec7658ec90c3e18548e180d50916121c2448ee11dae173476f83cd0b5e0e847698677048a26d4582832d04ae053471747fb85ee12248dd47f3a1021f9e1888ed08f6310f491147a78116429a3abcd8f1d8d1d5676d86c38b861af671786b982ba3b422f3cedd02c63b422e1c0e7055609642aec42b14b912967c68ed880cf0a7403391988473000c00682388823497c762406f88ea01bc3d0921d094a1042037c489012a01bc0df82a101ce11d42f48675094a104490e876b093a16042bd8ec7038607047698ec5057a0c7c06c81f90d7912961e28e2487b7052476843c787963b641e38ed50012003c1e282a101ce11d403486cb1a2e1db43a092850bca179c2d485af1d960f6c76f8fa90a5e15747648d9508fb388476643db81ce127415085830cee3b74769815f057a38bc7078b0b04b63b221e4c43b0e290dce34085f884cf099c754842b2179099e21184271d79091655a8b4506d22bc20b6caeb16fa0da45a0413782622acc1b98b0282630db41b58aa482372c243f941039b7a3d1a05bc0b71e9e119476d40b788d2117476c40ad8066086442983fc804f009c05b810302aa05840a48c5f191e318c44084e309be320c64980710159040e0138c79016f0b5405b810302be1e9a081c2d50c4e02dc19b81471a02054c66f806b1102138c26f8dd11bbe02b60e980ac816f057405b815f1bb902de0a98cdf00d622040a386070c1e340419384e309be07446e88ddf015b123405b4073891e2c742e480330f15018607b869c804f0b543138073066e0bf4013827f011e040c056866d0c0e183c16b82d102aa05840a4811b0b0207a40f88131026e0d54030832d24ba11c42c9848d094a345462d8df11c3e03dc0728da5011605b2030c5810c0e18ac1888fb5048a01841b88c8c848b00f412b8d8b0bee361c6c88479067904de336860f0cde18ac7e58191069e40cc1888b2b00e201843f3825719f235fc2718d8a826319b4307866f19da336c666813119a23f2c0c8834f20660c445958cd700e2095c67384e30ff504c610382fd108a1b5436d922b234e1c8c09b411b80e6189c16a814902c2055419b82fd004e09fc08182d7023633b466d8ccd17ae081c0988199035233444228c890db60cec8d3813799c60c441ed8cd6826320446fc81bf03a233440998ce30daa48ac391411b80e6189c16a814902c20cdc17e802704fe040c01e806305ae1d5c6d28d150116081c07b8c5b025a1b549158695023620446fc81d11a7a1c8c6f8411b878a18a4315809d07fa38041e383c91c1a46fc70c40ffa406387a039c62b015a009c098827f011e040c30782d705a20b546cb820719be01cc0cc81a903e207841aa8d2b0eae03e46ee814b01fe099c6e540ff9a0234ac6cb86070c1e0e6c3aa82fd065219d4422806f24ba1b6c34084710f1a48b46f14073804e023c081803d05ae0b4416a807302961ae40e78ddd08e203fc10040738c5602b4013813104fe365c047810305ae0b5466f8d0100e60594103808b00c6376464b811b040237e40df81d303a234ac6ef8dcb08ee0a9492587228237018c2c78ddf08ee04dc356811a826f377c0e480f7011647bc3cb86c1100a0a9415182a7179237446e58de3091e3232098c1b50489046e314862b221e296421083f51b9d009e081803d044202b433782d705aa0a5408d813701ca01e435691ef004e32cc0b081551936330c4408bd703e2189c19b82fd029204c464f88451945009e09b811b015a1ec4234846108fa0b5416b811b0f6204dc08184690cde088414a80ad0b86055408d87b1033204dc2308469015a19b4315860d19ca009c67445c38332066c314862b02c205240988d311a7a33c41fa888109c610ec6994131812637cc0e68df90262064223ec1990cda18ac3068dcf1baa009e1e88026826f046c056862b026e11f4093802100b632fc336862b0c1a009c653447d83321ec465f413799d6046c337810304420a5405682d705aa024c65f87b10332066c69c8df3039a06446fc8dd9026319b4303860f0c4e0cdc0b08149065a40cc92e411b820618a4313862b084217dc2f085a9026232fc713811b1b0e)) (q (ReplayFast.packedGroup 6 0x2bc765812b04e31d54767412b87b63b140578ecb059a3b441818ed300ce3b5c24181c1016602240328d170f1a04ac2d7800f04e10b3603382cd1dad04ae0338ed709060f6c76281c1011202cc07a82fd08a21a72057c02f015e10243f9812b1d9d10260578409005e1c8c084440980ce3b5c1cfc4751db502be01780af057a1f9c12540af88a216a476985bd015e019c76b8ee1059b120c084c3db1d8a02240e080f501661a72057c0671dae3b8424183db1d8a07040448065016603d4018802f001e0bf466d8ecf0fe6092c84092591a2e035c76691d30f1a0cec0bf851b12ee3b646d085eb08123b7a033c41f1c5e04242d480af05fa0f6c76280b30062008c01484411d960c0c7698ed100ce02ac0e481c11dbe3b1c24683b71b1e32347668ecf0416096412191d90d5a3352033c3db1d8a02bc2208ecb1da20c0c769841f1c5e0e7c08485a905fa01940598031003a008c014800f193a326c25280671d9e0ed476d83a30736328c33a8649217e16dc2dd86251dc2042c7638089106d019e05987f3073e04242d4841f1c5e09643d38ecd07b63b1405783031da60bf403382cd01120e9c3ab42cd8fe6019c166800d20ca1c62252c2b305723b3c76687f304b21e9a220c5c10211107e2218031003a214a1cfc1091db611e42dd8ee0821300c4084878a868b1174252413386963b32084c3db1d8a02cc07a8471091a121c76f8ed91db607240468ca311ce3b6c65183db1d8a0194238848d1dbe072405984871db202343cb86ad0062137c20d8edd0872110476a8a591c5d02be057848d1dbe0f6c762847103923b6c65180f50166121c76c808d0d3902be01891050212440c35986b91c5e02bc76581331d9e3b6c3f98a591f0a3b52099c02f073e0ac42e440af8d7238bc08491030d661b6c8d3842101660d140998ecf015e0e7a099c43b02663b6a123c24700f50d1612c86c5048f001c120410988420f6c76288091da6320405580b9039207041cf8edf1d8e3b3c35c8109021638bc1a28ecb04b23b6c0598031001e327464d878b0b52107c1238ee10e021db43a0849d0bd2160481e4345857a0d12640c3db1d8a03d4096480987b63b1407a81c702590e7e1ed8ec500ca02cc018839f05620acc1578ecb1da63b340e3808b1902114491046d7a36220221cfc0230052003c1cf43458052008c00780d907b63b140178c9d193607240e08edf1d8e1b5c0848345049917266608ee10b92093266dc2b1005e1eda640d2511902202266bd2470e470bf412746e78dce4a14105872299ab01fc21091048f7f3b642d490728f5f146c4bb46e382fe11ec28d85cb92ee3b622e2cdb301b111466518eda868b17142e58624816702cc14c802f049602cc1a28ee1055a1efa1a2c0b3053200bc22840b59f821c441ab40b38532008c014802f001e3b2c14e82a31d9e3b3405989a304e502ce76582a31d9a0a64017827905563b842458ed9091e3b5c1e584911dbe008c76d82a31d9a0a7476782a91da602d405980f5006200740148339217e0d2c1a28ec71b421b8c22e8ed50f5e3b241028697007a18147174cd1839233361ed8ec4999300cc839841b1db210ec6de4cc188f23b6a23ec1c700ca328c6608cc50d5a49348e491ef025a002c0098ca71dc201cc76b84750f4a0a942d4847c998b328c64e8c9b14b23b541ea8079084210ac76b85c1083533060e380651946000c0048005007a04b476486dd240218043ad85a90f4a3b5c2e48ee1194f11e41569220968b3b4c0e381491d891b1612c8dda882716a483980b6863f10ac24186c5039607247698ec5063e16a4209431f8856120c18f84139946052c76e84dd0b06104a18fc5af1d960c7c42f46c58856328c2418069054e022c36287970d96440c356875b19822d142d78ecb0c02217c76482fd007a01ec6538ec509ce48a46324b4581160a9c241806919461b2c3ad87970d5a10ac5a24cc180d2328c365875b0f2e1ab421585a9168b472c3d248bd9c420934766820304cb0a9c13241bf81164662099ca591da9003e76d800f02662d12007cedb1946003c76581bf039e07340e888bd1d89328e07286bc859736f476c4133859604ca62dc423198122f67698ec71b520aa41818cc4882722f420942cb9db611d40078ecb0d7207340e981d11c5e3b1c76f8ed301ca139c16549719c3a09e2462c6ad00fd1fce07186bc801f073c00747bf8fce3b4a066c5c10499003e76281d11da6074c76f81cd1d8e034c007824d049633342d482fd1dc2211436d878d0f7d003e0e88ed3039a3b1c00780d501a603340638217041a08547668357067645340f388c512e20694377874912924644148400f8d7206fc0698e2f001e383c71082511d92328c76682fd16823b8404582a71d8a3b6c62d80e5039a36a434e400f801e04ce0e78ec4801f16f477085c11dae120c7178133001e074c76f413381a6092c1068ec91da204cc2e98336826738bc768825b07823b3a007ced709ce3b842d481bf05fa04cc36e875b1992105403a800f00261a7415682a70fe63b4a666c0d308a1328e764825b194533262738412998b022434e4cc3801e3b3420a85a91c4132fe840808b1d991ede17e824a89371edc3cb8007093532f60728b0a997303cc7674caf83b604f23f9c7f31d9932ae27181611db9329e158860104a22d047644ca38bee) (q (ReplayFast.packedGroup 6 0x3d6492e85d510f105de04f86b91c5e05dc3a9922b041617dc1328ee084e3008c007809524ba3b2c76d8ed70d7238bc2fb8ee105560cec12b8ec904e20b5425d913084e31ae471785f71dc23b6c155833b04ae3b2464e8c9b048a3b3418f8edf04e219cc14391851c4909c635c8e2f05560cec12b8ec9048a3b3418f8edf08ea328c04f921f0d7e3b52122c2af1fe1008e76b809f0d7238bc64e8c9b08e209c4338829b060a17dc7708edb06963b2c3589237059a16fc2ea85cf073e3b642448edf063e3b3412280230c490e7e35c8e2f0856328c0078177243a1dac24e845d0b023b541fa854b04010d2e23886b91c5e0aac19d82571d9209ec766820b0b990cee35c8e2f19461572182c2d505350b36840870505290a6e44b83c11da109c664e8c9b053609c444b429b813e11c464e8c9b0bee3b84339827d050e3b3476482070b9909c61dd8ed082e710ac3fd409f9db617dc770809f1d9616bc76b85a902e6355c76c845d230e3b520b9c43b08263b5204fcedb0b523884766800f0bee3b84153808b05623d641388ed70d7238bc3008ec9007a0934101847100c60054651831f1dbe122476c83cb013e225c91b88bd06b60d8c38687132456063c34b830524b23b1c0b98698813f1ae471786011d9200f4158824d0406217c7108063193a326c6c282d512aa2d047628ed1013e1bf43f58ec684e30ac40668eda848f45cc126421588ea108c63641bf9dae3b2c10a8ec9037e1b0c7704215853a01a46518471018a005400786c31dc2122c2488ed91dbe02341e587a1042a345c3cb9221234e1ab490e840f136a137417e8edd048e12a4717421583923b1435c8b031c5e0b347b241bf8586179c584419385863b842488edf00d2328c238820d042a3b24766829b17ae06fa066ccc90199042e42f8edb01673b4417e831706220c641878ec508fa3b4a057c2590fe6493403f40a99d8a071c2084067879e0f22011c30f1da1005601880671dae02bc763801508e2120423d80a91dbd00560118029001e005476f819301663b8424880d91b66042c22880671dae1ae43d08e2f04e20b363ad86b700fd09c60338ed70f4202cc77080151dbe09c424880af1d8e00c47b280a8821702cc770810b1d96005476f802300521ae41678e2f04b23b3a059cedb04e2042c76580b300ce3b5c2d787a11b3e1d6415bc78d0bc9064e138810b1d96019c76b83db1d8a02cc22881931dc216bc6448ed305663b3c6338eda832709c40858ecb07b63b1405980f505820aec7698ecd038e0c0c0c9427180ce3b5c1ed8ec519563b42054c0a91db1042e085827107b63b1415e8ed3038e325a138c10b056e3b3404580b305623b3c3f983db1d8a019415e8ed3038e1b2c18280d7002a3b7c0578ec700ce3b5c13884e31dba163c0bf90fb1db2146c34c427182160ac476787f307b63b1415e8ed3038e0adc766808b016603d40178cd6821702bc763810b006200740118029005e327464d824b049a16e459e417f891247fa095c489015314cc4bb4015805e005476580a9057a1edc00a8ecb01520f6c76281c900ce3b5c27380af1d8e02cc07a8451248e022c084cbc91d9902a676980671dae03d41ed8ec50152319436e875b2402005476581c909ce01940598451248e0a9466140a9802a3b2c17e83db1d8a0724017824f192e092a00ac0151d9e019c76b812b1dc216bc0bf83db1d8a072427380af1d8e02cc0078109011602a463c8ecd19120bf47698ed1076a0d2c1cd417f80ce3b5c1ed8ec501ea0abc1598ecd1da60c0c36b8c6482131144084412b802a3b3c1ed8ec50392019c76b84e7016603d415a845111ce02bc7638031005e022c0468ecd02563b6200ac6bd0fe60f6c76281c900ce3b5c27380af1d8e02cc018802f04b200542d78ee10212022c0468ecd1db20aec095c48b04f206344bb410987b63b1405981c900ce3b5c27380f511cd00563e38015082902be0338ed707b63b14059808908123b3c3f980af1dbe120440140af80ce3b5c1cf812b1dc2042476986850052102476782710046003c3f9833b01b20f6c76281c10112019405980f524b2474c05782fd074a0ce40bf851b0ac502be04480af1d960f6c76281c108123b3c3f982cd0b52019c76b80b301ea491c76887b509c6096476e81631c5d04262048ecf015e3b2c1ed8ec506060422204c12b1dc202bc76583db1d8a070404480671dae02cc07a84511db611d476888030d3a3b7c17e830315b63b4a19dc12b1dc20f6c76281c10112019c76b8065016611c424584910d963b6476f8edb0eb61022166c12b1dc20f6c76281c10112019c76b806501663b3c3f9833b0d961d6c166848b09223b6476f8edb08130f2c27387a1081d0b360338ed707b63b14007812b1dc23b3c13882cd015e3b2c1818ed308123b7c2738029004603643f981c101660224032833b0d961e3c0188a1f0cea159428d851d0b95102601480231932036219dc3db1d8a02bc76582cd06063b4c767827102563b840338ed7004600a400784710902036464c8ede859b3b3c084c2710fe604240338ed7004600a4007847108ea1712138c7f302563b840578ecb07b63b140e080671dae03d401880d705820aec7698ecd06060cec37386e3021104ae0578ecb00ce3b5c138812b015e3b2c1ed8ec505663b4c1818451059904ae22880671dae) (ReplayFast.packedGroup 6 0x317a002c00b00063b2c00383db1d8a002406d86b91c5e018c8f48005007a1a7476482fd00d9001e04580891d9a2f24763400380163b441db86b91c5e003c0038ec9040a002406d80c30016003400186ad23b2090417e870900463b3c3558ecd04860f6c76280111b1e08fc0e08ec6800f003400480db00463b3c00a83a7058e000e006800901b61ae4717807700de000c003401580463b3c006800b07b63b1400480c30d7238bc0078011000e07040e48ec71dbe36cc03786ad23b2005476b85c31dc22d3c34282fd0742116c099401580120f6c7628db303923b7c0e08ec7001a031405f80bd002a01c41a28ed480e301741e780350406090c2d487ca80df00241ed8ec51b66072476f80db0d7238bc52c807f1daa1e8421a8ed70e1e3b72003c0231d9e00341ed8ec50012036c06286b91c5e018c3cb922123d2350c3569251000e01fc1218421080e16a420e8ed680230f6c762800901b61ae4717808b011202c47668ec7050a46ba006c0090d7238bc12c8cb880170f6c762800901b6031435c8e2f00c63b4c0e3800d1d9e3b6c0088ecb0606422c0058ec88023003476780111da61ae471787051d9200f4004810b07b63b1476d81c701b6018c3989081042e3b342df82a5249a3312006c0110d7238bc006825b04b201c4764820d1d95003600480db0d7238bc1ed8ec51da6071c00690371d95003600886b91c5e003401e8ec900db083400480c3049500361ed8ec51da6071c35c8e2f00c6002406d91e900223b4c1ed8ec50012030c0458003001a3b340368ec9041e01c403786ad23b2027c4458eca813f0c0c12040718012030c35c8e2f04b2092c765406f8012036c35c80771c5d01b600883db1d8a3b4c35c8e2f04b601b476583030fe901b665f80119da60044765806d01123b1c0468ed901163b3400480c5193a326c7108ed10b72193418786250a6a06ba036c3db1d8a071c00480db01861ae471780630f2e4884356921d00e201b40378ecf1daa027c12d8ec91f56383c76b85a9042901c66d9800880df0f6c76281c70d7238bc031800901b61e5c35680c5017e02f400a8c9d193601b47678ed1061e0c640378ec915663e1476b406f841a2caa036c6b9016638ba008c2fd07b63b1476981c70012036c06286b91c5e018c81b908b04b23b247678edb0017002c3cb92210d3a1ab492880050022296403c82491daa10ac2d487cb1dad002e0048edb07b63b1406d86b91c5e022c0058ecd025a08b48818ed50d662962011c0f3001301b476b806f001212346688ede80131ae4717802300123b2c12c829d0fe640a476d806d1dae1ae4717802300123b2c12c87f3013e01fc76a8421192901be76d806f00da3b5c01180091d960a7435c8e2f04b21fcc0388ed5007e10c45858239011a1efa038c06f00da3b5c01180091d960a7435c8e2f04b21fcc03183cf00e248840468ed9015216a411c80af88421cfa054c06d1dae023476c84870f9501c60368ed701524414054806d1dae121c76c808d083616a403840a98d7238bc01180091d961084057409f807e10c43fd407180de008c0048ecb053a1ae471782590fe6018c24d406f9db601bc76f802300123b2c14e87f30d7238bc12c83db01523b4c0368ed700e211e42398ee11db20254658406f88ee3b6a036cedb0802008c0048ecb053a1ae471782590fe6003c2e181bf085611d4770806f1d9a024c15d80d900da3b1405c87d9013d02e60e380cd1da501be0048ecb0d7238bc0118259053a11d43f9842b0d4216a42e18ee1080206fc0378ed3058202e40668ec507ca024476381c51dbe05163428b58819b0b0400a800f193a326c0e081c91d8e3b7c04880d9223219cc0d68529032102e60048ecb011611d435c8e2f0856008c14e82590fe6027e031809e80df0024765808b08ea1ae4717842b00460a7412c87f300c601bc04fc797118901be0e38ccc8013008c00482bf058617e2004cedb00461ae4717800f193a326c05c8ed708ea027c2d485bd0b7e16e477082a100de002412d8ec91da20f1c8c0888b062e17a4769830f1d8a19dc31281c71dbe051476c84890a5e4582004c7f30d7238bc0b980090f4a1d6438d82c880df11d435c8e2f08561fcc35686b723921db4037409f81723b5c01182c30d7238bc0078e0f1d9200f412d81730d6a1c6c55a824d03263d62011cecf00463b6c04f8ecb056202e62e080cc813f3b6c767802300e2003c132809f08f211cc7708ed9056a025406c409f9d9e2c74767809f02ee3b341518edb19461ae47178063048a05dc766820b1d9e027c05c85f70b9a3b82132c1771d9a0a8c35c8e2f1da23b6c6518ecf0046027c0318471091a123c76f8ee1048a05240e48ec4848b022c75c41778d7238bc0bb8ed104ae3b2476783c1048905de76d8ca31d9e008c038809f001e3b4413286c902ee11c42468487091e3b2476f8ed91dc202347d982ab234e09c2132ced11db6328c767802300e2027c0078ecd01160a8c8499251234e099440380d908e2123476f827182923e5476242659d9a022c65186b91c5e018c15a82b31dc23b4c5a28ca682ef3b6c767802300e2003c364822d090e0b2a011c0231dae1ae4717800f1db609c476c81771d9a024c92e8ecb0bee3b846de82ab067608b412b8ec882ef09c476c8ed70d7238bc76d842b0046003c0bb8ecb0562)))) (q (q (ReplayFast.packedGroup 6 0x137c855460ba15a138c85945cb8bb6172a2fdc11d09a917ae33286250bd312cc2588034835f3b8c0d78ee508d23e1a2f3c6890afd179627a84ff13311736027822e8b97013c37045c98666191c792405580aa08ba1abc7430c4901de03b83568b8b024c44f45c389be03ea2e0c0dd14b916fe7f48c3c8b73154c2a88b9e8b6f3adc32945b587020d641a745b385ee0f1a2d8c4910bf116ae34482cf0d1515ae26e84df1eed10de279911f0eba10da2b2c3631281090e12183aa8ac7398c740434182e20d022aec1d9237914d634587950a5f153c2c3451f81de05d2276c36b097505b62a9816c8343025c0d044eb86423d72274c08f05210e8636383a089870a7407391eb04b240a225dc3ab19c24a0a254c24d1c420ac414844a580620084093449b949223ec0898b22890701742d28c6087f7446c1fd434186d20d0223ed227225e063a23cc67108b740342d344518d4a2262220c25d19ed107e07e88f702262c7a17cce6305f105b61b58dc0826f04dc0b6441582ce347a209c6170c1e18743118970820b04146574205840a14f2208c4a70ab613aa091ca0b1869047608e812300691036279877c86a318e47a94185805e061214dc0d306a104ce305829a80d701ac099440988ea316a141c28322a90f9606e90ce87b70b5437b43c989ba3dd2021c67500850d2e328834a878f150c66340b3834e02ca1ddc0871dd10e7e1c9884686ef18cc2d84185803a06121a8c38921cd0d2e31787f8868b0d7c30d433b86b23d2218fc5450ecd0c665ca8ba90aaa2e8218bc22b045e083c8b542cd81d61bfa133c0eb21d503ee0e080fa8397072c33b8836802b0054133842d085210947534015802a0b34219842f1d590b3685a84351d45005600a90b6857b20ec842429b8c26188430c80b0842b0af412840fd85362a6407e8a8714f213e410a8a9b0aaa0b3210ac29b153229e431980fd150e13e410a8a5722ca153c18b8a471eba085452b836706d2450a18bc0fd150e085452b829b153229e427c863322ca153c32987c30f2a16240c18a810f761dc437591db05ee28fc48489e311ca0d9c345861506a214dc0b385430342370c53542cd85360b3454c430f8a1e34b2182c5550fa90b263968306858315545d1421581fa2a1c54785db14c2126410a8a9b151e176454c80fd150e176c53085031ca230aa10aca8f01fa2a1c2e78a95042a17644308a99147e2574318823d0caa1f043dc879b0e521de41608a610a060b243468a790a9e101c10542c986ce0e046a98a46842b2a3c2ed8a8f0b9e2a5453c863d0592178c530840705362a648b687c10f721e6c10a85b50a9e3d3478d8a3e85ff17b443042cd81fa2a1c31791648597452c7a542c78ae20f32152c5530fa908c61c383c2841319042038f0c838f18e41b59197203e19f207ec82b105e03f410481c715323fd471c887f1c2d071e11880fd038e164a118c4ef01fa08247a88a950582298428a850b153229e45358f631b4d082614d8a99058229840f891e3138223941048a9b03fa295c07e82a5148e0dac1188a6b05960b1c54042cb8fb6359479742c782e236e453c41c78582298407e85470a8229ac540850107ce0ef43ba87c322da2a547a881c6854b199c1ad823114d6097e3158d6e84632a6c67b87bb0ee208c46b0425d99c22782104c20914d6151c3158a9b0c5e07ac52b865313821f1465d874b13c2291a104c20904630f9c163420995362d6c53c41c799ee2a6a07ec0fd059229e207ec2cd05362a6415282310f721de487287c106ee1eec2fc82c30a9e25740e382cb0ad615bc07e41c792ba0b3414d8a99054a08c43dc877921ca1f041bb87bb0bf20b0c2a785670ada03f653c8a81153618cc253916909d613b40e38829105a0c1454a85ab0b5e10343d6825f04ba03f417f803d04121a5436a812c860b173c54742cb854a17e4415882f05950b3614d8a99054a17e42a7882b105e0cac54d856f0ada0b2e4d189c0854b29e42f1829b1532153c164832b153619fc15242c985362a6427d82c794c20b062ed8a8e854b20ac417856f0be2003a14dc5d9151d08c67a58a78802b0054863405980b208c2011c35f00450a1608984c284e3021c03180dd2039099614b829106b6458a125d20d022d09261938329057a091a122c4a708be119c28f913f2239090e8a8830684830d647f1423f85ce1eb211cc4f91e9508d61b59270845b12843198d12842f16f481a42158c7a1de43cc9058841718f42fd85b2840b063c0ca81d90a6d06fe75384611d4906be7718f7e835b045c8824193857a33ea0bbc99307ce26220b9c0eb014904ce0778f3882171d8c345410980c613a206dc0bd018e0802066c37b16b20d3a05fc35f22fd02e60808190816704040e681908163045c20d40a98152144462c40a98a8630cc2a38c4709de143c5dd8c170932449a04fca0b189101fe319863117ea173c5f94077a1aa0d3a038c0950912379a037cbf50aaa3072036c6150c460c9a011c2d50785005613384311d5d00461b08359031d003e1b8887a801b129c11a400b89de31a2004c1df0af9001e3108613064900161608dec8007000c00480f30e9a3b3a001c00900062df46d940038016000c76580050fce002435c8e2f231a3b2412d8cb8800b001403786b50e360f6c76281c11d8e002c0018ecb00463b3c084800901b6) (ReplayFast.packedGroup 6 0x2dfc8a28209047a153c2aa85e30d5233fc5c241e183e207845508635161219543dd877106ba30046d385db17550d7631a86550f761c7c40387c50e961f0c3ca87710e660d8c27f80fd23f208847028b0315b62ca45fb889106b92b6e2508adb2239078631a8b090caa1eec3b88aa11872302427f911d0f861e543dc90e506c62c2c33184670dc61614612854f0a8a0c7c0f086730c0e042a550c635161219543dc90e50f761e1458e8aa117b22f1c8298bed06c62c042a28bd121b2117c3714aa18ca22a8258ecbe10cee2c2431a86550f724394585cc511812414c61c4b0996ce07c431a8b7709f2194c3dd877116122e1433b8b5d1b4e2dec2ed8b54961318d427c86530f861e547b54b0389fe128c5ed8adb9c8e0f8c566c5950b4d2abe665874323820362534caaf0d19299e30b916306361a223fec671166d1dce07280788c9f2bf430282968a13173c32744158b0e10540cf44af8a120cdc25746a18ee6299c27c8a68895f151c350850b0ffa059425781e902792ad62558a7b0f052a562aa914492ab255454a8ab38c6a37bc691825517392a8e42f90350bf12a861b18a9b8a96176c51f48e584b2239254ccbc1144919de33182628cd7106c1ec84d0831300a40c440b5871e02d2208c6390821026606e8098815b0834056418580620612209c0890ced0c6e1a48412820b0c6c08244178cd60a5c20b829482d302240b4410980c647a2071c0e302110e7e069839e815b007c056477da4221df254ac36913b92a3e0e68740913330240068c24840b081422a80d51aca2262543c62507aa13244ff46f783d203621aec54506ba02742c3854f0ded2a0601884548ee713fc3b94a7985be291a535c6330c6a2b2a530c3ad126d239614e902e915f3a048e28bfa821b187c3108613021a07740ed868a8ebb18d43188ae48317062c457475786be23941ed418986b600c400e875d0eae09b40c480d894bb0bdc29d4a5995423b0a52bc63114ad01be03785531f911216314912a839712140e54a578c6618d45664a4991ca0a3a523c1131cdd28fe580801893f303ac14949ed840a34ea354c6a917391b1e0ec86c693c71e545e049b58e3a1ca4890498f89f6263a389ca4d02261c4c39249a38786079c3984999872e192c3da800e932318cc3188a769313114c3a7868681db03b467948479c42211a4aec64b065e0c921cbc3970be23e9a484c0c30dfd211e12682b1051d17962f2884691f71cb447bc11d13d90e1678e8ec11f162a8c7dc413b865e0e1409d832291cf389417b48e598fa0a4a462c59d02391bf615886fc917b031406a82008f6b192c1cc87b48643161c19083aa915f17a429f48ad8a8219ca455cc07186e35d45ef406d80da091a44fc0d50be922663c184890409207640e8990911741b45d542058956150c080c205020214f243fc0c11e8121ee31586250cd2134a43bc62b0cca12ac31246938d260c92429c16102960ca2423c98f09f226421c6c38d071e036202ac28f00aa0a4a41dd13909a501662558058906f156c456482f9e9a1244430482d83f6001202cc62b0cca0162415c38501b10be6250811305f212fa414c5550d89202616f8cd2900f043c77880fc90070c642a9855b172d1fee2a98ba28ff343ec81040b585d207740ec80b506591fd60ea832c8fe715cc71c81d70f051fae1c083590c963d3443090db1b091f9e3158ca48fb7153c36242cb89f20b2a3ecc1fb01b11f5639684d28f9b40b41cd47cb96322d5c1b48ac08f8f030c87a446588ca1efe3df846108ba3bf23dfd07908d23c020dfc1bf1d6a11742348e3688cb3c0c846846520f51ede40781ec8f6b15bc34547b3a1da1a2a3d3d0a107f11e963ac83288f4327e427c89f4835b48340d641ff83fe1a023ccc2d905a607ac34091a301b11e3e340868883c70e0490781f303c61a048f64135870204d4810478d8d12185c2da46c78c12064417887cc8b8b1b1c2e246958d8e1a522f5c6c70bd517a636385e88bf71b1c2fd45ab8d8e16aa08ec6c7023901c63638070801f1b1c00740058d8e00121b9c6c706e51df6363920a8ed71b1c66c47678d8e46b23b1c6c7229d1d763638c0283db1b1c0f646818d8e1a02167c6c7059d1d6e363914c8eb31b1c7b947578d8e43fa1f5c6c707d51b2636386c88eab1b1c6f447538d8e36b23a6c6c719191d0e36389a28e831b1c3d941f58d8e07d2398c6c72261036636380d8806b1b1c01a472d8d8e437a09ac1350d111c8e2b491da85971544165471b8ad240fc8f2853a8e33044c72247138eea4712387d03b014915662ac853a8e1b09e48b182b90d111c2619990f686bb0d7469a47058406368a380c5690d0d1bde36388ab1a0609bc2f441bf837e38ca2e0c2ab0b811b9e84390050b5e4272371c4f9224d1b867f68ec104ae40aa36ec1131cb51b6e12a8c6e81470ffc05146d78a8634da365c35d20bd1b1e45785db10ed182e3058f7c8d8b13e416546c38a1635aa35cc6b91fa51afe32286608d7b0db46bd46b98b5e3f6a35ac5470b251ac612d8e728d57182c7bd46a58c6218d44b444138572104a350c0ef02be488c26c4699809a020a34bd07d1e0a11a484a46958122397233ec0bd0105172e02785cb0106030c707820d252119de043808d1dd519364a2892b0ab6248a30ec35b069d186e0458087011a3bd2305c60b09ce)) (q (ReplayFast.packedGroup 6 0x93c16a89e313291e863528a07050b0a1427a85010f42176c55e428581fa1a943d085cf113a093c0f0828505aa0d143ef825313c6230a142c0fd0f42173c14285db14e6044c1f388e8850b0a143dd86530bfe18c452388ec850b1dc414288d68f4303f42e786a5113a093c0f08b630c6a0b7c87981130ca2234446f82d5068a1f7c2ed8ef70a321ac2352c5db0f4207841a286a509de0b3442488068d4b07843d083db21020d1457e86a505aa278e73d81610d611a965be898b0a062df44c585cf0d4a19544f187c296fb2d8c4d347a196c62df43d08b630a0628925bec9fb0cb21f0c3ca8bc1144a2d8e0fe81e083ff3f64748825b209907ae0f581fe96b703540c7853e968b2bf43028290968319c414b4b3d82ca073c09e4b3781de488a595ca9919e6030c13c47f58fea3f02484c90904f12c762ed8018961718144ed922296132c5c4f08b54814b029450f870e9607281c1de8a1a95eb12f45034aed9c4239ea4ebc9d71f9d08663588fa2819308643b580c904992b6e3b585ea95af189410f872c8197442c2bb82db01960dca566c6f51cda095473f4a69a22e29a248ac6631c3a1c322f9c3890be50ae606182d105722922489cacd1226129c48a4acfa2fa2f8a566c4a30942246a562cac515a218f45774ac58c7e190460845e58bca26a44ce84f1132d130669384c0950310741f048ad915a2eca048c4790b4e02443b5423395023f2a0b7c16f04661a220ebd1bd03ae0764345403787aa00da446c4fb0a062232559cf6913d902e68868ab301712ade069827315652ad61a783a315670d3c0eb910c95533cfc7a1842b1c7d2a868528aa1214610a484f4aa1884a10bc85447d3822e4404892450f81ae467a1f0c6150c260f82164c6230a1d048e31d867b05921f4a037c06f02452a66904828e915b0f9c5f148a989620f8244ac6651159220e4418887115213c444a4a0b9eb614e2037c06f185e1544609412380de310a04fca0b013e048c2a88c18944f16942f049559ede41bc18190028bfb25542fe46a98d52289c219843520b5289e741842f1cf91aa63548e848207040c5138427086242a2081d0a31d2e10ac84f40b7816e040c7a24a4f8b3a169a513ce9908463a723fbc58b0fed1e6e3cd8e6892ab255473884332029255621a842f1cd523be80d90170846409a401c02108351fde84390cd1d211e6e7ff842b2005125e75584971d611ac635890431cce09647e646b19ff21ac47e147479cce3fac2158fe48e470fd400a471b87ea0af2354d05d20c517f673990170862409a155c2ab1ce210a473642ab885a10d480c42a99ce6406c215902685470a8c15582a9207116e689e8c1517d613cc5dc45b384f633f2257ca09149e289a18cc803063216e45d74003807600e400142bd857a12bc7f08e8e8b17162c74784291d15162e21690c28a1f18841f044ff995a375c70b44af8fee108c744443781ae490a20ac3e7086d0eb633285451f0504961f981250dad0da63da864b0a821c8c2b487010ab2122c22a871b0062063a1aec64b0e0108e62558ab507a214f20f0c23903c22adc1a088ef0bfa2bd407e92830f8a1d2c4f08aa90cce0d744e6835b04be2b1412985010bb62afa11cc35d03c20d044778ae101fa0eb45628239159d0c3e2818bc12246438211cc4f9059608e456b87bb0f86150c25586eb0f2a10545e0810f061e2afa1aec1e115cd0d060f881e1159e18cc57084f90ca61eec3b88341157e0d746d38ac486bb07845678341157e2b84090863309f2194c3e187950f821d8424c91450dc6153c2aa8ad715ea1b5c7a883e321ae2bb21a0c1e10bb62b9a105ca071426369c4fd420991be044c50341e181fa0b7c31a81e121e6043c1a0820b0412194446f8113095e281a1a0c1f1041508fe566823e8417082c0f080fd0c6a19543dd871f0f721ca44aa89ee8417078410480fd0c6a195416f90f3021e1eec38f8def044203443e18795144a237c1d68a070a1e27ec2818a98841328b40f0c63506ba19543dc87290f821e6c3dd871f03c2194407e82df23f23bc4110820b06820da431484ff1aba22742e78337132a093c5f38ab3047a2d8c84483670bb6107c5f68b8f19762f1c89e8209200a178c2c5868c89ff07841a083690c6a19543dd8771122e176c4868da712410da631a86550f761c7c3a380fc8683082c31a835d0caa1eec38f80fd1de2043c0f086510c56151c79784af0c6a19543dd8733126e32ec59f83411849082e1ae80fd23f2088431a86550f761c7c77887c50e96078432886a9041613fc6ae83ab1f3a22742e7836905860cdc4ca824f083e39ec1ad85db15fa0a5a27fc1e10c6a19543dd80fd04161aa48fc82210ee224c448b84ff15b62482105c6a90c6a0d7432a87bb0e3e03f4778810f23f2088428780fd05be18d432a87b90ef21ca43e0879b0f761c7c32885b318022eac8ea85cf134e30fc559823d2112101c1048367188e3c3c10545b38c6a19543e1879520da3a842c38bc10a9e2e6c58b81830b662e92287c50f07de201e2d3861f09a91aa60f080fd0c6a19543dd871f0d521d1e49b8d5d17c11aa61ae86350caa1f0c3ca8c39181213e47508183167e1d1c612435d86ba2dec0f089030c6a194407e82df21e6043c08984af16b90d7607e86350caa1f0c3ca87c10f362ddc5bd8b6709f2176c2e78b551302) (q (ReplayFast.packedGroup 6 0x1ee43bc807d0bb6001c137859b045a06ac22883e3161211041d783bd080e104413c82050dad06ae116826f0b36167431081ab047e0d2c329807d0bb6486c1ad823906ee0efa11cc1ab06b608fc90d822d04de166c2ce86210696194c03e85db07e608e2137c5a7045a0f8c003834b0ca6176c13784518f8a1d2c3e187950f821d845848441075e0ef486b89e1167511065b38a9516ed09be2d3822d00fa0fb40d58e79047e0d2c32985db05d2486c1ad8a9904de08e601a8239077f1f0c3ca8279001a2e6c5e08c0084f3307c59785868473150c11c422d80fa06ac1a586290a8e32ec03e85db000e08b413c43bd8f8a1d2c4f08b42875f278459442798ca61f143a587b90ef209e44f08b2916862c5c5e68b3284f32d9c5bf8b55179a2db2116c50b050906ae1a586530f861e5403e85db045a09e40d54377823a1b5a13cc59b0b3a187c40788f6845b176c1a586530f861e5411681ab93f6289454a81aa8473063411c422d8b4e176c1a5807d0a16461c79683e30ca61f043b089fb1466284c869840708d63c420ebcc0517822e7a0d5c9f51782283203ec377035608b411f864b000e15e432c87c30f8a1e543a5807d06d20c845ec407d845a19645e387c10ec218a411f83bf035622741cb824d077a09e432589c503ae0ebc231807c875f2f9c03e845f0bb6434c5c7422d8c5208fc1df81ab113a0e5c12683bd045a13d459483af0e4e1f1432a8631181d0ebe07e8a4d124108b6314823f077e06ac44e8397049a0ef411686590f761ee43b883af0c66128488e83e30b4e16545b780fc877b192c174835b072222848ed8cbb0a521fd20d5c1ab077a444c5e384f917b10ef61a581ab0caa1f0c3ca83bd178e2fb47b58bd8877b0d2c0d586550f861e541d785db077a03f41298942877b03f41298931152a24321d7c0fd04a624820d5c1ab06ef19442ed85b883570efc1a5800706ee0d6c0d583bd17a20ebc58f8171122d0ef632987bb0ee20ef411683e30b4e165407e86530f72094c4898b6e83570efc1bb835b0696001c0d585a708f216540b38441075f15e458f83af17d9110632987b90af208b41d780fd0d4a12845b743af88a203f2116c5b1083e08b20d5c3bf06ee0d6c338800703560efc1bb835b000e15e458f844117d906ae1a583e30ca61eec3b88733097a44742bc849f0c0616c4352834102ce06aa1bbc34b0ca61ee41df889d047e18a444a8847090a176c2d385950c42184c0998377075e2f4424d8b2301fa2f2c2538b6e893714845e343af800e22742d385950c5222542bc86530f8a1d2c3dd87710f720ef41d780fd115e126c25c8b6e875f274c3ef85a70c2618842ed8629112a08fc35d82c3075e465c1b385b102a2148400a8b108d772bec1474377877e12142d386130c4216542ed80070c52225411f8579113a211c3fa8367075e0b0c2fc85e3231203f45f686a504a624fc1bb89108d4b24941298a7c890b08fc1a586530f7618a41df88950ee222741f183bd090a0b5c37f89d305d22f445f6800d178d12162428296877b0ef488e8a7104a6246a2d8c8f504a6290a2bcc0fd1206094c5ae43bf8bb627cc50389c104a6237a16cc8bd0e99082e3dd8771041509d606b917484931bd45668e60800f176c003416b865e008a003c23f000e07f40b582490ecd05ae0b582d504e90a6e8c3873509250a164f68d3b15f20f44102416b8ca2006411f82750b9e05aa13ac00703fa04ea124c88d10f104ee512850313f5001e0f780068193194400c40078b9e032416a80c9047e09d4064800703fa0efc8bf8248800f032416a82850276032411f889d05a6169c12683b9000d09d62fb886082770a6c142911b1406032413a83a7047e0bf416c82d32446093409d818f07720c8c0a5900522be3e8481886bb20e10d0690c90410a710a6e064823f1b0a374c0deca03149d03262e7865101920a6c11f81bd06be0a3c14b816b10c23d3441782bb03a61d020b5c16b065e0d7c14780230682293c0db416b86be0a5c0b586130b4e12164ed86fe837b0a1411f84850ece07f401581bc890b03245b281e703fa08c41e382498696289451b857922c908c62d8857c8193194411f80c9050a0d841188018819308fc064835f051e0cbc44e802306fe06da064c651047e0a14242889d03fa14640de80a50d4a18a42d3861f0c321884309859b049204e439d86711e2a184c31486190c3e18841248139000e051c09f805f01911cee1e18c57028e04fc10c805f006906f60f38397070e3d344178767049a1b4c2bb8b0503791a96328823f050a12140fe851903ce446c0c785a107f60f8c314834b1616194c0b287bb0ee21cec3528b028e771cec62b8cb50d62127c25e894a8d4b1b4c505849f15e912161ac837f078505ae6c2826f06b20dfc174884702d622221a0c35f059a0a5a142c32f047f1944142823f06820a6e1b08a9a847f1a94142834106c218a4328889d10d608fc1ed829b163908fe4e68285068208fc3148343220e06e41a241e383c60d0e3288b1c847f0a141a0823f06c2194454d423f93820d0c352828501a218d432a90610f76281c4ee88710ee22c0c1f184b9047d0d0e14285450682199424242e785ce0d0a352c1f105090a6e14d81e304f10a160f085db050a1a9432881fd17111e864c78984850b07843d083450fbe173c3528285113a) (ReplayFast.packedGroup 6 0x17640b4833703c20bdc2ed91bf02060af43e5416986be15e2081c5a70b9e1b6417b82210bb2176c1e291bf020608a411b87db02d209645da8a5f162a2e64828905709ba16da11bc959131a231c4b9898703c21c4c05f898482d3018c11087db0476096411b823d209e41548288a3b11d22a7c01f847501ca05a48a347dba016403c2348ffb1dde0cdc0fc8c7c88db11b422a47d7a30a29bc236ce2509161a32114ce97004200cc2d3846d0d1a08a42458e9d247e11a403e87d688db17642d385db003211b43ebc9d51c6111b62368e968f83146443985748f4b01a4046847b2441064e10b81928f433a34749851d1ca917066168ad9047a26822b2cffb1d0e41ac77d85c120e90a361ad8aab06be0cdc2b283630ce20a3439f841d230e0f6420d80c501aa2b6401091bd02e246943df8f9e851b2b445778ac1080e25b41af83370bc20a343d08fd30f4a2a8c7ff47a584ae09547458605208d1e865688aef080e0d7c19b828d109a16242d390770b360f9c563811d0ff90a3614685a51dfe41dc2349084835b06b4882476b92fa36723b0c0c301820e6a2ddc5bb1bad1d6e2ec8bb0890347bc8e484e7090248a4402475983a2074c71c460b822e26222b5c56b0c15064e8a081931c2d1d5e6658a288e772adc0c88fde8e5b1cb426a473588523a0a381c215206a450237accad1bae1a1a361c41b210d1aee176912e8d4b1514505466799ba1c0c1494601883a375c5f745b98b1215f463845b187f605922cec741052d1656710824d20ce030c524405f80be169a24bcabb092e10ac21890b88b13167411285a68afb187c73c872c8af327e452445218a8e142c47d872d07da1342275cbd5112e15fa056d067015a09321ecccad20e6106c1ec853689d318cc3188bfe898b013c0a787a480bf017c3b5445192762a4c0898be4841b083422844bb8fae49c225cc94102262faa253c113132d127e504811311c10be64838b9714b62c4c17c8b8a80db191c313806d0645126e174837f240912163a0829288fb13f431b84070aaa2e0223cc4991f8d0e365448dc914d906261c6818888d71e8427a8501130d059659b816488a33e9430085f8888307e4180441181a6227a1dfce5910421f8441388170e0e20921dec09309d10ec60198f9a875b08ac0c2436183aa059212fc6510bc1097631a880903430d84003825f04ba06846048c5118720e443ed91d08343001c0c28b7b075a068449b43ad800e28844148a0e84bb001c0c2836104be2dec12e8c0918a230e432584f909d61b1212ed28304ba2ce44148b2684bf0eb4333800701fa302451689371a360d6c12f8be0875b001c1b083ad1166266462843ad8c5e0eb40038655075f097459f43ad830a001c5bd41a189da2cfc17481a086430c844e941a186b618bc94184bb1f3a1eec1b382c30dd63f0414b816703410d860c281e086170b7c778830b021e475a187c7df0dfe113217cc2e105f1086e10d8a66860b198c3f342ad971a11f2007c1e9001d002e0058b8883970ab40e5430185aa1d5a0c5c0c7031509e61c3895c847f1fac49e422d8c720c12105c6fd065906160f7820b030a0f6c1a2822d164a458c00f81f9234908b613691cf0e8217bc592420b8416001c628420b83de061407e81fd041602fc94187b921ca001c61c82d5184a37d42f185f88417001c61c8a6117c1075e180857c83570dfc0b54185800e28b2092c5032289032e9068d3e81930d84435407d86c60eb2003c5cf0bb608fc06481ab00fa001c3318263113a0d8c1d689e7236a274a048d10b0b89001e0eb807d035608fc064864b0ca22a6c0488007101e0e5c325844101960f343ad4091830a3964092876b012221dc1f6875883af06ac3288b8904161962064c0c900f906ae0f8807d80fa176c116807d0bb6075c0d58999047d075e44884fb10f101f611f807d0356176c1d783970c96075c13c826f149e169c126862110a509be1f983ed098a09ba13cc8a5061e21e2137c64b0cc618a43ac85a10c49075e00383af00fa036c0eb807d035608fc3258397075e0ef400386590f861e543e2874b04f20efc3388285138a0ec41f683f30cc61d64208861f04de110606a839921f64742137c3af047e06ac325866300fa18a41378ad706223e9c8e8910b0d0109be00381ab047e192c32c87c30f2a1f143a583af04f2176c13e8e2106e603bc13786b1134d10463148625118a134a1dfc3f30cc618a45808a99098e25c213cc27913dd0ef6325862905d2485c1c891db1f4e02d424885770956468443b8f9115b6166c1f98376875f0ebc0d543b1a11e117c84a43af800e08fc4cc8093011e203c14882c30cb21f143a583b110c90c860298b2a84f30c84512426f97820c845aa41d78b4e293c30f859b0bf506ae0eb81ab0473176c116d19b1115075e0d585db1402001c94187b921ca1f143a5807d0bb606ac314854709de075c65d8285045a13ec58b8b55106e2e92116c3af16cd075e8bc89fa8357176c1a586530f861e540d5822d03ae119c2c48c4683af0d2c32987c30f2a075c3e0876118aa2eec86b8c46845b06ac03e85db045a08e48c383e30b020d2c32987c10ec21eec38f84b701fa305c62a8bbb1692434c203927f08be043c7fb86b51e5e3ea486242398b4e187c361422d835601f42a38629197628da0d5c34b0ca61f143a587c30f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x400c3918435028239a2391c6f7200a400c1f487131ffe1d1c803858302421cfc391474799522be48844723a002401c1e38ba103aa3f9a389c6f7200a400c21483e90d1f0b145cd43e98dee401480183e91ffa2be43898fff089a1aac347471388ba4444800468f8dee0fa457c8ffd0842401480184b70d1e3ffc2218e6923d61acc3c087130a091a3e1f486f70802477a1f4c4210dee401480184b70ad613241f48449087639a47ff82831dda1a3c679428385060b1627184c085070f9435987810d5a47bc14185052002160c803813f02560b147af45f383a61be406c85f304011c4e2c19115200d1bde26686ef9ffa400c2b581210ddb33cc24f4283885a0a0a162c0fb1f1d0a0e1ba83e4814339a407280891aee35e478a82c51ff63fcc050829f1fde32f473d85a505051b7e0a58f5e8d7b11841e890008d57138c0a08f5e8d5311a47fe45e788c23bb22b5d00301d63bb425c9003018a11a47cb8ffc898304fc7af44b988c2400224fc4691dd9114e22e9000861f190c70b8cfb0d110afe8c2871709690aae112822715b509b63a985c50bcd08461368292834b38ec1cb821b105e3d34386816f065a077410787410689067e3918bb082cf292c5a686bd11f9009631f863715ed00162ed89fa800700142fb800302ce067c2c98549004a06844ea85411f7e02da002c1a50b26152401281a10d6a20040aa813f03fa07ec01486f7000a0afc19181e0834b000c0b3819f0b26152401281a113aa122c05b815508c9000e2c98549004a068400186b50349059e2c980030a9200940d086b5034a000c2c98549004a068428f8166833f1ad42c9854900060c3a012c0030b26152435a82ab004a147c10885d90fe2067a187c0fd171e044c486419f80060aac01286b50b261524338819e8423059c0d2c5a507e9067e2ec85f707ea21041d8822b0af220041418867016d059e2dd8014812f23c40898ac6804b0aac00185930a82152433880251522298c4e182250a3e257c2fb85a50b9e16543548579002a17f412c9269222206fa012c6b50556088400185930a82152418784b9004a0f8c15582210006164c2a085490d6a059c48c8b9105f61c9437781a5012e147c00a87152222129405b416780062ee41f380258556164c2a085490d6a00945e9892b0226114c3bb84c0804b1ad415580030b2600942a484b8804b08842a085490ce2114c3bb802512322e4442582fb16421c94377819f034a059c04b8a090422147c4cb85f70b4a173c2ca86a91f7e17f412c81be88a70884865430f915a24e46138be30946044c72442ab8556000c1878bb087f715ac355430f8b26000c2dd85f70d6a0fd42a48671002a1f7c14b8a2c8557176435a889d0b9e3e9400185930a9219c42fb8bb9061e0b341fd8c7b07e20a5c4e18957089e1ac456682ab0852127c12a8f32861f164c2a48541000617dc5dc85a71f7e166c38a80150fbe04b60ae84648007164c2a484530006068409640038b26152400182cd08a619c42fb8296825b176c2ef8a2e800707ec0f485930a92114c0d085410ce21ad42ed80030bbe0c3c2fb8297145d000e0fd81a1091e000c721874301b20aec2bc4003a222123c0fd81fd084205cc35185df0886049c41680d9057611940aa80b7037e119436f8149066e000c0d782fd1e321ab407b91bd23de1b940964127803600a43f68831110e049c35ec113016d114e2fb85930a9219c435a85db076208ac2ea846f0af2083c117804f08a61132302c7af02f50aa615582a88af7146c2ba44c38442001a24dc5cf143d11b60ef87528663191c198849b22b10c1e31d830723f6454a11acdcd04690f761ee8022889f1d1c7328435085239821f8c0ef0b8d06562ec85db032a001c5dc4195832a03f2105c2270ef906562ec85db17720fc41058195062714b447341958b4a040c2ec85db0032173c314822506b6165444a81951f8a0c4a105c1030b9e176c1e287bb0bb6040c38f83f104420bd416e89fb04163f021f8c5a50442176c08185d90032173c04a844f01fa11b44798b15163208743dd871f13a20bec1138225021e044c58686d70a420fc2236c0fd0442040c2ed85cf08da176c2ec8bb888db47cc5db889b08b329949378b1a87e31c7c3c282f524de180c5898b1107e22c6a1e2c65525060f120b8cb57174e2ef4531890f163205c47294043977a010c53143df977a2d5c1b58b1880872c6402186ec878b18c45db4313938a0f142ec83131c360cda189c31300460782189c313018a48fa1eec1f9066d0f168c28458862727142ed81750b4a040c2e78d570bb2386c19b82bd15822ef44c68b570d7a2ed20cac4590062065418982f6850b089c1128034841715ec17b4003800601e2067c6130c42082c067423b91f2248c4a281c7120908de7eb8e8f2006421484c8257136508a62ed81690b4e18142fc41698e7a17e2081c663012a18a48df846d006600c41e883df07ba176c2d381030bb2153c24490c914de149c2b9856900fa32ec3a181690c96189416e851f0e5e0e5c70782290646052c1428b891d2242548269005098641f2114c22102aa058436b801517120be42c387910f261c7c3de82f50cb2298a0b4c66305e6189433f85f88207169c3eb82250bb611b41ee803123a21a3434582f70916458c2fb862d247e01f408187df02ea45ac06087508207) (ReplayFast.packedGroup 6 0x484029400b801600047ff80472002004c7949003028e39a43cd803b01ca0372005c00b2006011c800845d1ffa11841668eec801700040a5800b00823bb4801805700e23ff2005cfff200a137480380a31cd202640f88fff200a10b400081cf0016000408380131e5200ec02390011ffe0f2c034808d00823bb404781a91f1e400c07c80e500e201e47fe86ad07a61a4410180348017401400590f70aea010409586a4813307bc0518fff03e2066400081cf008e004c04c8f79027a364c8c980f501c2151429e40e1a00a137480384db09c239a421680131e5200ec0239001079601a4046857521ee400c07d80e500f21ab435791c90d2246a486e859905c6046434f87ad09e213d438e872b06162b8a04cc00101463ffc80281f11cd210b40098f290076011c80083cb00d2023409c809900823bb404781a91f1e03e4801844d01ca0f4c03c87050069026604c8013000204e47ff900509ba401c0518e69085a3ca401d8199008e40041e58069011a023c0d48aff1f1e14f407c857521ee400c22680e500f21ab435786912352080c08c83eb09e230ea055d1b507f9028e0a38000814312440a240019ebe400c0098f2901ee011c8008fff079601a4046856b08c211747768ffd00ae0b3424a8267033206e47c781c1014203940738e691fe6057c13f8289200a3fbc7de84e30002081c3cf40a18382004c79480f71ffe011c80080a10daa48048e987a502f60a6428e900703a61d04248900905420a9c7f9827f1fdd02860e080131e5203dc02390011ffe11ec034808d0d8220142719007200a074c0af8e690f3600ec03c80a1027e1ab2038c04708a5014e7fe804b80a6011e02390030146011c36f8475008e02bc0258ffd015639a48f586ad23de493407280630ad62014803858f02fe01c47c782990112070491040af80263ca407b86de8157057c02340a39ffe10fc39f404b809602660208eec8097011c22280570ad6469424a83d11af2098c1fb40478026010477680e1009602640238ffd087a02ba023c0a3033202641eb8487025e3e3c0559007038a004c79480f9200a011c36681970c09028e0208eed01c2012c2b591a48133010477680e1009615ac8d280ab200e40147ff84dd01c2004c794812f1f1e03e40cc80a31ffa400c04c815681c302ac0709006815702ac0108e24815741047fe848900263ca40978f8f01f2010477690050ad646940cc80470d9a065c91f851b02f602ac0e086cf1ebe051c734412f825e401c0bcc533219104be0208eed0352010477687df01c104ae0d48eec824315ac3d840e1a00a004c7948e6900761bcc80140dd86ea01e2057c3d110b2444204cc429015e3ffa020d0030d52400c25c80e1079e0374802900300263ca40208099200e160c23b833d1cd24444028843d10b1026607080af079e15ac09783e502560262070c0dd200603840098f290082118480083d11c4a400c7ff8475200a10a48038583067a127473487690902051c7af40dda0061aa406e856b088e488a06ed00301c239a42348ffd01ba0f9435686b708c21db480081211ffe11d424e858102f2401c0bf809981323e3a0bcc4810dbd048621c873e81bb400c3cd80af09710266357923500263ca40cd809881470f24822804680a7114c801401380a6004c7fe849f2005004e80181211ffe05e40d380a3200a10a402d8053002616040a98e6901ba3bb41f283fd0d661e042d281a1058a141a0d3c0530ad6069a0bcc0530ad605e40d3c3d120021bfc2f34179896e3ffc0bc8e690146401421480dd05063bb20bccfff0146401421486ab02af11245cd4121a00603747768461024103762b5805319e5028e06e900301463ff426680a31ffa014c2b586ff13fe1af477640dd8a26004a051c49f00a735e46bb801301ba3bb42b58053014504be3d88e6881bb054c0978ffd0332004c0d381e503ee3e3c2608e6901ba018c043900302ae04fc23a84731ffe400421d873e82af400c73486ad08c20f9480084210e7e1e6a09fc1c123de065c3cb884502f20a641b782fd06720e6c7fd412f88d2400a090d1bf200103ee350838c8167124406c401381663ff48018121027e3d7c009847501f5004e0598ffd02ae4014090801309c603ee21d8ffe802702cc7fe805b01f604bc7ff801303823e3c0d38e06825f02cc7fe843b0241004e0ab900520060484210800100261ab40a987731cd1004e8e491ef081e004c09740b3a00606d4803847702ae40142c1813f1ebe137c1f481c91f1e02cc28d856102a61e24734924d23d50fa60da900702ae4014801813f1ebe170c88186b323d6054c73441b582a615ac07d812102ae0f8c8029003089a06d424683e921ee220c25285f30e9d127e2b586ec836b06d424f412182ae04820cec2df136a3bc2090d00501f62e240908ffd21ee067480183e988ba400424486f8833b401c80281211ffa054c09f8e691ebe10cc26f8b9a8243067480281211ffe400c214868e833b03ec28c81418bb20fd2090c0fb00b631ca07dc10f096e400c37b900507d21c4c7ff81411ebe1c8c34c8e6901ca1bbc1e787510242296c48387470a0a1dfc3c091ef0d6603ec1f2910f1c9e06723a3c4df0e8d1d463898fff0dde0f3c80186f7200a0fa42c187478176401a34cc3e90ad61a62391c56b085e10d47fe8e6900b6020a0a0c6f7200a)) (q (ReplayFast.packedGroup 6 0xbdc1cd80d705ee07c411940999d3615a42a0868b0d1a18542f785f10a6e40fc0fa82f70465023e2b8848b078d01de2f786810ae61d8a03ac5d91639018657e8464808716941648284804b0ba43fa40058a5a43f2000c0010bb6147c2ec80050ce215242a085910b1a000c2fc85b303fa0094343868d0c2e192c0e883371b62443405c8360804b07f42e780010b4a00142c8858d000617e483385b3058615244ea85470a8219c433485db0a3e168c2ec80430292055419b82fd03d201dc0478075237a0eec372834b004a00542fe873f083a0a8c238806108d6463c4c040778c520e84186831506ae443203ac5d903fa00142a080010bb6173c2d285490b22163400185f9008607a419b82fd02aa052483385b313aa147c110808f237a05c41dd86e5002a17f439f841d054611c44db8061837e02dc0d7807500c1010e0fe80010b4a00142c8858d000617e42d9854913aa15042ed851f0bb208840f4804300ee023c0b880150e7e1192047c671069e0d4c178917680ef0e8417b8464808700042ed851f000a15242a085910b1a000c2fc81fd03d203cc2d9867103c2010c1d0896b1f120ba41b08354808707f40f080010b4a176c28f80050a9215042a385910b1a000c2fc85cf20ce16cc338832303aa0d4c0128de50a024782002c1fd000900962e785db0bb200041108171078a1eec38f8459020e2c5a002c0010bb6147c2d285cf0bb2088431480250bf2178c00282271976089403b89db242a2c74208852118fa0e842dd80711736065409585590bd2153c0808167008639d45dd40778bb200040028629197600942fc85db0a3e169433185f119420ffc2dd8077011e0cdc0aa87b503f601c40b084d906e62e6c434887d1032346c3f2408f8002169423240779f7e040c1b48402800b00942fc80010bb6147c2d291850e2a0014038c01502c20af2012c0010bb6147c2d285cf0bb2419c67780711f060a1c1be8897004a164c0b0814b064610740f082bd13f9009600085a50bb6147c2fb8cef00e23e0c143837d00ee023c0128688811f01dc00085a50bb6147c67780711f060a1c27540778b1e00042d285db0a3e173c67780711f060a1c1ec8015000901c6385873908d209a2012c6170b660a1c5ea837d0e2e07c403b8364800317640fe81e903f607c42e7808f015600042fc85db00e2164c35a86710a82009404c8e430e862714249829b0266169a04cc0fd138a176c2fc85cf02e602640518b0b0259028e89d82b106fa05cc4e282c30b9e028c0aa83371e3204643008a0913fa044c07d8aa88147028c0ea835312ae180407a40a38b621192038c1fd0002176c2fc808f03d2173c0af859102c2052c285800718a6028c89d860112ae0ac403880f70015028e2e7800704ee3e0c2ed85f90c5232ec168828b074202b4191828d014625548df91870f7d028e0f0812f18a50006055808f03fa07a40fd81090006144c0af81610296142c2e78dd70bc618a4003889d18a6049c0a28cbb1f4a0e84051827700020c8c7c1823d05190516351889d000e173c7d28e7b12ad02ae04781e903f607c42c680ab000e28d42e79215059e1714314829119760b348d285a7003a157c0c7900c8157001c0fe85db0bf2163404781e90156159c51a81e903f60b443a18695003600b472c83f708b502ae161854f0c5215fc44b8cbb0155049e31b863d183102ae0558c1481eb1fdc1ef89d6811f07f40f481fb0b9e023c2c781270bb632b407a86891f4e184c0f08aa3066e08a462987f7001601c407b898c81eb07ec0f4808f024e17e42b680f50e99049e34080f5800e22ea047c1f1000e03d43458687079a20b4001801b005a023c04a85130a160fdc09340f583fa001c0f481fb03e2173c309864b0b4e176c5519187066e0f8c1f880f50bee1a0473d880a81eb0cdc00585cf18a618a42fc868d00e21ae44b58db104ae32ec469854701e904fe2cd85a6825f217c08d823700e2275c835842b0ac904ae0b883c50f761ee438f90e508b23c2c5a890e9162104860ad82bc8233193411d41098b22163400141078c5e19543dd871f000e088493780fc81f7277c51c836b13e103e6629899d080e263207bc2570d7103d64b6898d12be265c2c58a7881cb061c2a28cbb1142183c013831f1b362d3c2fc40e19eba19641b385350f85037611e800a815f01741fc850d08dd02ae62c8b83038e2d1a051c9bb130646dc4bc4099912e2f543644079822624b2038cb6b1d2901a6170836b0e41014e1308440809707e40f386811649011e16a835f070e20bc7a6864b072e074c0d28484808310ec8c340258a920682009c6310049002e0258ffd0016014c80180472002118477682cd1af20f3c02b80411cd210840098f290076039403c86af235206641338f8f01f2046425b80aa80a7400c02390011e42004c79480411cd200ec00583cf220a400c238848d200e014c368900480a7002c1e791050e2a461c057814b0016123480380411cd2400c072900908e216a40098f290076018c0239001011a3d7c0e4806900a63fcc15081cb08fe042434e8ffb0cea39ec17e84370f92169402e8281080901a60208e6901ca40240239001011a3fbc15382b71f29014e804800b091a401c0208e6901ca16a403180472002023402981cb1ff5014e06a83b906fa09f413f8f510cce39dc28740418016) (q (ReplayFast.packedGroup 6 0x1924325826100160f0c3218ae9013203cc325864901162b2c51e88eb0d8a13e4129854f15861a343c1808f056a1a52043c3c31e0e1e64043408b986e269411e8adc810f021c2a7868d1e0e17bc4d140878c860234043802312ad021e324864b0c860984005808d0046021c045823d139d0236324864b0046190c04386c50c92192c13080230c86021c045808d001608f44e4408d8c92192c0118643010e1b144a7408b8c92190c6298a2305962862043c2611422002c0448087129a08f45648c850bb62e6a044cad101ba2672043c209159501de03b8688810b0b8c04288bf25061eec37588b110aa01d43f4408591620b8c04283a703c2192c000820301c2228a042c2e3010a022404582e3010a4a0c0448863010e22d2044c08501120b8a045c8430c6a022a043c2ff010d022e32a82e28113173c043c21d116d021643188b1034618a4171808d010e0b9c7ab808b05aa02940448007014e021412089d502c2080c78b4085814a0b8c003808518fa06362e78b0e810b18a47ab80a7010a104a053c52705ed021616a835905260b8c00386290ca202141a6818d0a120aaa052c2e30002078a044c7bb0f0a0224171800704420292044c089011a207c41140a58f0a1c7c044808d1bde20f48bd85248117029c1718b710626022c00385b3151625d2045c08d010e022c77a85cf0149029e5b886291eae0d641c0833b05c6001c05381030e2e186c1a6820f14d214a439d42e785c6001c1bf8d8506b216cc8ee41a38c521eec3c286eb0112023404382e7060e000459d8815101a0d7c023885b0a462144064917f03450c1e3dd8733114e03f20d1c1a3109d0b9e399808901160c1c40982e710290c1e39988a70e3e0b8c41a84c31bdd068e0d187e285fb080c32c42f1914214a48ed42e39172176445842cf9f763e4c2d78fae85931cdc25d42c59de63c7c2d78f12856f145403742a9870620aa0f4c1e901f9092622782a904aa095c358873504910a9e93e8296854711cc24e42a190160374426429b866e1192146ca991212274a0dfc1bf01f90a261268e0f149d0a0e18887f68167074c05940bb850602ea143c6270cc6190c30542838bae1d3a140ca2113b2391450242698c7a19044b4406f866a01ba133c715164908ee14b804f062d082606e899a81f7421c656909a80df176403786bf22b22b9c4d680fb0bb2177c5d881fd00de456451089cb047613dc50740a3a18e43442d7902680df176435f915915ca082403781fd0146198435f90f7186e301c626855504ce426c7aa8af91d6622aa133cc07186e13dc2ef8bb080df1afc03785d9145501be2ec806f0bbe0fd2037c35f0d7e07f405186610c2243dc1338f830a86133c2ba806f1e79099e1f886610c220d7c8ac85df192243042678b3c846f304c5788be9176e128427987dc84131afc11b40a384121afc05182378bb22a32051c23704121afc87b80a303de08e2051c23701461afc10485d917bd028e0fe82370146082435f81130bbe07bc4858197015908e649f811317d102b6056892e8147082408786bf0472028c5e242398d7e082453b811303de247a11bc10f0145082608780a304ce066411c82370d7e4564104800b047a2652104c26106be082407e42678472198408786150d7e45640f78267042a217c13086d306be134c46c426783de08e411b810f001608f405188c884c3085442f83c2847308e407e811304ce07f41304267a1ee07bc492426181fa044c11c90f704c213c40f7893284c303f40898239046e43dc11d81ef11a908ee33086110d7e456411e800b042a1b64128824f10be030c00f86d3078607fc2e3919d107e1a5a11cc1fd047208ec2ec8a748477044c11c81ef0bb2247211cc5df0eb603f408985d9047207bc496423987ce11f211bd1590bb228f408782370147176433086150bbe135486091590146051c59e42378bb2456456185d922b22b2c2ec85df046e456455f811311d607dc0cb8adc846f43dc8ac85d915d508d651e811311d508ce3a685aa845300041154203840607f40d2c203034a000460441a583c2069410181f103420004108ce2b1331069627d86330caa0844101822910ca2d544f781a516f508a610182110a8e18ac0008c51145a32ec1d74211845213d41088be084533024108c001040708e4101420781fa2cec0d0822124de30e439387c50caa173c2744203981213e461c40918c960d6c450839110ba476c0ec80910d1107a693f8b3a83cb279450a41cf8d02036434482b30bf1072e8248e8e838f39ec15e898a838b13fc15e41c185be455c1b6902304aa0c1a0dfd26f167506e61b18aac836b44dc22a41a78226069a0d4c5631de1069e27e8bc107ce20e20d2c3ef0b71065e1f38478831f122417b417f94ae2b120bdc6c70ab905ce224864e82e315041a0416788922d120b2c363155d055e5d68bbd163208d45ab414590820642097c2d5068a0f6c57e8aec825b2b7c621836d16e904ae6208ae2823304642ec8c44824f169437f8344823303f40c2822123f22b82084cdd700e1041e2db8b3a81f708f40118215001503de26583f481eb0d6c1688210817318a488340b795f2223c36b40ad82262f62055c2210341028e8b78511066a059430a84d481330264055835c8133026405180ab81323a6c2f7882c814707440fe85690a821c0430a8537207e) (ReplayFast.packedGroup 6 0x105c2e784a90096176c2d3859b0c26188403a81a10bb2173c000812711ce115413a805f0649049e09981a11772187c23280cf02b2058c26a8b8921762faa067c01502b614643e087fd22fe027c24b405f8c26188430f86290d26033c0a88143027204cc00a887d00bd04662fb8264819b012c03a85cf00021044100404b9c52033408c804b055205aa025c2d50bf2012c24d411985aa17e406681ab009601d41af80c5021329248b1801f234a0a9a066cb25019a16941a2804b00ea173c5878126819b176c06682d5009606dc15d8075031a0d7c71480010c521624084816302b22bf41a2817d044e19cc396854c8213176c08c85cf0211033608c804b036e173c15d80750bb60d7c01181d1074a0d240668a1f091e049c15e81bd8a3e2bf41a241198bb6012c2ec8001023206345cd83190d8a2ee20dbc04b05aa0d7c1ed82930b9e01d45878c7c831b176c03e862906be1994339804b05aa06dc8b5818d060106de03e8b250b9e06dc10581db068a187c16685a6836f0d7c03e80bf037a0ae40d581b684172c947148227044a17a42e781db809606f43e482d5014214fc7c08b58837b176c011832f0bb201f401180bf00022e2428c83dd024e057459285890b9e01f4220804b05aa0aec2fa8dd722c608640c7820b0b4622a2025ce29009506de0db91cd037905fe32580e0829f19dc08040df847208da044c3370111021e2ec81db072e000432581010cc618a42ed8b890b9e08fc0a7817f042a0acc06280870b46383c38b91850c4a09e406f84b484330a2400a86b1131508560158e4d049a09e4514821882ff176c0bf801b0cf905fe0bf85db0002040410a85a3000e12bc5dc4215847e0acc062817f029e192c08086630c5218942d3876701be0afa0bfc5db029e192c08086630c520144205414f8c96198c3148623029e31dc043414f8002192c310823f060a0acc062814f0bee1cc434380df0aed053e2ed864b0002173c37a80870b4a00544c586290c46088411f8101171208543108663072e091c18282b3018a05bc3b38bbf061a47440bf814f0aed0c16080801b005a393429542b3872e03641b9882f112d08fe1cc81d323a10856000864b0c52034411f921723b60e4405a8fa70d0217bc06f910a83b7000408085db0a31037e2e781010002176c2ec86f50a322e2415981cf0ae61a2c1cc81db03c20cdc7b88c5301be0852159c5d90b9e030c04382210b4625d40a78a3482ff00545dc414f8202176c00085d91712198c31481e105fa1eec38f814f063e0ba48ed83910c4a14c43e7414f8bfe0bd44c840878bb2021a09fc98b132e26745a980f9082904761f6813e8203176c2ec8169000a173c3008ab10202043c08e820d13f6053c28f8014829f39340388b2d02c6131414d411d8b9e00143008ab10202043c0bf85d9000e169c527811d029e2ee2102ce5906ed053e2fc8fa500e22cb40a7816317260a6a08ec61f09aa22ec08e41018bb204020d8c99d135203e45a984f7218d05fe0b48005000217dc5588a29112e2f5434486870aee0acc2a184ab22fe14f41a3836503620e6c808826f232505a6002864b03c2190c51a412198a630545dc89b7080e3f4c745825704b6002c42f9046800b00142ec83ef0203173c5138087800e28d2002c3050c5200142a184ab0dae3d5c080852d0409001600285ef010e07e43db410f895a1ba2043c0010f66000406986a7000a17bc04385cf0c2618b432185db0b4e375c110833d1772147c03840878b6a185c3fc40058002034c353800507021e32002c5f9000a0e2c043868c800b00142d385cf0bb6461420d880f0e62021c70d8492810f000400285a710c2203c2ec85db0b9e461420d83230c2a0c140b4822102fe1a0c19e810f010e135a087c10f0672048400a43398cea0ce403f433d84060c7a19cc0fd11c2212c58c43238d121a1c1c5910b07720dca002c6130d0e0014344838b101e0004182910b06e60ed43878464810f13543388161010d0c7e4e085b713b9034e06980d7071217c47844317800e08844ee8313a4de1c9c3e282fc8623237c1298a068617094c25e83e711e50b96410881b1066103440c40e3a2660b92042c08501c50c1e042869a85ff02143cb4017810a005a173c0852331040e0818ddc80131244342800885c741ec2d28fd684db15b413642d380020d6c58082f1012102260448c52842b16a410a8088859716240db42c985920cfa15ac51100dd0aae32f82bc84c32bf411d42419aba044c795421d8cbe002a03fc10700fe08245d885df184d08262ed875b174d01fe03f820910de012c4fb42098bb630920f1c047045501fe0f180fd166601fc1108007184901fe03f926e83c7078c4fb81e78bb628b20f1c1e703c607841ad864b072221742ea8e2103e200920f3cbb10002078e04881e0834719543dd871f24de2cca0a2c145127901fe03f9166820f30a408385db1751041e61481a3186a041c32c87c30f2a00045e08c2283471764614410798522fec27b80011845040e4408cde81e70a9c2e640118022022a053c5710ae61cc2045c08b1e0e0f040fc81e706e5029608380fc811f190c627408d894e257a045cf070c2a0f0c079808701160b4c081808d0d1a14fc2f786948117192432582610016190c045802304560614629823d12ad02362b887548117021c30380c9010e)))) (q (q (ReplayFast.packedGroup 6 0x1f69378657154901de07e807500d23d3403e860700ee1514883407d81fa3d34034868b0d0e01dc2f78ee703e607b203bc1a1044247e45734075945a01a631480c900d101c61ac83811e62022c0fc807680d301a40c680fd04060c42034c5430172001200cc001074e0cdc0348019029e3c9c038807d0c02146407c908680e3000400c814f13423c9c4d4899d0a3203e42a880fa80d3262c4b680011352234c03489bb12be01c40d3899680e3004c0804069811a2e8a02fd26f083e0bea021c0df152d00de0b184c480271764021803705a6004c2e786d900960cdc0f08c53136e037457940378086012c00985a3044a089c11085db000218a401b81e105fa192c3dd871f037e03f49378857162e2ca417a849905ba1b8c2f58b32806f03f4009804b0b9e176401b8b47000217640258b83188a1764009822124de1c943ca82e10086176c390836723a230542a7858709ee2ee201bcc5304421b6419b800b006e017c57940438bb2012c00982210b9e025c02186d9066e07840058c53006e017c57b8ab900d22aaa021c0970002012c2ec80750026169411085db0b9e01c4021809b01fa027438f8745168e31644f08b82813b49bc5a3409b84423edc3dd871f0ee203f417a926f0c06026c45e923e813702dc0d2830b163d01c645d8fb700e21eec3e1871f0f0a06fc04d83bf05c9026e170885680e33edc3dd871f05ea03f2021c07100ea012c00980010bb6173c17680a3008501c60258013012e00042ec85a50442176c2e7809b0aea0274038907f08c64242038c86d013e06941a580e30b6e1e4c0388b3a813b000403a804b0bb6173c04e80a3917a107204ec09700ea176402580130b4a08842ed85cf000202a428c80a3013a0052054c0130b4a08942be810f02c217ea04dc09700ea176402580130b4a168c11282270442176c2e780010c5217a42f5809b07c2081428c80a313d205d400a40a397120be45cd81571e961eec3e1871f0f2a3dac22c409b883632b420e803116b5025e00985a50b46089411385db000218a41ad80970136486c17485eb0152028c18a877d0c3a0f8413d80c78b7617e2051c00100260d6c04d82e90152173c03a85a5014502a60c781d705ed028e4f48c7d08c9027639e89db02e9026e00985db0a3e004c02585a5044a01d404b822713aa03d404d83a303be0bdc0c5409b8bb20cdc2ed85cf0536355c15e8194812f026c16b80968137173c00985a5044a01d41ad85950bb617640258c7d0136031c06a923f05360e3c0c4802515020a1204dc0750096000410040978bf2173c50f80cc80e301c45cd8d2f163501c62818bc080bf08f416f8983023e25e201bca41047a257a009c5db0bb2173c000800718a6004c02f83631536006403e889d027e2e2428c86630c960e5c16986f5049a01c435885f71f4e028c34380370a9e2e6c5c88245041100de31480150fee168488d830d006d01c60b98afd05dd017e2ec8007000231142ec80070bb62ee42ec8007182a126402f8013012e3e9c2fb83bd0c96176c2e786f50bb2001c6298001080e13dc86390850a3209bc0b18070812f17640038c59000217640038c450bb2001c2ed809b012e2ee204dc0070bb2305204bc5d90b9e001c62984f70aaa065c8a287930ebe1dec86b8bcd07c616242d38beb1862166c102405f8002012c2ec85db000e0d9c02f809701362de45c387a916d21264116409b8002012c2ec85db000e0d9c02f80970756311460a87490f2a13dc5e0409796ae2eb45de8aa71735017e2ec80070bb62ee404b85a100260e4432586630bb6173c02f811d083618a404d809d099a13245438915061a059c3fb409d8ce2025c02f80130096000404e80db07e609bc3ea409d8b9e176400380970b42004c2ed805f023a106c025800100560bac13781b1013a059c141821e813b388413e8249117a01aa04dc3f30cc618a4580828d1532131c70e409780260e5c1c8864b0b9e017c2c485a70512187c310885309a21354338832080bf004c2e785d9000e314c2ed8001113a04fc5c4851916c2017c325839107321bd404d82cb012e2bf408c829110221b9a04dc01300be0e641c8864b0b9e22745b085db0002176428c8b89000e04fc3868167012f1ac4408915e80bf176c0258001000e17642e7813f1712146444e8b6100be025c08c85f901b60b6202fc5d90b9e001c2ed80130002169c02f813315fa457c0678bb8812f2c3c37f40138bb2012c19b85cf1546004c1f885db0002001c2ec85cf0026002c095809716a6461c07c9084812f002c629823d158212640e5408d8aaa2672009c5db0b9e162412785a70b3617640258337024e2bf4003809b013a002c62980130bf20a2c076917f011a08f45608a41012e3782046c98b11a602346f040138bb6173c2c4824f0b4e166c2ec804b066e049c57e8013013b17dc38a81c6802717642e780070096169c2c4824f066e002c2e080010136176c0938afd0256184c31086190c3e314c31485f905a20a2c076827f0ce6153426a84ef013a004c55a80a902360e7415289d716a5027630581208137176c0938afd0b9e17640038c530b12093c02585a70b360cdc150861306c6006404d8a3f013a06cc0dd8035021a1a043438b4b0241049e02585d90536049c03e89c4824f00042d3859b0bb2012c14d88bd08a9017e2c481190bf2) (q (ReplayFast.packedGroup 6 0x9c2fc849100ca00c430390fb0eca163c2f8844d1196003a01dc063004e17e42488095007600f42f886850ae603643a080270072026c0188627012e07e491c83371bb236bc6e58d2b00163744659829f0386096423a8270807b00f403180270bf2124437c403d8076019401880390c1a05c4045403b80c6009c2fc84910eca018c01385f90922026c31486270c5600944bb83b1009226ba01cc06302f2026c01d807b007200f40394039807201ec0318065006211340a580270bf21244934820f0c0e026c2ea860f0c4e02841bd9163065a00bc14d407b8c5218ac8fa809b009200e403285d500c6009c31585f9092201ec012837a807700e404d80650baa018c01386290c5600ec2fc849106f6009403d91f5009101ee31389b6807701ec64340398152178c01c8c870076027c03dc09d191500ee031854f004e19bc03d4039807219bc03180a90bc6153c013809f00f500e6337860f00ca026c2ea8063015202841a781d900e600ec01f803919ca3db465b40a9804e17e204dc06500c6153c013866f0bf2175422b85e31c4201ee14786290c4e18ac03d403180ca018c2a780270c5219bc313862b0baa17e42f1803108ae3884147807b945e009403d4031804e01942fc85d500c6028404b806303a600c424680270c0e48e490381fd03f2073c118407b9cea28c2039c0650842009c0398db511ca35f2039c065084202a44728d8308ba361a018c065004e10ec21f85d50bf200c4031848d0c52189c31580bf00e641cc01683b10092026c2f2802723fa0194210803d009201ec35b876d0bf2160405c80c7054637fa063c065084202a422e88e51b0d02e66868d831c6a20b46f5409b9c02387c22e8e188063018c246802703ba17e405f8073005a00c409e809b0012025a04dc82d012d0196032809b1906023c9188c7f0846322a032c0650137009c0634065811e01942188d6680cb023c314862b07ea02e2031c0650136009c2fc866d0c1a032421080cd00c647f40678d111a32345423b843f088a342468391eb0d5a1adc8e4876d0812127422e85510aaa155c686846900fe0bfc2458c9f0a720a6454740cf8296026c0a48ddc819b019404d80cc8193019404d80270bf216ec06480cd98c6052c64740c9811e03fc0a58d110856342205ccdfb1bfe10ac63f40a9804e36fc22e8dba80cb026c01385f90152115c03280b90c4e18a460540b98252178c31486070c1e18ac0128a75178630341299189123a0d9c19680a783de0782032c0270bf218a405483b1017e115c04d85e300ca324c6e28d8d04b202e2032c0650392139c05340bf891e2582053c0271c1236dc6418d7f014e11dc14e825905cd02a604d80270bf2178c314866f0c4e18ac05480bf009216f47108073051e0324517802514620cac2738db704b6320a064cd6909ce356a05fc0270bf2178c05cc6290c4e18ac4d7899312b600944d882531a1e23340f889a48153009c2fc8629015216f4024899a815318a44cd80270cde0124710828f0c52283a04dc4ef0c5619b42c986270c52026a053c02723fa039c63a40a5846a2b0a024c049014a31ac12c8d44814b096c36d4049804e31d46a682571ae500f601e8c7f009231aa04fc05d0c5218ac8f840278c52009c516403d807e00f46ac409d88ba31fa04dca59159d025e303860f1a5102460a384430896054c6808dd11bba138c081408f93f6004c5d8408d843a406a012c02500bf017c03e402580ea24dc07e80250406094a012c005004a01dc5ec8b5d0406038203ac07d00ea017e009805e80eb0bf43e187950f761e140128005034a01d41cc91d10a9e15cc61c858508be2f841bc8c2480eb017c1b18ef9000a0e5c03b808d02ca031403a837306ce0b0c17e87c50e960ea45bd408d800a017c1b18ef9004a02340d2839705fa1f0c3ca87bb0e3e01dc11091cd037e023c3a1852f0799023e1b191e706e502361b180e50121017e0438a2c804b009403e805f072e01dc1b8800106c63be40fa405f800228b200bc5990b2e088c00b4025834208a403e8025242e017a012c07d072e01dc1b887b501321d0c2fc85ed0342383c046802500bd02361c8805f81fa068411082fd0f761c7c02f408b8a26113203bc0770c9601f600281e080ef023c3218071802628d2034c623244e483453d402f8702473c90781f90f1e0e041ac808a802317642ef8bb1002201bc2e98cad066a45c40af871a8023174c00885d90bbe38e41db806f02be07145d840119c7201bc1d986270cc617642228f3b07e90016038804b00e2000403881ef002200142e785db000e088409d89c1140e0c7c129863111b900160028070802301c45b8807100220e0434490210c520d64034817b06750046038800100d2034c30b807707020cec2da8273005e473c008407780ee18b410186530f761c7c038816901fa001c110805e80ef01c4068831701f901c60f7807080eb1a2c248868880e307f4038808d00d219d403a842100fe025c3ae80ab0406194c05287bb0e3e1e1403e88e300ee291204bc08d03c60682046c3ad00d206841c0920f164a473c2f781eb21f604d442080110f4501de3838a7480eb097c038c5ed164a0eb2034c06900ee07bc03880bf00ea19fc02c81a080eb01dc0388e59014e17e2038c1ef00ee153c0388069013206841108075008e29ac52c91650149) (ReplayFast.packedGroup 6 0x13fc00484b3096212ac7ea8029033e00d404086808127017c321802b00de01a4163880f0ec2073a030c51100bd00ae02f851100be1764050800f07ea13fc047865f00c20aaa007c6430cc6003c0da402980be17641fa86430142198c015801b005202f4179809d011e020c00a408b8bbe017a034c06900be190c0508663013e177c053809280d3017c32185d9014219dc25585430fe6022c806853900d221da053c0ab1f59024e02f85d907ea023c049851f0029027e02f8b250bf20b44187409380be17641fa808f0012024c57e801481270f6c02f829105a217dc187400980be190c16385d90142024c04f821b0e1a12c42558287003e002471c8573018e0ff42ef808f01de005615580148013017c321809f005a05bc386826b00220c3c0048d8f0ec212c40da853b0ce215142fb81088143174c02f402d805a017a044c0e90475000600080888033000400c40978002314a04ac001145d01f6000898280e3192c1c891d1016a1cbc174866306b63f04009803d0c120bc4050819080a70004029405f800201c40008c4e80a7004c62740378002021c51740258b9600da006cafd0e7a03ca003c91d02262f0a002ca050226236a000c02500020034009800513822894667811311bd0016006801305fa00140008a070bb6023c0038a250f861e540f28124804b00141a1800c800300040064007801a004c0068007044227042d280b6801b28b40028c5125061f0c3ca800d1872080c7b58c08801b4a0c006835b004a0ba404b8898801b014c5f0800d126e4a0c3dd871f167e293407e4053801a00142a3803d0342088402f4025807a02e40f0400d804a2cfc00681f7000a01f2012c053001b029c0028a2d004a0bf417487b921ca314400680390d9615140c383671a4a2972006c363001a3022012c025000a061459f807d96f613b4628402584420bf43dd871f037e001451681ef004a009e013803880bf03f462891f3167d009e1b18094804b0bf43dd82210e3e080c6288b3f24de05b45294005804a032402f80050cee28840f8800580be01f400282110341001602f8005004e081c064c05f0406001403e817f16f502fe0e8874d0b3902362108643080e13dc37a808c8177126404740b98b1a16440018b2481230f9c0474067a0fe41e428e8f98805b145403385df01221c2487b8759011e085c2fb802d017e05740fd82490fde1a02033c5df0bb21c242e98703011e024487b815d228200b405f837d04922542016c02d00ce0f3c05d8e16805b177c01640a98bb22542016ca850192190c3318759017203342b680bb015216ec016914107261f6205fc0910bb208aa048c0cb0122033c1d880bb017e385a067c5d10bba13fa065c0cb0122145406685a5009610843b540cd802a113404740cb8a2a03260ae90f6813323bc04c9015084a406204cc429085e404a048c09105ae024432185150eb217642e985df06e21d0c90986f5011e006c04180148123190c0488291168207ec04c85150b25026604c856f04d9024628a80910ce20a3c1de875901d6031c2b680b8818f03643a9912c8123145433180910132190c2c9856f0ada1d0406480c7009503261ad839e818f0b3454286430842164c2b6866301522bf400a40b98006385a007c00f019502c600787a68157003c12540a9801e06b2050c00f0d75027e0078914813b003c3e9409b801e02c204bc00f11290256007886a8123003c1ff408b801e0ab203fc00f0df901ee007821280eb003c54e4073801e045a032c00f07a9018e00786248077007c010859e807300ec01c4059857a023a025c5df011d00e601c804b00b2041c03a814f0cee285a02cc0390cea2c74612404b8096309a029c00f1125012e0098a1c80931d141d54047847a067201cc039184900f60078cba8073000401c803b8bb2309201cc03b00722db201dcc1f186200ec0098a1a807700ec5998039004e041c01c82fd0f861e545f981a51ed500ee01d8a8300720784276810700fe140c0bf403b807608841898c30807706846184039809200ec01e8039008e0bf43dd871f000a041c31781a104420bd40d182dd06b2361410787170e7501264de803b807a00ec024893d0072011c0d081cd0002051201dc03b009629fa024c04901fa00f401c8047000a041c0b5837f167602ac8f94049809200e40238005020e014c2aa804b17e5014e024803d0072011c002810721060d9c0b540498b0200f401c8047000a041c0f2908306ce012449e8d8503aa1c4472b404981fa00ee01c8047000a041c31780ab034500e607e803d0662012402980590072018c72281130075018e2ec8b3080a7176460d4049950a00f2023c1fd0092287401e8047143a00f45418049166a3084083832f00460d9c5fc80530591012650e81ab007b012407e803d04ba2b5201ec049007a309a024c049007a012c50e404981fa0684110804b23f2271a01ec06f0a2a00f42ec804900b22fcc56a86dd1251016615a85d9179d012615a85df011e03f44938ad317b209045f8403d8bb229fa01dc5d9125100e62ec8bf2804f00940f0839123a23e9c32580b50bde06840138577001e150c65d8058804f485c4cc400f8152009c0ae800e804f003c0af8dd91bba00e40138dd08073003c03384431b9e00c6217808e804f003c6ec84290122023a007c66d0c1a00e401d853d00c6))) (q (ReplayFast.packedGroup 6 0x44d2032d085212a0154747804907e241ea02ec04b230e41ea02dc555212d013628a805e8073017c2ec8c3c8047004c8c3866a801b017c2ec8be0800f008c02f400580be0cd402f8005001a017c002804d000e008e2ec8992800f017c003800503de008c2ec805c8047017c00380230c8200142ef80a1000207bc07e806f09de1dbc3bb87790e4e357446a88cf0aaa00e46a3400780be008c002804d056e03f403784ef00ca001a011c05f000a013415b806f09de01ec011806517b2259425083310125008e02f807b000a177c050800103de03f403784ef009a008c4b1896f12d2230c134855500722d7c7b3402380be176402f807f0002001419881ef01fa021c250805d0ede008c46a8a4d12f5008e02f877921ca001405080fd00de13bc011805b0aaa0d444a489531b022dba043c005009a264a03fc1ef000a01343928775012e264c02ec05d01f901ee0028079812e266a003ce4117b1001602f85d900be177c0f7800700f6017c07e82b7009a28845078a05000a396c1408331139501de03f8fd0800b03f40268004800f017c02685df000207bc11588411a960ec40de880104ce01dc00380790046114203fce5f00a63f5a03dc0a1025d01e60fe80fd009a01e45ec400781fa0134003406583fa07bc07e804d103901767b388cc80b718dc31c8c0e80af0fd40bb907a80a3106402c402380be01bc2778d710045013615a805e806f106c02c40298282017a00dc05f0ba61072009c05f0bbe017c33885c900a2176401486610c2a006c00983f9099e43041d88173167900a602f80290a8e00042bd85c90ba62a8c2ec805700a2152c338866900de197402d801b002602c41fc84cf00821dac032817315320c6c1a682cd02920274054804d016600dc1fd902b0dc236241c2405b80be174c3348623098e026c0ae80cc80af017c2a380fd0b9200a402f806f000217645b98add134a16fc0e08c3c80a3017c0148547000201bc2e485d9010d01362a9809e803b25fc4b389b10de2256a009c05f1ad613547d880130bbe017c330864502a60132009c05f003a135426886690cba004c03d401d80be022c26886711f6235ac00d801d0c2619142d3804d21e20982026c05f00de028c066401d80be13540aa86608037017c2ef805f0042006c26a804d00b6174c20d401b80be174c02f805d1076015c5a08051003600742a3854b00520fcc26780990cc219c414a82af0cd201bc8c3807f000217dc2bd85c9029222f405f8089013a02a40568553014e02ce5b38ba3159502b62bd8bfd00be01bc1fd855b025a0b3c162819b1e4502a661e857b013e3034053c0371e463ee40cd8f1c813f1544606409d80be01bc2bd88ff127624741fd836d11d5026602f86470cba2cf202dc05b0199025e2ec805e812b08f40914093897e398c0f4406780ce014c3d0407780ee3cd2047c0190079023616f863b048502260e690ee810f27ac5108a310ff6272a040c03b1d1501f683d8e8f006b01a4842402f805e00b401a40779c7a01a479b40718846023a035c429011d01a6213808e80c710ac0474055885a023a029c431011d012e219808e80931094047403b886a023a01cc407011d00de27b808e806b14ec01c402f830e00e2016c545007100a62a180388033150401c401582261e1a008c36d009100362ec899a801302b407e4001800200442ec8a2c800300442ef808f0bb20004050867707ea13fc00a801100120ccc0af90f68013004400083631d76177c00c80c50106007433b8021096a2bf42ec800d052a44a43318643014200241a4803b00c5006600886630002353c1b185df0bb200640068afd04c20a542fb82d7228211b470b4019814200442ef84ff000219dc2ec808f07ea0052008c0110012014c01b401180a6000401680d08003006401a808f005200240178011014200b404b85e1066e040403b91ab04a2000437a85191712294200cc035011e00640088029014200b42ec8703139628ac11e8a21011a283a01ac01103cd006600c802f006a17644bf4035805e01f200cc029014200d402585db0031012e0088095006b0044054402f805200bc00440298116004432580290142021c2f086f5011e17241fa815f055500a60508011010e192c8ad85e0802301dc01a8009007a00b4014854d058e02848d5801106b6004c11985790096014c05f806b0bbe0ec423784ff011e0aac0cf404b806a00241ad803d005a00a42a682c7002208cc01791ab00260284344868b01662bfc0448297076211bc02f878b002a012a014c03500120d6c016917f00a600a43ac8134805300b401a8009005217dc16b8689072a0802015c8eb119a08f449a4029805a00d4004835b22fe014c2ef808f014213fc01e80130cc6098401480c123060054015806906920152034c0f7099e131c032859f10f500a600485f90bde46ac008802903a6036201ac071002600b407e805f167e30e449b85c917c21c64604402b8bbe25f2014c6870d160e54340401180260d6c77c400f81561062004c00f0012017c321802d0f661d643e6810a801f004402f400980be177c02f875900be190c015806f03261984050800f09fe01a42ec8093228200240408029033e00d43404081960e2aca01ac08f0cc62bf4040814d01622a8404c89cb060606ba004c05f0056024c8a080690bb208ac03781930142) (q (ReplayFast.packedGroup 6 0x2840008003189a001407e80890006006c4d5800705be3afc8a4825518b9001e00c8003812e022404b800b133e001400580fd0b52000c01588eb05be001c000893a800f003c62e4003800a03f4003801d001a18dc00780130006009c5618add0aa619e43e8878506f2117c2318009159500360068001187900360018be1001a13c40008c0c801b000c5f0800501fa001c00e8001004e2bac0d482df022a0444006823d0c7e128c25e87ab0ede1dc42cb85990e521e440c18306801b000423384631a0a3032005c09700023144001800d01fa002c38f8d5d0021002e0078637012e03f400e87d122ba19ec00281311596000c8ae8097001a005443a808f15b9001e00e80fd000e01bc04b800b000a259a005c0970ffe0214007915d22921f4438f8d5d1de223340228111004e005c251800a803b007404b80011461007600e809712a1007604b801d000a272a00ec00f01fa0b7c11e8c5d012e0172009c2df06da0252003c003000d002e007879d238d000e0058003002600f404b8a2c800700040028003012e02a2001c07d00c2028404580230006021a00dc0a1001e312a00cc0a115c9003e0078011800a025c573400f81fa004411e800f012e0222008c011012e0212008c07906da0b7c31b8fdd22420c242d68ba309ca1eb4008400f86da0232001c15d0005002e0348002801313c40074005813e000e0008003009a0284002800300b6002413b801900c2026401a801b003a01042dd809b195a01dc082831d0016025c00f825700aa3a2200fc00300c2016c0bb8bdd13710076001805b0012016403080288037000c02d800904ee018400d801d083a00a402c401d800a035c057806c80370014001805b001209dc030809905d2026c194832700b2280c5b04019812e000c030805b000a02646a583b11c56106c0128058801f342c88e40058142000c02d8009000a025c0078951012e09dc13183f502ee3a2413b81990df601d477e400f8012025c00783b10006025c02f8036801f025c0018057000a002404b80191cf600d4001809d016a002c13b8059001e028c056841b005a32b46ab80ab00e601dc12b87a1069a06e2007ccad1aae003c01791b90e860604033401984a2093c06b803312fa0142004c15f000500160018061012e00640508009000a006c000800d000613bc07e801f1cb6007200fcc0d007e011c607401b800613bc00680fd00360004575401b8036007400a8aca800b00040024009803e028400c802100120034466811301f900260058001014a08f460780090086155401882c100f500c60e0807e804300640588250803f016c001401d95ba39045fe401b923a23ac72d892c80330134001c0a1012e00d4045803900060064038801b014e272c02e836d003a05dc1fa906920fa02cc035841d20ed00660458039000601c400d8097139601745078019038226fa00cc54f0ab6006200ec6b50a9e2e8c4a3400381160284025803500060084078922500d600c400f4003812e00740538003007100760ba804f003a08ba001c5f90006124457e837b0521006e045803b003601940498020807700d4050801b006201ac01d80f1244a007e041880320ed006e00d809300c9006e04b80a7189a029c4dc805300c6035c06180a71372025c045801b00ca026412786d912fa007c041804903fd018e031825100e302640324063814e26e4029c00b047a029c04b806501322baa01cc053006a018c035803100ca02640539077003602cc01c406387e2012e050804a80a7028404580210bf216ec01a9087007601c41f8907c8043022c01a803b01e24894041907d004201c4361404b806a00ee01d804b00820204843403b80a600c401d8e8880a741f40298e9080ab024405d8bd8807301ac83b848f091a41fc5ee85830071012e03580631d2101260248e8b009641da024c04900aa3a22043c0b7010e00ec0358e98816f3a7485480552161021e74f8063215501fe03f8113010d007601980c5220a025c077897d01990016002801c815f001413a405f815e017a05ac0050ead01b6036805e8167001428740b1800a1f1a056cd4f00bd02a60028136814f43dc02f40a3800a225a04fc33300bd027632d805e8133191c02f40938c8a017a044c00516f5021e0028900810b00144bf407f800a2d7203ec005073901ee0028a5480d3197c02f40658cc2017a02ec00513d5016e28b805e80af01841fa403f800a2d9a00cc0190b2500d602f85df006a01a48424035800a017c02e873f00ae002c01a851100ca035c0628471091a05d484b8e8f090641ec01f805b010a412c460846480b701740e4805a80d3017c01a8065018a05d4747822100ba1444200806900fa0b8c6a5406580be176402f803500ba14446a583b1220a057c02c405b82963dba02bc05f006a174c106403580be176402f805d0a2a015c51080651d1e016c4cd805f000a017428884ef00f6153c2c2879112961dc488e85d30c0200d203dd0970aaa01be00089b880b7017c0028fd700ae0194747805d0a2a28840e58a0f04b6002c82582b105b6000443f805b146101960af805c80af3f5c02e80652096015c0af8e8e80af096c02b406580be01742e982d102be017c02e851100ae072c005824d0066221401b405780be0174288805680bb017c2e9909500ca01bc02e8e8e80df019400d841b018a) (ReplayFast.packedGroup 0 0x12e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37446 : (runProg 6 (evenMask 217) (s37446,get4 s37446 0) p37446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h54 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have good : Claims4 f s37446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4166 u50 50) u84 84),(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨(R u80 Z808 80),(R (R Z5268 u22 22) u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1765,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4554 u107 107),(R Z7747 u28 28),(R u76 Z178 76)⟩,⟨Z1107,(R (R (R Z5393 u53 53) u90 90) u117 117),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z6000,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3255,Z6833,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z418 65),Z4986,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨Z2256,(R Z6194 u28 28),Z2256,Z2256⟩,⟨Z3506,(R Z6995 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z628,(R (R (R Z5123 u53 53) u84 84) u117 117),Z628,Z628⟩,⟨Z1583,Z5646,Z1583,Z1583⟩,⟨Z2454,Z6424,Z2454,Z2454⟩,⟨Z3729,(R Z7267 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4280 u90 90) u107 107),Z7619,(R u65 Z23 65)⟩,⟨Z864,(R (R Z5292 u22 22) u50 50),Z864,Z864⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z6676 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4654,Z7770,(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5422 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z6036,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z6853,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1386,Z5549,Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z6238,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z7047,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5170 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1603,Z5680,Z1603,Z1603⟩,⟨(R u116 Z2589 116),Z6472,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3821,(R Z7358 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4346 u50 50),Z7674,(R u1 Z40 1)⟩,⟨Z938,(R Z5325 u90 90),Z938,Z938⟩,⟨Z1853,Z5845,Z1853,Z1853⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4720 u53 53) u117 117),Z7812,(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6084 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5052 u53 53) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5576 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6284,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,Z7139,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),(R Z5754 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2649 116),(R Z6516 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3862,Z7495,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,Z4442,Z7719,Z88⟩,⟨Z1023,(R (R (R Z5359 u53 53) u90 90) u117 117),Z1023,Z1023⟩,⟨(R u38 Z1928 38),Z5960,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z3120 u128 128),Z6799,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4935 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5490 u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,(R Z6132 u28 28),Z2197,Z2197⟩,⟨Z3443,Z6900,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5088 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u126 Z1542 126),Z5616,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z6380,Z2423,Z2423⟩,⟨Z3656,Z7221,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5234 u22 22),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1706,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1706,Z1706⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6560 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R Z4060 u90 90),Z7546,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R Z5275 u22 22),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1776,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1776,Z1776⟩,⟨(R u121 Z2950 121),(R Z6634 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4590 u107 107),(R Z7751 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5401 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3259 u128 128),(R Z6840 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4996 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5519,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,Z6206,Z2279,Z2279⟩,⟨Z3517,Z7010,Z3517,Z3517⟩⟩,⟨⟨Z637,(R (R Z5132 u50 50) u84 84),Z637,Z637⟩,⟨Z1588,(R Z5663 u107 107),Z1588,Z1588⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6432 u104 104),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3753,(R Z7283 u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4297 u53 53) u90 90) u117 117),(R Z7624 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5297 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5827 u50 50),Z1823,Z1823⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6688 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4668,(R Z7777 u104 104),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R (R Z5427 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z6048,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z6859,Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z5030 u50 50),Z493,Z493⟩,⟨Z1391,(R (R (R Z5555 u53 53) u107 107) u117 117),Z1391,Z1391⟩,⟨Z2325,Z6252,Z2325,Z2325⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z680 80),(R Z5176 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5686,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3830,Z7367,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4355 u53 53) u117 117),(R Z7691 u28 28),(R u1 Z45 1)⟩,⟨Z943,(R Z5339 u90 90),Z943,Z943⟩,⟨(R u116 Z1860 116),Z5852,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3055 121),(R Z6754 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4911 u84 84),(R Z7824 u104 104),(R u71 Z325 71)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5474 u107 107),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2171,Z6098,Z2171,Z2171⟩,⟨Z3388,Z6887,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5059 u22 22) u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1484,(R (R Z5583 u53 53) u117 117),Z1484,Z1484⟩,⟨(R u126 Z2390 126),Z6354,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3618,(R Z7153 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z723 7),(R Z5215 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5759 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6532,Z2658,Z2658⟩,⟨Z3868,Z7515,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4476,(R Z7733 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5375 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u38 Z1937 38),Z5968,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3198 126),(R Z6808 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4954,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z5497 u50 50),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨Z3451,Z6920,Z3451,Z3451⟩⟩,⟨⟨Z602,(R Z5097 u84 84),Z602,Z602⟩,⟨Z1554,(R Z5623 u107 107),Z1554,Z1554⟩,⟨Z2430,Z6390,Z2430,Z2430⟩,⟨Z3689,Z7242,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5240 u22 22),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1740,Z5782,Z1740,Z1740⟩,⟨(R Z2850 u56 56),Z6576,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4107 u53 53) u117 117),Z7556,(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4246 u22 22),Z7602,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5280 u22 22) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5809 u107 107),Z1788,Z1788⟩,⟨(R u121 Z2954 121),Z6650,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4608 u53 53) u107 107) u117 117),(R Z7756 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5406 u50 50) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6016,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z6844 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z450,Z5001,Z450,Z450⟩,⟨Z1372,Z5524,Z1372,Z1372⟩,⟨(R u76 Z2284 76),(R Z6214 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3524,Z7018,Z3524,Z3524⟩⟩,⟨⟨Z647,(R Z5150 u84 84),Z647,Z647⟩,⟨Z1592,Z5670,Z1592,Z1592⟩,⟨(R u80 Z2493 80),Z6446,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3759,Z7326,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u90 90),(R Z7648 u28 28),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R (R Z5302 u22 22) u50 50),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,(R (R Z5833 u53 53) u117 117),Z1831,Z1831⟩,⟨(R u57 Z3020 57),Z6722,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4679 u50 50) u53 53) u117 117),(R Z7787 u104 104),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5436,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6866,Z3353,Z3353⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5038 u53 53) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1427,(R Z5560 u50 50),Z1427,Z1427⟩,⟨Z2334,Z6262,Z2334,Z2334⟩,⟨Z3589,Z7122,Z3589,Z3589⟩⟩,⟨⟨Z684,(R (R Z5182 u50 50) u84 84),Z684,Z684⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5694 u50 50) u53 53) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z6496 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3839,(R Z7383 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4391,Z7698,(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z5345 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1876 38),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4917 u53 53) u84 84) u117 117),(R Z7845 u104 104),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R Z5479 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨Z3415,(R Z6891 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1496,Z5590,Z1496,Z1496⟩,⟨Z2402,(R Z6362 u28 28),Z2402,Z2402⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5223 u22 22),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5764 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),(R Z6542 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3882,(R Z7523 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4486,(R Z7737 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z5382 u90 90) u107 107),Z1070,Z1070⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R u126 Z3209 126),(R Z6813 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4964,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5502,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨Z3458,Z6965,Z3458,Z3458⟩⟩,⟨⟨Z609,(R Z5102 u84 84),Z609,Z609⟩,⟨Z1565,Z5631,Z1565,Z1565⟩,⟨Z2441,Z6404,Z2441,Z2441⟩,⟨Z3708,(R Z7253 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5245 u22 22),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1754,(R Z5789 u107 107),Z1754,Z1754⟩,⟨(R u120 Z2860 120),Z6586,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7572,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4268 u90 90),(R Z7613 u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5287 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5816 u107 107),Z1814,Z1814⟩,⟨(R u121 Z2958 121),Z6658,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z268 u22 22),Z4642,(R (R Z7762 u28 28) u104 104),(R Z268 u22 22)⟩,⟨Z1129,(R (R (R Z5413 u53 53) u90 90) u117 117),Z1129,Z1129⟩,⟨(R u38 Z2041 38),Z6028,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3322,Z6849,Z3322,Z3322⟩⟩,⟨⟨(R Z462 u12 12),Z5019,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,Z5530,Z1376,Z1376⟩,⟨(R Z2289 u107 107),Z6222,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3547,Z7026,Z3547,Z3547⟩⟩,⟨⟨Z652,(R (R Z5158 u84 84) u107 107),Z652,Z652⟩,⟨Z1598,(R Z5675 u107 107),Z1598,Z1598⟩,⟨(R u57 Z2522 57),(R Z6456 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3784,(R Z7354 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,Z7659,(R u1 Z36 1)⟩,⟨Z922,(R Z5312 u22 22),Z922,Z922⟩,⟨Z1846,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1846,Z1846⟩,⟨(R u57 Z3030 57),(R Z6726 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4715 u53 53) u117 117),Z7800,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5441,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6074,Z2145,Z2145⟩,⟨Z3372,Z6871,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),(R Z5045 u50 50),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1447,(R Z5566 u50 50),Z1447,Z1447⟩,⟨Z2344,(R Z6274 u104 104),Z2344,Z2344⟩,⟨Z3608,(R Z7131 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5189 u53 53) u84 84) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1640 80),(R (R Z5703 u53 53) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2643 116),Z6508,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3858,Z7392,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,Z7706,(R u65 Z69 65)⟩,⟨Z976,(R Z5353 u90 90),Z976,Z976⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5871 u53 53) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6773,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4927 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),Z5486,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5076 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1530 126),Z5597,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,Z6370,Z2412,Z2412⟩,⟨Z3649,Z7182,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5229 u22 22) u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R Z5770 u53 53) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6550 u28 28) u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z3903 u84 84),(R Z7527 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4500 u53 53) u117 117),(R Z7742 u28 28),(R Z163 u12 12)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6825,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4977,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5509,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,Z6182,Z2248,Z2248⟩,⟨Z3500,(R Z6987 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z5113 u84 84),Z620,Z620⟩,⟨Z1574,Z5636,Z1574,Z1574⟩,⟨(R Z2450 u107 107),(R Z6412 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3716,Z7259,Z3716,Z3716⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5251 u22 22),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1761 u102 102),(R Z5794 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6600,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4150 u84 84),Z7584,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4170 u84 84),(R (R Z7592 u28 28) u104 104),(R u1 Z4 1)⟩,⟨Z811,(R Z5269 u22 22),Z811,Z811⟩,⟨Z1766,(R Z5800 u107 107),Z1766,Z1766⟩,⟨(R u57 Z2947 57),Z6626,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4556 u107 107),(R Z7748 u28 28),(R Z190 u84 84)⟩,⟨Z1108,(R Z5395 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3256,(R Z6834 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4987 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z5515 u50 50),Z1358,Z1358⟩,⟨Z2259,(R Z6196 u28 28),Z2259,Z2259⟩,⟨Z3510,(R (R Z6996 u28 28) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z631,(R Z5125 u84 84),Z631,Z631⟩,⟨Z1584,(R (R Z5648 u53 53) u117 117),Z1584,Z1584⟩,⟨Z2459,Z6426,Z2459,Z2459⟩,⟨Z3733,Z7274,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4283 u90 90),Z7620,(R u65 Z25 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5293 u22 22),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1819,Z5822,Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R Z6678 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4659 u53 53) u117 117),(R Z7771 u104 104),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),Z5423,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,Z6856,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z481 76),(R Z5027 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1388,Z5550,Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z6240,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,Z7050,Z3568,Z3568⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5171 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1604,(R Z5681 u50 50),Z1604,Z1604⟩,⟨(R u116 Z2590 116),(R Z6476 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3823,(R Z7359 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4347 u50 50),Z7675,(R u1 Z41 1)⟩,⟨Z940,(R (R Z5331 u90 90) u107 107),Z940,Z940⟩,⟨(R u116 Z1854 116),Z5846,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z3045 121),Z6742,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4906 u84 84),(R Z7818 u104 104),(R u71 Z321 71)⟩,⟨Z1182,(R Z5467 u50 50),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z6086,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,Z6880,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5053 u53 53) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5577 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6292,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3614,(R Z7140 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5206 u22 22) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),(R (R Z5755 u50 50) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2651,Z6520,Z2651,Z2651⟩,⟨Z3863,Z7497,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4455 u53 53) u117 117),(R Z7723 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5361 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u54 (R u38 Z1930 38) 54),Z5962,(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6800,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4946 u50 50) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z5492,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨Z3445,Z6909,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z592 76),(R Z5092 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1546 126),(R Z5617 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,(R Z6382 u104 104),Z2425,Z2425⟩,⟨Z3663,(R Z7222 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z787 80),(R Z5235 u22 22),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1712,(R Z5777 u50 50),Z1712,Z1712⟩,⟨Z2825,(R Z6566 u28 28),Z2825,Z2825⟩,⟨Z4067,(R Z7547 u104 104),Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4184 u84 84),Z7597,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5277 u22 22) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,(R (R Z5805 u50 50) u107 107),Z1777,Z1777⟩,⟨(R u121 Z2951 121),(R Z6636 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4594 u107 107),(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z5402 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z6010 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3260 u128 128),(R Z6841 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4997,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5520,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),Z6208,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3519,(R Z7011 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z641,(R (R (R Z5134 u53 53) u84 84) u117 117),Z641,Z641⟩,⟨Z1589,Z5665,Z1589,Z1589⟩,⟨Z2481,Z6434,Z2481,Z2481⟩,⟨Z3754,Z7287,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4298 u53 53) u90 90) u117 117),Z7627,(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5298 u22 22) u50 50),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5828 u53 53) u117 117),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6700,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4670,Z7778,(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6050,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z6860,Z3341,Z3341⟩⟩,⟨⟨Z512,Z5034,Z512,Z512⟩,⟨Z1392,(R Z5557 u107 107),Z1392,Z1392⟩,⟨Z2326,(R Z6254 u28 28),Z2326,Z2326⟩,⟨Z3574,Z7099,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5178 u50 50) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5689 u53 53) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6490,Z2625,Z2625⟩,⟨Z3833,Z7371,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4356 u53 53) u117 117),(R (R Z7692 u28 28) u104 104),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5340 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1864 116),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z3057 121),Z6757,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4914 u84 84),Z7827,(R u71 Z326 71)⟩,⟨(R (R Z1206 u22 22) u56 56),(R (R Z5475 u50 50) u107 107),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2173,Z6100,Z2173,Z2173⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5063 u22 22) u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1487,Z5586,Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z6356,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3619,Z7154,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5216 u22 22) u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5760 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z6534 u28 28),Z2659,Z2659⟩,⟨Z3875,Z7516,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4478 u107 107),(R Z7734 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1050,(R (R (R Z5378 u53 53) u90 90) u117 117),Z1050,Z1050⟩,⟨(R u54 (R u38 Z1940 38) 54),Z5974,(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨(R u126 Z3199 126),Z6810,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4960 u50 50),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1276 121),(R Z5498 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z6150 u104 104),Z2210,Z2210⟩,⟨Z3452,Z6926,Z3452,Z3452⟩⟩,⟨⟨Z603,(R (R (R Z5098 u53 53) u84 84) u117 117),Z603,Z603⟩,⟨Z1557,Z5625,Z1557,Z1557⟩,⟨Z2431,Z6392,Z2431,Z2431⟩,⟨Z3691,(R Z7250 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5241 u22 22) u50 50),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1741,(R (R Z5784 u53 53) u117 117),Z1741,Z1741⟩,⟨(R Z2851 u53 53),Z6578,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z4114,(R Z7557 u104 104),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4255 u90 90),Z7605,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5810 u107 107),Z1790,Z1790⟩,⟨(R u121 Z2955 121),Z6652,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4614 u107 107),(R Z7758 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5407 u50 50) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2024 u104 104),Z6018,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z5012 u107 107),Z459,Z459⟩,⟨Z1373,Z5525,Z1373,Z1373⟩,⟨(R u76 Z2286 76),(R Z6216 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3525,Z7019,Z3525,Z3525⟩⟩,⟨⟨Z649,(R (R Z5151 u50 50) u84 84),Z649,Z649⟩,⟨Z1594,Z5671,Z1594,Z1594⟩,⟨(R (R Z2501 u104 104) u128 128),Z6448,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3760,Z7329,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4312 u90 90),(R Z7649 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5303 u22 22) u53 53) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5834 u53 53) u117 117),Z1833,Z1833⟩,⟨(R u57 Z3021 57),Z6723,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4680 u50 50) u53 53) u117 117),Z7791,(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5437 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6062 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z6868,Z3355,Z3355⟩⟩,⟨⟨(R Z518 u12 12),Z5041,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5562 u53 53) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,Z6266,Z2336,Z2336⟩,⟨Z3591,(R Z7123 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z687,(R Z5185 u84 84),Z687,Z687⟩,⟨(R u80 Z1635 80),(R Z5696 u50 50),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2637 u52 52),Z6500,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3840,Z7385,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4392,Z7699,(R u65 Z66 65)⟩,⟨Z969,(R (R Z5346 u50 50) u90 90),Z969,Z969⟩,⟨(R Z1897 u53 53),(R (R Z5864 u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6761,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4919 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),Z5481,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2185,Z6108,Z2185,Z2185⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5068 u22 22) u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1497,Z5591,Z1497,Z1497⟩,⟨Z2404,(R Z6364 u28 28),Z2404,Z2404⟩,⟨Z3644,(R Z7163 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5226 u22 22) u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1694 65),Z5766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6544 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3883,(R Z7524 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z141,(R Z4490 u50 50),(R Z7738 u28 28),Z141⟩,⟨(R Z1072 u117 117),(R (R Z5383 u90 90) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z5984,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6814,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4967,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1282 u90 90),(R (R Z5504 u53 53) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨Z3489,Z6968,Z3489,Z3489⟩⟩,⟨⟨Z612,(R Z5103 u84 84),Z612,Z612⟩,⟨Z1566,(R Z5632 u50 50),Z1566,Z1566⟩,⟨Z2443,Z6406,Z2443,Z2443⟩,⟨Z3710,(R Z7254 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u80 Z798 80),(R Z5248 u22 22),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1758,(R (R Z5790 u50 50) u107 107),Z1758,Z1758⟩,⟨Z2869,Z6588,Z2869,Z2869⟩,⟨(R Z4130 u84 84),(R Z7578 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4276 u90 90),Z7614,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z5817 u50 50),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,Z4646,(R Z7763 u28 28),Z287⟩,⟨(R u7 Z1132 7),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2043 38),Z6030,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3323,Z6850,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z467 76),(R Z5021 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1379,Z5531,Z1379,Z1379⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨Z3550,(R Z7027 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z657,(R (R (R Z5159 u50 50) u84 84) u107 107),Z657,Z657⟩,⟨Z1600,(R (R (R Z5676 u53 53) u107 107) u117 117),Z1600,Z1600⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,(R Z7355 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4334 u107 107),(R Z7662 u104 104),(R u1 Z37 1)⟩,⟨Z924,(R Z5315 u90 90),Z924,Z924⟩,⟨(R u116 Z1847 116),(R Z5841 u50 50),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3031 57),Z6727,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4716 u53 53) u117 117),Z7804,(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5442,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6076,Z2151,Z2151⟩,⟨Z3373,Z6873,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z525 76),(R Z5046 u50 50),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,(R (R Z5568 u53 53) u117 117),Z1461,Z1461⟩,⟨Z2345,(R Z6276 u104 104),Z2345,Z2345⟩,⟨Z3609,(R (R Z7132 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z696,(R Z5192 u84 84),Z696,Z696⟩,⟨Z1643,(R (R Z5704 u53 53) u117 117),Z1643,Z1643⟩,⟨(R u116 Z2645 116),Z6510,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3859,Z7396,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4419,(R Z7707 u104 104),(R u65 Z70 65)⟩,⟨Z982,(R Z5356 u90 90),Z982,Z982⟩,⟨(R Z1923 u117 117),Z5954,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z3105 116),(R Z6774 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z334,(R (R Z4931 u22 22) u50 50),Z334,Z334⟩,⟨(R Z1229 u84 84),Z5487,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2191,Z6122,Z2191,Z2191⟩,⟨Z3428,(R Z6896 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),Z5610,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z6374,Z2413,Z2413⟩,⟨Z3651,Z7185,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R Z5230 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6552 u28 28) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3915,(R Z7530 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z164,Z4506,(R (R Z7743 u28 28) u104 104),Z164⟩,⟨Z1103,(R (R Z5388 u90 90) u107 107),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6829 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4978,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5511,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6184,Z2250,Z2250⟩,⟨Z3501,(R Z6992 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z5114 u84 84),Z621,Z621⟩,⟨Z1578,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1578,Z1578⟩,⟨Z2451,Z6416,Z2451,Z2451⟩,⟨Z3719,Z7261,Z3719,Z3719⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1762,(R Z5795 u107 107),Z1762,Z1762⟩,⟨(R u57 Z2939 57),Z6602,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7588 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4174 u53 53) u84 84) u117 117),(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5271 u22 22) u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5801 u107 107),Z1771,Z1771⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6628,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z194,Z4564,(R (R Z7749 u28 28) u104 104),Z194⟩,⟨Z1110,(R Z5396 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z6004,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3257,Z6835,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),Z4989,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1360,Z5516,Z1360,Z1360⟩,⟨(R Z2264 u12 12),Z6200,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3512,(R Z6997 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z632,(R Z5128 u84 84),Z632,Z632⟩,⟨Z1585,(R (R Z5649 u53 53) u117 117),Z1585,Z1585⟩,⟨(R (R Z2475 u46 46) u64 64),Z6428,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3735,Z7275,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4284 u90 90),Z7622,(R u65 Z26 65)⟩,⟨Z897,(R (R (R Z5294 u22 22) u53 53) u117 117),Z897,Z897⟩,⟨Z1820,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1820,Z1820⟩,⟨(R u121 Z2964 121),(R Z6680 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4660 u53 53) u117 117),Z7772,(R Z297 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5425 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z6040,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3333,Z6857,Z3333,Z3333⟩⟩,⟨⟨Z484,(R Z5028 u107 107),Z484,Z484⟩,⟨Z1389,(R Z5551 u107 107),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),Z6244,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z7062,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5172 u50 50) u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1605,(R (R Z5683 u53 53) u117 117),Z1605,Z1605⟩,⟨(R u116 Z2602 116),Z6478,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3824,(R Z7361 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4353 u53 53) u117 117),Z7677,(R u1 Z43 1)⟩,⟨Z941,(R (R Z5334 u50 50) u90 90),Z941,Z941⟩,⟨(R u116 Z1858 116),(R (R Z5848 u53 53) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z3046 121),(R Z6743 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4907 u84 84),Z7819,(R u71 Z322 71)⟩,⟨Z1199,(R (R Z5469 u53 53) u117 117),Z1199,Z1199⟩,⟨Z2164,Z6090,Z2164,Z2164⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z576 76),Z5056,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1475,Z5580,Z1475,Z1475⟩,⟨(R u126 Z2384 126),Z6350,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5207 u22 22) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5756 u107 107),Z1659,Z1659⟩,⟨Z2655,Z6522,Z2655,Z2655⟩,⟨Z3864,Z7506,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4456 u53 53) u117 117),(R Z7724 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5362 u90 90),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u38 Z1931 38),Z5964,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6801 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R Z5494 u50 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2202,Z6138,Z2202,Z2202⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z596 76),(R Z5095 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1547 u90 90),(R Z5618 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2427,(R Z6384 u104 104),Z2427,Z2427⟩,⟨Z3670,Z7224,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5238 u22 22) u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u38 Z1717 38),(R Z5778 u50 50),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6568 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z4076,Z7548,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4199 u22 22),Z7599,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z5278 u22 22) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R (R Z5806 u50 50) u107 107),Z1779,Z1779⟩,⟨(R u121 Z2952 121),Z6638,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4596 u107 107),(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5403 u50 50) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),(R Z6012 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3261 u128 128),(R Z6842 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4998 u53 53) u117 117),Z436,Z436⟩,⟨Z1368,Z5522,Z1368,Z1368⟩,⟨Z2282,Z6210,Z2282,Z2282⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩,⟨⟨Z644,(R Z5136 u84 84),Z644,Z644⟩,⟨Z1590,(R Z5666 u50 50),Z1590,Z1590⟩,⟨(R u80 Z2484 80),Z6438,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3756,Z7314,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4299 u53 53) u90 90) u117 117),Z7637,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z5830,Z1827,Z1827⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R Z4674 u50 50),Z7779,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5430,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6052,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z6864 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z514 u12 12),(R Z5036 u50 50),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,(R Z5558 u107 107),Z1393,Z1393⟩,⟨Z2330,(R Z6256 u28 28),Z2330,Z2330⟩,⟨Z3575,Z7101,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5691,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2626,Z6492,Z2626,Z2626⟩,⟨Z3835,Z7377,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R Z7693 u28 28),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z5342 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u104 104),(R Z5856 u50 50),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z3059 121),Z6758,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4915 u50 50) u84 84),(R Z7833 u104 104),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5476 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1490,Z5588,Z1490,Z1490⟩,⟨(R Z2396 u102 102),Z6358,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3620,Z7155,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1680,Z5761,Z1680,Z1680⟩,⟨Z2665,(R Z6536 u28 28),Z2665,Z2665⟩,⟨Z3880,Z7518,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4482,(R Z7735 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z5380 u90 90),Z1051,Z1051⟩,⟨(R u54 (R u38 Z1943 38) 54),Z5976,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨(R u126 Z3205 126),Z6811,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4961,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5499 u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨Z3454,(R Z6961 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z605,(R Z5100 u84 84),Z605,Z605⟩,⟨Z1560,(R (R Z5628 u53 53) u117 117),Z1560,Z1560⟩,⟨Z2435,Z6398,Z2435,Z2435⟩,⟨Z3696,(R Z7251 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5242 u22 22),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1746,(R (R Z5785 u53 53) u117 117),Z1746,Z1746⟩,⟨(R u120 Z2856 120),Z6580,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z4116,Z7561,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4259 u90 90),(R Z7607 u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5284 u22 22) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1791,Z1791⟩,⟨(R u121 Z2956 121),(R Z6654 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4616 u107 107),(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5408 u53 53) u90 90) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u38 Z2031 38),Z6020,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3319,(R Z6847 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z460,Z5013,Z460,Z460⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨(R u76 Z2287 76),Z6218,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3545,(R Z7022 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z650,(R (R (R Z5153 u53 53) u84 84) u117 117),Z650,Z650⟩,⟨Z1595,(R Z5672 u107 107),Z1595,Z1595⟩,⟨Z2507,Z6452,Z2507,Z2507⟩,⟨Z3762,Z7337,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4315,(R Z7651 u28 28),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z5308 u22 22) u53 53) u117 117),Z917,Z917⟩,⟨Z1836,Z5837,Z1836,Z1836⟩,⟨(R u57 Z3022 57),Z6724,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4691 u50 50),(R Z7798 u104 104),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5438,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),Z6068,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,(R Z6869 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z5042 u50 50),Z519,Z519⟩,⟨(R u76 Z1439 76),Z5564,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2339,Z6268,Z2339,Z2339⟩,⟨Z3593,(R Z7129 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u80 Z689 80),(R Z5186 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1637,Z5700,Z1637,Z1637⟩,⟨(R Z2638 u52 52),Z6502,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3841,Z7387,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4405 u53 53) u117 117),(R Z7700 u104 104),(R u65 Z67 65)⟩,⟨Z971,(R Z5347 u90 90),Z971,Z971⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5865 u53 53) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6769 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4920 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R Z5482 u50 50),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1498,(R (R Z5594 u53 53) u117 117),Z1498,Z1498⟩,⟨Z2407,Z6366,Z2407,Z2407⟩,⟨Z3645,Z7167,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R Z5227 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5767,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6546 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3885,(R Z7525 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z160,Z4494,(R Z7740 u28 28),Z160⟩,⟨(R Z1073 u117 117),(R (R (R Z5384 u50 50) u90 90) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),Z5986,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3211,Z6822,Z3211,Z3211⟩⟩,⟨⟨Z387,(R Z4970 u107 107),Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5505 u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6178,Z2245,Z2245⟩,⟨Z3495,Z6976,Z3495,Z3495⟩⟩,⟨⟨Z615,(R Z5107 u84 84),Z615,Z615⟩,⟨Z1568,Z5633,Z1568,Z1568⟩,⟨(R Z2448 u107 107),Z6408,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3713,(R Z7256 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5249 u22 22) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1759 u102 102),(R Z5791 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2877 u117 117),Z6592,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z4131 u84 84),Z7581,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4278 u90 90) u107 107),Z7615,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5290 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),Z5818,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2960 121),Z6672,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,Z4648,(R Z7765 u28 28),Z290⟩,⟨(R u7 Z1135 7),Z5418,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),Z6032,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3324,(R Z6851 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5023 u50 50) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,Z5544,Z1381,Z1381⟩,⟨Z2310,Z6230,Z2310,Z2310⟩,⟨Z3563,Z7031,Z3563,Z3563⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5163 u84 84) u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1601,(R Z5678 u107 107),Z1601,Z1601⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3818,(R Z7356 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4339,Z7667,(R u1 Z38 1)⟩,⟨Z926,(R (R Z5321 u50 50) u90 90),Z926,Z926⟩,⟨Z1848,(R Z5842 u50 50),Z1848,Z1848⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4718 u53 53) u117 117),(R Z7808 u104 104),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5445 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6078,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R Z6874 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5047 u53 53) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1464,Z5570,Z1464,Z1464⟩,⟨Z2346,Z6278,Z2346,Z2346⟩,⟨Z3610,(R Z7134 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z703,(R (R Z5200 u22 22) u90 90),Z703,Z703⟩,⟨(R u80 Z1644 80),Z5707,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2646 116),Z6512,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3860,(R Z7491 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4420,Z7708,(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5357 u50 50) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1925 38),Z5956,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z3106 116),Z6775,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4932 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5488 u50 50),Z1235,Z1235⟩,⟨Z2194,Z6128,Z2194,Z2194⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u126 Z1536 126),(R (R Z5613 u53 53) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2415,Z6376,Z2415,Z2415⟩,⟨Z3653,Z7209,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5773,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2706 116),(R Z6554 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R Z3939 u107 107),Z7533,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4508,(R Z7744 u28 28),(R Z165 u12 12)⟩,⟨Z1104,(R (R Z5389 u90 90) u107 107),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z5996,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6831,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4979,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5512 u107 107),Z1341,Z1341⟩,⟨Z2253,Z6188,Z2253,Z2253⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z5119 u84 84),Z623,Z623⟩,⟨Z1579,(R Z5642 u50 50),Z1579,Z1579⟩,⟨(R Z2452 u107 107),Z6418,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3722,Z7262,Z3722,Z3722⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5256 u22 22),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1763 u102 102),(R (R Z5796 u50 50) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2940 57),Z6606,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4162 u84 84),(R Z7589 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4176 u53 53) u84 84) u117 117),(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R (R Z5802 u50 50) u107 107),Z1773,Z1773⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R Z7750 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R (R Z5399 u53 53) u90 90) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3258 u128 128),(R Z6839 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4995,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R Z5517 u53 53) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),Z6202,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3515,Z7003,Z3515,Z3515⟩⟩,⟨⟨Z635,(R (R Z5129 u84 84) u107 107),Z635,Z635⟩,⟨Z1586,Z5652,Z1586,Z1586⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6430 u104 104),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3737,(R Z7278 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R Z7623 u104 104),(R u65 Z27 65)⟩,⟨Z909,(R Z5296 u22 22),Z909,Z909⟩,⟨Z1822,(R Z5826 u50 50),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6686 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4666,Z7776,(R Z298 u102 102)⟩,⟨(R u7 Z1145 7),Z5426,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z6858 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z491 u90 90),Z5029,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R (R Z5553 u50 50) u107 107),Z1390,Z1390⟩,⟨Z2323,Z6248,Z2323,Z2323⟩,⟨Z3570,Z7089,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨(R Z2611 u118 118),Z6480,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3825,Z7364,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4354 u53 53) u117 117),(R Z7690 u28 28),(R u1 Z44 1)⟩,⟨Z942,(R (R (R Z5336 u53 53) u90 90) u117 117),Z942,Z942⟩,⟨Z1859,(R (R Z5849 u53 53) u117 117),Z1859,Z1859⟩,⟨(R u121 Z3048 121),Z6744,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4909 u84 84),(R Z7823 u104 104),(R u71 Z324 71)⟩,⟨(R Z1203 u22 22),Z5471,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2167,Z6092,Z2167,Z2167⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5058 u22 22) u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1476,(R (R Z5582 u53 53) u117 117),Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6352,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,(R Z7147 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),(R Z5214 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6524,Z2656,Z2656⟩,⟨Z3866,(R Z7512 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4474,Z7727,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5373 u90 90) u107 107),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u54 (R u38 Z1936 38) 54),Z5966,(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6802,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4953,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6142,Z2207,Z2207⟩,⟨Z3447,(R Z6912 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R Z5096 u50 50) u84 84),Z599,Z599⟩,⟨Z1553,(R (R (R Z5621 u53 53) u107 107) u117 117),Z1553,Z1553⟩,⟨Z2429,Z6386,Z2429,Z2429⟩,⟨Z3672,Z7232,Z3672,Z3672⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5239 u22 22),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u38 Z1723 38),(R (R Z5779 u53 53) u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6572,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨(R Z4086 u107 107),(R Z7552 u104 104),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7600 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1787,Z1787⟩,⟨(R u121 Z2953 121),Z6644,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4602 u107 107),(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),Z6014,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3263,(R (R Z6843 u28 28) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z440,Z5000,Z440,Z440⟩,⟨Z1369,(R Z5523 u107 107),Z1369,Z1369⟩,⟨(R u76 Z2283 76),Z6212,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3522,Z7016,Z3522,Z3522⟩⟩,⟨⟨Z646,(R (R Z5148 u84 84) u107 107),Z646,Z646⟩,⟨Z1591,(R (R Z5668 u53 53) u117 117),Z1591,Z1591⟩,⟨(R u80 Z2487 80),Z6440,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3757,(R Z7322 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4300 u53 53) u90 90) u117 117),(R Z7646 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5301 u22 22) u50 50),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,Z5831,Z1829,Z1829⟩,⟨(R u57 Z3019 57),Z6713,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4678 u50 50) u53 53) u117 117),(R Z7782 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩,⟨⟨(R Z515 u12 12),Z5037,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1426 76),Z5559,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2332,Z6260,Z2332,Z2332⟩,⟨Z3579,Z7112,Z3579,Z3579⟩⟩,⟨⟨Z683,(R (R Z5181 u50 50) u84 84),Z683,Z683⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5692,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2632,(R Z6494 u28 28),Z2632,Z2632⟩,⟨Z3837,Z7380,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4383,Z7697,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z5344 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1871,Z1871⟩,⟨(R Z3069 u107 107),(R Z6759 u104 104),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4916 u84 84),(R Z7843 u104 104),(R u71 Z328 71)⟩,⟨(R (R Z1208 u22 22) u56 56),(R (R (R Z5477 u53 53) u107 107) u117 117),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5066 u22 22) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1495,(R Z5589 u107 107),Z1495,Z1495⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3627,(R Z7158 u104 104),Z3627,Z3627⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5220 u22 22),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5762 u50 50),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6538 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3881,(R Z7522 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4484,(R (R Z7736 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5381 u90 90),Z1054,Z1054⟩,⟨(R (R u38 Z1946 38) u46 46),Z5978,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u126 Z3206 126),Z6812,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4962 u53 53) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1279 121),Z5501,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨Z3456,Z6962,Z3456,Z3456⟩⟩,⟨⟨Z606,(R Z5101 u84 84),Z606,Z606⟩,⟨Z1564,Z5630,Z1564,Z1564⟩,⟨Z2437,Z6400,Z2437,Z2437⟩,⟨Z3707,(R (R Z7252 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1752,Z5788,Z1752,Z1752⟩,⟨(R u120 Z2859 120),(R Z6584 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7568 u28 28),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4260 u90 90),Z7608,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5286 u22 22) u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5813 u53 53) u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2957 121),(R Z6656 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R Z4618 u107 107),(R (R Z7760 u28 28) u104 104),Z247⟩,⟨(R Z1128 u118 118),(R Z5411 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2035,Z6026,Z2035,Z2035⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5017 u53 53) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1375,(R (R Z5528 u53 53) u117 117),Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z6220,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3546,Z7023,Z3546,Z3546⟩⟩,⟨⟨Z651,(R Z5155 u84 84),Z651,Z651⟩,⟨Z1597,(R Z5673 u107 107),Z1597,Z1597⟩,⟨(R u57 Z2521 57),(R Z6454 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3763,Z7347,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4319,Z7654,Z35⟩,⟨Z921,(R (R (R Z5309 u22 22) u53 53) u117 117),Z921,Z921⟩,⟨(R Z1839 u52 52),(R Z5838 u50 50),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3029 57),Z6725,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4695 u53 53) u117 117),Z7799,(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5439 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3359,Z6870,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5565,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨Z3596,(R Z7130 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1638 80),Z5701,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2642 116),Z6506,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3854,(R Z7388 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u53 53) u117 117),Z7702,(R u65 Z68 65)⟩,⟨Z973,(R (R (R Z5348 u53 53) u90 90) u117 117),Z973,Z973⟩,⟨(R (R Z1921 u102 102) u117 117),Z5868,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6772,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4922 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R Z5484 u53 53) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5071 u22 22) u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1499,Z5596,Z1499,Z1499⟩,⟨Z2408,Z6368,Z2408,Z2408⟩,⟨Z3647,Z7179,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R Z5228 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5768 u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2700 116),(R Z6548 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3886,(R (R Z7526 u28 28) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4498 u53 53) u117 117),(R Z7741 u28 28),(R Z162 u12 12)⟩,⟨(R Z1074 u117 117),(R (R Z5385 u90 90) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),Z5988,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3231,Z6823,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4975 u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5508,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2247,Z6180,Z2247,Z2247⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩,⟨⟨Z618,(R (R (R Z5111 u53 53) u84 84) u117 117),Z618,Z618⟩,⟨Z1569,(R (R Z5634 u53 53) u117 117),Z1569,Z1569⟩,⟨(R Z2449 u107 107),(R Z6410 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3715,Z7258,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z800 80),(R Z5250 u22 22),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1760 u102 102),(R (R (R Z5792 u53 53) u107 107) u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6598,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4142 u84 84),Z7582,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4279 u90 90) u107 107),(R Z7618 u104 104),(R u65 Z22 65)⟩,⟨Z859,(R Z5291 u22 22),Z859,Z859⟩,⟨(R Z1817 u107 107),(R (R Z5819 u53 53) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2961 121),(R Z6674 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4650 u50 50),Z7769,Z294⟩,⟨(R u7 Z1137 7),Z5419,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨Z3325,Z6852,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z477 76),(R Z5024 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,(R (R Z5547 u53 53) u117 117),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6232,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z7035,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5168 u53 53) u84 84) u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1602,(R Z5679 u107 107),Z1602,Z1602⟩,⟨(R Z2556 u117 117),Z6468,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3820,(R (R Z7357 u28 28) u104 104),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4342,(R Z7673 u104 104),(R u1 Z39 1)⟩,⟨Z935,(R (R (R Z5323 u53 53) u90 90) u117 117),Z935,Z935⟩,⟨(R u116 Z1852 116),(R (R Z5843 u53 53) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3033 57),Z6739,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4719 u53 53) u117 117),(R Z7809 u104 104),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5450 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6082 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3378,(R Z6875 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5050,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5573 u50 50) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨Z3611,Z7138,Z3611,Z3611⟩⟩,⟨⟨Z705,(R (R (R Z5202 u22 22) u50 50) u90 90),Z705,Z705⟩,⟨(R u80 Z1646 80),(R Z5753 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2648 116),(R Z6514 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3861,Z7494,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z87,(R Z4434 u107 107),Z7712,Z87⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5358 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u54 (R u38 Z1927 38) 54),Z5958,(R u54 (R u38 Z1927 38) 54),(R u54 (R u38 Z1927 38) 54)⟩,⟨(R u116 Z3117 116),(R Z6796 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z5489,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z6130 u28 28),Z2196,Z2196⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5086 u84 84) u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,Z6378,Z2417,Z2417⟩,⟨Z3654,(R Z7217 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z751 71),(R Z5233 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5774 u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6558 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R Z4050 u84 84),Z7540,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4510,(R Z7745 u28 28),(R Z166 u12 12)⟩,⟨Z1105,(R (R Z5391 u50 50) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3254,Z6832,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R Z4985 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,Z5513,Z1353,Z1353⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3505,(R Z6994 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z625,(R (R Z5121 u50 50) u84 84),Z625,Z625⟩,⟨Z1580,(R (R Z5643 u53 53) u117 117),Z1580,Z1580⟩,⟨(R Z2453 u107 107),Z6422,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3725,Z7266,Z3725,Z3725⟩⟩,⟨⟨(R u80 Z804 80),(R Z5257 u22 22),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1764 u102 102),(R Z5797 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2941 57),(R Z6610 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4165 u50 50) u84 84),(R Z7590 u28 28),(R (R Z4165 u50 50) u84 84),(R (R Z4165 u50 50) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37446 ok37446)
