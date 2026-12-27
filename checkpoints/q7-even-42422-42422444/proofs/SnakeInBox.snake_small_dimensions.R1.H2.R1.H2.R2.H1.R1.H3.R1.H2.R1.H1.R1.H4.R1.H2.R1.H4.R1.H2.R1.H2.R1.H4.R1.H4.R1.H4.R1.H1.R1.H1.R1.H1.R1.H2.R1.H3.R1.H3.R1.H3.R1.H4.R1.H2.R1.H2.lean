import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s37281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 720660609754202138) (lf 90117)) (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 123152416637004) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 6272523563778688778248) (lf 7047274569) (lf 7047274569))) (node (node (lf 106507) (lf 1008889888743620632) (lf 8781442902787499622436) (lf 106507)) (node (lf 11068532859376786292772) (lf 6863008545114027376684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544200349672429617172) (lf 1144050653250650218) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1859795) (lf 7969741112153366380552) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 981886979388424203) (lf 8191246189211708604484) (lf 7748434236364146507923)) (node (lf 12416639127) (lf 9371783759039157452854) (lf 12416639127) (lf 12416639127)) (node (lf 136904298930377) (lf 1130525562193559572) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847))) (node (node (lf 7969822190145161576596) (lf 1117009263874179083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 1130500274633703462) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 6272613642368306118676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3473779) (lf 7453277323980437848090) (lf 1597575)) (node (lf 1026915284114751620) (lf 8043618169236979400728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 9150566961834990714964) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 7453151213295266594824) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 900814492802809900) (lf 882806693175001126) (lf 253969)) (node (lf 3288719399) (lf 9371783753541599313964) (lf 3288719399) (lf 3288719399)) (node (lf 14967054535) (lf 134702523547656) (lf 14967054535) (lf 14967054535)) (node (lf 2040055) (lf 792708308187611144) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 109960491532360) (lf 1237015) (lf 1237015)) (node (lf 1414197357163462682) (lf 1144014369366573110) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 121510733373595) (lf 1130534358420930582) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 7453223273088327909388) (lf 3244301) (lf 3244301))) (node (node (lf 2214813717) (lf 1117012563684425818) (lf 2214813717) (lf 2214813717)) (node (lf 97926681115941660810297348) (lf 981894675969966152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 1103500667370799146) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 738671709728833556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 6494001599448057430048) (lf 9463472261)) (node (lf 2617548809) (lf 954846689524023320) (lf 2617548809) (lf 2617548809)) (node (lf 1958095) (lf 9372062998708729348180) (lf 1958095) (lf 1958095)) (node (lf 16040911055) (lf 6125012661583527231496) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 7969786166841337839658) (lf 1695903)) (node (lf 1369121227842879504) (lf 1116987273641558060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108007568218308758) (lf 1130488178260787212) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1121531563521802424) (lf 8191246156226359771144) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 1117002668079775816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499311) (lf 1008906379203444790) (lf 1499311) (lf 1499311)) (node (lf 6241820749) (lf 1130496975696117792) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 792710507210866700) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 1035953265466703883) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 8486484168583169130568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260036) (lf 134703329247300) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391829) (lf 7453376399873705295892) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 819738704393715736) (lf 972865487422292000) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 9371927857734559154200) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 6125057697579801018376) (lf 811091) (lf 811091))) (node (node (lf 1187977) (lf 1008906381418037302) (lf 1071953475720249392) (lf 1187977)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 137998105378828) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 7231790286609372577804) (lf 2007277) (lf 2007277))) (node (node (lf 119307817394327) (lf 136347495530507) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515697) (lf 8486403096093294919738) (lf 1515697) (lf 1515697)) (node (lf 17114603743) (lf 1130500274499485732) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 8191029990041315360788) (lf 3244331) (lf 3244331))) (node (node (lf 10625756950164884619280) (lf 1144040757645852683) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259986953) (lf 1117002666804592712) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 1130534361642156102) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 828753600967917590) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 7305649328194964455450) (lf 548875)) (node (lf 12013887651) (lf 9371720692151699734552) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 125351439925324) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032777) (lf 7969624018563054534664) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155211) (lf 1035911484024225803) (lf 101166076461092) (lf 1155211)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 6494019600652427411464) (lf 2040053) (lf 2040053))) (node (node (lf 5704458261) (lf 1035930175722176523) (lf 972885278631592004) (lf 5704458261)) (node (lf 12282388631) (lf 8265042165009354391606) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 1130488178931875862) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 6125039685380314759180) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1144030862913814612) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 8412724206189379584058) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 1130511269750145062) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 7305631310497920057364) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3408249) (lf 972878684917268506) (lf 1335443)) (node (lf 1368103) (lf 837753100688637976) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1008922871877861460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 5682272789415183171592) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 954857688331354156) (lf 999900283486847014) (lf 1187979)) (node (lf 7449468967) (lf 8265042159511796252716) (lf 7449468967) (lf 7449468967)) (node (lf 16577667223) (lf 1103490769484300296) (lf 16577667223) (lf 16577667223)) (node (lf 17114783927) (lf 909828288926007304) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256632915856673923078) (lf 954873081494143048) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 103916399583387) (lf 8486457137089800208438) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 1130494776270176282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 6272640659568023879692) (lf 3244303) (lf 3244303))) (node (node (lf 2214764557) (lf 1035951068658057312) (lf 2214764557) (lf 2214764557)) (node (lf 125908377215173) (lf 109958276939848) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 134702523875376) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7969741118750436147220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7969741125347505913888) (lf 10000375941)) (node (lf 7046750217) (lf 1116976278525280280) (lf 7046750217) (lf 7046750217)) (node (lf 14966972615) (lf 9371954915616207143002) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 7305604282303086018568) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 7969876238833885413418) (lf 1140957193)) (node (lf 1450157) (lf 8486457131592242069548) (lf 1450157) (lf 1450157)) (node (lf 53332287332377) (lf 1130493675819008012) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007723) (lf 909801898499457032) (lf 1007723) (lf 1007723))) (node (node (lf 48929945346057) (lf 116557561364556) (lf 48929945346057) (lf 48929945346057)) (node (lf 2089119) (lf 9371972910223507357750) (lf 2089119) (lf 2089119)) (node (lf 14832853205) (lf 138001058627616) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 882782499758440460) (lf 3490077) (lf 3490077))) (node (node (lf 1319071) (lf 1117018060974129252) (lf 1319071) (lf 1319071)) (node (lf 13490512067) (lf 8412724213885960978504) (lf 13490512067) (lf 13490512067)) (node (lf 1099008066820014244) (lf 134704671424600) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539285) (lf 7969903248337021779988) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 900803497418096664) (lf 7453232293481722200100) (lf 1122313)) (node (lf 783720904639398026) (lf 9150593950447406153752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1117015860944126048) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 7231862342004387381256) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 909835988728627270) (lf 1204243)) (node (lf 837769598262853778) (lf 1035922479409578028) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272265) (lf 1130491477332590612) (lf 15101272265) (lf 15101272265)) (node (lf 1941693) (lf 8191020978444014092300) (lf 1941693) (lf 1941693))) (node (node (lf 88520954912905) (lf 1008922873824018516) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685090977) (lf 954865381221695546) (lf 12685090977) (lf 12685090977)) (node (lf 17114587355) (lf 1130511269615927332) (lf 17114587355) (lf 17114587355)) (node (lf 3440941) (lf 6125012668180596998164) (lf 3440941) (lf 3440941))) (node (node (lf 15100813465) (lf 136348770959466) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745161) (lf 1008922871206674508) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189808295) (lf 1130534361910591562) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 972878684648833046) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 7305658335394219212826) (lf 1106053)) (node (lf 368677) (lf 7822239225953552613400) (lf 368677) (lf 368677)) (node (lf 99740291233317385788735498) (lf 1117019159478976588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 5903624711100845686792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 1116976278524854283) (lf 1071946878650482724) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9150404810258172526636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 1130491476527284232) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 7453250292487068925960) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 102263910383674) (lf 972886378143219782) (lf 117108257235091)) (node (lf 12416639129) (lf 9150485880549023481910) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961290) (lf 1130496975025029142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795))) (node (node (lf 6107389979) (lf 1026940568519524363) (lf 6107389979) (lf 6107389979)) (node (lf 55531042021443) (lf 9371954898024021098554) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101272225) (lf 1130525563401519142) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 720657311219318804) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3506553) (lf 891797395594592282) (lf 872488965)) (node (lf 127005875298467) (lf 7822320290746845429784) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1026937270387376212) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 828744803935240200) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 7453376409769309945894) (lf 1695889)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 14966907031) (lf 1130522262853320712) (lf 14966907031) (lf 14966907031)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 1008916277022687304) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224218816401005428890) (lf 8265123229802647207990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 138001058578458) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7453232280287582666764) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873855795212) (lf 123154631311456) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1026937276696404162) (lf 8265096218100487585864) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13134568226422340206660) (lf 1130512369932877872) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244363) (lf 7453277320681902964756) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 7453277327278972731424) (lf 13221666949)) (node (lf 7046832137) (lf 8412670144302153367576) (lf 7046832137) (lf 7046832137)) (node (lf 1695945) (lf 9371972930014716657754) (lf 1695945) (lf 1695945)) (node (lf 15973843120) (lf 6125039683181291503624) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288473609) (lf 100064886882358) (lf 891813893100847152) (lf 3288473609)) (node (lf 450611) (lf 8265123224305089069100) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 1103478675124649996) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233353) (lf 123154631229516) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114292399) (lf 1116992771199942710) (lf 17114292399) (lf 17114292399)) (node (lf 69825498701915) (lf 1130525562998865952) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 909804097522712588) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 1144039658134208523) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 9371954905720602493000) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 16845832296) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 999880488116797460) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760533807327459983364) (lf 954846692946640920) (lf 6494019616045590200356) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 9150611964845915668504) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 9150621013826612281444) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 738665112659066888) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1116992772206690358) (lf 1071965575314260038) (lf 10134659219)) (node (lf 169328146415636) (lf 1144008871808679980) (lf 169328146415636) (lf 169328146415636)) (node (lf 14564270233) (lf 1103478675661520916) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529118) (lf 675616916899020812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307280490633) (lf 1026937272601968724) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 102261695545402) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 1103500666968145956) (lf 17114587295) (lf 17114587295)) (node (lf 3178801) (lf 7231817312605183361044) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 1144050653250650123) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1117009263874179148) (lf 14564270279) (lf 14564270279)) (node (lf 1108012517094375590) (lf 1130534363252768862) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539297) (lf 6051252716781923729434) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7453250302382673575962) (lf 1597573)) (node (lf 125905692565667) (lf 9371765728147973521432) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860392116362) (lf 1144050653250650188) (lf 119860392116362) (lf 119860392116362)) (node (lf 109412288167125515646877738) (lf 6493920521460625080328) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774698310208405636) (lf 819749693805658123) (lf 828759099599880230) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 8264979109117012951084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 7231916385199915925512) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558434312338) (lf 1144016568389681163) (lf 116558434312338) (lf 116558434312338)) (node (lf 136351858475160) (lf 1008906378532192310) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610379350227) (lf 1130514567211335702) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 6125057699778824273932) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1035947770391609434) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042086981) (lf 1116994970223198266) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103478677137915946) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 828752501322055700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 972862188887408666) (lf 4630618117)) (node (lf 1035927981061849222) (lf 8486403077401597247512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 9150621005030519259220) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 7969669054559328321544) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 909818391173873702) (lf 1302663)) (node (lf 1433767) (lf 1008900880974053420) (lf 1433767) (lf 1433767)) (node (lf 999917878626533526) (lf 1130534357481406472) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 206716307161176) (lf 882780300735184904) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12282224791) (lf 1035937874786959432) (lf 12282224791) (lf 12282224791)) (node (lf 1532087) (lf 9150566945342316298294) (lf 1532087) (lf 1532087)) (node (lf 761947) (lf 137999044902938) (lf 761947) (lf 761947)) (node (lf 3326231) (lf 7969759128750899150860) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 1144037459715145824) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 9150539933640156676168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134568226422339960868) (lf 1130525564072607792) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457357) (lf 972878684514615316) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 972878685319921696) (lf 73735)) (node (lf 32438613270563) (lf 9371900836136794882072) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646737) (lf 1144034160576118874) (lf 1646737) (lf 1646737)) (node (lf 974899) (lf 7305631303900850290696) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 981884780365135883) (lf 7969885249331675054128) (lf 11879456909)) (node (lf 3959873587) (lf 8412724198492798189612) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987481672) (lf 1130512367516958732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 208915397443676) (lf 6124985642184786214924) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 101715094462613) (lf 126450682920971) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144016572148727966) (lf 7822320309438543102010) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 15101321435) (lf 1130494776941264932) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 6124994653782087483412) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 1117019160485757030) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 9371972920119112007752) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 134703328591940) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 828750302432985110) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 981868287690473483) (lf 765702103586127908) (lf 900799099506311300)) (node (lf 59926403964965) (lf 9371981900930087698456) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 9372063007504822370404) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 102263910137914) (lf 118759604682840) (lf 10403111059)) (node (lf 1396180759362289686) (lf 7822257256844736544822) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123709622493337) (lf 1103489670777962516) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114718431) (lf 6493947545257412608012) (lf 17114718431) (lf 17114718431))) (node (node (lf 119309428072601) (lf 116557293109332) (lf 119309428072601) (lf 119309428072601)) (node (lf 13356277955) (lf 8412670162993851039802) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348696) (lf 137999715991588) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 693635713455046676) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 7379472332187444281368) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 1035947767908483148) (lf 13490495625) (lf 13490495625)) (node (lf 57731273498697) (lf 5682227753418909384712) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 7231844337501482516506) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 6272631660065350516762) (lf 155653)) (node (lf 11476983971) (lf 8412490000317058220056) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 1117015860944044108) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 6493884492663606050824) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 221195) (lf 1026904286984699928) (lf 882806693040783396) (lf 221195)) (node (lf 11068532857727317475340) (lf 7379517379178834346028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237843) (lf 1103458883646619656) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 8191102041038283653128) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 981886982677020730) (lf 891820485338775620) (lf 1220629)) (node (lf 16577405111) (lf 900819986133090358) (lf 16577405111) (lf 16577405111)) (node (lf 136904298930329) (lf 134700107366420) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227907) (lf 7969687071156861091852) (lf 3227907) (lf 3227907))) (node (node (lf 7969822186296669536392) (lf 1117009265149542484) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14161600707) (lf 981886980462428218) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 134702523793446) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359031) (lf 6493974571253223391252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3506547) (lf 882806692369694746) (lf 1204363)) (node (lf 125355399856260) (lf 8264979098121896673304) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153092) (lf 9371927890719907987540) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742765) (lf 7969660047360073564168) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 94563100622859) (lf 891813892429758502) (lf 385041)) (node (lf 7449485359) (lf 900814488574951468) (lf 7449485359) (lf 7449485359)) (node (lf 14967054487) (lf 138001058430984) (lf 14967054487) (lf 14967054487)) (node (lf 16712130743) (lf 8781442887394336833544) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 954873077803057159) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414197357163397146) (lf 8043735279319965663286) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122610245066907) (lf 1103469879971020826) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7969732107153134878732) (lf 3326221) (lf 3326221))) (node (node (lf 2214813709) (lf 1144034161180262490) (lf 2214813709) (lf 2214813709)) (node (lf 117111478853827) (lf 1008916274136842312) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1130525563669954602) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 828753601639006240) (lf 10000343173)) (node (lf 7046750245) (lf 981868287690899480) (lf 7046750245) (lf 7046750245)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 6272586614173472079880) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 792726999885283370) (lf 1695919)) (node (lf 11879702701) (lf 1144008871808434220) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1130491476795719692) (lf 1777753) (lf 1777753)) (node (lf 136905573990584) (lf 891787499989942280) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945346069) (lf 1144024265575612488) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499295) (lf 9150593966940080570422) (lf 1499295) (lf 1499295)) (node (lf 761941) (lf 1103478676466827296) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 909828289194442764) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 12027736542807803314182) (lf 981894677043822664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099008066820260004) (lf 134703463465030) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424597) (lf 7969885233938512265236) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 837753102634795032) (lf 6272640672762163413028) (lf 1237127)) (node (lf 102816082665643) (lf 8412724187497681911832) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586579) (lf 9371972933313251541088) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1026920779659116598) (lf 891820490707484740) (lf 11879587985)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 1130534357749841932) (lf 14564368585) (lf 14564368585)) (node (lf 2007261) (lf 7305577262904345001996) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462601) (lf 136348770959436) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515681) (lf 900822187169611834) (lf 1515681) (lf 1515681)) (node (lf 15101321375) (lf 134702523777060) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 675621314945531924) (lf 3326251) (lf 3326251))) (node (node (lf 10805829785) (lf 1144040758518464614) (lf 10805829785) (lf 10805829785)) (node (lf 57730333745221) (lf 1144024264971468872) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941383) (lf 1130522267282505802) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 7453232285785140805654) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7453223280784909303834) (lf 548883)) (node (lf 15235113123) (lf 6863008534118911098904) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1117018059967332428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 630578721601978376) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1269899) (lf 83569997447179) (lf 7969876235535350530084) (lf 1269899)) (node (lf 95119232770189) (lf 8264961094718503436332) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 1103464381204840456) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007269) (lf 828755799051681800) (lf 2007269) (lf 2007269))) (node (node (lf 5704458261) (lf 1035930178205564986) (lf 8781623064364780814404) (lf 5704458261)) (node (lf 100617327796375) (lf 8412616117599299239990) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 1130491477466808342) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 6272613637970259607564) (lf 3326211) (lf 3326211))) (node (node (lf 6107160603) (lf 1008926172358901850) (lf 6107160603) (lf 6107160603)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 1130512369261789222) (lf 15101305049) (lf 15101305049)) (node (lf 3359035) (lf 7453205263087864905748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3424633) (lf 101165405372442) (lf 1597587)) (node (lf 3691307043) (lf 9150422813661565763608) (lf 3691307043) (lf 3691307043)) (node (lf 12249124504285601103884) (lf 9150593983432754987092) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429720636300764741676) (lf 5903633718300100444168) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187975) (lf 981879286095626284) (lf 101166210678822) (lf 1187975)) (node (lf 11879702699) (lf 8412616112101741101100) (lf 11879702699) (lf 11879702699)) (node (lf 14967005383) (lf 1130512367248523272) (lf 14967005383) (lf 14967005383)) (node (lf 2023655) (lf 972878683709308936) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856606773254) (lf 981894678989979720) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824107) (lf 954863183674900534) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029609626) (lf 1103475377529241626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 6494001588452941152268) (lf 3260687) (lf 3260687))) (node (node (lf 6241394701) (lf 1035951066443415563) (lf 6241394701) (lf 6241394701)) (node (lf 117111478853765) (lf 1117002666804346952) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930430971941) (lf 138001058758704) (lf 59930430971941) (lf 59930430971941)) (node (lf 3342663) (lf 747678908983590932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 747685506053357600) (lf 11074117765)) (node (lf 3288637449) (lf 1143997876692156440) (lf 3288637449) (lf 3288637449)) (node (lf 16040714439) (lf 8486529214475047567450) (lf 16040714439) (lf 16040714439)) (node (lf 1958125) (lf 7453178234893030866952) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 900819990092513334) (lf 909820590197129258) (lf 2214731789)) (node (lf 11879686289) (lf 954857686116761644) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 1130494775330652172) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007707) (lf 972852293282758664) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 119856096297036) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550856879) (lf 1035927976967716918) (lf 12550856879) (lf 12550856879)) (node (lf 15101305045) (lf 1130512368859136032) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7453376395475658784780) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 1117018059967332363) (lf 14966595743) (lf 14966595743)) (node (lf 13893181639) (lf 8486511190180933402696) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 138003206307928) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 909808495569223700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 40133852209157) (lf 900803497686532120) (lf 7969741127546529169444) (lf 40133852209157)) (node (lf 837765199746654346) (lf 9371954879332323426328) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916691) (lf 1144037459111002208) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 7305649318299359805448) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 100064618692662) (lf 972886383511928902) (lf 1543675923)) (node (lf 3422855189) (lf 9150620983040286703660) (lf 3422855189) (lf 3422855189)) (node (lf 16711950553) (lf 1103472078591655956) (lf 16711950553) (lf 16711950553)) (node (lf 1810621) (lf 666609717644263436) (lf 1810621) (lf 1810621))) (node (node (lf 101715631349909) (lf 1008922874092453972) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685025441) (lf 981886979388571706) (lf 12685025441) (lf 12685025441)) (node (lf 14967070879) (lf 1103490771363348516) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 6272586620770541846548) (lf 3457325) (lf 3457325))) (node (node (lf 1008894837821472912) (lf 139646433312779) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 1026937269984591948) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846534) (lf 134704670769240) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440993) (lf 101165136936982) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7453232287984164061210) (lf 1138821)) (node (lf 6778363941) (lf 8043600154838469885976) (lf 6778363941) (lf 6778363941)) (node (lf 981897982089117834) (lf 1144040757645852748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133265261609034) (lf 6051198663690790535176) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5167751181) (lf 1116976279800709144) (lf 6494019617145101828134) (lf 5167751181)) (node (lf 8707709976289488486564) (lf 9371765739143089799212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 1103472077786349576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147495) (lf 7969759126551875895304) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235077) (lf 1116994971229945914) (lf 972888577166475338) (lf 117108257235077)) (node (lf 16711622839) (lf 9371846809433940754486) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1130500273559961622) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 1026940571136852058) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1026922976736215098) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 134701315325990) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506491) (lf 8781370836397368541204) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 8191264180520473935898) (lf 1409359877)) (node (lf 127005875364007) (lf 8043681219631762702360) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 9150611997831264501844) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7231799291609604079624) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 7969885243834116915238) (lf 1302667)) (node (lf 11745452199) (lf 9371846803936382615596) (lf 11745452199) (lf 11745452199)) (node (lf 16577716375) (lf 1130525561388253192) (lf 16577716375) (lf 16577716375)) (node (lf 66528440295513) (lf 7305793433487435923464) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10671562903) (lf 1026930675532202056) (lf 10671562903) (lf 10671562903)) (node (lf 1548475) (lf 8412697182392592056374) (lf 1548475) (lf 1548475)) (node (lf 6510321755) (lf 1130512368456482842) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 747674510937079820) (lf 3211543) (lf 3211543))) (node (node (lf 1279072873453092876) (lf 1117015861950873696) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 954873085387358340) (lf 8412670170690432434248) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134568226422340206628) (lf 1130514568956166192) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342667) (lf 7969786154746709934100) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 83571943604235) (lf 792721502327144480) (lf 13221798021)) (node (lf 1333122667527847972) (lf 8486457120597125791768) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1843407) (lf 9150621008329054142554) (lf 1843407) (lf 1843407)) (node (lf 1007735) (lf 6272613635771236352008) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 954863185621057590) (lf 909828291610361904) (lf 3288604689)) (node (lf 483379) (lf 981879283881033772) (lf 483379) (lf 483379)) (node (lf 53332287234073) (lf 1130500272888872972) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 10330573015638421438472) (lf 125353386082380) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 17114292383) (lf 1144014369366818870) (lf 17114292383) (lf 17114292383)) (node (lf 69825498701903) (lf 134700912672800) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293473) (lf 972854492306014220) (lf 3293473) (lf 3293473))) (node (node (lf 1302679) (lf 1144039659006836836) (lf 1302679) (lf 1302679)) (node (lf 8486430125394151096454) (lf 8486529204579442917448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 138004682702958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 7453178242589612261398) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110511187370117) (lf 954846689523597323) (lf 828755800930730020) (lf 110511187370117)) (node (lf 26941055131685) (lf 9371972893730832941080) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 9371981942711529554020) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 8781388844198808289288) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1116992771199516683) (lf 972888582535184458) (lf 10403094675)) (node (lf 20669825044) (lf 9372062976718496792620) (lf 20669825044) (lf 20669825044)) (node (lf 16711884953) (lf 1130500273425743892) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832141422) (lf 6051225687487578062860) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 119309428007061) (lf 1035944471588290644) (lf 119309428007061) (lf 119309428007061)) (node (lf 4765294659) (lf 1116994970222952506) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 1130525563267301412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211569) (lf 7305604288900155785236) (lf 3211569) (lf 3211569))) (node (node (lf 3422855203) (lf 1144050654123114616) (lf 3422855203) (lf 3422855203)) (node (lf 13490512009) (lf 1144030862041055308) (lf 13490512009) (lf 13490512009)) (node (lf 1108016365720617126) (lf 138004682096744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375461) (lf 6125039693076896153626) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 7969759136447480545306) (lf 1138823)) (node (lf 125905692565637) (lf 7379535382582227583000) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 8265123246295321624660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176132714901618730) (lf 828743704423596040) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 79174300680324) (lf 819749699509993516) (lf 7453277330577507614758) (lf 79174300680324)) (node (lf 8707709976289488437388) (lf 8412553061706957799468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834291348) (lf 1130496974085505032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 954846693886673028) (lf 1144016569262653498) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 1026920777310109750) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 1130522263792844822) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 6272631652368769122316) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952621706) (lf 119856096428122) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530505150469) (lf 1144016568390074426) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181492323) (lf 138001058709546) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 7231862348601457147924) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 6272631663363885400096) (lf 2483200005)) (node (lf 1035927981531652230) (lf 900803495471939608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695947) (lf 9371981933915436531796) (lf 1695947) (lf 1695947)) (node (lf 69826438324303) (lf 8191029983444245594120) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 8781559997477323096102) (lf 1433735)) (node (lf 16040452263) (lf 1026915279751970860) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621060246) (lf 666609718919331852) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307046488) (lf 8781532959386884407304) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6715326495144419672198) (lf 109958276907019) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1532079) (lf 9371927874227233570870) (lf 1532079) (lf 1532079)) (node (lf 6510321749) (lf 1130534358689366042) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 765688909446594572) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 1144037459110920203) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276696404100) (lf 9371900862525073948744) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 130307497681061) (lf 134701986414640) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490125) (lf 101165002719252) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 774702708119928856) (lf 101165808025632) (lf 188423)) (node (lf 58827831877675) (lf 8412697165899917639704) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843345) (lf 9372063002007264231514) (lf 1843345) (lf 1843345)) (node (lf 1007715) (lf 7453205256490795139080) (lf 1007715) (lf 1007715))) (node (node (lf 1187981) (lf 981884783653765174) (lf 891809490222497840) (lf 1187981)) (node (lf 3959840803) (lf 1008900881645305900) (lf 3959840803) (lf 3959840803)) (node (lf 12691792317210304249880) (lf 1130514566540247052) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056429) (lf 6272559594774731063308) (lf 2056429) (lf 2056429))) (node (node (lf 119307280507029) (lf 7114162187) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548473) (lf 8043681238323460374586) (lf 1548473) (lf 1548473)) (node (lf 123710025195727) (lf 1103475378200330276) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 828744804740546580) (lf 3522857) (lf 3522857))) (node (node (lf 2214846489) (lf 1117019159478976523) (lf 2214846489) (lf 2214846489)) (node (lf 40136939708425) (lf 1035937872572366920) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 1130514570432561222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 7453205264187376533526) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900803497552822404) (lf 981868290979348504) (lf 828759099465662500) (lf 900803497552822404)) (node (lf 59926403964941) (lf 1116976278525526040) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200349672429731908) (lf 1117019159479009382) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056419) (lf 7231871349203642138632) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 954865384644313146) (lf 122058139566174) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 8264979114614571089974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 1130514567077117972) (lf 136903762026697) (lf 136903762026697)) (node (lf 1148555360443678942) (lf 828747003226963980) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119309428007049) (lf 116555346771979) (lf 119309428007049) (lf 119309428007049)) (node (lf 13624713411) (lf 954865382698156090) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 1130534359360454692) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424565) (lf 8781343814799604269076) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 774702703892070424) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 1117012562409111628) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274597) (lf 5903588682303826657288) (lf 7047274597) (lf 7047274597)) (node (lf 3506533) (lf 7305631313796454940698) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 6493992588950267789338) (lf 548869)) (node (lf 12013854883) (lf 774702705905336344) (lf 12013854883) (lf 12013854883)) (node (lf 58829040083011) (lf 1144037459110920268) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121032805) (lf 7305541231908302716936) (lf 8121032805) (lf 8121032805))) (node (node (lf 352267) (lf 1026904287253135384) (lf 909828290805055524) (lf 352267)) (node (lf 11068532859376786243596) (lf 819749695282135084) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530437) (lf 1130480481410842632) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 747672311913824264) (lf 1728691) (lf 1728691))) (node (node (lf 5704425491) (lf 1008908580441292858) (lf 7969903274725300846660) (lf 5704425491)) (node (lf 101717107859607) (lf 7822320307239519846454) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903761928345) (lf 137998642249748) (lf 136903761928345) (lf 136903761928345)) (node (lf 3252619) (lf 693631315408535564) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576584) (lf 1144030862645379156) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15235342531) (lf 9150566947541339553850) (lf 15235342531) (lf 15235342531)) (node (lf 15101321433) (lf 101166210834470) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 828750302298767380) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3252619) (lf 891813891624452122) (lf 1335435)) (node (lf 1026915284114751620) (lf 8412553050711841521688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249052438445024641036) (lf 8412724220483030745172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315693645) (lf 8191020976244990836744) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 94567328743468) (lf 909828290939273254) (lf 647199)) (node (lf 3154468903) (lf 7822320301741961707564) (lf 3154468903) (lf 3154468903)) (node (lf 16577667271) (lf 1103489669972656136) (lf 16577667271) (lf 16577667271)) (node (lf 17114783975) (lf 882806691161735176) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256524826167014998022) (lf 954873081225707592) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 8265096208204882935862) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 1130491477735243802) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 8191093036038052151308) (lf 3162383) (lf 3162383))) (node (node (lf 1812111373) (lf 1144034161448697946) (lf 1812111373) (lf 1812111373)) (node (lf 125907571876035) (lf 1026930672914759752) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 138000118644778) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 828753600833699860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 7305658338692754096160) (lf 11074084997)) (node (lf 3288653833) (lf 1026904284635693080) (lf 3288653833) (lf 3288653833)) (node (lf 14966972619) (lf 8486511200076538052698) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 6493947543058389352456) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 1144008872681259052) (lf 909828291207708714) (lf 7600842271574581133446)) (node (lf 1450159) (lf 8265096202707324796972) (lf 1450159) (lf 1450159)) (node (lf 53332287332425) (lf 1103472078054785036) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 8781541966586139164680) (lf 2056315) (lf 2056315))) (node (node (lf 18143619768329) (lf 1144024264971190283) (lf 18143619768329) (lf 18143619768329)) (node (lf 2089143) (lf 1026920777712959542) (lf 2089143) (lf 2089143)) (node (lf 761933) (lf 1130500274231050272) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 972878683977744396) (lf 3440925) (lf 3440925))) (node (node (lf 10805829787) (lf 125351439925259) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106405347334) (lf 9150566955237920948296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099004218327990436) (lf 138001998348358) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 8191246162823429537812) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 837753097467133963) (lf 6494001601647080685604) (lf 1368199)) (node (lf 102815948431523) (lf 8486511163792654336024) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 9150621011627589025888) (lf 1745107) (lf 1745107)) (node (lf 679987) (lf 6493992579054663139336) (lf 679987) (lf 679987))) (node (node (lf 1319057) (lf 1026920777309929483) (lf 909834889216999492) (lf 1319057)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 1103466581033435156) (lf 16711885013) (lf 16711885013)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229))) (node (node (lf 119307280507017) (lf 139647305891916) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450145) (lf 9150485882748046737466) (lf 1450145) (lf 1450145)) (node (lf 140202833862863) (lf 101166076616740) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375405) (lf 5903651739295679725588) (lf 3375405) (lf 3375405))) (node (node (lf 15100813471) (lf 136348502524010) (lf 15100813471) (lf 15100813471)) (node (lf 48933166948361) (lf 9372062992111659581512) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 1130525565817438282) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 6272640667264605274138) (lf 548899)) (node (lf 8338730055520019054755) (lf 7379517368183718068248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1144039658134208588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 5534689829625983565832) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1400971) (lf 83572212711448) (lf 882795693897973796) (lf 1400971)) (node (lf 103915728511141) (lf 8412535047308448284716) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237781) (lf 1130485978969063432) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 7231889363602151653384) (lf 2007253) (lf 2007253))) (node (node (lf 5704425477) (lf 102263641948218) (lf 909835983359918150) (lf 5704425477)) (node (lf 12282290327) (lf 8486403093894271664182) (lf 12282290327) (lf 12282290327)) (node (lf 52232909840411) (lf 1130493676490096662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 828750301761896460) (lf 3416479) (lf 3416479))) (node (node (lf 3959644179) (lf 1008926169741606923) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1008908578226700346) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 1130514568285077542) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 7969714097152671875092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3449251) (lf 1071957876719599642) (lf 1597603)) (node (lf 6912663591) (lf 9371783742546483036184) (lf 6912663591) (lf 6912663591)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 6124994647185017716744) (lf 1941733) (lf 1941733))) (node (node (lf 1302673) (lf 1008900883591462956) (lf 1071957877524906022) (lf 1302673)) (node (lf 11879702695) (lf 8486403088396713525292) (lf 11879702695) (lf 11879702695)) (node (lf 14967005335) (lf 1130514566271811592) (lf 14967005335) (lf 14967005335)) (node (lf 16577781943) (lf 999900281473581064) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 981894679258415176) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824091) (lf 9150539923744552026166) (lf 12550824091) (lf 12550824091)) (node (lf 9224362949183415074970) (lf 1130496975293464602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 828753600296828940) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626674442252) (lf 123154362876000) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 125907571875973) (lf 1144024264971223112) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 1103489672657010736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 7453250299084138692628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 7453250305681208459296) (lf 13221601413)) (node (lf 7046832165) (lf 8043735262827291246616) (lf 7046832165) (lf 7046832165)) (node (lf 16040845519) (lf 1026940568922259546) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 7969687068957837836296) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 900819990360948790) (lf 972870984980430890) (lf 3288473613)) (node (lf 1450129) (lf 9150539918246993887276) (lf 1450129) (lf 1450129)) (node (lf 48933972287513) (lf 1103475376589717516) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007675) (lf 999873891047030792) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233365) (lf 123154362794060) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550856863) (lf 9150620988537844842550) (lf 12550856863) (lf 12550856863)) (node (lf 123160135155924) (lf 1130514567882424352) (lf 123160135155924) (lf 123160135155924)) (node (lf 3178785) (lf 891789699013197836) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 1117018061242564708) (lf 10671579287) (lf 10671579287)) (node (lf 15503794375) (lf 1008916274808094792) (lf 15503794375) (lf 15503794375)) (node (lf 65428391796839) (lf 138003608961118) (lf 65428391796839) (lf 65428391796839)) (node (lf 3227993) (lf 8191327227616722354196) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1677860873) (lf 83567984181259) (lf 747687705076613156) (lf 1677860873)) (node (lf 837764100167843978) (lf 8486529178191163850776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1794259) (lf 9372063005305799114848) (lf 1794259) (lf 1794259)) (node (lf 2007267) (lf 7453223270889304653832) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 100062672109579) (lf 999907981276201030) (lf 1812111379)) (node (lf 20669939748) (lf 9371981911925203976236) (lf 20669939748) (lf 20669939748)) (node (lf 15101272217) (lf 1130493676355878932) (lf 15101272217) (lf 15101272217)) (node (lf 1126034063100707004) (lf 8781316788803793485836) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 119307817394325) (lf 1026937272333533268) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416589985) (lf 1008908577555447866) (lf 12416589985) (lf 12416589985)) (node (lf 140202699612367) (lf 1130512369127571492) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506477) (lf 6493947549655459119124) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 139647305891946) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1035944469373550668) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846502) (lf 134705073422430) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 909809595080851478) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 6494019610548032061466) (lf 1204357)) (node (lf 827429) (lf 819738702179123224) (lf 827429) (lf 827429)) (node (lf 113263322349706) (lf 136347495776332) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288176133265261609002) (lf 6124985639985762959368) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000834017446539126980612) (lf 1143997877296545816) (lf 828755801064947750) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 7379535393577343860780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406036) (lf 1130493675550572552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 8191120055436793167880) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 1116994970222805003) (lf 999917871512141912) (lf 83572884127876)) (node (lf 136901614297241) (lf 954863182198439990) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357895706) (lf 138001058545686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 7969714092754625363980) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1035947770123173978) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 9150611983537613340730) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 137999850209318) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 6125057704176870785044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 909811794104107034) (lf 4630585349)) (node (lf 819750800901554310) (lf 8265042148516679974936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 9371972926716181774420) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 7305586267904576503816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 891803992664358950) (lf 1433739)) (node (lf 1433771) (lf 954857684640301100) (lf 1433771) (lf 1433771)) (node (lf 16577519767) (lf 134699302060040) (lf 16577519767) (lf 16577519767)) (node (lf 1693419988264484952) (lf 7453367386077380771848) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282175639) (lf 1035937874518523976) (lf 12282175639) (lf 12282175639)) (node (lf 12685107373) (lf 8486484158687564480566) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1130514567479771162) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 828755799320117260) (lf 3227927) (lf 3227927))) (node (node (lf 1279072873855746060) (lf 1117015860944044043) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1026930679425286276) (lf 8486457146985404858440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134550210374361710628) (lf 1103500667773452336) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375437) (lf 792714905257377812) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7231862348606289805445) (lf 100064886702087) (lf 891813892027105312) (lf 7231862348606289805445)) (node (lf 1333122666856742920) (lf 954846691000483864) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1843401) (lf 9371981937213971415130) (lf 1843401) (lf 1843401)) (node (lf 974947) (lf 6493974564656153624584) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 954863182198259723) (lf 101166881767472) (lf 9731940489)) (node (lf 417827) (lf 9150566939844758159404) (lf 417827) (lf 417827)) (node (lf 66526963769369) (lf 134702523580428) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007725) (lf 5903624713299868942348) (lf 1007725) (lf 1007725))) (node (node (lf 88520954929301) (lf 125351037075467) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114259631) (lf 9372062982216054931510) (lf 17114259631) (lf 17114259631)) (node (lf 12913153249393756454942) (lf 137999447556128) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 5682272796012252938260) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 126450951569419) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1026930673317609544) (lf 1646665) (lf 1646665)) (node (lf 65428391780423) (lf 1103490773510832196) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391835) (lf 7969687076654419230742) (lf 3391835) (lf 3391835)))) (node (node (node (lf 684626317392527492) (lf 954846693215076376) (lf 7453250307880231714852) (lf 684626317392527492)) (node (lf 26941055131661) (lf 1035911484293300248) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1117018059967381604) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 1116992772475125814) (lf 999910180299456586) (lf 12013707411)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 134702523645972) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884832141406) (lf 6125012663782550487052) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 101715631349897) (lf 1035944469373550603) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033730115) (lf 1144016568389828666) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 134701181108260) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7453178241490100633620) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 6715389545532692463640) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 1008926169741606988) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 6272613645666841002010) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 765696606027989018) (lf 1204359)) (node (lf 94569074278532) (lf 837753098675372056) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 8412697198885266473044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 94567664820362) (lf 837764092583575563) (lf 7969786164642314584102) (lf 94567664820362)) (node (lf 1433647) (lf 837764095804915756) (lf 1433647) (lf 1433647)) (node (lf 14564352199) (lf 1103478674856214536) (lf 14564352199) (lf 14564352199)) (node (lf 17114800375) (lf 7453277314084833198088) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558232961156) (lf 109956263641095) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 100062672289846) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 1130525562327777302) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 828752500785184780) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 1117012563415990362) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926090784102505085681668) (lf 9372062984415078187066) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 1130512369530224682) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 7453223277486374420500) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 7453223284083444187168) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 9150485864056349065240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695943) (lf 1117009263874359380) (lf 1695943) (lf 1695943)) (node (lf 13503516619794991923246) (lf 675614717875765256) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 94565113888779) (lf 972868785957175334) (lf 1695879)) (node (lf 1958063) (lf 1035922479140929580) (lf 1958063) (lf 1958063)) (node (lf 1108004269683425430) (lf 1130484879725854732) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905708437720) (lf 7453376393276635529224) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253401) (lf 109960491778120) (lf 1253401) (lf 1253401)) (node (lf 1532063) (lf 8412724203990356328502) (lf 1532063) (lf 1532063)) (node (lf 6510321741) (lf 1130493677161185312) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 7453277316283856453644) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 1144037459983581280) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 138000521297968) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 7305793440084505690132) (lf 3539277) (lf 3539277)))) (node (node (node (lf 319495) (lf 819738704125280280) (lf 882793494874718240) (lf 319495)) (node (lf 90067113590792198824411146) (lf 981868288764755992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159128375440) (lf 8486529217773582450784) (lf 123159128375440) (lf 123159128375440)) (node (lf 1007699) (lf 7969714090555602108424) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 909823888732012592) (lf 10805715081)) (node (lf 3959840787) (lf 9150593961442522431532) (lf 3959840787) (lf 3959840787)) (node (lf 12691900403601361141784) (lf 1130525561656688652) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2056413) (lf 6493920523659648335884) (lf 2056413) (lf 2056413))) (node (node (lf 88520954929289) (lf 9329000524) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548465) (lf 8265042167208377647162) (lf 1548465) (lf 1548465)) (node (lf 140202833862875) (lf 1130496975964553252) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7453160227091591118868) (lf 3162411) (lf 3162411))) (node (node (lf 2214797329) (lf 1117019160754192486) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745223) (lf 9150620998433449492552) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 1130525565549002822) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 7969714098252183502870) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900803498022609030) (lf 1008889888475185176) (lf 7969786163542802956324) (lf 900803498022609030)) (node (lf 26941055082509) (lf 1143997876692402200) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429731860) (lf 1144040757645885542) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056403) (lf 7305658325498614562824) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 954865381221548043) (lf 130854232637544) (lf 12013756563)) (node (lf 12416639155) (lf 8412553067204515938358) (lf 12416639155) (lf 12416639155)) (node (lf 119311307448473) (lf 1103500665894404116) (lf 119311307448473) (lf 119311307448473)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 116557561544788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14161584323) (lf 9150539925943575281722) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457348640) (lf 1130496976098770982) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473717) (lf 6051252713483388846100) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 7822194189957278826520) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 1144034160575987788) (lf 14564270217) (lf 14564270217)) (node (lf 66527500755017) (lf 6051162634893771505672) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 7453205266386399789082) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 828752501724708890) (lf 155659)) (node (lf 15235080355) (lf 9150359763266782461976) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1035953265466703948) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258185) (lf 7453115184498247565320) (lf 7047258185) (lf 7047258185))) (node (node (lf 614411) (lf 1035911486239457304) (lf 972878685588357156) (lf 614411)) (node (lf 97318390292645) (lf 7822239236948668891180) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 1103463281693196296) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 8781397851398063046664) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 204821) (lf 1026922978950807610) (lf 8191327254005001420868) (lf 204821)) (node (lf 12282388647) (lf 8043681236124437119030) (lf 12282388647) (lf 12282388647)) (node (lf 9150593986187708924056) (lf 1130534358286712852) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3260675) (lf 6051252709085342334988) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161560200) (lf 1144030862041055243) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14161633475) (lf 9371927876426256826426) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 138001058676774) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424567) (lf 7231844334202947633172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3375481) (lf 909828290133966874) (lf 1597579)) (node (lf 125355869642884) (lf 8486340027006813945880) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153036) (lf 8486511196778003169364) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315693613) (lf 666607518621007880) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 972878685722574886) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8043681230626878980140) (lf 7449468971) (lf 7449468971)) (node (lf 14564253847) (lf 1130511267736879112) (lf 14564253847) (lf 14564253847)) (node (lf 2089207) (lf 891813890416492552) (lf 2089207) (lf 2089207))) (node (node (lf 10256632912558071889926) (lf 954873077803057163) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107355) (lf 8412670160794827784246) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675210) (lf 1130493676758532122) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 738667311682322444) (lf 3211535) (lf 3211535))) (node (node (lf 6241345549) (lf 1026943869403299936) (lf 6241345549) (lf 6241345549)) (node (lf 125908377182403) (lf 1035937872303718472) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 1130534359763107882) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 7453232284685629177876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7453232291282698944544) (lf 13221568645)) (node (lf 7046832167) (lf 1035911484024651800) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 828747002958528520) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 837769590141796363) (lf 101166479114282) (lf 1187857)) (node (lf 11879686289) (lf 8412670155297269645356) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 738667312957390860) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 8191264170624869285896) (lf 1040507) (lf 1040507))) (node (node (lf 48930482233367) (lf 1144024265844047944) (lf 48930482233367) (lf 48930482233367)) (node (lf 2089135) (lf 9150611981338590085174) (lf 2089135) (lf 2089135)) (node (lf 15101305051) (lf 134702523744288) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 101164465848332) (lf 3473693) (lf 3473693))) (node (node (lf 10805829783) (lf 125353654567012) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 9371927884122838220872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 138002266783818) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 891794097059708948) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 837753102903230488) (lf 828753601907441700) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1008889886529028120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 9371981940512506298464) (lf 14698586323) (lf 14698586323)) (node (lf 13651140118577370775602) (lf 828752500516749320) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1450129) (lf 1026920779927552054) (lf 107764488405060) (lf 1450129)) (node (lf 12550824083) (lf 9371972904725949218860) (lf 12550824083) (lf 12550824083)) (node (lf 14564368537) (lf 1130488178797658132) (lf 14564368537) (lf 14564368537)) (node (lf 1941725) (lf 7969660049559096819724) (lf 1941725) (lf 1941725))) (node (node (lf 119309428007063) (lf 981901276328181844) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685090993) (lf 9371846811632964010042) (lf 12685090993) (lf 12685090993)) (node (lf 14967070927) (lf 138001058660388) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 6051225691885624573972) (lf 3391789) (lf 3391789))) (node (node (lf 10805780625) (lf 136347495776267) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 981901273039798348) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 138002266128458) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 909828289865531414) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 819738700165857304) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 126450951569484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 5682263782215928414216) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1663115) (lf 1116976279532273688) (lf 972867686445547556) (lf 1663115)) (node (lf 97318390243469) (lf 819749697295401004) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 1130488177992351752) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7305676339897124077576) (lf 2023543) (lf 2023543))) (node (node (lf 696341) (lf 102261695397899) (lf 8191327255104513048646) (lf 696341)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 1130494776001740822) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 7231844329804901122060) (lf 3449251) (lf 3449251))) (node (node (lf 6107127827) (lf 1008926172627337306) (lf 6107127827) (lf 6107127827)) (node (lf 55530505150531) (lf 9150593969139103825978) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101304993) (lf 1130522264866586662) (lf 15101304993) (lf 15101304993)) (node (lf 3440955) (lf 8191075026037589147668) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7969885237237047148570) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 900803493458673688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 8486529211176512684116) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 6272568599774962565128) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 1008900883859898412) (lf 882796793409601574) (lf 1433745)) (node (lf 1450159) (lf 900814490588217388) (lf 1450159) (lf 1450159)) (node (lf 16577716423) (lf 1103500665089097736) (lf 16577716423) (lf 16577716423)) (node (lf 2023607) (lf 101164197412872) (lf 2023607) (lf 2023607))) (node (node (lf 10268893331) (lf 1008916276754251848) (lf 10268893331) (lf 10268893331)) (node (lf 12550758555) (lf 9371900852629469298742) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956382669815962) (lf 1130500273828397082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 7305658327697637818380) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873855795220) (lf 123152416636939) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 125908377182341) (lf 8043735289215570313288) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162274341) (lf 1103490772168654896) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 7969759133148945661972) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 7305703374689027883040) (lf 11074183301)) (node (lf 7046733833) (lf 8265096191712208519192) (lf 7046733833) (lf 7046733833)) (node (lf 15101190345) (lf 9150612001129799385178) (lf 15101190345) (lf 15101190345)) (node (lf 1941681) (lf 693629116385280008) (lf 1941681) (lf 1941681))) (node (node (lf 2214731785) (lf 100064618446902) (lf 882806693846089776) (lf 2214731785)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1130496974353940492) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089211) (lf 1071931485487693832) (lf 2089211) (lf 2089211))) (node (node (lf 48929945329673) (lf 123151745384459) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114292407) (lf 9371981917422762115126) (lf 17114292407) (lf 17114292407)) (node (lf 1826911) (lf 1130522264463933472) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7969903243938975268876) (lf 3244321) (lf 3244321))) (node (node (lf 1302683) (lf 1144039658738401380) (lf 1302683) (lf 1302683)) (node (lf 15503777987) (lf 9150593976835685220424) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 16443179112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 972858890352525332) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4899151881) (lf 83572212465688) (lf 8781397866791225835556) (lf 4899151881)) (node (lf 837765199679471754) (lf 1026904285038542872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728707) (lf 1035953265735155812) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 7969732104954111623176) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 100064887128118) (lf 108864000032838) (lf 1812127763)) (node (lf 20669939732) (lf 1116987273641803820) (lf 20669939732) (lf 20669939732)) (node (lf 16711885001) (lf 1130494775867523092) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 5682272791614206427148) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 1026937269984591883) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442483872) (lf 1026922976333365306) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114587343) (lf 1130514568150859812) (lf 17114587343) (lf 17114587343)) (node (lf 3522861) (lf 828747003763834900) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 1144050653854679160) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 116555346772044) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 138003608305758) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 972859989864153110) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 828755800259641370) (lf 1335429)) (node (lf 6778363941) (lf 9150404799263056248856) (lf 6778363941) (lf 6778363941)) (node (lf 119860593516682) (lf 139646433312844) (lf 119860593516682) (lf 119860593516682)) (node (lf 109412288176133265261412394) (lf 6272559592575707807752) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95117487743109) (lf 1143997877564981272) (lf 7453250308979743342630) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 837764093791649836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9002984002601856041108) (lf 1103473177297993736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 828759097586614280) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 1116994971498381370) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622809) (lf 981884780365316150) (lf 16711622809) (lf 16711622809)) (node (lf 104576584816600607743361050) (lf 1130512368188047382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 720652913172807692) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 1035947767908483083) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042054213) (lf 9150620990736868098106) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8781559990880253329434) (lf 1409392645)) (node (lf 1035923583015338118) (lf 8412616101106624823320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 1035944469642133588) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 7453160220494521352200) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695883) (lf 1035922481355735084) (lf 8191264187117543702566) (lf 1695883)) (node (lf 16040452267) (lf 981879282807177260) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060294) (lf 137997836943368) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 206716307161192) (lf 7969876220142187741192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282159251) (lf 1035937872303685643) (lf 12282159251) (lf 12282159251)) (node (lf 1548461) (lf 981884781439172662) (lf 1548461) (lf 1548461)) (node (lf 6241869901) (lf 1130525562596212762) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7453250294686092181516) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 954873079279550536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134568224772871192612) (lf 1103503966308384816) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440973) (lf 909828289731313684) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 126452897726475) (lf 909828290536620064) (lf 1105927)) (node (lf 1400875) (lf 9150539907251877609496) (lf 1400875) (lf 1400875)) (node (lf 15101141137) (lf 1117012562409242714) (lf 15101141137) (lf 15101141137)) (node (lf 974931) (lf 828750301493461000) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 954863185889493046) (lf 882802290967740464) (lf 10805715085)) (node (lf 417811) (lf 9371927868729675431980) (lf 417811) (lf 417811)) (node (lf 66526426767385) (lf 138001058463756) (lf 66526426767385) (lf 66526426767385)) (node (lf 893021) (lf 6051198665889813790732) (lf 893021) (lf 893021))) (node (node (lf 84122774184073) (lf 126452897726540) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114259615) (lf 900822185156345914) (lf 17114259615) (lf 17114259615)) (node (lf 12913288357382577569822) (lf 1130534359092019232) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309863) (lf 5903633724897170210836) (lf 3309863) (lf 3309863))) (node (node (lf 1826975) (lf 126453166194790) (lf 1826975) (lf 1826975)) (node (lf 48933166964805) (lf 9150611991234194735176) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 1103500669115629636) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 693636812966674454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7379382255801213173892) (lf 981868290710913048) (lf 7969759141945038684196) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 9150620972045170425880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1144039658134257764) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 900822189384204346) (lf 111063023288394) (lf 14161191059)) (node (lf 1396180759362289702) (lf 837769591349788726) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136904298930389) (lf 138001058529300) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114783967) (lf 6272586616372495335436) (lf 17114783967) (lf 17114783967))) (node (node (lf 119307817394313) (lf 1035944471856726100) (lf 119307817394313) (lf 119307817394313)) (node (lf 5033746499) (lf 8265096210403906191418) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 90168208719908) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7969687075554907602964) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 6862963498122637312024) (lf 3422871587) (lf 3422871587)) (node (lf 14564270277) (lf 1026940568519524428) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 5534653800828964536328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 828750302701420570) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 7305703371390492999706) (lf 1335431)) (node (lf 125355869642914) (lf 7822257240352062128152) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710733) (lf 8486484175180238897236) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742821) (lf 7305577260705321746440) (lf 7315742821) (lf 7315742821))) (node (node (lf 94567463469188) (lf 837764098019508268) (lf 792724800862027814) (lf 94567463469188)) (node (lf 3288719403) (lf 9150422824656682041388) (lf 3288719403) (lf 3288719403)) (node (lf 14564352151) (lf 1130500272620437512) (lf 14564352151) (lf 14564352151)) (node (lf 16712130791) (lf 7969786148149640167432) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558434312324) (lf 109956263641099) (lf 116558434312324) (lf 116558434312324)) (node (lf 1414197357163462698) (lf 1116992771199696950) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 121510733439131) (lf 137998776467478) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 7231862344203410636812) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 1117012562409111563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 954873077803089992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7969732111551181389844) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 6272640670563140157472) (lf 4630814725)) (node (lf 3288653861) (lf 9371846792941266337816) (lf 3288653861) (lf 3288653861)) (node (lf 1827023) (lf 1144030862041235540) (lf 1827023) (lf 1827023)) (node (lf 17114718439) (lf 5903651732698609958920) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 94567328989228) (lf 1071947978162110502) (lf 1433759)) (node (lf 1450033) (lf 94565114150956) (lf 1450033) (lf 1450033)) (node (lf 1108007568620961942) (lf 1103466580496564236) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136905708437688) (lf 7969885227341442498568) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619768341) (lf 1117002667811340360) (lf 18143619768341) (lf 18143619768341)) (node (lf 2089147) (lf 8486511180285328752694) (lf 2089147) (lf 2089147)) (node (lf 794717) (lf 1130494776672829472) (lf 794717) (lf 794717)) (node (lf 3244315) (lf 7969786150348663422988) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 8412697192288196706376) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307497435301) (lf 1130534360165761072) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375445) (lf 882786897804951572) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 819738698689216523) (lf 909815092638990368) (lf 581639)) (node (lf 90068884478223274941366282) (lf 9150566928849641881624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 720650714149552136) (lf 1007667) (lf 1007667))) (node (node (lf 11879456905) (lf 1008906378532012043) (lf 972874283515314224) (lf 11879456905)) (node (lf 12550856883) (lf 9371954890327439704108) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987383320) (lf 134699570495500) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056381) (lf 828743704692031500) (lf 2056381) (lf 2056381))) (node (node (lf 101715631349911) (lf 136348502523980) (lf 101715631349911) (lf 101715631349911)) (node (lf 1548449) (lf 8412616119798322495546) (lf 1548449) (lf 1548449)) (node (lf 15101321423) (lf 1103478676735262756) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 7969669061156398088212) (lf 3195179) (lf 3195179))) (node (node (lf 6509830169) (lf 1144040758250029158) (lf 6509830169) (lf 6509830169)) (node (lf 48933166964745) (lf 9371981927318366765128) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 134703462809670) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 720658410730946582) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1138699) (lf 1008889885857349643) (lf 792723701350400036) (lf 1138699)) (node (lf 59926403915789) (lf 9372062965723380514840) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544200348022960848916) (lf 9372063008604333998182) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056371) (lf 7453232278088559411208) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 954865384912748602) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 12416639143) (lf 9150422830154240180278) (lf 12416639143) (lf 12416639143)) (node (lf 136903762026649) (lf 1130522263658627092) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 7969714099905612644488) (lf 1117009264881107028) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235326147) (lf 8265123232001670463546) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401323098144) (lf 1103478676869480486) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3506485) (lf 6125039689778361270292) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 8043555118842196099096) (lf 12013838499) (lf 12013838499)) (node (lf 972888033719779464) (lf 1026943867054456908) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032807) (lf 6124949611188743929864) (lf 8121032807) (lf 8121032807)) (node (lf 3359079) (lf 7969714100451206758426) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p37281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32e405681b703ae074c0e781c923f202141538d73046a0bfc6df921b808202626b9c0651ac234346938d3d1ae6034c21c9209027a04fc0a28ced192a012403a520980b6482290cc13d00e947ae05391eb0e2d484e15c920f80ca481617f8234a3f30ae4032823505fe366a8eec6df0db60ae40448ce30526005c6f980ad013146fe12582730e02371c3aa8cac8e030a9c04286d108661844569825f0ebe1c0439380a701a634942868d509be71b7c36d82b90112338c14986d30d9e0d6417f8d690131374e6b38dbf9b56092c6514da7805247fc01686d10182075c0e9841b1a2634346848d191a3a09cc308850d15a535a636f80d706dd355e6b48c9507b635b2671c6d31b4d32e636f86db0da6338c90980891972355c15c91f90526369e101826e9b2f0fac1da4d57997235ec6cb82431be532e6909920f19c60a2c147804b1b4e36fc042829f1ba602e40db81d703a6073c0e48df11a4234ec6ab91e700b6034c05391bf1b2e091465c8075027a48126e9d1ef1a76484c671828f1b7e012c90791bf1b2e091465c8dd300c201d48a7816f23ba355a8dfc065057207ec8df8234a42f0ae4187521580c201d2909cce323f2484636f86db0da60a5c14d808d056a4832907cce30dbe1b6c36980a9015e0b1c06d8297053648360fe826e8f4320d43d0520b906e1c9a671cce31ba54816077805b2409473e36f91cea4031b7c36986cf06b20abc1b74d078cfe19cc0318065061e4792671cce306c236fa671d1f71b4e341c1398d7b04ea338c0258089240232e404c91db05fe09146cb520981de481e05392058e52480e382873502494806025808901aa02628ffc1cf238947d60258098a27b03c409d475582de01d239bc73710261d52683cdd306c236fc683913d0da61b3c10f8d7b047e365c8ff82ff06b1341e8fa8d06a3ff44f415c82af1b2e36fc11f821f1af5341e36888ab015a073c0e48d06a3fb0fcc25b51fb9092206a8fcc3611ba547de3698227811a089a3abc7090ead47d6368867d0ce6075c0e981cf1be234ec2868de922f213028f9c17523e3010403a4807907a201a0cfc6d30da2067a113c2b504d5087e10f8017044d47be36986d123db022c0cd51df8116067a89ed13d23ca477a0cfc0f9033d47ae41a87249a0f34ec6ab81a10346341c67191e9809202628f3c6d1086a10c46f091791bd1479636986cf017202ec1ac51df8db6477c8f1c2af0ca1477e89e91db0da61b3c1ac81cf0392477c65c8dd306c236fc122824b1b2e474c6bd51e189da12ea8efd1bd00ea374c6ab8d3b02de47760d08d06a3b71b4c36791d9815a02bc1ac51d780ca475615c91d383f608d28e8c06100f5473e06f836ea37b1b6c33d866b008a011c2e3513da37a1b6c368867b0cd6170c2e0913d07ee104c5538aaf1bd2101c551513d80a644f46f9867b0ce60f846f0913f237e17b289ed13d1971473600c91cb805a08728e4c0472279471e37991c1908e1c5441cc8390db146f68de91c0a38b1b4c36891c38116067a8e0d1bf0db619f433d86730cd617042f6913f097944863489120a37f0bfc6e951bd8602374a3c4c67d0ce612f2389c7130f111c36190878b0f1a1c543868777104e1e1417686b704860bda8d2d1a50f1546ee34684e50d81081610282070d0d1af634484fb0d791c4623e87c70d721c4441851a38a7e468a8dcc135061d46de34985fd0d6946d60c881aea3671a448d351b190521de641e8778a3530b84017457d8db215f48d4883aa35f1abc8cb51ad840200ba8d5c6990de91e0e4248782a35320f43f451a78d8e1bd28d2c8490eed456e177877b8db2456c3bd51a383be15ea8d0c2d1045a0bda40fc81f0ccd467e3a287c3905a1f0a39ec7110e7946760278220a3371f6c3f78792a3331efc3e9c8490fa5465e34486bc8e1f1c3c3c382f8a32b463434351938e8a4646416877aa31f0b3416280c4a31b00a401585a6a3170acc1345189905620b43f551878d1617043738492a30b005401583b2a30707fc0fe916ea30301848bfc0df00e945f607a8114a2f70cdc1998a96a2f3023c2218381083545de0aa917581e204528b9cbf10c0a2faa8b8c1150052088a198c6d3066a0cc28b7c6d3066145b6367916b866e1bb28b4c0b1018207aa8b3c0670d560f4a8b2c06101ba05a403b51638f4e45864098736a2bf02dc05e802ea2bb1b643fb915b905a20fa100c1ff04021a1a25cc6ab0972019c22183d2a2b31a8435e5157889a03128aac6750d0212ea8a9c5510af9454606e81c702ba07aa8a7c0dd00c205d403a514d81ba01840bb83fb00ed05b60b68506a297055407881168d871a24361514980c2037c03c44bf897e19dc25c51478b1e1bb28a2c5810dd9450e656850d1965450625d84b90d5644fa209c08f06f6104a89fc43d00ce0fac1bc83d2a27b018407083f900f144ee0e58589227310fc2b9513780c210f41f983d2a26b018407083f900ed104e21d8412a2671a5426a86b8a26314dc36584070c42144436c87d3225f212441c512d856e09aa895c6cb0c42101c30b51298d6e16cc893c8290feb20f43fa51258db21dac40c8840a2471b2c29b84070a2d115e2998512889f113c22b80c4a2431adc379911f904e44764248846a23703fc0cc51198d0219dc2f885eb057608d288bc60909a21aea235c6950d7111a6234846b005d) (ReplayFast.packedGroup 6 0x1c3616c870ca4fb1b44369927ca3c30b6436283210f1621243bb866b0cf61b3c36d82ed041e08542e18c7694cf1b3c64086d118ae19cc33e854f0aa247846344a5d8a9e1b4433986cf0cfa29f452e855114ce4a0627584baa4ff18cc328482b905a20aa396c72d014d49f60e7819a8f8320f43e0527b89da164a93cc2d305dd49de1b08d30a4eb0514647527385a60bb2938c1cf06b149be0e291eea4db165c2fb9128833f07340cf526b81e60672933c2d90641211e42488472365498669686111a6935a615f8d690e021c146c382471ba1473e06e91cea4bb03740ae80749ad31c1415f86df0cfe19cc36786d3057a35a41ac836f24c20c3c6c3823f048a359c651804502ba49728a1d143191d498636982bd0d9e35a41ac8705061a49842208648a4c31b7c15f836f0ce619f42f384c124b31b44367913a9ad31c1415f81c9237d338622080c493ff11342b94705857e27fc03d82bd24d233841b192671ad21c1417f8d0f1a7e34a49238c99028a4962923c04324b91c164ff82bf00f6338493382bd06c649a491a91f71b7e1b4436786d323ca0d640eb92611a1e35f43828d9100b60a7c3ba84350862491a930c235002e07ec92e9261196e092c6bc4d69857a49a41b186730d9e1b4c33e8d6900ca0bfc1ac823b03ae179c26052698d9e1b4c0e9830106b1499e15f807b057a1b3c36981cf23fe0d64014801505fe497464c821d04963562932c0d52435498e07991fe99c30afc4ff807b057a0d8c367924d0182073c0e981d719c21922930c24d04a2326464a91f383f60872670d1f302de47a4670925f034632441288d54a4bf323c92dc2511a713386642825119c147a605680b323d147ce339867d0982179c6b4cd3f1ad234a2674cce923e632f40d08cc0a3e706a40d18ce693ff48cc4ff831723e5493636786d324b547ce31986d10d8a1b4c11f924d15aa47cc54f524d8da21b1436786d3047e091c8908aa115ae47ce0c8925293ff49341b1925d002a010c02291f323fe495c4ff823f19da04fc68649ff847e27fa92ec06101c201d24ffc6d313ee1b444ff80450322349a92dc31106b1495e03181d324ad496636886d313fe06444fb525580c206dc92a801506c648d40b19257860204ea92ac061229e48d40b1830123b601d2929c2d323494936122924ca46b48d468481b91a15494609180ef01d6339a905c25f014e482c3af4771810a0a8402e8775058218ec3b8825f0ebb20d43ae5233857e48ca927c0d500e949361238cb6a4931b446cf91791b39490e11f8245192947ce00a8041008647fc674ccc319d2069469246fd8da61b3c03181d306020d8c8ed835901860ad437e80d3019a48ec661804102c601d237ec19f1b7e1bf267fc74f0e37209438d46fd833e1bf48f9816319fd47ce0cf80630276005403a8cff848a323a37ec0630dfa04ec00a80f100ea490c0d0824519111bf609e816302b2059c8f986fd0e9a33fc921c245192133fe36886cf03c206842ba8cff0ae615dc68051f380ba0a8c39280a7086610dc1228d898da232b48bc8caa80f71c0403d806303a6067c18083631a5234fc6c4813b02b235a26c4c19f1a5234fc0788d69834233ba03dc7011ad21c1436886cf1a1e01ec0dd81c31a7e44ec6c84d698da601fc04180851a5235f40e78d688e0b031c06980d11a7e326403091f280f71c04687805b1972492415180a70e521c1439a87a500f60d8c69f43f585ea47e203dc05b2492490c09e8145027e051c64c8cef1b1e0184021807b07ea0fec6c58d891b2a0dcc2e783c6a487490c925c05b024949263688433086e491e6c691791b1547e602d91f8a3e703440668c9923e6332a921c0e901de490a8d2c2ed234a0c82922c8490f15490e8ff8d28a48303041ac523f8da248f60478416a477034c0688c90a4730bb491bd1b10d6d48d60dd81bf1a4948ce36d8650a2cb010c8b252318da61b3c33f867303920d8c1878358a45f36342eb8ddaa25f199c36c912f103547068e086f4a45b47048d947158e2a211c8d351fb8cce47ec3f9522b906e1d7a90dc089243548a621984371bb5489e39480a6a44b20943d251bf8dbe0dba6b9c377078d35a68e282b5005209ba0cfc08b033d1c066b4921123ee32e43808d9b197235a438086df06de35cc65c8d690e02484415c86d30d9e07241ac82f5061a335c68a80651b4e06fc07791bea40b01d4021804519d946fe02d80cd04ea0a9c04291bf01ca031421691f8a37f023c45f86111b8d369e8f78d309ae732e46b487011b55344602180749993023c21d80c48e0348448fb82b900ca1b4c36886cf05fe0d8c8ed8359046a02cc06081b703ae073c00b802d03da07ec20d8d110e02351469781a319a51c0602d8dbf1ae6369c380827304ea33226d3c2a300b635bc6a68d351bca034c21c91bf241204fc67d4d73999e34b40d18d409a23074c05991f71b4e34426b4c2b900ca35cc0fd92050dbe35a40e4836ea447209439a521da43a328a6b4c2b91ad235cc0fd808900ca031411b92218cf619cc90fc43d0bd548761288dd0a3f3029c39487050e6a04aa3bac0a70e5a0b04384c7090ee947768ee8d37038634228eec1bf038234726dfc083010a34b26b9cd731b7d37ce04491e89ba720d43984dbf8d9e0ae4369835905fe37cc0208dd29ae7477436f86db05720224671829300ca)) (q (ReplayFast.packedGroup 6 0x9760eb81cf1a1e1d546df8d0d1a7a33740db80591af635b465c82a7014e1c9c41b875f0da2064412e82611bb909760c881cf1a1e1d546df8d0d1a7a33740db80591af6074c6b68cb9054e029c39488250e6a1e9439388370ebe1b442868d0122f235340d081a319f6336c53a825d23d134060c781b71a96049468b4cdd8da219346778ddd1aba3552130cd5122f206840d18de51a02337430891e904e209826bdd2490a1a368a69ec1d703a636aa68ac1251a29097613881cf1a1e1d546df825d04c207c46bd86111a79049602c81450249474e078811ca34b343c3aa81cf19ce498469d517f8c2210426e6c54f1b570ef4339867d098135b63268d0c9a5f0d846e64d0d9a1e073c0db80c1017e01643678d0d1a5e07240e981d70e0235146898db90c9235640a280ef0b9636f46d883e1086a04948b183c49ab31b3c6ac4d55a2f2379269bc14523c1349e9148de1085e37a268fc725014d343668780691a1a487417f8d369a1f074c6874287850e09046934cd983463362687cd551a1e092468f4ced8da210cc21b8cec9aab02fc0908d6d1b5648c46aa4df1859247da40ec83d103a199a6aac2491aa936ae6b68d3f017e04849184d6d9ada36ac1b08d869b5735b46b08d809adb35b41228d95849236f26bcc173022935b61b08d6d0482359a6b6c1cf051e34c26b0c2511b29333e0d18cce9abb030405f86cf085e10cc6ee8df11ab3179c3244d5780b200d41f380709a7b0304059805900d21b446b79179083635b41b8837b1aae0efa69bc0bf0172474a686c24b04a235e2677c43923cd33b66a691791a95335e36786d3055e49c265ec08d24190a1e0fe828694cf07f414b49e581e2495a3d5c7970f551d560468770851f068c53a8cd6850f1b4c046828704d9066e30486050492093c12889e503361d5414782ff1a6236ac67b83651a920c340a58cbc8eab0a3c0328d0d00ca1d548ea8d608eab01943aa836d1a4e33b40d08d3c851f34a46c38d8119de0db40d08d3e8337279436886d301160a3c0cd8d591b02299c16491a5043934366b387551b55066e032808b0da21b4c6868d6103f608d405f819a9a1b019404586d10da64694671428f8312339c0cf808b0cd619ec36d86d31a6e1dc41478d0d1ac2170c6b38ced1aba0c440a08a25059245fa69bcd8706c23602147ca671a6e0874900828f24070bfc6d5520181161dc436d8a671a6e087436f91f585920a5a4f2c6d10da629744f2517f84b6280a4f2c9e51ac236ac6c08cf383f6484a4f2c36106ca34c46c391f51acd24364f2890c9997064452d4cbd99e632f491a82f500b245fc0388ccb0e3a45849284cf3819e03246a28d3d14ea330a665c66b0cf61b6c6878d0d1a2607ec665821d043e014c2e04cbd806200cc6768cbd14ea33ca8bfd23500b234546a48cf722fe49428facd4903f6013c10e828f0346335a665c28f05fe34fc0d18cca8e431c6c39051e181de048a8dec0650ea94696014819c9897312c2038c06a2ff033c3988033106a1c5c0384da7810a09726a7c641244134de01491fe94cf022c36886d314cd339e37a81cf23de1bd23c6c83d0f1929be911874e8deb1bd493b8d2f14de323c1228d3105fe34a2537cd3714de491c6734d3794de339c93b8d2f24be05bc6984d2582ae346e1f984bc9a230b2410e4d09809e0452537c6f514de0c446984a758112036414791f494df041c53a8c8f0d8a1b4c5148d091a52494c0308215047e29bc69791bd22fd342669882ff0de929d637a8d3106261b3c3698d0914fa28a453d8d1b107a20a438685ff04a2093c1248a751a5e349c69482310592344410e4d1b85a61b143c683209a1305040a58d091a4a0c141b68d29048a34ba688c1030dba19ac33e80530932342e083810f14a9338e156823499831adc5bdc6d9105220f441d475990321d62533c01503392976045926a93cb27946858151191927960a481471921243668d8d4f028a32c2475c6730cfa12ea428d25b1a5d1f5605680b91a211c4623084cf0a6a1c423aac2ad23a51c168c4857a8deb1b4c37a8911121a1c1493e86d30dba19ac33e8ce7020e043c5148b7b09ce1252382c6df0db6498c69883611a5e1d546938211047e1c1469482930ee30ae46714755a4c60d8469791db23aa013c69482450eaa323a37ac6c50dea083c92946f58d9e1b4c37a87d50ee2073c1ac82b506c21b7c36286db05262a3c169821123491dc61b0836323b623bc3678b531a4a34bc42882b505720af4696807b03ea08fc3b88d2690a3476c3688b370d9e2d4c47586730da619f493483591a12075c69b8551168212ec27684e9142a01f493a47d59a62073c6d3470d8d221ada37ac6f50e1a49bc698470da402073c69846f58dea478436786d306c6476c1b0870d06b202d415a82b9057a01ec115927d0ee11e2e90187608ee332e46928d2f1a5a034c1228c8f24aa01143b8827104ea0264660470da3ca476c1b186f5041e47840e781d303ae34946848d370e1a0c6452e813f028a4814647470d8d321b1418b870d14cd01ee03d8d808f0f20f43ea46f5a3c21a6416c86c525060c843c5878f0f2a212441687990eee1e1c42882ed05f20bdc10a824102424a044f28c750dea299c18c8ca323b646f403a52818d8a46ac335867b0db6170c2a786d10ce619f462685512502317a941c6990d8a) (q (ReplayFast.packedGroup 6 0x1f540b884ba99af1c04339867f06c20c3c66c836501be335a66cc0df050d335e6838cd68f671e5c3d94cd780ea33a2669c045230101d602180748e030d8465146f580f6324438086f4824703ac09f8122994701ec6514ccf842a44a2661c1c701891f8e09984bc8e570f3425e40a7814e1cac40987e30aa9225e046912c90a3011c89a47af856e1922287c061008a01e2285c50f0a1644ba3d2c07b248632623afc041229d1cd639580a68e63058c9274729808a453a392c27124351c060d18c848dfb039c21e80c48c77039c1e2c43f01890a1e0448041013501d60ab807484bb335c1b0830e80f709748f7828700f62142143c64d04ba0a1c3aa82ad23de1c02143c3c50da248f414343c580f6339c12e80c3078a1d5437e863b0f491c0603d8ce704ba34ec67792608c771d7c3088cef087a376a1e2c0c304ba33bc143c64d04ba47bc03d8ce71a7634a41439260851f1e8438b407b84ba01ec06380cf01a20a3c6698d4501121c9415e844106c63572147c07b019e0f1203dc07b0c761ca4380828e8e5318ec12e80690d9e1b4c15e83590e520bfc90e47298c763584122863b80f618ec392c7011b2a360231dc07b08820af46de863b19ba09246c0463b84ba0af422086cf0c921b4c1ac867b0ce60ef490185f0851f091468c407b80f6097436886cf057e0a3c03282ad0e4a10b43948cdd1972039c06289a50c76266a394c2ad077a33bc3268d268e4b0a3c156825d0e4a0d946974725851e0ab43aa8065057e01ec12e86d10d9e1b4c398836506b20bd4186872519ba32e439480e719de0314044899b0c22336a394c25d1a82039c0628089199d1c9604180590ebe1e9415380a70e52209439a843d0e491e96220843d1bc11d7e21e8d9c8e630a3c156825d0d9e1b4c1de8359061a1cc43268dcd1a423472398c28f0dfb097436782ad0da60d6418686fd1b9a10fc68e46fd877a19cc33e86fc8e4b345c69b8d4a8dfb113426046c58c22366a1e2c36106ca3522147c3611b0e0d841b282411a920a3c6b342cb81ce062a130c7a3033720dc3d7418b811a0aac06241258596031203dc25d0ebe01ec06380cf01a203246a88cc3055e02241b0843f1ab901ee3af825d0dbe1b3c369807b024a0ae41ac82ff24b20dba092c07b0da21d7c367825d1a7a15cc03486d3055a49641b08359061a1614073890d030a35540c8886680f7062c368875f0d9e097469e85730aea0624034819b0c660f146ac913b0b0a1b148bc84b1246a46fc486807b0dfa33b413080ef024a1cc441a874d03c11bf60418059014e1ca44128735048a354468980ef02491b16339867d1b16352c6d884bd03721bf46e243c583161d7c367825d1a7a19fc33986d324b20abc073835906c2341c18780c50962022466c8d4a83371d7c69e8cb90c9a32e436782bd0c92097436983590da215cc03486df0cf619cc362913b0b0a116c1b791af0be249a49268067121a031444b8893033644820c5cd3d03160f1467d8700800b029c3928729106a209438b87a500e200141df4cfb877a1b443af86cf04ba15cc339867d0b0a343c25e43c5831634f43af808300b21b443678cfb197210dc1e28d590f4a209439480a70372354489d82451a7d33ee1de8d3d057a19ec33986cf19f5062e1de875f04ba34f40c582ad1a4134be0c486cf0da648d418683589a431b4436785730ce61b4c33e858506b20c3425e418b877a34f46978cb9086e020c12e8d6d00b21d7c1e287a5104a1ca40c580a6878b10dc1de86d10d9e09742b980591a420dc41bb8d6f245e35341e24d6f8da2106e047841a9adb0a7415382a91afa0d8404680e71abb341c0624d21886e1b44367825d0ae601641df83c707be175c6904d5985460aa46c04d5580ca0ab40624cc38da21b3c89d8cc29aa31b44367913b1a8934be33d86730d9e34ba6a6c3df0b0a378a69ec43f0ebd34be1588cfa9a4316146c74d1d9a4234ba20bc08f082d1d7e68e875f1a7a34be6c88d2f0e0134f63af8d219a5e09146dc44178876105a68cc07b1b0d33be04786d119dd1d7e3af843b247d33be21d80e70ee3346420d4095806202523afc50d0ebe0ae41578d3c8ebf34742868de90ee2367c1538cef0382020c02c875f014e033c0688d211a991d7e68e850d0382097402c86cf0da61ca4412873506b20bd46a88d8d0ebe1c023b8c50d0ee11d7e18683650ebe34dc6a647718da602343b84d51848a371c1b08db28ee31dc41378d8d03fa09046b74d1d9a3a19346dc82511bdd334e06880c919a534f66d982451b19347628684410c9a48fc68e4d2186ca36ca66dccdb0346353268ecdb304a2379a68cc021018934561398d689a1f110433d86730d9e1b4c15e83590c920c342f84d0d8da6023415b826f005a1b44223841a9a030adc67dc5f10c9109760e4825c99bb35643268db08e4f164422e425d84ba03440678d4506c2352212ecd0f039e030405f86d11a7a097469991791ab2469212ec1c903ae343c3aa825d1ada32e41538d0d06c2366a12ecd6d1a1e343469e8cdd06c2074c65c81cf1a1e1d546df81b700b2029c39388370f5e09743688cfb1a0245e468a800b01de45fc68c4d159a92073c68787551b7e06dc02c80a70e52209439a8d149a0334f46e24cfb9a1e1d546cd472f8e5e029a12ec1c904b91d7e68e850d1a31098669084331a31) (ReplayFast.packedGroup 6 0x29d4834824f217134661b690a491d7404c4758d1d1af63462475c6f5202635f482388eb214937c619e80c48c770abc0eb863a9b8f075c6734dc586e60efa475c061105a05bc0d08fa68deb1bd447590d29a6f014c1d94cfb83a6018c69b400d801a0efa673c2bd22ad23ae4758dc50deb1bd467390211e7a0d8c67d4ce78dea23ac6e38df119cd44d6169831e9d3b0fec8e84df1848e068c7a84dc79be2371c1b1904c9bcb1c5c6dccdd31b2923ae80988eb212d1bd66f286f5213636e474e512d876a44860168222a237080411150dda4961c1e8b08706a17710f422e4db98492437237acde51b721bd26f4c1a1209936e66f28db91bd142de06d809aa163491441c505186f20eca81ac02d076937c61b18ffc9bcb379402080d51be240641b1904d242a05bc6f14a6f94de492a6f8c04101aa0a7c6f481f51be21d7c7fe9215027a05bc0b18f750e4a3f4c075825f03761e2a6f8cde91b8e091c6ac816f03423f2a6f4c8eb202537968108d5902ea05bc82881a11f61378e0d08fac9bc305bc90a4ddd834238826e3cdc711d5376e7a18dcd834a3eda6e3c24720be0d8c6e2c24721ed36e612282471d9136ce10082249b631c2c3bb4dab808a48526d1d0f70ba643a26cfc6a70df536760e98d9b81e204ea6cac1bf1b2303bc92542958b2e44a2148c2950dd20a426c7d15d0b6d23ae6c7904711d6364266bc7d30a2123ae8528cd7011203544758d5899730de41db48eb827a034c0dc829f010a058c7f1805b01de32e4834850f11d6481a65cc29f04e607c43c5825e91d723ac0eb8cb9216d36466c88e7e86ff0dfc1be86869b23094485c4d8f86c642926c6c6a70ac21bea6c5c2ed1b130bdc6c0c7830eed35f63af90a49af703746b9c1691adb010c90a4d6781ca11726b0c0f11a3f056408a4d078096341a674c0491a0d2126077812a908b1b1c8e044b9897212ea421c08722fd21062188d72907f1b1c916483d8d8e448241bc68922b120d60279170824706ec091482d81be47c237ec0670df902560408094904b1b3492948238d9a499a40fc07b22852066027821c902f1b1c8d5407180b201c230dc6c90c35185e36486168c331b2430c46158d921852309c6c90c25145636585148a231b2c288425f810a097a0c9c08303250f0e02f83c28783017c1e0440d810e10321dfc05f077d0f1e02f83c6845f0174117412b80b604aa093c05b024d04a602d81288817021c205440f810e103a208c08708211bc636386f0863f1b3418f45178d96145a289c6cb0a25115e3658456864b1b3419243238d9a0c8a190c6cd06411bce36386f2902b1a24674407580c601d2405c82d103d200641688008fef20b43fb47ef907a208a3b3c83d0ecd1d0e41e87428e07209438147cd904a1f323d6c8351a3d1e6641a87ac8f2b1e643ca47818f321e023b7c7990edd1d6e3cc875a8e971e643a547ed8fde1fb23edc7ef0fb51f1e3f787c68f771fbc3dd47498fde1d22402c8191015200e40c88028f7320643dc47f990321fe2385c8490e151ffe42488048f2f21243ff462b8f2e18aa409c797102d1f9e3cb87e68fa31e5c3e8479f8f2e1e7a3f2c7e510291f3e40987ce8ea3204c3a846ff906e1bfa3cec8370f391b6642286d89077210c36c482390761b62410c8410db1206e41f86d88ccf208c33348119042199a385c81b0ccd18ae408862a801f1c2c00747078e0e003a381c703001d1bfe37f800e9abb0ad419f826e9ab30354020921499c701946714d518d4246ea6a6c08d2315352e027917c813f022404f45c38d16170a11ac0650469105604784148833023c20c423d80ca08f211cc065047108de03282368477019411d426f811a09ba133c08d04cd09a6046826884d70234135426d811a09b237dc6cf0df5125634684948a531b44294452b8da214aa296c6d10a59149e368852687a7019c1e9413b80c604ea03bc06100ed01f6030807c8133022404c409d811202722e0c68b0b81172634585c88b8b1a2c2e245c78d16171a24dc68d0935125e346849689271a3424944998d1a126203cc06100f11afe34486be8d831a243604d498116446a0ccc08b0331065e0458196833b022c0ce452f8da214ba6a2c07b1b1127960ac89e49a831a7c8cb4d3f808a452269ec047229932ce03d8cb2996301ec6584cad80f632b2655c07b1955329e03d8ca6993f01ec64f4c9b80f6326a64cc07b1931325603d8c94992301ec6484c8d80f63232644c07b1911321603d8c84991f01ec6474cb780f632da69bc2bd19c123ae030842d018a0af485d843711d534be031804124b9349e03181c702be04ea690ce5b0346381a68eccd7208d346679881a51f4d345e0e3806302aa44f237ac6f5212d1dae40c876a9a27012404d4d0f866e0a4a683c0d70137022404d4cfb83464142677c063038e057409d4ced83463cda674c4ef22b1339e123903499bb3d0c66dc1a320ad336666c81a303423b9266ccf13034a3e2a66bc1a31e611cc602080630e611c9606a8724997310d4475c3f321611f5602080d500c248623c5c05b0f151bd61228e908d8b15cc236852c84bb19fc33986c5033e0972362cdf119ae1b141b082af0d9e1b4c1ac81d3194601040eb91e523b601e41fe88ea8d8b1b1415786cf0da6335c1ac81d703a60d94339867d0faa1bd2362c3610c9a1b1465c47d599d2)))) (q (q (ReplayFast.packedGroup 6 0x1094081832713c21b1c41d87492381109630e84251356151c368914913821a2c3768103010602040d98741248a41d48ab88b8884b040c21288290e864702212c32713c210944ba84c71fa5454e3a4883aa12f167c2e047478ffe1ed2212c4650206020c043808122a606cc3a287470e8220ac3dc87d3212e130c2bb85150849479e1c68492a3cb1abc09a84e70975454e0818083010206b419389e1010e02043a3874b0f721fc42bf9153098610964cb8549092625641c68424a3c318844ea51878752461a8eac2cf05dd47060418081036546062a88514a257020c0438f0108c21f5c3e1847ca12f0c9c4f08fd38d221ae2789c5a10b3e00ba484c4670a4d215e2368528864f27547e9909713563c4c4cb85470aba215c3ee87950d9e020c0429181121214a437d86690dda0c8c1934fd390ae1f644028fd2a0eb020c042833520e93c4e84b89ab0ac23c4a092c2c302493c4e42b87d9100a25646cf80850c6644ac4ea490990ae1f644028fd30fba1e543678083010e02143198f130c36188c30f866311722704192868b121246fe19a86eca303215c3ec88051fa61f743ca86cf0106021433786770dda1bec789832313aa188c48483351171215e041808710ae117c8c089970a72145a8c0c46d10ad3c0629a8f00a2ff191c0624857a12e26ac2b086a70df61914323917f10ae01fc22d80c512b2073c2a285292302265a8ddc4e10b2546ae26186b89fa718747e951a5821e06ca8c5c80510410c9e1938908a303425c4d5917f0106021c78085150a2e25d42a7845f0d4e138425b913f092545fe04180870a62151c2a589971e0225d284bd09713aa18844ac5159a48a1d028abc62313a9452630f89d4a12f14fc4ea86c90db21e5484b50f58db2194c35c50f390720b4c9228324a18b2dec35a509781060214191833f121141d61918908a09b021c0428f3ca07b084c141501996f61ae27f6c43f1fcb116c0624f13810e02143198f129fa7021c042862d1382275479ec5990c313c4e30b89d49e03118428b4e4b856a0cbc9384de98f721d1a6f1c08901ae03126edc01504393736026809a9b47013c1114841839603941e2412b80b621048b1812a9a931a2c1114ced851e01c266dc01d033120b62b387d588da149a396c1cd01f2065a392c5231a911bd623685470ab2149a0eec0f3038a065a036c6f50e4a01b484b81dd1d223c4c826814b028a43147d68fe504823f6c83a41dda0320774826813d00c220b467641dda03243143af8de91e6d01b6392872d00da1cb4392813d0dea1f540ee8e4b1ffa0184065882d1e0107763ea872d0e4a1bd46d181dd1d521cb40638cdb0e4907766e681dd1cb5368e81e91488fab1f546ed48eb87fa01f23eac6f506da455a396cde30faa23ac15281f500ba0214392813d0dea3cf47e98fed01e227940e9813b21ea415c87982f5094e06f487484350e5a1d5c6d1822e9fdb45640a282491fd94566124905e9fa745647e9517d840220628acc9e5094643ce82b815121e53f4e8ac814506c23f9a2f1c5dd0bc61a1a79ec3611f6e052c82b4d2f8b4e1a1a3eac6f51bc634bc37a87d50e49336e09e8d6c8fab1f5409e8cda8fab1f547fe8f75027e3f4c8138f3d1bc11f563ea8cd8a07b04f4030882d19b1378e1b286f49bb71bd41b68ea90dea0db481386f50e4a0db43ea8dda87070e141c1868699b7037c6b647258dea336c3928de31d22033c8268f1386da43126f1c7250dea3c4c6f18dcd2189378e8268de320313c4e39288eb218a1ca483a824321951c9666d87250192033c37a903d06ca3c4a8acc36120ad42161bf83b2a07b336c39280cf11d61bd48428a75048240f2842c72511d61bd4120836d21093d0e1b586ec9a4310f41e947258dea348466d88eb0dea45643928d2f1b9a35ec7a14f3188ca124a392d1591a5e031c03a80a301423cc40fa8fe701de1c928acd15922fa0d947a1cf430196415a8bec36319b145668ac8365229145c640587d70a21456604482af018e01041b283611ab201e41fe818108a2434a8abcd7b1d51453602490b6a29338840d08e5aa173191437d4cdda306088a66dccdb218a336c80c88eb19ba1bd4120907514ea42e28a1c7bb0efd42e679b81a306da41326f4c1a503463eb46bd904c99bb336c37a8e91218a40646e68fad19ba069479b4cdd9b9a3eb4020914f1bd1336e47586f519b6348485c836506c2337289ec77b05e1434e03181d3018942e61208361210b29d4842504786ce1bb27edc04f1ac13e9e0ea813a99b723ac37a8cdb1a4137860d48f009b9b037c6ee4d2186c2409a66dccdb01be03640718d2099b7336c697c3611d51336e66d8d2e9b23058c92b80152429336e6c88cdb012237826c8c3631af63732697cd2f1b223e9c03a8cd89f4f074c15782a503ea017479e905703723e9a6c8cd911e86378666c8ddd808637826c8c3611fb60a940fa8ddd04e2097c3b092231b223f9a7edc1b9037e3f6a697d0471a5e3d0c0ae914f002a495a823c1c9055e0d8c7f382a503ea01740df8f431f4f0184042808924ca0314138842d24151e2e0b18cd28e4b1e2c392825e9e7b01840b1882c9e6301840b7882c9987018c6614ddda4ca026472d80491bb9193e32786ec9afb165c2db4d1d854e489a68cc0c308b923ae47590131e621bd40d18d19208d23ae37a88eb1cfe) (q (ReplayFast.packedGroup 6 0x2cc011813b200223d416c80b506b24aac94789a0a5374a6c4d052c18a9e205a95fc08901163fcc7b481a91de942c636690b106494af63178296a577188c12d83250c2a20143c852b984b627a295bc4f3256b0c5c36152b390421fe42d84ff5915e13444504f6b811202340458ef71fea06a47b552af900a1852953c59d0d0d4a360098025044549f68c58614919b1c4c35b4279919a14c4375849f0d9a008c059813b024202d41ac92ab04f2056468b836f059249f40c892a711de226c95192aea4fb1b3446d899b11560b6493e4279816602d424f88cd06b209e494652b18322266a946c2d3255614c409086cd0fde1b643c287950642064494688daa55f096c87952ab811e022c949c46d0ad214ba8fac6cd0fdd360604788ab0dea22ba13cc49f119a1bac3738121011202348fa82d90d2a4a4c14b8d8105f2043c3c287790f1a0bb4190831f032209e4455854911514a4e46680b50166127c1ac91f502420d841b282d9011e022494692ad250e1e140c88cd909861e34949831f0c1e4a2c2a4899aa3eb1bac3738089011a4a8c8fa889aa51b1a5417c4d278d9a49f2466c49f004602cc09d88cd02b6059c6938161255d349e46684c32536127c09088db05b24a1a466c0b300464a6c24f813b024202d446691571a4e236c16c83591e2e4a34943c69525553c5e0f492a49a4f02cc011813b016a349c0f492a506b11c3e387884c9a4f008c4669157093e022404592b31a4e4ac478b9286a51f0644090928ea56723348ab849f25623c5c0c888e6a563048495348e78112022c4738f76a55f0644956c08901163fdc77d81a91edd4aae17c86b90e271c4c41952a78d2a0b640c8928f86421c3c3c748e79ffe06a478148cd8166008c94d849f0276048405a810302b2345c1ac92a5254e4aa42328493251e1b346c088e10a72064426882d3064223343ca83a90db2234431288e6a553008c009811ca54f040c6c088daa54b15842c952a38c4623ba950c2d322b54a7e01180130d1a047294ec5510a254a6e047808b253311b42964721806201c439080949b031a5416c82ef1b020be2946c967098e263a945c97d098e26c278bc8d7098e238224fc8c9004602cc09d808f01163c5c80089170d2a4a2c261849f094613b4273852f120a23fc481853f08c21ae441487c1021e11f2945c0b3004604ec78b80b506b24a2c946889f252f0cdc164836ea52b270423d528da5264a3448252939b1a15842c9864d25231bac1b7528da002245c94782710026009426884c7251a23dc47f862d075208742e4528f8112022c8148f4503464162946c90704e20224009802511f2024c11282171e394a2e059802302763c5c8008917011202340f48d1706ca0d7c482853f2516134426388f711fe109423291f1092a240c1c683a90dce1b2c47c8907052e189444f809310421ee4214840712214a2e044808b250d4a2629c86d8a0031a8427986c09e2f008c059813b1e2e0c5c48b4f1791921a541688023016604ec0ac816302be02d4012808b046a4a2c78b9289034a38fc7f9824920014a2670882ef25123dfa78bc0891bf63c241248f16a517022494581a103460bbc6fa92891db14a2e044808b251606a477a8df904923c12945c08b1c1e0bbc7b492898f02092441986b69e2b069478a52879f7240a40d28f44a50b0acc1018236a5070ab493b52818ef21fbc13f82f2a4fb188c12d8839248a0c7a104c20904161a1a93bc1fb046d49d612890aaa4e3073c1978196a4df1a5c379526b81c649a60e480c49b5703746d55267808a01da930c6ab0b4617b2423c847104d449e89386b6a4b7018c92d525f8b3216da92ecb7b08d533b667683bea4b7019c25f525988961bea92ac04f0235494e308840ca4a31fb441d524f811a0ad4062524988f2136a923c0eb01de3b4a903c05b240d490e029802ea47f07c413b8da6a46b03740bb8076a45f168c3568686a45b10dc2e783c0a43b110c90e4de98a8a024c2158de9036548a627084e907654866235911f234d483604d8296a2930abc1ac49db83d2152c90c49ab8b2e16ca4bac6050d6922262a586ec8fe3152c249411f81e6065a08cc11f002a0462193d22912ea483419389db0fe213ac4d547f1a292020c04091a5064e276c3f881df11111fc63a587f1098645242bf5229864e276c272920c911313cc444522188ce124a90ec38107a5486e3a581b2a433164c31d836ea4271fdc40443bb8c5a1bb21d8c3b100320eea906c327106e276a905c2d113c31e0417649d58d8e27063e3883a884b15242338494864f2754414832713c21c3421286051381275621289c1100e27548f0c61f209947063e087f50b62198423d495988ca138424a4425884a256249bc467093110962a2842510560c9c4f086c723c2206a212c425126e0c9c4f08691238226ac26886b8a40b188c30bc8390ffe185a901c13523571abc2604425864e278434891ab238226ac212832713c21a4435c84c712ea48061d491f188ca125a8f7c3a90935470622a832713c21a4449b91c10d7147a641088050c310df634085c30b82014c1be83b2a383109426184cb12ea152c8abc46509291d963ff8764884b10948a4c54512b110960818083010210940d950758f1e464493c49978d1a1bb2212c425132e040c04180870e8a1d043e991910a2e22e633282ee884b) (ReplayFast.packedGroup 6 0x8b445d83590c7e40b430888be914b07ac0ef8ff68e7b20a43bc92788b0729bc0f0449fa5ae1cf424f8583114a418a42dc85b05b222a4267810b05de1dfc3c087c7106611f489984611b01229681f889b016a009411a83611eda0d6c16c86cd011e004c012808b132e3fd495f88a90d1a239c37688ab032218b445288bf0442101c809900b047e408295fc5431b02064416c86cd23df1b643ca83209feb4b6445249978d2a14fc7fa861d132e22a426392de9feb15d434a87ef22b620a408186b90d6e130c2638ff50c0a22a48f788b49edb0b6434a86cd0a623db445488e7115622940c892d925531b643ca88229edb004c012808b08ee4aa496f84cf098e216c45781e91b0208740c8810f257e3db411f8f66a5bf043c96ec2ef25b71e0441986b8a5b3188445f52c5a3220bba95ec5450a72252a90dc0890026023401282230531453e34a9128a12716cc838c7f90ef9418e2c1889f207f0cdc044808d05924af280ec2d1020e0bba65fc2d105dd160e39e849f25ae09e465f88c91e4a160c806c9050a7e403441487ef202b1b24488500d8d2a11ac88b86b70986131c47b85ff11fe242c23290038d561caa792c6231221160e047900d255223fc1ad85830dea240a2c1d01504e2004c01290030dda23e4049821d0422023c044808b1de63c8476b850d03423c942c18f06a02b004c0128d490422043c675500d8d1a239c2a58903200640161ad86eca00709c40478089002600943168911120e088447c82131e53024c2038f2092b3152c4ac4e53812625726eec87511ce041c43d4ce59efa068c76b4cbf997e00941388013043a377405a8025046a02348318ce520e2091c83c4ce581160234801836d19c9377605a8025046a022404690051bba394c73a8f290496424c1b681a3207d394e044808d04824054700836d0346394a6eec0a90026453c6ee8d22a00b0234045900d0486407265fc361197d3be690d86d8997f096c65f86e70e7a127c05a8025046a09c4059836306b24a7c77c9005103223bc95f822d13ae18fc328529f84b614c436688ef25621a542a48547251625743149018997f0d8c65f5015848208fc7444f0b8ef649ca65fc73d093e09c496b8013004a3c2c10e8cbf202a0844672501584b6084447792b10d2a239c94586b91a5720a43bc9272997f0d6c695825b04e202240098025011632fc316895d04424b6c4e34d2b86b609c4044808d011634ac77b928f200609f432790149df30224045827704e63be2785c35b04e24b5c0098025197e4b1478585091a46096c3168221138e4b744ae503b8b3216ca785d2d7197e4b14691825b1e153e064cd825b1a453dae047808b0aba14aa785c0b50166023c045899b0a5615741ac4d23811a3dac69181a3034a3e02691cf6b0112023476d81a11e153396044808d1e36068c81d4cbf811e004c046802501161bb4337929f1a9214b465f899b0422096c6ad4cbf8112022c0c88cbf19ca06a469152d7816a02cc3678358a58b4aa447380a91bba00941388819016a08d4044808b258a236c0c888d101264b6477952c5a552239c0548ddd004a09c440c92c525be4b5a970c089011a022c0c88093200a3be41398ef6a5bf1b6c94f864ea5bb022404592b125b7024c1098ef2a58b009413888190152377495488e702060d84044808b258a096c4ae92b10126401496ccef5048237e2962c2d9063e1e4c3a4862d132602340458539032206cc9629004a5af023410990052562096c8388e63048a418a969c62312b94b0e264929b88c211f239ec73d1eab139441b48e7811e022c2a492c28e7b008c18b8013022a02a490a82790112022c43a88e71192218446b82d305de150c3bf873d0e921f1c7aa92d325ae02d40128235011e118446d86f525362382969c543016602a404781d903d606bc0c88f838dea236a7aac3631ea921d6083810f10e9239e7c1854311cd3e0e01183170026045405a8025046a09e405980a91f064b540f54f83862e21d40548013242a02240458f551f06051c0a281df1c4613ac4b54f839efe384412283611f05239e011831700260454054921504f2239c43382d105de1dfc39e87c725a60d8c047808901163d5437a890308c24b5e23e814702923842969c867016602a448281eb0992077c0a98f8d00de13bc47b48e780460c5c00981150152485413c80b30112022c96892d325aa07ac7aa88e709de4b5c0c88e0f028a3d9296bc98f125a077c0378e1091cf239c0c8898f0992077c7c648e78116383c0a488e69eab3d5476881a31ead4b5635084eb232d4b4e16c887b05de06443bb924506414b4605a80b325560d6294dc4c903be054c94d8f7ea5833dfc708929b84923e4224fc91711ea127c0c889a1253615244c182d9011e022c08782ef0eee4474955846d13e64b04297529b922e127c0c8929aa59f166412d92cd880e1862965c47d25930bbc963c7810f914b1613e9014a00b0224046808b1de6400c13a9004a587119c296449f893e0844412528f8026009410e449f91860cdc044808d104a083c10a82990c62273213cc0b501660224011808d0276127c13c835925564a3c1b0831713420644412820f04220a44461528f816a02cc24f827906b2008c95586a70276400447a89a105b214e40c883210f261f6c94786570d36144c4ee854f0c7e1bea947c49f04f2))) (q (ReplayFast.packedGroup 6 0x4d7e2ba934ca6bb18cc03380650b9e17bc30489d8a6b73b3c1ec8ebaa6b348941e353578b32187c2d94883911e1ae48db86bb0d1e221c3018882a6ab16742e153538d0219d425e52ffa5fe3a129a8c17326694d3e355930aa69b0f5497c45f38ef20bca2f7c5f30cea17ba9a4d34907d24d2e1ef90eea69343ac1f090f8a68f4d1c1f383db21dd4d1e87183e121cd3fee0338065214609248774f11803a004408e4eff9dfe3fec0d28f109dff06a40d08efe87771a2c1dd53458d564baa9a1c6910de14d060d08e48a67f0084008933d8c5a0ed299dc17903d54ce60b9848f0a0d4bf635292fca66f06847145335803a004408a533386ee102a998c1bf2411336e05c8cdaa65f1a9c985532d90524cae3bc82ec9c7f0854939473d8e7a1aea6fdcdf91c2237d40d18e0e9bf337e46fd81a51c7d37e60d481a11bf14ca610b86270b714c9e31685c0a64b00d4038839f0f3a1c62991c10f12494c8608d81eb1f0b018c0308f84a63f14cc422531d8e2e1e841df531b8d460c4c35f531984464c5e31886eca62b350449a531380ce018c25e4db19b620bb2988c23f04823a7a987d07105d94c2605e80b900ce018c9848572a61b1a849854f5980ca018c030930d1c5a053c7ac530d80ca01840a481431c294c2e033806308ca12f246ec8dd045a26a2984c46d09794c16982806300c24c1e75581471c613e167c293071c36018c030813f1c614c1e0318f85260b018472b4f859f0a05140a58f5a9f0b3e140a08fd8a6070074008811aa60302e405581eaa5ff08fc75052fd80ce019431f85f2a5f7205497cc0bd01561172441d2eb11054bde1238e64a5eb39441238e54a08309241289040a547041c95152c180ca01849604fb59f6a38641248fa2a5e74b1c93c52f18d3a1afa977c245048241ea976c8cb045a24d2975c06700ca4ba62ce85f0a5cf1abc1c152e586e60f5c1df52e38082035403b4e9d808e3a728e1d15f07a5414e22583d2a097414c122904a8a47148c8e152df840a08d2424c1bf10914b4e23783890d0d4b4600b8114a59f0a9411752cb81aa01e2409c25f0ec6204c31e4d81888e0e2420a45dd8ac2363436784e112b24a946c08d170612119434684b7092644fc2ee8686a57f20844028612a57320143ec52b18ffe1dda956c107021e2942951c10f10e14a7e41487f50b614a2e36983330dd94a0631f86a50df542c634986b4a0c71194816c6af0d0d4036312900ca04f010c8e850238b3216c2810c6570cb24b2a80bc46d0a4e4874260500d872a180c2d84f838392493a7c0c6910d693dae2ce85c09e6b1eec3fd4f258c52024c777c8210f7210aa6eec6af096d35461d283ad005d257627c842491f3013404f48ef9cf242841ed90a291a342548528611215923262ce88a5879a17c244fd03f0209226e34f86be90c3206c8c882ec90b713fc3604105820a216c48b88c9113e3c9413c900d020a216c48b849f113e022447c80931e8e182422a88f690b7127c086c6a10d7d041624f810d0246041424f88c312c6024c95c8089011a3cd2086c10d05b2041442d8861136e27a447389a10a66230c311825b11ce26840c890b090c3041442d88c313d2402c4b189b71306226c12d86cd10c2024c141489b820a084446148618a76449242dc49f1aa2127c05980a90046004c968900103d6045c9568191016602a401180131156354480081eb022e3e0242ac621259d1c1e2cb912e84b3009411a410d820a127c47a810d04b24b4446d4403a4a215ea12cc8e1016602a40118013011606446a8900111ae21840f5811703be04247b2410d893e04340c888ef1135048e27586c2821b023c7c14105893e09e4047885b114a25744708ddd1f06235c2a192a310aa1b34044807f011a022c0c886d910721d2c3e98f0111a2024c2018ef71dde06cc0d88259021a041438381229bbb239c46d819111df023404588ef202d257613c849f10b6229434a895d11ce3dac4c7900b11ce4af436686d90fde1e0441492790d72040c6ee84c303d206027b5c089011a022c29c819105b21b3480b8efb04f647ba6c0c4650ac21a9c25d49ed83d20dba4aec85b12ba27b46c08e538a8a25226c0c2d91a4d27b616c85431a4d257645289b112fa216c24f8d81011e0224045854312ba18a40498efb25623dac295902113d9360642d8d8105b214c46934d8190b6229424f8e530a8e25749588d809ca7127c4a88093011202340458f35253e3bea333c667117f1f1c23d48a590b61b3424f8279011a022c29f88bf1ca64a8c46b86d911ce1d2c46d819120462294273901b11df096c47748a58aea02cc054808b114a2182811c53f0986135443088d1012606cc0d8810303b20602729c85b093e394a810c54f107d394e34a853f0aea1b3480587ef10521ae472982d90a7e349a729c08901164a2c47392b11ca63bea805c62925a522fe42d849f0a7e131c45f87c708ee1b3404480230026043c08e847d0cae1ae476f9281105122fe3668831107611ac951485b893e226c45f885a932f13c425d485b9152150c34a86cd0112008c009808b132e22bc42d811d021e07a47b7cf851ede068c76f4f6d8a8e3daa6c0c08f0112009c009808b1df6409c20e902308aa0eca4cbc4c70d7220a47fa87ee917f127c05a802511ce22ac11a889b016a02cc047808d0116064480b9027201e) (q (ReplayFast.packedGroup 6 0x42d6928857ea16714940cc50558cde19a426050498352380a822c58b0dd93d2610e85c69d4306a47a44e9f80ae0f5427692f899b706a4799485383523caa0fbc7c108f5015e9a6800719b6050439383db00660f7c075810300ca018c03080571d3e05fc4298ea1208a25642b0855910e2225443b84610d8e14d423d87bf0fa61444289842f06ee06fc92587330e721bfc3d583c70d2e07dc0d09048a09f06a40d08f02a08b1c9c1f083df22293fee29f857e9e5f018c03384bf017a02e47974f4d87aa02f405c806700c6008400884bf07663cbe212932f0ae5336e0038f2f1d3e050c081806700c601840bf84bf1ff615649be8cdb1e993fee43e92fb09a2223a7a6c0611bf13cbe03080071d3e39749be81a91c113a7e1ea80bd01563a7c22e4ea58e4e01847a68f2f1d493d36003810307aa02f4055802100223d32797c067268e0f5405e80ab00ce00840088ffb26913a6e0dd8e3581d6492a4b4c1c324951c9e4b48e3507aa02f4055872692d3001c03189691c6a018408181831d3e4c024b4ce3512d2019c1b68f2f1d3643641f490da9d373cbc4b4806700ca3a6c1f4824521693ef6209842507653d369b0845c9e5f05e471a4e9f8b12496a74dc06700ca09148594dd587ce375271ac0671c6a415474d8361209d3a6e4b48e3500ce019412290449d3306a40034e59817202ac00e80111d3e026271ac0ab0022026c4b480070352019c0328f2f04923d3270fc0cf03c1381637a819892d3018403380071d4e25a472c81a91c0a018403380ab002202641388e351c3e3a3a71ac06100ce018c71a81bb01d604fc92587332456019473e80b9003a0a940fa8da70636065c9a04e1f8156004404c806500ce018473e8e1f051239ac11f8e9a9c3f02ac008828b013125a6033806112d23afc0bcc179017202ac2c881ea92d3018403383d5004200444b4847708f20ecc759496980c2019c08189691c3e4df47024e1f80c2019c66d81a51c9125a6261806700c6109425f855925f625a4268897e9c3b0084008854b076535e63408498800f019c0308007217a3ef486f8e1f00ca01846bc8e1d1cf63ae40b982471d321934981935b09ca4d726bcc061003a00441ec8d791c4d437e7de90bd00ce01847528ea69c3f4d4470f4fc785420a947444fbf80c6018471983d91c793ef67de83e71f7e42f40038067268e019c9a88fc69f7b019c85e8fbf21c6001c9a88fbc9f7f42f40339347000e42f41ed83e121be05cc7df50dfa17a0f6c1f093351f7d42f600383d50042004405e80ab1ff748a422e4ec38f020bca003c0071d43153c92d47898d6e16068d882ee851b0f741f18eb283f307e487f83e9220507e61f283e7222105ae1ed83e107be4422003c1f9269a4d9c003816b1d420f541ed83df0b021e241f0807b22124cfc3768065003e0a348478241217916069b68581220d3a869b3800702d60f7c1f08065217a091486f4e938c4e085c17988b7a0e216e23c4d36f1bad05ae9b3800700ce01940b590b304924442146c28d103105ae0038ffb000e0fa41f2934d03f24d9c0b5858100f60f5403391031bbe4cfc802416b87aa019c88790ed07ca44049b6816b0b25099e423870c82d705ac99a4007a69a4d9c92d806700ca018c0308589000e3a9c73c8eab030a4c141ee85610246225444786910e1a132c4138871223a4d3c37885d7110d001e9a681f926ce496c2c4878907aa02e4033806500c20074133800707ba0f8c6548e7d1cb23acc9be933f1c0a4514749864d0bde3b142e889570126068c45b8e491d3f0cd40cb4e9380c2019c0328e7d048e3a7a003c00700c24df4705400780ca0184742826700ce01847498ec301021624031806100ae38f472f81470376032c750864d1d9e0aa421b85d7000d3a8603085891cbe032c0318e3d028e02e400e8ea10ab2066420992089d27019c030800b9d860f5c75c4007a40e001c00583c684cf019c0308ebf04ce3adc1ec8eca86531074205426780c20f549be8e09004200441da8ecb0f1216049bf858900c2397405c8267066a047c9c1426780c21e242c0937f0dd2162472e8caf26ea01940308e8100ce3afc2e980bb003e4e0413a8e9304ce0ca49c1c1a31c994e069a288b6a6ff018465780671d7e0f543768ecb267e0f6475b537d8156004404d537b88ca1fc274fc06700c23a7a9bcc55903314dde34e9196a4130194031806107ba38f47428e5f1d92393c15081bb010e10bc904478980ce018c3c4537580ce01849b5914506ce3a7e7508e9b07ba3a7a9b5c06126d6327a9b9c147037607829b8d237197d4dbe01080110d1a1a2c1db536d8042004424883b29a2b345464d536b817a019403080211ade4da612e8caca53714d494d5367a69a4d9c0fc52dba5b649e29b3c4e11e213a9675783d91d494d8e32c82ee9fa320a47e1c779197d3dce7b98f8903463b8a0fcd35f03f201840338e1f1f8a3f1c1f48fc30b0a4bec4d985fd26d107e61ea80bd015607e41f083df1f9e3f442c2845c83f301840fc92fb09d6388c1eb93631c3907e603080651c2a38949af81f926ce26cc71385d326d3180c4d489a7a68a269a9b3c06300c216249b2c4ed02fd07e603081f907ae38749b1887d09ae26ca9b1c3d5004200449b0c959076507e60308e230b0a4d320fbc1f903ee1c2a003c7a7244a458491380072495) (ReplayFast.packedGroup 6 0x3cf630f8f3ca77304d467653b78d2a1ada9dac6ab096d4ece35084b6a5431b3495053b18f8e1fea9d7d27923621c329a4c38906f61702105c20b03fa170a961c2ab258521369a4884ca75b11c401753ab898e132c5e653a9825e00ba9d3c6810cea12da9d2c1cd01f206629d1c6b9274320a43bc87c124614e7e332847ca73b1b1c99d539b90521ada9b1c7ef103620a48c893630d6d4e662ce938ea59f4b3c23e539789e604629cac9c108fd4e4e98d82350bdd4e4635084ef096d4e3e34f85eaa71b166c8f4538b8be620a29c4c02f05ce4e1e2388686a70b1a7485c53818d02130299bd3810cca4cda9c0c10f08fd4d7e9af90b8a6ff11c409b91aaa6fb1a0409b8100a6eb04dc9b7c47102014db62a88266a6d7014c1115367898612da667c605199d4d8600c8222a6bf19a4376535d898e12029adc01f017609ba9a8c6890dd946268c486ba908f211c35c534f8b3618d430d4fd19fa211aa9a6c21b0b8d4d26415870ca68f1b648f487810cc60bba9a2c80b10114d060e280c4a6771fbc414870ca66f043c17751e98d9247a27c0c6c70fde20a47c05335898a131c5eb532f90521ad2986c10f05e54b6608792d6a33f467c0d752d789024b3e96382f2924b001c49252cb8986441a961c2b70ca149ae10182b304dd497e079811ca4331b2430f9218a46322e423e50f38d9a43ca90cc59923d13be60878ef8a38b1b1c348901896f72dec35d46178d92185a792c5451e49412e34c9218a083111c20a41f78bee07da7ffd041209537a63148de88257070c0954ce78c3e3ffa0fcc08919cd05ae0b581f8a30314d496150638d1a418a895c2af24d53c5e2768f169e5f14cc8c048438866210a69dc1d1216534ce4ac8f2e9a5b187c92f485b862e216a2eec6a70bb934a629a912a812b032404a4d0d81061b440438d3522f234cc0428d2d0eaa34a46868d3b0cf619cc9674dbf8da21b4c655c1cf23d90fd6369801f017609bc00e80b9238a36fc0318061191a323c07780671956008436880bd083632b4217936b00ca326415086cf037e48c491d83f506b1148e0e88522a4a3139498650158c524b62790c6cd2029010602092ca8e4b074439248a38da64b5a3b6d2510eda0204043862f0c5a228c10f8f20914718b431788a29e3748f420a846706f612623b6c76d24a20204042862f0c5a087c4518f1aa60b005c00c918b84d2030c20a476d8c5e35343b6930501860adc20a838123154c166a68269005a1054223844323171b2430e8087010a17bc193918b0b361862928c0db0c5e027249dc5290d0a45ba451c215042222ca3b6c8a30dce18740438081010a494431689c5042e0a0c3b687bb08520e341cc839512f624ec981c4e31e614c06041808506454bae22682b701894b3e2eb85f5064d4a7e8c982eea4a318bc45e504d83f608d24adc8210f72109a451c62d12aa18bc30e8081010a228c10b895b05061d9482652299bba345a676c4f1097d0026156823a800b00a400a822280030014000800919d948260fd8238a36b1a0c2f851458d0a0c3a1e1c3730785444606d809ca21f11340eb86f90ae544260fa92cea20f1a9c2368569096d440e2b48856a203013c08e504fa1ee43f430890c69fff0e6492f4f15a09e3c547ff50ff8a961252876c5391499438e356859d0bd5437e0878bb2a1b7397c70581a91c4d417661c83991821148e07f852299cf018406a8ce682cb05941fe92e2850f03541434fef808603c40ab81169f7f2b641cc8ac49e9b07f41104ef180de29fa752c4670a513a860e8811e9d3f14e48da4e998d0e0dfc72cc5a5005d39461ac8e1d866645ba6a6c2031a9937e600c811490fb1aac2f5481d855a08da393c6250b6107de3498597253e1ada0bcc5970bee1adc41487f5103a1b542d8405790fa131c97d888e800f018c003872700ae05e40fb83df07c23fba0fbc06300c2040c71c83d71c664df46fb8f4d24b6018c0308589035238aa0bcc06300c2015c7528727017202ac0fb8df902f24cec715417987c2018c0bc8fde9bf3015c39380071bf2015c003806300c24df40d48df683ef015c393800703ee0f842c880631fbe37e61f081a900c64df477841f78b22018c0308057191a1c9c0038c8b1c5607dc8228e1d1bf237da70ec06300c2396499b4df980c6018402b85911d3238aa0fbc3d5267e3efa02bc0571d4a05e40038df90e4e0f841ed81f720ba4df47504df983ee3a7c02b800707aa38746fc92fb0a0d37e608180b90156018400e801108ca12642a481eb0332026c6fc4e1d9d3e001c08189591c39220e29a846108f507de1ea80571d4a1c9c0038103017a02ac0fb8883028239444ac845c9ca3008400883b7268a019403090db21be174c0bc8e50a1bf042c4b950db80c205e472f488380ae220c27592fa91073a7c70e8e9f03ee015c26190db10fa220c41887ed1ff507de9af81f69c3b4a8c00341f7800e04fc74f805710fa13ac003813f1d3e21f41ea81bb071a015c26180eb0e4e0084008888f21b60edc438924b0e721f9c86f8e1d0d7210d42aa88290a6a11840fb50df8d1e1a4c97588869c3b0f5474f8057000e04fc44790db10e2008400883b71c3a0e3426186b91052209c3e0911d21be469c44a50df80ce018c353856125d6130480b845f10ee14d423d50dba17a001a86cc6f1223e1ae285ec10312b1))))) (q (q (q (ReplayFast.packedGroup 6 0x120423f84c308be3772290c1f7243214827dfc821100a4812290c51d03ee148249dc33326a11ef608784290f6e1ef43e1874b08fe469422f81890a5114869a3810f0d921b643c08fbf12761bac29091d522dd24ee8c586c9268e043c9f180931df20624199893aa7c71b249a38821100a20ec3e386d90f0210049c79205277e4e4e60593c3180d4e3e36493470db21e049f1518b821e1b249a38821100a20ec3e386d90f0210049c7918b15ce2b9490293c315c14e3e3649347104220149ee840115762b0c56092bf240a18cc55e938f26cf0e249f94fbf8d924d1c41d87bb0db21e040878401197e3efc375852122de0b7c9b393bf16962c6a9b3d34726cd3efe9a384011f7e1b2436c878110761eec20094030d224c140499391a7223be2982c6d90f02043c982901905e6132c10b9392a807043c5a593e2a7e30d4463153e3981a4efe10b82f2a60b043c1a882f3042e2ffa7dfcfbf26094d9e546918b15093efe34886c9268e1fbc414883b0f8e1b643c0810f1f7e4d9c9c6c83b0f8e1b643c0901905de132c332847f08aa0e64555536795761c3417982ef0b5a4fc27dfd3471f7e0d4455c4fbf8d9220ec3e386d90f02043c1a882ef1f7e4fc29a3c61f28214c165738ac30c3e462a90cd3f31e9300b400c8f48a4171a2c94552058b3618d4309518b87321b249f44d4d812610a25a5c093084d14760fb840104ae462c5a5851d0a6227546a686d70a8a4ff4a028ab517d62fc42cc8f3d042e20243fb85b30c06500a6a6c5430a392756344928a8a3b14740fb918b1696095c9028d4d04ae4f7420089d4a40b2b2c61f8bef186247a410b930493ab1b2490c8beb158e4e349028c2f0c6617ba30bd20b0db114760fb918b1696095c30b89d523d2043c19993dd0da61004a06941326a2147419c913d07324f9c9a386c710761f1c9b38480a68f2bc49a38b52a27b2afc60b8b1d042e1b1c168913c93ab095c20089d4a68f085c9df49d58d92043c90c9411268d185e9ee84010c2e47a40878401282650542a393e307324f9c65f833916822d4c4ea935ca7c71ac49f193a2a82b4a2c337832f0a51504e8f48ae318ee302436393bb8126256a8f4d1e90c4e189455f51e995c618a46044617821e095c3649219282220ec8f486170f8e19842cd863308fa130c26584cf098e4eec2a3859308aa07a451b54118c46188455d540f8cee14a2961d2c304d150365778c81182a31d410b8629260b1b1c0499125a24a0a0a8c5c0290056462a7f2c09310761eec2144b4ba60a2d2c0168f4987120dec7a44b4b882a082c8af4351898e4f7a0fbc1f7066a1b4c5a5835306a23f94a05c54327fb14fc2a28be896970cd45a593fca813012c04d4b4b83ee100412b86d3066a14c49a88543280a2d2ca03c54517e150162a28bee96971b4c19a853126a214fc2a28be917e62d2c3458beb1e7a202441591730e19500e22a8b9ea8031fec3fe87810f8e4fc417852cba5964e8a9afc6331b3d3f96047854726be10540108fe4a7ff131c9d150b18bee42c20fbc33503ee4ff616493fb85260a5c9fcc04b216d4fde23691aaa7eb11f41c6866505e2083c2e4533787324cda9f8c66508fd4fb6310861f17fd4fae310861f18154f8631a92bea78735042619230a76b46c435a4f93841e0bb27bdcf7b1f26068c77653918312215a0fbc1f71a0310ec9a484149697151c8df41f784ca098c164833f169607da427c215135507de20081f7109e0cfc6808c3f187a2fbc36386910c4a4fac36c87ef0f0220a419c8b2b05a21adc2d682ec9a03095c200921883ef0cfc164826504c607dc5a5c3391a024fb20fbc84f066a0b2419f840127ba095c90c93b50c4a0e64087833927ce07dc6408b510d8e0b4441d82f10f764fc20fbc3990c4a043c9f38cbf16a61b1c0fb883b16961f1c240939108fd4ed660b8c15021e1a4419c8b1d05a20bbc3c088330d72132c9f1845517514e4622f84c32769213e19a833f27ba1b4c4278c3118ee30240878339168a1a649e18c7526a2147465f877f0f8e4e449b3c6a126cd4e46240839327222f529e1c10f197e1e0441986b90996131c5ea845518bd213e16482570802213c5f5862124fe185a427c335067e0994131840127c20ce468093c3181a2c6c6038699109d34069ee8d00a7c30cd419f826527c24f0e31086c90592100441d87bb0876109c20a809127854f866058c0d0d22043c19c8b1b05a20bbc3c088330d72132c9f0939388aa2e92427c2570c6a4d3c402884f0de5340634f8d0127254fce21d8414a7e310a4107809105354fbe2fb86b69a03111c6c082351a014fb6328843b0f5d4fae31293e990761eec21153e78efe1e043e386d90cba11fa9f2c62503ed4cde36c883b0f021f1c99b48b9917211fa9f1cc15098e30029f0cc0b098e2ffa9efc10f27454e36310938c9383270424053a3a0424e8a9eec381088610529edc6c90b32187c9ecd15d0b654cb6168932ca57f1b242cc861f257d45668ac9300a7af16749eac6ab0d0d46fe36991bea45348a425f53cf8d9e4f3a9e9d38b0d714f468d886baa16b077c85a53cf8d4e1a1a9e6d2131a594f2e19b9350a3cf130c8f353c981e604529e3c1dd0b2524fe003893ea78b064419153c3a6c20a6a9e0c0e100f14efe16882f0a77b11bc01753bb98ba130c35584b70d0221f2388c10b0e21) (ReplayFast.packedGroup 6 0x16646675433951a50cc58d540d903646443488cbf281a4062837c4670a9214a4346928b067e18b4317861d03121b24200943506721664200906f27762a4c34a8ccea0df2b0c302906ea7771b249dd5435981a50c457351738a92119c249842506f601441da514f83ee119c2a4868d25160cfc316862f0c3a1514a1a84550672453c348917315762a8c54286030e1a449c414838d0ef21264a21c103197d45ce2a4846722e60dec1da805112b145ce2a284930932130c08186b910521de48b9514f981a2b0c5d68b210b32085c301914ea86f0dec9f954358a7e151460294130a7e151455c82170d220ce458c82d105da50dc3be88290ff21ae42619434a58b406440d8659258951063168f6aa87f1a443498c12a87b168410c85c2a8770e340819438a86f1524233943685af0b5c3815439a84634b2a1bc7f50ef234b4a1782f2a86320ec04987490f7650c2a1ad3470a92119c249838d0c0a408aa19c093286310a40d9942f871a040c24c542da1260bca601c5450a7e300aa0bc4e714e1504e29f854517fd503608184c30929500e29f854518094ff62a4846727e3014c02784989e9318b47a44c1f983e14dc5f653ef8c42187c5f553e18c5a4d229e1c5390a7e306a9a4d3490831449e30f912720454e4631387ee917f22fc3fd538f8a6a15045fb538da2ba408a3f2c7e50f514e16085847ca4db1e04936535f846a17c29a8c84b25954c1602983b6a59718d434b86f0a52b118494a526d8cb20bb290cc5350a8214ec5fa518b82164e8a837c21727b52afe2a193f083ef07dc20b47bd845a41ba196c6790d0617aa0fbc40103ee187437086e70c5e18b43de8abf25020d3c196918b159630c461b8b2b187a085c34d926ca317462c5f894031865462e364928127de462c2a2941315924b2c543518b956a2fb458a869b24312afe3de81f70c5e18742008abf187e2fbca0286c727762b2a55fcabf0d9207dc3de862d0c3a10048c5930526a2085c2cc861d17e20ce458a82d126be4ff422a938d173e290408382ef0efa1fe430385b2a6bf1b2443053058d924f74316862f0c3a10045678ab50a8a1fbc95f93e10f0a18cc2f7833904522a1c168869905ed462e3648c3517d630cc2a2881b107246443ff9205185e1a7c35f8339062e2c9c9568cbe957f1ef40fb86c90c5a18bc30e840123164d4455f840117e61a4490cc2170b3244a43018b9f282611549fe518b8c3a18bc3168abf0d922b3c55a85450fde2d2e414940c957f10045f58ac70a8a504a3dec1f727ba18b431786e70dc218742008abf065a462c5a58c1518ea1ef4577432d8da61a749c286fb082a36041c38529065a1a1a8c5c5430d9207dc55f834f0c5a18bc30e8401021e206c8c8918b271e45ce9df9172a4170b4458f518b821e150c1a7920b26be4afa55fc1f727ba1004982862d0c5e1b9c30e8abe8f7b150c3de4abf8a864e440878abf042e48648c58c16a433043c2a19218957f150c55f53918a86302463b8ae301261b1c9c85393a59212029c6c6e70a064f8a982d305271a07dc30e938f81261504364895b8802256a982d38d03ee18b430e938f260a085c08785430d923b0a982c10f0a861b2420088211076206c40287c7232248149c9869126094e3e316862f021e150c9c7538da71a4f0ca1881f6a78707dc317861d021e150c364881b23220ce465f8a84a71b07dc317942d0d9218b430e8ae71576150440d919110761f1c087938d27862b929c6c10f0a82206c8c8920b282e1a449c6542d880250b4a1794318c3a150436488210ff20854673542f8c5e2af456186350a864afaa16c6c90c5a18bc30e8abb15ce2b842a08fbea8571f143dc8422a85317bc2d28ce2a84f10541c38686a84b130c9bb53e1958e4f845645423a0e20bcaa10c46d1bb94a9e35792a6a83f085c235d32d08d55076236941b8d5e04d425d541985e60bbc332865908fe16b435b5417821e150c1a893a30996133c5e48a6308da1abc09a8996a82b1aac1e684b6a8231a7437d41f7867e07daa01c5450d924afc40d863323221bec34e8b2d23aa2b329f7d3470d922fac56393518a8a4eea965c69b0bee330279ac4291e6a16da90cc09326a11ef61cc80930f7914062809196a41732fc5465173997e2c6a5a5c10f0a864b2a28ec69327dd07de28e8531241614740fb85430a8a2fcc55a94050a622d2c4ea8bf096972fac10b85990dae1ac43489173225114760fb851d16962b2c5f78093187e100431486c712b52d2e0fb92190a3a07dc5a553678096027a5a5c40127ba50449a386c928061b6441d88210ede1eec402920526ce0ce45a58217257e18cc328843b057e1054142802d0126338c2f78bec969710045a58beaa6cf4f742008ac7159a2b2495f869f0c664d9c2f55411a68e500ca0894138d9220ec3dd8b4b0d622fac10b917327b550469a386c90fde20a4563940d8d22181435b54038d924d1c41d87bb17e62d2c56753e383d2164a8eac2170a430b44176451d83ee48640fb851d0a424f7420091d4a6a3085c1cc93e708520bc43dc865f104147568f4810f157e475404993510d8e1b6441d8ef90f021eec0c48cbf08520e645a282df22de1bac42b5351821e31dc10b839927ce0bca8ead1e91812305c10b918b8d8e3b0e76186d8957f47a40878abf15c62bc41cc86c727ce20ec65f87c7151e)) (q (ReplayFast.packedGroup 6 0x2a92a87cb4f203154261709508a3534dfc8d49062aa1b2ac456e84c51599540e05780b10c9153eea8194faaa17110422e550985c600baa83c43f08b9526e15d8236a8cf519c51884d51761519e26784c71469447e348911ea1b31a4486c5087a14e421c1208eaaa8bb519ca2e949b185554166028407189111ee310847aaa07092c11f8e78a9ff3abc86a8245215553f6357847105c61a1aa32d4ff29fa5192a80c135283612fc23783d2826304c40bf51b98d5e46e25a1cb43165953fe5f28c41098a31b2a7ec4cb098e2f42a7dd09925de3a5aa7cc2e906fd000602f8000a9ef03d407b8686a9db53b484c82491d2d0e2e237838aa9eb0b4c1688afaa9e717fc4d454f19a561c32a77c56302721302a76c24704a239e2426c84d268537c619d8df0a9d729842668bc680430044010806100ce0ee41ff54e9a9d2132c26789f8a9d32a9426b89fca9cf539c26584cf1475539e5db84d714a936c634a8db0a9cb0e5c9c654e38d5617b2a70c4bd1f4e12da3b8c5990c25111e2238770a9bb0e64a6e54df8ac24a02964d2c9107153761cb8baa8e2b153c38a53518fde4d42a6bc2d129ae4972a6dd18f06dd535e26194d70929536630992b90a29515e364853728ad535e081915a885310a42d954d58d561a1c72cc5a31cb1534e3328512a99f189ca6748478d22211a8f3c61f238936c610b86271b62117c10b869505a20bb43be87810ff220cc2db91e70d7153461c6930fa61e34b2a67c2172972206aa42c54f290952e63fb919105e60bb4081866329721262a66c61d2515532e27191569b67014c6d954c986722d1aa63c6270c3e2bbaa62c55114bd530e31f92810c761942a39c7d328e55306313861f15954b1e963847e99af335c3f94db185a236c23b8c08f0ee152fe2729156a97b0c5435f54bb8992042c9cfc81b22b61f0c9cf54b9871a16daa5bc5990c2952d610a903aa71b1b249c6503b8a4241c481d4ad38d961b2456954b3a61e40eaa58c6cb0d923132957c8210b324abaa57c7790e7552b611685daa9574ae430954a9880e108a9a3d191227947a69a391e8a2bb1b248ae8ce6a94f12ec25e84490ae55296024811aa9470aec96f518185a24602a50c10b2725527e2e0949d80a6087288fc6b9223e1bcaa4dc4d317715266060845ca92f18cc2a79410a92b11bc9e75493888a48f2964c7d30a254ad628292b4a303042c9649180a923153c309863328211b0618a86c0a91f014c8e5d1cb07651bc63f7884b0de1523636386c91901522e2228414a91320bc40185daa90f1674a3c54858c661bea452c6ab1149520e43e9481857608d2a3fc2d122b551f6267918aa8f716742e25479879a21f2a3bc62d26a950ae10793c38c5a170a90cd219278511ee2308407098a0e4ca15847aa8eb51d43148621159551d65f78623156951ce2308456a8e3005c01683b2a54f1a2c95352958d924a5287ad0f50f020bb432f865920314a76230929c98033004310862315713006600862915b551b62ff946ca8cf519ca2e546f898e132c2678a34a8db18245da546b8d2a1a4c59454698d321bca430c21110c1519e26484cd179d519661684d11775518e61684d514b12d0e5a184c516215186168869505ed345e68b9140a8bf2c942658b08a8bb29a451e84c514ad21a60038868a6bb14ec9ae4b4f8d221a543498b4ea8b711142239410a8b311949e742e785ca0b9c01750f5906643d2a2bc8390fa6448aa2ac7810a7a1b62a29c69125b9514634586d305ca1684343544da89a18843118ac2a89b2bc43148c16a89318d49375431a86218843118ac0a8632bbc3148c14a81b084417653e988ca5122962c20104394a5636386cb18b144f61088520a0df1b2c94a4e998da600bc1728e989e6b13946404ddda58a194c32f92dc999f44a44148663265510a632c930e83ef105c0fb868d0a92333c2144c0983be06ba214c1f70852119ca26442983ee0e1c2a484670a521a34945833f0c5e18740c4840120de10a460a8c8115de300c36394308853152423385290d1a4a2c19f862d0c5e18749ee8189080214fc79a84c3084a124c081838d181210a436393e8981330246ee913c9e6b1a342a4928b0c5a18bc30e8467080250348e2842995e231dc049821728a2040c24c838d08523cd43dc865b104151460d987450e96464436c865f05e150362a48467182e1b1ca0683391639513e31791bea0df31ac6008adb0d8e41baa22c62d0b914ece83889aaa29f189ca22495b8da6453a1c3c95b03ee513c8bc8419070e4ecaa27c1f708ce256ca26d3dd2765512e2728d40a76713949d9544989ca124aa23c2ad0ca1511610b8616a86b1ab42d28686a867313c2998c60a85f14fc29c8c4692b7256c20b415380de054a905d16f056a09a2382c7050d71453e16f9062a0df1514a184ccfa51618b4837495b999e07dc23385490d1a4a2c317861d0d92453c4ad85992416206c19c8a9105a20854a17520b83ee333c2a4868d251618744ad914f0802085c9dd85990a92119c364881b285e0ce4905542fa3221fdc178942f0b6d256e8a785490d1a4a2c316862f0c3a1b245728c0b0126256c605529f85a2041c94f81b2a29f1a342a4928b0c5a300c837c45509c245ca667d14f03ee41bc3468549251618b4317861d08ce14a40c486c908021a4441086d90f721d2ca0683392866) (q (ReplayFast.packedGroup 6 0x8ea2adc55b0876149a7a2cf4520b23ee60d481a31f723a848144ccf826a0612214cccf0caa10a2667cccf0d6d0a563498294a4df043c2a193a2a4b73f0ca8491b8a41b13549e9519ba3362b042ff86050c122af455d8aa323e70f34355859d288247cca3b519b9eaa20548cd51f3875a47cc2f8519b954618043038abd2a8a2aea7e1c5a3079e17c21c4c6810a5214b41c4948a94033f0c50084c713f942fe5668add0992281a7e1c4d5099e2b12788c47109793a962a2939c817716643fc8805017616ca289d19b0a25175e2eb85d121dd1c3e34c870f102d34ce63a8625182933fe102823893df070c71a49df886a4b924ecc0e100c2075c1e249cf885e0ddc1df49c98876026c00c841482bf071c0af81ea86bf0d7c37649bf87fa03844bcc5852a0d25ce06d843b0136006420d495f8a923a924abc62f22d9254e10a930e926b14ec9ff48f19f86212a474d193035d238e29e87ee91a7043c65f48cf85a60c82458c4d525b9225616c82f6910f33fc03847058312208a2c0c3a9264d02f638285810d421abc47882d101321a9c4f786c7017a02e449f84e324b634cc4af8573020614f491083a9139218948ad45818e0a1a9c35586af0cee026405e80b9000e16044ef88e9126a1b1c271925b12ae15cc29e92210a920ea44df862529ad160638292f901321a9c35780bd0172138c92d8d330ae6040c910838d0752221c168889512a6160428e48958a9219a433b83f50a7a4f944e786c729ae1874314916b1161221e46793e511c51c16469925b0a9e1aac347809900c6018400e801113b23c4444a8973110e1c140ec90be912b496c2a786a712f221c444a84c7108d25e64bc918b80c6018400e8011217f04740bf4979a4b61a9c0ec854f0d1e1c144c285ff109a18d44bc47058a76131c3824f118132276405c88d30156018c030801d002204f426a811b217d276605c88d30d420264055806300c225fc78889d9111e132485fc1eb1c712766031806102fe0d8c0c148d38d4e1aac35786a111a62764478809913de25fc05c80ab00ce019400e8011127e13c4447811b021607ac65f81df0eee3e247bf911d0bae49ba4dcc53b1367077c2bf48d38132130c35780071366232c46984f10a76462c42e49b38d1e130c35c88290ef2001c65f92a309e24c8a4d6c3191f0926a6353806700c624be236892e929b138c985492f8ad2130246ec543090105060a0813f1cbd22b63418675061d20f62a48526813302644d98007102a24ba05dd4b7041e095c1494099907a26a434994f3273620f44d480ab0022201c04c862f05920cdc4c58633129a26b42cd86210c2a095c9064099817620f4a7980ab00ca0044456894d01320d1446e80931e65269e319898b8c5e0b2432840bb907a53cc4d486930d6e209c88e8807129a26e44d480bd0176019c0328063135a19242cd86352596188430990bf0a9e101c46e91ab08da262a41ec83d0c0a269a41ec06700ca17bc97e8633107a26e26bccd790b8d565e316959587523daaac9c5e729353a6e09f8e9a8ee3187c3b854b78c3e52da811c61f204507e60eb81f8aa9b151caa6543d8c6250f2860c6c7218148862a49220ab2300ec1ee83730b5a11e41d0533181064cc2ac7c0452359563629b881a8bbb152c2ee558ba30a045aac4c45b2af1561e31694c2ab0b043c93c558380a20ecaac0c0e519c155fe74f957da32649e287fc4f921fd55ee16992dd820e4b728bfc64522fd15962b290b8aaf30d241a380c4a7c713e49f153aba7562edc2688c28aaef3ee475581411fd155d62a88816aae7011c8e84ebf82d63adc75f8ecaaae304dc9a9556f826e12f4a9084baaadb04dc187556b87a2190443e556985761942ab3c6770cf20402ab2c59f074e1702ab1c5350a82252a837c5c90b86167c1d949318a6a41ba440c88109a2135443548819102135c49855618d5e12f22f2c5e50d0d517e35685f09687517c5a1555fa3a2328a105c20b04dd5576321826eaab7346413755598b424f0aaabc12f0201555614c829b058609baaa9c21d03f646e2aa8c25b21e5553e4928007098e24ba140c25b050155362ac8856aa7b42247a38277218d545e3048b7aa563096ca8a92b10c29321664f953d1909430636686c9173541de314862316e13cfe045808d22dd3ce604795169e473c8c8608f3f04ee41f2791cf2304e609f479c4f239e4609d483b4d15993e345464a42ab855609aa816c46d2059552e362852aaa933d2420a554784b60c7aaa2c62d2882523c9aa5499815a5262a81d5030ca1550e02985c0aa8351b426384cb2a7f17fc5e5553da3ee35a413a8c9aaa7707f4136549f8d0607fca4f5539839a03e409d4d19815e34626edc0291bb5545e1bd802e9ebf3d7c5ae84cb16ed3d7e26395169c7338e47c68e23028a3d7aa9bc22d184d3f76164829a9c7354d471c814b1fb954d609f81411cb94ea603193a8aa670b24a98c2932a370ad41374d15844e3452a2fd45f09a2546aa97c1d502fd54b61089072aa574c2492d5529a372549e15c8236aa4b4874a4584b6aa470af4324552188920f4aa8fc507097d3afe1ec8ebeaa3b522c296551b960a2c242638b10aa17542c32855198d5a542434342858c520a12a7dc5ff17bd4bbea7d8e6725de419aa8bc4d116b154561089272aa27075c25f53878d5e4e1aa88caa9098e) (ReplayFast.packedGroup 6 0x37b2997c4c302f2040c61784b102fd4a962618179020630bc0bf86e30b2615d42588c2f02f204f44b68d53196a377c01980cf07be44b68968070985f25b46a9817912da30bc0b18dce985f25b426186690cde12f41f98041185d449e3458045044607f410f86e50dc2010469f829699bf1e843e54c2f8352337a0bcc10702f21a243468a53821e295a14ac54f04cd05e64b684c3254a043c98984c30d1a08540bc829514a630bc51882eb872a290214ac68d052a187c52a41798d1a08541758a530d2605e4332923885d7130cadc868d185e28c42688a4f05d62964348912714a94a96345868d25590a3e14789cea3f7189c99742eb8dc6363495282bd2b7a56020bcc5970d261adc0bc882905d61fd42da45b1a3f616c2ae8d2a5068e0d24ac055cf81b63732ae6c3eb1bb14e3630f938cab9745fc6c655c98ade42e299acc33266a3182ae1c4cb2b85571e5e49335176502ee05d8aa4ab8b02a405b845cab87134461255c1808e32e2adfc68b0d1a32e2adec6690cde072c0e384baab77309c26a8a5294cb131c2678a64ab731a3443a55b78ce21b94ada53138cd219bc98955b59e7e09e2617c6690cda0f342f5866f096e113425e81d50be2190c22c8c2eab67190cac055af8c8619424b6c4c3021e25b2617c0630d1a031412c813510e925b6345866d0cd21a24346866f2b6a25c4619896d0bfe18246178bb32b5e56caadac66d0cd21a24346866f0bf618143038c3912fe260c5dc83cd2b6712f42f584b703aa11343218459018956be345868d17660f3461754d98c42101c29b94d8ab57130425d84e320a50c96169825b064956a610a94f0a95b1a6ca5650118c5a40443285029a052002432855a581e634eaa08c54322b54f261099356a6f30ae496f533f9d42149a997c217085147068e0932ea67b09941985035802e40d2983c30704694bfe0c888249f733ee48ab5173a2e6479625085eea2e70ae417f92dea13f0854214507b8c62473281bc6310b851c4e34a85ff112a1c4c3864895845a2252818d02f25fe39c2817d02f048a090483f502fa0da092c84f502588ca1abc09a84bca03f1a3436885490dd9404631d9410a01315449a14ff98dce1bac14b474d88ca455c3a684929fef11948f24cd78a6a11842cc83990e4e101c66b4fe992b2152c2708fb980a2124a799c2d9063d3bee7dc8f331df53f5e024809e9fab023415b95809f7306a477d4ef58352068477a4f79856e09ba7bbcf772112435411f90aa9eef3ddc126824321313dde83d824720cd3c3e2a187ee89ef13dc8cb4efd9dfa06940d08f0e9dfb3bf40d48ff89e1b3c3476c4f69803201e27a2cee71eee068c7c64f0d9ed2068c7bf4efb9e1a068477d4f33834a3fda760cf911dd6068c7bc4e4d842a08445464e47808a4b12702c9cd042e230a6d1c8a9042e25c212cc2590189347e1228f328f5b4c1c0a881451fd11d4e01383b48e9f08046d1474d81e2014468f47099d82143475e41ab835625620f0c509033106ae8e481a30f9a06ac0ec854b0d1a123c2c981d722e61d34199928b06760dbc0f080f326f107864f283d5267e075c02880cb0aea3f5472681bb03c21d4c384874f1c0a0de499e474f9c8a1d3c721808d1fd91d3e13a829f05811d362a581ab2392068c0ec848f0b2615d4750874d06b61d3c25887ad1c8d29be104826c8f5b068c7dc83df20491d3e7508051034602440ec8185022a391c7a28e4d07d23f5c07480cb037629bc9b9474d8a96076424785931d421a340d580cb2392068c3e6917300a202042ba86ed06de27947268fd5037607843a7874d24461eb2702d009203e38141228cf320211eb602d81d707aa4a942ac841302520bd41ac829d057a1eb43169037076a0de4818902f07d239227eacfd51c520fa47eb4e4dab5639340a28fd4a2e70d743275009a0120f7c1ee8e4ea01339341f090389c0b3924804824b203d221e1b3864e8f9b36fc64741abab5e1ba40ec8959091e01440d180cb239215d423b87cd110e38141b789e5035638a47ea95ad225b56d438e444fa2e614b20d5c1d92b5e1ba4702836f12b2152c247859303ae014430e854f0356024404580f3023e49c408a833b067e0c5c9e4844f2b4a18c48968290ab4b569441f95a8a793115499f4e05ab5e1ba436d854b0d1a193a443c13d279256ca3e6c1d912b2123c8e4857508ee1f34079854b0b2634ec0e88e048f9b06ec09080510346032cad987cd110d56be2a581d912b2123c2c98051239215d4346928b1d4256ccad755b58f9e136aad9c1a3027a045407895ab110d56be2a580cb2392068c0ec8959091e164c346928b1d42323c376857508ee56bcad6871d0f9e0d6c26d8fb8ab5f152c8e481a303b2256424785930d1a4a2c7508c8f2b5e1bb23e6c1e10e9e1f3426d55b186ee10bc1e055af86b6391aad6c03100e156ae0a881471c51221e0658e4d1faa00c40dd8145110e0782ad4cab101262eaaad3c093140d569655980931759568e0cb95a1802a00ac1da54f9805a00aca7c5037885e10dc81b48eb81c223aa89cc0450446087431885c08567075489c420384060acc11a559fa09a01140579214a2eb010c8ba559d8086046aacdcc5d185e131c638559981ce53ce1f98078a7cb093c70a532386f6522a3f2c5cf078e18f63f2863c9a1f18bc68752f98a8e157429450298576)))) (q (q (ReplayFast.packedGroup 6 0x1ea420847bd9dfe3dca3d4c89f0d8a02a40098079242a1d5e0128013043a02d411e80b7067e4ad4a9188f513d2230c4f989dd042218d43de4411913e0cfc20846c58112023431886c488231cfc07680b7016a02cc044808d01163944a9184d90cf257544ee84110d7e0d8c1238e031c8a068c72a473f81da02d401282350cd702d4059808d01164ba433586a51ca11c2670087091bfa09cc701470984ea09dc73245578c5a194226cc0b5016e1924012823d1cfa174c20840ed81da13642ab46c5866a0a5a2abc557139a17ec4ee80b7016a02cc00d80a9011a022c12c85ef0c7e3944335c6792369155e0548013102a01e2282c91b134a259497088c489b303b426c86a30152004c03c92150a0a1b0226cc4d901d91466724898289b327340548013011a009490a89e9067240fc18889170442230c109832984b641ca076c0ed0652136498d89dc89b303b42fd931b1399064e97b8e6081db0ca438484d901da10442e989dd0a32064c8cb4519816a02dc3244411816a02dc32480b5004a08f40478e7f011a1042076c0b5004a08f4047808d01da146473f841188223a1c2e789d68a33174c4ee93770327174c04780270026023440a84e512720edc1ec8e8d1d6a3aec152842f06ee18443f240ed81da174c4e189dd102a181c49c40ed816a009411e808b1c8202cc01185191c5a04ec0c980ed1c2a056473c4193816a009411e85191c5a09e418d808b1c82023c73f86f91d0614340e081928a3302d4012823d0dde155c37c8e828327023c73f8377085e022c72080270026064c28c873e8aaf022c72081bf011e39fc1bb842f004e004c28685570fc2146691283bf07aa0f641da8e7a89b31a9c33c80b5016602340458e50882339d43088e86865302d4059808d011639ac19486790d5a3942194c4110eae0ca40909381016a00942f893070be239ac75e86bf1cd610443ab89cd13e62684303894108aa26dc2a88eac8823023c04595d71cd6136420888e70da202dc05a80b3003602a4047808b0d8a19ac37585190d5602d4059808d01161ea43418e511e7e4c6c81f89cd1306258c4f4891711860e6412d8e8c8f5302d401285f1260e1a1a26cc08f0116151c29686770d021a142f88ebd08aa1afc4e6860712811046473802700260ee2194c5cb0e12104426c875711ce14240478e3706ee10bc0448df7004e004c1e387a30772066c1948e328eaf136473580b7016615cc74486ab0eae161470e475788ca138425e44d99cd61c2405b80b30112009c009808b095a128c3ab85731d1215d44d087a91c3a11dc2499157076a27941ea913b09b238249c18e5c89b3023c26c87cb0f42273c7544e1d93062734384802700260ee44b183ff073225041ee8eb68f53152c70e89e88eaf02dc05480270026022c473954d07720ffc22e44119cd6023c046808b0822390c7488e2f1d2a14343d44411882239ac3d480b50166023c011808d01161d5c7638e3b1ca204ec95b86850cf227cc25b855109da26da71dc08f06023aa23abce6b0e121d5c3d4c0b50166023c011808d01161ea4728813b256e1a1429789a08f53023c04586ad06020c34a2f86810a5e1afc4d0475786ee10bc2e580b501660234012808b0d560f1c3d487571c763944341935e9c770bd418691091c82143474144118e12104471d4e29891e0eda208c08f1c6e0ddc0458e29086a14340448df70b963acc208840b083a3a2caec8e329d6710d49ac87b09d171a7c0478e37011237dc0138013083a38cc1da86bd07713a2605b80b325aa15ca735ce6b25e227a4047808d1d163aa431f86111d6139ae31f80b5004a483c2f74e019c02398c13e8e889c3b260c4e6808f004e004c4b183b90732101c75a47099cd63874384863f1d651c2638489e89d7b02d4059808d01160bfc7284eb3811a3a3c0478ebd1d8a18444f44709811e3af44e6870908aa258caec8941072a3aca70ec69f0d7e4c6c34f80b5011a009404582350be21a0c70e849eabb717ec4e655d9804e004c4b183b9080e392647389a08e13273405b80b3004e004c384857311ce258c1dc898307323aca384c08b1c92023c38489a12baf11b42974e7d9d8a174473e4e6b816a004c01282371cfa090c1118e6aabab0234747808f1d7a3b1430889e92732275a9c5c605042a4e2c38655d3805a00ac17455bd822204bc2738182a96b1b2431085450fdd4d6e30f94b483170a6414d935b03151b5e36b909f8c0a427aadcc6cf0dd92dfe29c853f16fd4d3631883af2699564e14c80d9013549962b48d9e998714fc3f7428985124992508c10f142119ae371866b0d8a022c062444b8896330a997c33f068a227a4b6c1fb2b2505e64b681791b9d4cae3fa932b0cc616d297fc625085105e61b18178a54b35542f6412781d6049a890c695246e1482617c05322420eda597c21504222b620bcc10f02f12be633182ec82f3130c0bc8103185e05fc4b6868b0cd21a24346866f254a4cbc09a8b2d164e12dc10a854f04ce2cbc883833f16464bfc57c532f898605e40818c2f02fe4a94997866f0cd2130c25b854f0d121a343458c33042a0b44090870f1882441c19f8c2125fe2df2997c2d1098605e40818c2f02fe25b409086952b794a9695284c302f2040c617817f024225b4344868d265e04d4adc8c2b164a1a5416895bd919a0be2adccd530aee) (q (ReplayFast.packedGroup 6 0x40fc95e80270b56076404a801b084e25644c7876910f61b1c790833f134921ee4c7925d0806236c2a78ff68ed3006c26184d1125a47c41d48756804f252c2d581d90112259c013810f207e22ac21380930e4632ec8a947238126043c0da45ab8b56006c39187578c0a264a391c5ab012a006c391875709862564900898f09a224b23abc0890116139c20f472393364af443d89668c1f17f449645ab8b5640fc31688e704f6006c69187570e461da4364860f24ba20ec40d87c72322221408793f51381221645488d704b60ce447f476991ce006c9ef897c8e47022c473827b00361c8c45d897d098e1da2391d03f0026009408785190e4521ee08788ba8ed355344d84723803617fc4bb45ab91ce006c2d5810f0ed116ae2d587571a46239c13d801b0c1e184439187698c0a25c2391c6c9011e022c787883b10961f1c955846d2a9a14bc2a7934312ca274c4de839926b918e608794108c5711849c245ab803618144e3449f84b6023c044808d0116024c79b8ef7080e0644488441f9e2a3d1213dc5431ca5025604a808b0a62023c94c92bc812b127c01180130c72239c08a87570ed2004c31c8023022a2564083801b0c72004c0118115093e1d5c43d8d230152022444289b103be377476a827b083e16ac3158723012a485470845ab802600942d485ab04463df2442c107110a006a43dc8e700361da426a8959131e26c420389508ed321ec437840711191d5e0478089011633643b48de11ff918e60098023023624cc24f88750036348c3b488930c72240c364860f0fde20ec8ad881b10521f1c16982d12322506447f88d705e61d5c6d149339126006c24f80130046046c43a88bb120725f4267888c91771da4691862d016e02d4044808b0d921844307883b1ef6456c40d87c70cca0b4c168919105e6083ca3b85c90c920e3423f88ff069e235a449c01b093e21d444993a312f9224e0098023023621d4442c7691a46183c6ee4769811e02240458cd91ee9192e0838ddc8c7322142678970893f02cc054849f03d518de00d86050bfe22d4a3b88ba893f127c00d84550c12006c3028932893f1a2c316903f093e04141a283650c5a02dc05a8013004a19443248519843a51da24fc6d30666451a213d00b202a466a013d56312ce14dc4a4401b816602a400d8519093e26dc0138427134218dc0f5889311ce260c264864b03be18e2325c8e70046004c08d463982123e3231bc08f01161274250852e884f127c4f4849f004e224c28c89b703be02cc05481eb084e101c4b14427811e0224011801301163ff408a8cd8804f02dc28c802711ce02cc213932f0ae5109e24f863700360f344ee89e907d6009c23284fd0a32239c4d08963080e109c37586e70d1a26dc7fb86391e7e1a0c2e095da8c73023c01180250116245c17482790322455481993cf0aa227ca31bc5192b89109e0138519084e006a257c3a92605109e05490bb07d64c0a013c49f0a32006c4c18903084e27a44db853b004e008c009802512c618846cf8633095e470c4ee84f12556166c4d084070c2620343dd8423071a0e6432589cd0b821a048aa941b067e09e2257c963136e12bc95589a0895f14ec23d8768884f127c48189e90d921b3c28c89b7130614ec09e801b004e00942a7894113ba12bc25592ab0962166c4d084611b16258c203862119ca14442e685d10c6e18e43eb87d910161ee416784270dc218b46974427804e023c0458651226e44fc2118427073227342e49283202639fc7f180c92661362e24f92ab134227a44ee859b0a9e18cc4b18ce5880e1884a5585109283146400d8941015251044e1c3eb2175250624f89e90a3226dc00d89c3139a260c04780270026023425083cd12820edc2628397221643243089104938718fc481c49f0a32023c04589031386153caeb49c3893e27a400d85191385279636880b70166023c045954a938726dc4f986c7130614ec4b1862113860f349a889dc938702a485d490393d226dc4f9898313421544230913112c5127e00d80270046004c012849f102a470a362c24904a23e8a24fc903016a02a40118013004a4c6c95b889b00f208d441b849f09ca0d8408d86c510ea08743f28e13049a3862481c3cd0035146696a89630a32240a49cc08b2a99246e1998f3e8a33150429b8518920740fc461896313d2022caa689a1080e18849dd4769879a2502076c0930855006e076801b0ed123d66728f6684b33c1c7f881a51ef9006e98d889f003602cc05b80a9016a4c6c12c8013011a0094045833f1ca219e435f83610d8a08743f2c24904a2093c83246c58112004c046802505221b14111476981da093c1248769122e0ce419f88f513e60b4434c8d8a8ed327a4076824f04a240fc46182818c460a043b4919124e51f2e91289ce8f53240c12d899a88230b7c79f40ed88224c6c0764757811a022c16f83308cd7069478440ed81da27744f48025016a08dc20880a90026023419c903f122e230c12d87a9242a0c444618013011a009410e952c81db03b4a3b801309b3009481f821c882303b420884d9004a338c33544d9882203b426c87568f533a3c2e98e748eaf004c0468025011618b444f835d22de1cfe10e86830b851366208873f011a022c44f833f06620d8426c86790d7e277239fd03f0152004c03c92150eae227a208c0ed0e7e) (ReplayFast.packedGroup 6 0x6c03080010bde0aa402281fb005e168c43e42a98c6604042f78eeb0256038400d878b1bba2792095c1011c0603847008edf1b2212fa080c43d1dd6006c030800102023b74123824d1db23b5c02281fb005e0de41c2913882033bac00d878b01be355476c83f31b45031e0738e0a800300ac4fe8ee302023b4c000842d086a10bc7748ee50a4a106a000c12b1dd2031c000423d936e3b62063c0c71db20abc11e40c7857204ac7748001818e0ab4768801d00461e2c420843f1daa03140dd80e11bea05140958ee902023b4c4fe8ee3055a3b4415480e9240e000404383db1dca3b842928412818f0074011878b018e0f12095c02919c23b6415c8de119c23b6415c82ad1da2070c0808ed3055203a409591f9010a3b6c197926a825700a409585cb046d17962208eec820304046fe423d936e3b72095c9fd1dc60ab476880e9003a008c3c580c7018a10fc21d8ee902563b92080c029020208f46fb881d1db908f60c48101047a00a44c18988847b27f477182ad005210dc77682bb0bca08f2080c1011dd526261568ed1010606fc07482a923f104060c489fd055a0074011878b02020aec4c4842d138e03124c4c2ad13fa062408082bb13a63b440df808300b60aa439a916113122122080d567065a17ac340810093fb005467289fd278237d2672c3f31bea27f64fe8cdb99b63b724fec2af00461e2c37e4989805237824c1c2f504711796171936e855b17944c18edd055a3b644c489fd1be9260e67285e5015e00544c145e58bca37f676c8ce1936e27cc76e49d3803a008c3c580c719c117964e985e48bd317842f48686938f039c0708dfc8bcb00a411a42a985520a740148235138e0aa2165c5df0bc90aa676c801d05523bb43c584410595382e1588ce09c13033c0a880709c071d5c76f4e019c023b7477580e10a1e093476b4e01887e03843c58eeb0036355476c8da38486091c76b8d3f1db927f61248eea8f1727f476c80ad1c0237d46c58ed51dd6380c76e82431dbe3b5c3ab850f0f163b9c7048ed10f4e45840a38da29c133bac7008df513fa3b641ea83f307f23b8c77085d30785380e77589fd048e3b62700ceeb13fa092476c4df781a6034476a8d8b1be9368e0db81d3039e3b44923924a93fb02b405f8da31da238044fe8235002e260e4c1921493fb27f46d1cdf71b4638026fbc0bf046a005c0568e0100f20fcc05f823503f63b5c7018eeb049a37da701c0bf046a081c43e823a9b47380c11881211dd6368c76e824d1dae0114111859d239244e2701c0ad017e08dc11d8017242a0c4476f4e019dd637d405f824f1dae3b7c17f904c9bff074ca894dfd9bea094476e4df78c9a3b726f0c2f5046937762288d549b473b4415682371b46037c03c83d5242a04f46c58ed51dd60bd48e495990c9a3b847718eed06e604a48b1922c9b473b4476f80471dc2172c6c58ed501be3bac17a87571dce0f8c0a3831100fa0fcc771812922c60f0a6c5cedf1dd61ca476b824d06da3b72225c2bb0895348e1f98f69226d1cde0bb88ea845f08bc39b88489a3f06ec4fe4ce59bea336e1288eea99b3082413742cb85420a9476e82cb1db532ee1bf924293fb3b7c1828ed093e70d8476f49e59dae093476e49d3860a3b7a409c2a71025271e17f8ede936f091c77549b18a4a45e24c9c6f92a45262677582431dae1e2c76f498382c63b7a4bed075119d25dea2e946728de135c2688a4e92e3189c3128ac292cf1194ad54965899e135461244a59df63dba24ec4a5093a1a1a4a8d0591cae05247ec494b8292053c0a88f569293280485f4941821e296249cc133030524ce09c891b8d5e12ea488c107021e27f2485c02d040e4f0c1dc49078ea24dca481c373245922d645a8dc891ff010c08e48d782f23722094c1bb02511c860648720918b014408e48bb8092047245ac17919e922be6578179190d22ae1f38dce915322a484490ab04823aba454c8a90492090c73348a9a0ce093c73c4331839e0cc2449c58f1acd221644288931c06091c6ff48938492094479548859e82347c7054853a9da53fa28dc1d10a3647b2391c6c510f6214c86d8cdb048a1c8a429c885049209444294885a092091c0d48dfe90f73ffc97a8e5e90c3527c10f47698ae62794062475782f623aa362cfb50d8a389c1228faa81fb03f40cb472383523d02362c6c5048e38520c9d0310e461f940c9473f88f20f5c5184723a062093412782431ced18de3128aa28c1f1a8ca5e4519808e01e21dbc017005a0eda194c5430a8a2fb204ac013004a1462013c62128ad006e04a903f004e18b42d581050622006c009808d004a0874a3b863713ae242c10883288b57004c012873f1235006e2ff801a8af711949ea440387d61702013c01b0c0a009c3658509012a004c04680250446271c81f88b50422100c483810504b60c448394403938e40fc45a862312364af41678860804f008c0098027023a006c473875711ce009c081894b257a266c36486210806109e1078ec2880718b4473801b28ee17244cc83a90c1d009e2d581d9004e239c49c903f04f6023c045846d0a5e153c9558427003615ec20184c710f615f22bdc42711ce26c44b58951115e1b243b4440391ce15ec20187e90d8e21ec3a189650e46231243dc8e70d8e3c8419f89888ed3454c3914403880614f429d8948804f))) (q (ReplayFast.packedGroup 6 0x40f273ed2fd298539ee0a195349a2b1b4c68a4e778da240b273ac3371fb939ae35794ee88f714d423d4e678a6a4a72732c2e1286939862a183509cbb087c11181fd1ff1396e06b8dcc907b119441e81989caf013c8d64e5582de409a729c35d0dd9240e1ec8902857319dc8a2423b857208ea6cbc3791b2d392629e8399098e4702722c4d52312468a360c5690a92441c9ee890889ff13fc3604e43898620da44ac69b112939062b690b8973718bc1648b9b1fb938ee34f939925d24d5415dc2bb209938de08983ab092d38ce118820c9c6314e40c892c89c5f0f343558465096d38b69109437121138a60f4927a9c3b165ca564e0b8d164c5a156c4410559380e34986b69a2f345c3f84e0188a656226fec54b27c52226346888891bb043c46e4df9821e150c0d74df78d5612f26fac17500f937862cd86350bb51a8634486a1284d377607d82e89ba30a6c14883351ef1372e2c88d669b4701447144d91a86e1bd26c5cddb2201345e68b85929aab574c1c14d2b897a03c4a704d2380a2123cac54d1f891e0462672c30f0572031a670d0431fc2051473c4cdf89ca46ba66dc5970cb1216e34e885a840b0814a4d4c6d8d2a3302635c56928391ace09a91cd0d665424aa945b390421b643fc878115f216ca50dd2b7102a286a622c6912419304e6958fd297fb14eca5d4b9b843e088c3178a6696a70fec1d845798a7a15e259ac68305c60b846a89326964326242d3918d25a129f630f94e494cb17dc3499238949746cc425878d0f0e534c19049fd832e06740e88526820310cc08049e58a864b624d9c4350aee0efc66f84da92b710c42bb855481ef03dc9de48938c4a188463b47eb866e18bc80f464ba67e4a622fec0f3038a0662241c549090617f432587eb080e139462d47eb890615242a584e509ce138c3f5916911251fae20b8c6d14fe077c5f28ef111d6396a325c4e5183117f679a84838a92120c2a585310dba130c2fe8c6b182e31642738a7d03be192c3f487eb09c61fd43a1882b17c644cc8db8b5318fa256c5cd81071d3d256e16f895b254e16548068c768c97130c2bf45fd8a92122c2a586e7098626cca82864b17fa139c52581df09c62eb42fe86bb105220c43a187ed234614342988107035d17f630185fd1819192e2a484070c9627924e9c2150c0a50b24d9c9b313a6138c2738a3e93a7274c325c4c30a62188432549f38c0a2f624e9c4e3175926ce2a492950916152c29886e70986274c60289f30c3e3034a2085fd287e1ad441887ed09ce26cc52549f3891614c426189f3181a180c2618b7a93e715245fe85310dce17f441d90c50fb6195c34a943f0a2e2c842ce819112b62dd22fec5fd0b82167460949d38a924a5426189d293cb139c53049d38c4214c4a8b472b89e21caa4e3cbfb0c522b522dac2150b6a0bca4dbc4c7218926960b8902693470cbc2914995808a47424c7c6cd2031254e30f92ae8cb70e644a9465987321c9a2f4c65b225113a627485e9131e1a4c6228099132a1964274862517e9265627485e9131e1a4c6228099213e1966ac38c4289d317a42748d8c8bd313a434886590caa31242f48c510c0a0854176877d0ff216cc3128bfc8b6b41c42da45a38b460f3c2f546b3809e01140c145e9932a1a443498c550b3a1a3c2f48a610bd60f345e3860900de51dca2091c919e63aba2f4c9b70d2213b44ca869318aa1674345868f0bd60f345e386090bd233cc87c45e98d221a4c62a83cd178e0f3c4d286951676268c26586b31846014c67984652a1237442f449b78d221a4ca3b8c54932b1a443498c550b3a538a359c4cb0d66119461146b38986132c3f88c2289d31a444ca8c490d2218cc3498c5518b2271ca3b944100a6083c2ce868b134a1a5459d89a30cb21a3c32a84e908aa2f1c30482ed0efa20146798fc32a121acc017821915ae188c30a825b170e1b4c4ad90848d674e1c8e48cb689d31a443498c5518b2271ca3b944100a6167434589a50d2a2cec4d1868f136e1acc3048bc7079a13a41d292e91b965464a84823108e232ea4dbc6910d26315462c89c728ee5104029859d0d16269434a8b3b13461a3c6e889b704620c1c9c38cba936f1a444d2869318aa1a5459d89a30d1e4ba47e19509136d271e3488c510c3e19643028215296526de348869318aa0f345e3869516761a3c8dc830f14c2129c26b90f8932b18fc4ca4999820e456a4cac693188a1a4c34a8b3506ae26544cc845b2b9526260158df893072994add423d847a3d0479382731e752546abb89511eb6053c71849518292050c70d47ad8f5a254243ec2d125b921062739156903b150c08792f309011e2e3148fe48e5f18a404985452249179633a8677230d0f163bd913c8783096c7994385817a54aa156c2bd24d10aa60798198847b08f4861827720fd08f613e827520f104061ba9252800300046fa89f319b5031e102823680033bac08080011dda006c030878b047a031c76e412b808e4852080c0011dda3bac00d80610f160aec07080c50bca000677580010b96173c77180e11a450006775812b00023b64070801b00c21e2c4db8edd055e1144062400180020c9c09581011dc610dc77591c91dc20f641b983c10f56038402f801b1b163b543c592851db60a9c1548d1f0e5e37dc6ee8edc85533bac004920913c900060808eeb0c66) (q (ReplayFast.packedGroup 6 0x2f44a6802108aa153202bc0ab08aa02f4447894d10e2015c93740ab88aa02f409e80ab063202e419c894d004214c404c823f11f625fc26a92a305a6514c1a28984847f132408593ff12263b444ce40b9929a11544d483851c2902ae22a80bd017202ac00e8011047e04f44a69320847f115405e80210a6202644a6885d10e20d44447402180421154884402180ce018c0108ced047e0074008811700ca018418c92a31c363e941248fba847f00740088117220a4a8c1b0801f047d008622a80210d5e0ae41a28385803a004408b92a3015602e40f5854f01320194030930909860e1444781df23463dfc70887e9048217ca1c2d2a3070a14ec9ef4385803a004408b887103be4b0215cc06500c60c4415c910a80431154010913308aa008400e8011022e02ac05c81eb01320e1418c84c31f0a14fc44793df10e100862a7845507ea018c030801d00220cfc28984f12626217408e817f06d2008242ec06309e23bea289c9a9017202ac0f589ad10e2218c42e851310ed26b600e8011022e26b270ac06700c64fda010c0210dd9007e008801f2136087211fc06500c241a47d18e15047e38627d1c24104963e8a84dc33707ea004400f8d49263141a603280611f2a384c1228f969cff41a484d824b1cfd44ee346854b2b713ea627c806300c207a40c24f5980ca3d647d440218c5a008249bc549126d44e63108cc0a26f1b2cac65133817a019c03184f1261233b2894c0a100e144966f28ea89c931894724510b80ce018c2789560a213138c76f510580ce019403182b92355440e2cb94889d03092c74050e3841e4f3286dd0db18e2181c5ee50db8c0217ec5eb432d8d0619e433f86850be2528c19650c997aa349c55550c3856a3b1a85fd3e705de197c33293948d4740a41168e8489ff1a8c27f46778cea19dc27d9186a1731a2c3699451271141fe27e9200a0f31a34a7b84891cad41d63538ec5097941ce2d081fb0b8541968119059a4261dc2824c04300f123d62c4950684b3096447a503b81164d0212cc2590352068477950339e8e40c60d4905aa05f1b941b7502d989e1544630502581260002096c045025a4f027ffc631052d3cde0428081010e3cda2f0c54b093504b68e481fb0bc240947ff81fb008a01849048237025a088c05a8f13227140961fe91c903f60fcc80ad3532271404e7168496874311e401e83a0a01b1cac23793ac9fff0114111859d227117860229215015e49dc8e481fb0bc2177c89c45e18bc2567c0229215015e3ffc93b45e1808a48540579277239207ec2f091389fff07ec87182229ffb3d1c0d48fba9fe3440446285c69fd3012c1114b9d8d8e1b345ce4fe582e6347a12fc1f5054a097a7f1c543021e3b0a7efd15529c53f7604692ea9fb307dc4844f099e124552554c4cb098e2aa27eac54517493f0e23684ba9f6b150ca034eff83a604ea130ceb304c2273a750c6311dfe50f46a845238a463a8428d84949f5719e434185ec9efb531c572862318e93dee71f8f758bf64eca6fcc1911bf256142bb94730eed3dce0ce91ed274a03fc01580c107a6130222bc78d0f0e0c8433284569edf07448f6415389a6054a7b4c103108123fe23284e711fd3b1635383791d8a0f4a47fc4931cea3da47fb40f589e204d40c088ff005211c407a872b2a513da61bc95209ecf119442084e71cea38b41bc84929eb7138c08c475380261d4a7abc6930bfe1ada7a2c10714453d062a88a4a9ba3573c6e84f358ac624ca706c2330c86538a0a3c1471c19333e8e48cce9dff3bfc2e04941820e2502795c1191a720452790c02b0032047278ac68326f93bee008801d00c23bea47fc135030223fc6674f09aa424d4a783c6e50dbe51dc2ce83a729ee395a6fcc191021e37e277fcf1304361722289c5430322118428948f1a34e043c47845138a26208a525c1910a72292a778c0b52a123bc277dc11d03053be6041850d0862029a77bd18511893bc635792169ddf041c0878a4c886710cc8fc4ed1a5e64a6a529c10714a527062708ed112b115fe78787e9072613144e0857f03523bba776cf9102823f7a775c68319c93ba607e9195032d12e623684b89dcf187c60b4ee5980a39845f94df9aafa37e2771c10f020e287a25cc4b90a4d1c3e2a781210e1d3b86236856922061a9c39684ba8e0b1c14aa64edf817a4c2a25cc46d10ae1cb425c4edd8cf212f24f2c20f13c93b6e1fb913f26a53b6680b8ed789461cb442b4abf957e30d276acbd71cc22f22769ce6118613b46aa68559278d3b1e33c86710cfe1a1466c4ec58ade496275ec9fd0a5938b60888113005d37862a48e2c855b0394156462b8a6a18aa34bc6971bc11cae355872a8253051c094457b8d1a15ea75dc6052b511f963f2902e8ab7151c2ad4eb78a86469275ac24524e93ace21793329c6f13f471b45a38d56168a642d21119093ab60ab91749d530324ad64d0f8592343a73ac4e7204937be3558fc29bcf050c4f74dbd89c648026d2c62f1ce924262a48908934b0ff44d24d698d4e572269cc4651fd11ea60e691de888f072407286d1057a111c1fa82ad0036379c0458d390d9e44ec6f7850d0da60d946de86df01121b6c7ea82971ad21ea46d24e9580c2563a748c62f2a653a3e0fe955a9d1b0cdcaaa4e8b8c4a4572744c5431df1276e27c89da9d0f187c81d4e838c4e) (ReplayFast.packedGroup 6 0x1c75047d9800e3bc2359c0070d650ab600382ac8faf001c59a40f7800e03da3e4c0071cb11f1600394d48f7f001c92d4771800e33223b4c00719751d9600395188e4f001c7894707800e1da2354c00727111a8600395868ccf001c808465b800e56ca31dc0072af118de00395808c33001c8bf4613800e3ce22edc0071be1176600391a88b9b001ca8445b1800e536a173c00705cd144e0038e988a23001c6a84469800e3e0a231c007249d0e6e003912a8723001c4ed4125800e04921c7c0071bc50e160038fec863b001c6e34309800e18ea16ec007231d031600380c4805f001c01742b9800e11a208dc007223102ee3178e7c803f189c00f4061873228ba00fc2171fc5003e007801f0d3a390434486cf08da15a4932928100c214bc6c093dd082a1a8488384c1005613cc1848efe80c3073c0cb84751dd1007e003801f001e0074030892917662e7c5dc86250a8a20845db85691ad24994abc92810c660b345da82b912a617dc37386eb04b602ea030c00f0a860b7476a85692502007416d881b105601840328be121b64e32030c01d02360184aa08c6c823742c45d3811b17950b76007855d0a8e4a0415c42db8c4a187c5d442b98d4e3b64770423f8c661dc2030c4c312ee31ac5a1401f803e2d7c0078b5716b20074312806116ba2ff450d40618d3a151c2758060803f003c5af8b6516b22d5c11f855d0a8e4a041a28f17003d08fe5ae8f5f023718142a083991c92195432b88bf0e4d02f674187651e7902663138636801f003c04c8ba917422d5c5cf8ba5017a4c6c58140bd800e14d42308921017a2e9c94092f106920d1c7f683171746460451740bd85a6187c00e85fb05721a6c05e4099801e02645d78b5917662edc98d80070d3a24a434486cf160a046c22f8d692af202bc96f823f176a350431f91e5250108fe2fd935a8237001c20386250a6e24a400e82b905b5026600780992636046c11f8bc3160e0b6432d423f8732150418e823f26362c3a11fc007127a118400e82d9047e2f6c6a094c3098618bc4418aaf0f92084c4f040998a821a7400e8bbf16be2f542308621080e0b742a785110fae1f0c04c82b9068a2c2a04ccbd30d7e350418b809885bb0074940834517a62c2c15cc59b05710b6e5da94c3250218bc2a78aa50a224ae442a42b985b21a6c40591711012524211fc59705b21a6ca12866682372d6c18e8b62801f046c0078b9e817b166400e880b0f1e02f43089134817b0074405870b10121fcca5b935704ae096c1078d0f1545003e5d08461174a2d5c00e800f2502153c5d4861f1c61003e5d584610a6a2e9448f891d003a2e9c2cb85f70d262ea430f93db271a20ec41c8707017a0ae401f83910fb61e5c16e82db0c66003c28b85d90f56273a08dc11b0c260e1431f8345047e2f0c5d78b070a820b644c58d27154d08fe003834706920d1429b823f176e24a458282d91ad255e48c78d27154a18bc19b80db1b4a32f414b423f8a6e4a042a7863f08c208fc5f084070a221f644c588050f7d08fe30283450d4a08fc58786951c92144a1c2c0070c260e144968baf178a2f042fb86931c9238045de43858c2614dc2d88bb717722ed42fb8693070a0d1458282d91a4e262c5524385976e16642038923124e189431983f50ee20e3c1cd88090fee20044d585d90bb607bc1c28463001e1eac1df8435032253621c2c01d070916c600e84610b622f845ee85990c321aa431985cd068a262c5888ab105b24d1442a46a98b32101c00e877110120d1458882d90d36202a30cc59908c20e6400e9023047e1fcc34786a90e160b6458845b18c0a11842d886a7047d16c61cc8625003a2f6c2cb86930b620b641a28b0e8c272efc5d9853717aa184c5e9863f068a2c2c16c898b2191184e203862108c22f5c00e859b0d26184c319834516160b6440888050c32096c4c58aaa8c27101c310801d0c2620241a2880b05b22c2a3dfc8551561144ea6f8bcc87eb101c832411b96be2d945ad8b59073215043128b63080e24c408d92be870b202c16c834516090c762038537073211849bb84c311061f143df88050fa61dc4a4b85108573166400e80bd225e18cc18e8952847f101c1cc8cd7290a419208dc6330235048e0c880931de5046e6c68f5e817b00744db8d8d174502ae19b836e8133130c9c28a36803b1b1c00e86c917c5019e04f88f900921262032cbb929ba2f5a030c0071eda5744030406389ce1092030c55d0df5007619f801c803f1a9c42b9539202d007636686c916c500462a48f68800f018400f84eb000e004498a8815003d0046008801f00c2048c2e5881500c500460328011003e4adc00e92510236018427592a31eb1019600f92b7102a21a2031c007003e0c4c9764061a5f6007a02bc2d102061e22010c6851db9007e010893f00ae008400f8925099e49ba00fc057000e008403188cb003e026426a869510f9007e2a5806300ae04f403280610632007c45440638042015c055800700ce018c23286af097a46ac261854f068a211c4a140ab8156249205cc10b25b502ae2678007068a250c34888470a9e3854388892a80af008443480ab00ae07a4276918a8157015c0108099124a14ecaa793de80af008402b886909ce3b7a02bc0570a961a341fa806500c23ea400f88870325015e434802188aa015c89989a908aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115422d845312262ff45f180b90ac60d041c24be388b6114c00d81e50682031205cc69108aa2f8c2c9854701712f8e8f4845509862f8a05cc6050c1228dc05c8bb297fb006c4c586430ec52f8e8e286090ec125d61a290c1090e2f34489897517361a448f4940b20312f3600d8ba0977b2b9c0498c0c975f1cb4aeb4bad815a02c42b9448792b22eb42438b9b975e0b2419b862f002e2e6c06d950a890f121c8f88487126e47a41a28bad12261a443638bb58986247a4edc3371735121e5d683451226121c4ac843f0a9e52642b984250986211a243c959175a0d14356801b29322ed44ed91570dd6121ca5384b707a2359c18085b0975f0b244c583370c5e261419c955c93b72eb481a868d0986122c5d782c9131618bc4ed91bf2ab92ed6a1b8908923f4064304891e975f47a41a28913131e47125d6cbad16c711945b14bad96ce0d1422a83f707d6109415984651bed2e861a1834116092d9e2718e2e96c7138c24b44958d1a1a1c36e849496b31a3436884670d0d2d5e9b48c8496971a3415c8764960b114457ac45901892a964498c0c93b718bc4ed4a4b8dd219421a5c34b069a03124f9c3370531276e19b8984935347a43f7898fa826180c47d498585263fa414b44ab8d0212ac2f549138c1227ca2efcd3912250c2e2f385df1bee04e41858e7713fd25fe09b811492eb1ac430486052b8d24ae69c84e112270ed49bd488f9002126242bc55928411c461d187f6817302e43888b80908b08c4a2f47e78d8e1b2463b476386860312382c3cd1ce918360798116897344f4555445785ce15ea0d5c4c3003a21120c6c00f003a01b45f28bd716222d940c68bcf0a7e06ac1338bc50fd6278455886271071099eaba85510322115c42541ab80da2c445b28bb905b22f5c00e897f0c7106365b2800f17ca2f5c0c6854b035627045e241ab8a72064441187930e922564270937b020606aa0c6cbb9031a2f144698777248a1c120c6c2d90d3200740c8846110461e3c405859917c101b6552897500da12e40c682671d76130c5e48f41177e278421287772885099e5af860d213d06364ba806d031a1d8c12f854f0c0a099a3b1c7630f67152c4e04763977e292c2a7825e831b152c5af818d1382244a306c61f16c512e67e98829104e1e3425c882313c2064457a892a89732d7c25c87eb111d12e648991e716c5103e270937a84bf152c232895909c2345a036c975154a01b420784b92b8e097c16c84c30d2a18343b187851052212c17c82f70a3a205c379812104521ecc5da460d85b2130c34a84c70c1a1e14414884b05f20bdc28e88170de604841148bcb0f67153c4c2460d8ef2561225cc40f0c1a12e43b0c5450a862e7a25cc2d909861a543b087b3175e151c3b187851052212c17b851d102e1bcc1148bb50a9e18cc93084b88ec71d8c8fa47b3803a276c3b1c625173d1d865a5877911a518365d98ba110461e3c8c888d2881f2d7c5ac8543031b2d5c3128605273901b64ba8aa50d2a3f4c41488270f1a1e0c4d482d92096447c94382f710463ccc0c4818d03221f9c306806d04bf150c29f8bb080db07d412b8229024210e40e1854f0d2a00744c793910c4a187c12f88130ec21d8c2e592230f66103c036924b243a04f4a8f460d8f1a3ccc00e8bb31e1e18345ea47e79fa620a43c68f33104606440c482d9104e1e0c34a82f72096447c21c92870386153c2ba8b050fce151c42b47e78d2a00744a9898f2722187c12f85550fce1d8a582c77911a62eca4d4caa512ea3f4c414877911a62d624bacaa50d2a003c00e8b6717b22eb44ba8bd10a7e26a430f8be292eb003c5b3854b12ea130c4ac8b0526f627040818bc70a7206ac3a29191197d25d62a5800f17b22d9c34a8bbd12b22c149bd89c102062f1c29c81ab0e8a20ac4ba4bbd801e2f6434a84f9147e2ef40d7c779203906ae0d781ab03652eb60078bbb05b22f6400e8bad0c4a18e25dec82912e9113e233844e97430624aa6892a966b1b9c3284b0583120644aa68bc695eb3f4c414878d1826507c89a820f154e095c6874aa5801e2c4c5858ebb15e902e626780b893c3447492288170a9e27844114a958aa24c7a4f0c18912bd276e0c88539255126b60878788908b1a643f788450f0a212c2a782f705f21bcc1148121130b18cc7ef49538a8614e45d742db852e08047f4400f801e0b6c441c4e526ed0b6e19f82da847f0bb43be8805047e262a16dc953067e220c16d8984935700748a78aac93531814660499d81ca16c24c2d09f1105250e555862317a9220e4a18b5f001e00744418bc9130a2aac29f8839248a26745df8467068a1524a6b8b0a933b06441928bd4930b0b4c007868d003a1fac4ab8bbf0a6206448f7495397ae220c4a9897f8c4a2eaa4a9cb65003a2f3c29f86d90f0238fa4a6c2db12872e943108bd4927f14fc6604931871a040c8f8492b83222efa494c5ff17a5249e2cc8db0924b041c9b147c588ca1f12491c2d30f11247e29c85451741247629f8b08922714e45ad48fb8a8a14fc5d148cb868a041431d48bfa9f20ed2447caf5283e2a52443c20126d5220e2ee800f867e003a43ec2cd10ef35a431d487181b20272003c00720f121a60038fdc90c7001c81d485d800e404a42ac0072019204600390b89013001c7b34801800e395a3fbc0071c591fa60038f068fb7) (ReplayFast.packedGroup 6 0x3f270ad4770c5a1674a718e0da0e60872700c53917ed2bd67998b9288f7046400041ab95ea06aca3b944100a618b405c847a95eb55140d5447ba87a11ec6f783b29227188caa846038a8e3af223dd1bd2b5e08d2185c30b052506ae0d5800f0c0611ec26584d129be309223dc1ab001e180c05c801b1cfa18fca6f861d24ca4864a58925d164e2d1459e8b1b08f62cca0d5c9130356181436380b91c02182457a8bb29c032c2c2658b2695eb25342ecc2d10c7106ae0d5862f0bb2301a528c4d7099629420d5c1ab122517b63e485ec8b63079c2d841ab81722bd430491e90c0a2ecc5858ba505a215040d54af5817218247e988290ef2181425c8b0a890b1a2c2de8484911f0364689435788ca1a2c00d859d1cca53f444740b9868a02e21aac3571ad20d5457a4dd188e21efa447c88f025b0e9c096488f8b3a51ec2e0907b111d1f562b487d490af1bd49ee885698fb1b1c3648c7c9b630c242c94b4b8d262bb2447c68b0036170436d86e7111d168e2738f30825b16741d78b4a817304b422a80b9025a168c3168db11ba1378e3fb90fe999300541d78de3199137de2ff8ba69be32f6c3118aac9bc75594345801b0b821a0433d8675111d3746ab2854b08ca13844ac8d3911fe371e3df81149b63114c22d801b0b3a3834062846509c23cd26c0c6c90fde52d4311919a982750f46e885c8921b116c22990d28b4704b42d1813908b6006c22980c5017218b41628cfb0ca1168e05c812d0b461abc316845306fa24342c291ab07a644fc84b45a38b3a38343578c130c5a006c22d837d0b4603141e78e6a99774c0c2718549197612ea6a8c1d70ae534de2ff8c669a2f08dca4d9446979b18b400d85c92ab21442096cbcd025932ee0eb94a698d717fc61d4b619802131ca3a490d8c5a0df45f184bd264e0de42d147bf8d5e55ba2d1c62d264e34dc2e14485890a1a1a1c4c0f1022a013c66441f7a91607da185d409052d04b609687bf06160e242d18567060202e46378be3017218b463b890d0036559499383af0f5b173483145a3817204b43df8c6f06160e243d68c070c5a31dc2d18c6b061a2d846ed88a896c302e42d086750d0619ec316868b003633243b48b6098d718b499385c3075e527c6ed811517971abc23284948f5b18b463b85670f590e2605c862d0f7e04b42d186b112ee17641c44567a2d2359a1c4cc07071251c4a4e80b9025a1efc637830b179618b463b830d11510e2605c812d0f7e31bc1858bcb0c5a0df463b868b0b82167c2d0952706720d0c39686750d6225dc65895250712153472988528713006c1c4852f0dd6159c6b385b0979718b463b811912a10c2e05c862d0f7e31dc09685a30d62130c283830b0bb30d8493f911e86171abc05c862d2aca1a2c00d8c07061604dc25184a719922d8424580530b7a23e49458ed718d617642098b5696c302e4316801b1992170439393fd067218242ff8bcb17823d045b0430b8616527c65d47bf825a02e43168311180e1efa66bd5650036170434085a110b931763418c5c9993006c2e485c3075e1c9a65dc68b0b92170c242867b0d0619d467247bf86221efc625c683189531de4ca95730b9131be2ff8609147131ae31690732936262c10e4c5d8cea0c2a625d49f0b85301e94b801b055b0ab44c5430b86160c3a5fec5a10fed2f8e2cf8f088f7f54a483991b88b471824a7d430ba0e6549a183c6832a5104b635880b9288251dc029859d0d5a18b4345801b182604b4183956508ca1d941a182dd12ea038406d8c84860f1ab434583b306fa141c6f785a3079e0c2c25b412da88251dc02986ad0c5a006c18887bf046204b418395652b7a00ba183d47706221ab400d944100a61efc2ce8c130c5a1a2c1d9837d079e480ca4c8573060e39da5dac621080e3efa5d0cc4b18dd2e6e312861f181d1c4627e84250e224882531ca63098e2942471c62511c526a62a386ec907f18144d484d5107d29b62ff959a844300b400c8220930715145f549298c0a24a205cc01b0172260a4d4c5ff14d9267623284c093072e8431b444592be111432549298bfe31ca48fc5ff180d20fe2ff8c5c8ec717fc4c146378c0a182449440b980360ce405c845b08a6177e1a0876281730d1405c8311003643042ef883f0c66190c1a18bcd0c6e244c94b869123d2502c8e3483f931647a405c831106820d0c48f86ad0bd61a041a2801b1742244c41f9202931f06040c28043278120fe2a7883e923f006c37e843d0ca20314374899c8bbf0d1486080b90622006c5d089130d22177c31982ad0de64a5c4d4884a8bbf0d0c1a080b90622006c2ef80c505ba0394525836e907f263c41f45df817210fc7fb444f926e568c4af40b98672113c08c80b8889f0d14860844f0172115422d845312262ff43488989123e130c2ef444f867202e408c844f29320f3409c846509c637da48fd1e91312247c20a864b88ce1524325444f817204642328bcd173602e41a289130d221ab48f490c10036047c5da82dd1ace2f8c261844f294e04dc08a8fb90dd60c041b74be3817226249f9811f068a2f34489869123d243045f1891f091a14b25dac465087e0f444af8bb5096d2f8e5e691e9068a43045f180b89827190490f4be3923e047c227c549089d25d600d82dd2b5e031205cc3390171121e16e86508173121c1a2801b12ea)) (q (ReplayFast.packedGroup 6 0x2dea494c3a909eb13d49bd491f8a8a3032458c8c92902521a2adc4f52442119c2ad8ba907461052442c5451c0121ee0818936907f14e45f347e38a8650123d7c2d11bc51a167308c5e82370f34a1e859d29062322008c5451489001e08d8011000e006c22c84510592262c338863b0f5d17ae1d49444865b1a1433c92df1f55046e08d800708b20cb4008862f2b2a0cdc164898b0fc6005c04d89da8237004400380b90bd60cd422c862f00360c2c131811b160915c62b88d9e8bd71aac1e685ea8fc73de44c2411b879a046a196c00708b20cb422880068d734fb462f4671866e18bc185432d803621dc00880b90d621ae4603411b823619c4196411b8d56075c19882650236074c26046b980220cdc003862f0592262c22a8e2f09e225d45d387e30a9a19bc33e86ec8cd71a9c06290d30ae212ea2b5cf0d1dea19ac7f94011800e004400d852f88b221da235d38f17d614dc60e42fb8a86260a0e7c623181d009e28893268023004422a80068023073c003846b004e130c00882fb28061ae2235c01105f624a2008c1cf05f6001c23584c30022009e2c083a92402168440c94448023130c41f8b27004e15ac1c685ff23d21b1c40d91910a5e004465f456ba3d21b1c40d9191288647c2297c6c70c0a247c5708ba10f15009e8f488b1004e2ab2235c46b000e073c1d494450b02168405c82fb169e15ac298852e8ad718b4664821c88d70bec59380b9169e14ba1b4cc3b098e319a0e7c2fb0ad60da42b581cf06661b4c17d800714da0eec298854d10f6083c36380b90bfe11ac3b1487ba78655645e68683032a482a3b1cb3f098e2ca22b5c2fb0ad6502c35cd44d0172543c2ff8c7c8ad702e417d8b4f281614be8e285ff0d710d464b28a62839f0bec1a881cf06d334dc2638c6a839f02e400382fb06a229b42619111039e15ac5b0940b0c5a40a43b190c10a5e15341dd87ef10960da22b5c67b264e0d848e48c8486d318b436f836906ce194431993430a9e15ac1d683eb239233b4442887b1ac206a4362456b8d1651149938d8b0d0219d472387228a5f001c22895490c5a0bec00d852f05ba548c328452f8ad604cc2979155264d073e1a8800705f629b405c862d20521d8c26184512a92335c49c801b0a9a548c59a82dd0612073caeb4cd78cf6328c8e493269273006c66b91c929da22a416e8d8b1271335e316868b0036511499391cd1bb6362c34086751d2a061c7a194ec94db18143588a6c86a30bec1a846b983563604607452f88da15ac297872d22810d46a0590c101722d3c35c88290fde502ca3a8351180131be561853d15bd17ae32694290bd51f8e35583cd0fc52f6e29f854516312e9e355856b09e204cc7e14b278c0a504a2f7c6430bdd2b8e33085b688d714843c0846b16c21b6227ec4fd2441280ea608ac70c4630c217dc00723e60bea4d5c5430a8a2c52464c6ab11910bee17d80070c0a1154a0949278a8a2c6a17dd1e9124e466c5568695000e18144d58ae3296a0b4440d87850c72456c8c88ac7020e1484501824305f60484232872a955b02e43028a8c924f249c30283c513571b3436489ab067e2e4a493c8b1155a009e364881b232202e42618b27124e18147268b1b0e5e0bb4179927304ae1994167810315fa10941998b3322de06240134b278d9202e47268fe2955b02e472690f4935718143f349278172181459348b1817218145a24457961e188c54141ab8c52188457440078c120074718800708ae18bc4d581ab1bee15145d386211162152c49348b18a8a06ac16886952a7e2ab44588c6e974f001c2ff8bda955b06acab2943d003a006c92e881b0986464466b8521075e083c0178e3f206d249e40d94d723221a04a15852088af17fc304801d1c62001c05c8b0d17b62ab46f882d108ae18b45d38545124e130c8ad8103020e109451c8bc119ae101c1c6878a924f18240038ba70a8a02e45868df1003a497222bcaad161a00745e984570a62249a6c0c6b91b0220a2724c189253d38fe0978be29c63001ca3685ff0c12007400380b9161a2f6c16886390c422e9a717c7af0615378e2a1810f27252abe31d95229357001c31b4457961a26ac5e941ab817217fc586406d8d1a513a003c01b017206ac003806d0c6250f42ce90372aca4d3415c8de3155e1b4c22b4de38d1a1ac42a58de322d60c644ca8ca2955f001c036859d0c622abc81b4e2d81ae0a5a557c3370592297674786179c5a542a036c0070c1206ac34680b90d6201b430b8531289d185e05c81ab0c12001c5578609000e02e4358862f035601b419a86d31112007452e894d041e185a557c00f0d6218bc03683350da6222400e8b0b161e24745848b130c3e20e488e87eb13162c1c3199008800f38bc0d594770c5a1a3405c8aaf0a96001a5d4c64b08492abe7178609154651dc1079441071a02e447d8e3f1c612a8e5d48aa30c422aba5d4c6230c522ea271fc01d0c2d38c600e8a831e4a2c0a717ce2f0c12250c00e86051faa1dec30284b89c5f02e430486051615250e04c8942980f0c646034e2d81b60a5a3e2c68d0f89386687583e11d5538563fb884094bb262c3208da501b611724e0c4e70631001e945953b0d1a18b42a5928b28820ebcab2947700361a842ce86ab12b2097c4e08e15000e29742b186430cfe394207ec4650a92149c2968b590ad6) (q (ReplayFast.packedGroup 6 0x1adc413878305f2048402b817e9247396c6748df691ef03b43588da51a1e0b24020820311ee270497748318d2a4ed489e40ed8012001ca3b8a8501da130c49185790ca61a4c34a8bdb1ed115e635b88290ef244f4a068bdb0cbe3302076c62d150a03b400386bb10522ae42bc853f23ea2f9c8bd86cb203e2ada2bcc0ed157214f400386bb10621fb42bc854f000e2a140768b7b0d921b3454e8fd915a52ae600386bb1052002455c94b515b503b65428009000e03b2574c6930d2a2cfa076c6bb236203b2542ca85154600242688c0095a313445514a85800e1aec414877915a2209c3c1947715d22af45ba8a8495d3001ca3b862115d22a3c35d88270f062dd6116946095a318a4311913d16392a2e91b913c9247248c268801d11f631b4541492395162ae42a2869526e231b408186cb084a2b42076c211227a2f6c87a40098bd6152c00483370c62382c33d85c2801303b449194770011248e2a580df00fa146403c84f912450026076854b0d1618b4945810500122564089811116031c9c9e140098d62002418c88a881db51dc07649238226126a076c62d0d16152c9458f7f09f237f421f95491752041400389590206044c08887270b8a0e342ee8b4f12462a5c72c939d16022a845ba80ed228644f2794c2111e513dfe00386b10632332484490d504963aba664d57300fa409c06e8cc906dd3dc64c484449ed331b459f84d116193d9ea5a88289ec7007447d8b7a9eb308448904f438a3203740c04d4d8a8a3532755c4c71d553d06357830109792eee76e8d13015e09ba4bac9751776133c51f4f3d9546132ca3a4a0593f62812722c6250c4e2a1262fc5511c892e8638688270d221b1c5d091e919812e864428c5f05f627844934a97974241dc54b4f3b8a8e14a279cc7131509081e1038727016a08da79acb73080e2e12798cd5919a60a5a78dca5f080e292278bc4e723e10cc619881989a5f080469747638ec62dea699d3eb1a65390636782092a351d8e3b18cc0858718bc05782c3056a0c2a2d8c5450a722fea1a4c3491c8216c431d4f1381262fea786c0e708b9009e39380269e170d240cb4f078a7e31a277ec54318793bce29f8c608c071514608444f889e568430140659daa019241fcacd01262fc2264cc33099231821bfd03506fe169a07bc02f01ee03c425d47e3a18a1ad43f18543107e20a260fc56109da54024b8c9711de52fe660f85350a822fe277dc65527b13a3e2a18e8e8ec71a4c34a87629deb189436c4ef3981a18a45734ef18d8e1b2c62d416b97c22eac2038bc4828305ac0a08e2694970aac5254eed88b6499a030ca3100c228da227c4132646113c78d4ee1ab8e570c99a46f18d8e1bc276ed59305253b5676a8edd18653b7e8058ff49dbb0e4c1cb8c0a9dab0e541cb8bf093531b444d44bf58a7214fc5fa4ecb8d961b345c24ebf8a8643b275ec4e307460f241ff4eab899e29aa74cca77187213246324e81969e1ada6cdc3830979286650c84ba946728cc51f85511469067e0dc81bb191e067c64649538996254c6cd428581260a126fdc5630abe0b72120c2411bf539be1bc9166851b1434764416b9dda052c0a28f6280173afc0b5828d00151ef63de8dfb07b63bf40008e6f03463dc2737cf8707b63e2271ed4e9159a13345034d9ba73a25d250cc0c11b3528560e589fe93eb124c37385c68283050471e456ba422476ca0442598c5a16842e3424184b209042b5493d9d3243e2156c2ad252d24862a5916a8293429c0a48fe08ba724842e885d321e1248685185cf215923de47b93111cde091483e48f7a13a3a0483548a1942e28544fa8a190c463e02156d03f0559127e49e892111ee228424f892c9d2f419c7968277212939b686890cf07b63a5a05fc0af017e07aa731ce6d1ce618447314ea1a0b24d5a018c03300620002005c16b00153a669a58eae9d2b038403e49b784b626da061c0c324813a4687890ad0ba643f261bcb2b045a30da4a9d0ed09ae254a3d6c7270f5920fea5a883e9d1f14e46114e8b8a8a2ad2735c5450a722ada72cc5450a722daa62fc54516dd1f262338c5f06f614b23b2d22f0f921d923c5c38d0f15395e85e93629ca3040c6de4e318c3e188458d4e2f821e2b2a700c041053537de2e38681092d37c6330847e935b1a544d64299811a022414c4d91808239e26c0cd91081d35e62cd863529593586317921a9a6f14f46604cd78c422dba54bc621152d332637586e91af1330e89e8ace98d70cd479f8c6b0fed32162a28c6c98fb0cd46354ba78d922e9a635c2e504ca45bc19882a898bf119ca8e895e93f7188c31089fa935b0b444d64c1d8c424e72607c2150a41301e2ce857a97d750f411c4be78a7e2dea29dc6230a752f8e1ed8eae97b33f3c765814b20c12f36049825b1e752e9e3118cc2974341dc54e4b618b3a2f8a255c6ab0955232e19f88ca8c6f18dc86d45e98ca617a2485c1fb12151c464738710964f003c5ec432b8656430a4dbc6c924f91aa636986a88f1715143c5453b8a7626da570c3371d2117a636a85e892b706f44ad490b802e242a537d1f714dd2ab63668f0a94db29b4a864aa98a823a2a536d511155213445624a638c5e2222222c64b082a030408f844494b30dfc02883b885d70e5c175444f8182113a4c1c68706fe1224ac149758996135c52c4939a182) (ReplayFast.packedGroup 6 0x966268830281fb11941d387bf0589038e12c9499001203f407184c304d60964a3b84830a621b7419c82ab21821abc232888104f6001ca538137058a47c408193628607135c53542c5875e0e9c3d642ab97521094910837b088909ae07182590012130c07e833906860aaa12cc0fd001209642a580e3098651dc2414259a8ee27b2120cb61278505f6004825902fa038c261800904820b14440833908ca09ac24186eb0ace0c0c1b7426b8b3a09ac4fa43038d5e11944d58ba906860c04a5342c5848200240be833912b234e4207873d022a008c13542418012038c261817d0686090419c82ab9cea26b49ee8ba884f72b44600424186220c0a0bec0fd00120ce419440fd8d620024071833901fa502c9d58a6d1ebe0b4c69340fd8012038c79e84c3000e03f442b8975273a254c3b040fd862207a413d40e3a8ee03f41648009068a038c07e82cd00fa18b400480070d160d8419c817d0a62328c729417d9272513434893d10481038e0048345001203f407189ed062218b41838311059a05f40f18a0482fb146447f848b0922061a071c0fd0592001c07e88710b8a0aac1b386b101c6141c08c90cd211e3d4c7e782771221038e00480fd01c60d741b381190b8a21c4345862d2ab20b3416285c7046e01f433d859f115a394c1b2872d0a8e05f21b3c35d01c600243168307aab20c1c2e3435d86c203f20bec41f094e04dc24f40e38d62038c07e947106ba05f428382c52ae608dc843417d86ba3bdc07e8009059a14641b2817c86bb038c8c28ef70b8a03f400486b1062255cc2838cb106ce0db400488710776153420f81970a36147c49942418ee62382071c24101fa038c1b6836b28e21a2c31682c51352146411b841326d20eec2c6908684834614a388ef70b8a03f416682c50a3208dc1ae862d10e21a2c4d4819d0481171619c800881fb51dc07e426baae6167468a812d044e09aa282cf71126d0c0e0f484f904f704d44c7426b85c238ca07ec00901fa096619c8631066e0a6c57095cf04b103f600483450d16002413d830313562a2c55b8339199234542b3836f0dd6120c07e86af08ca09ac8888007108e14143848acb0b8a0964341952719ca3a5c25382451cd92b2e6558d23094903f635784651dae3bac07e4ab7801209ec39e8a8b80120d14004834304f627b4502c8ff0a9226b24f6c54b11fd26b623284e70d5e04d4a53430380120d141ad830284d73464135484795463d8a282c9ad0d222d2a241c46522ae3ee42824303801227b413d834306020c0c316901f06221a2c23294a7140a171433d859f0dda120c423854f1a4246aa502d573091634541dd49ed80120c4439e827a935b430473588e1198126ae21d954891c32a5cabd8a048ee7545454b473d92b234e423284e10a0b26246e344578672546a13dc009067209ec194d55915c10b0662e85c284f71ac4004827b06720b0422b85072ab209b41944457aab254a434193c2858318b4358827b00120c44283955904da0b0447c85c886534444160c119000e3c8c48880011f3e3ebc7d981f1053e0334160877324561cf46d3427b8c5a115c00485c70b420ce413d83372a6109ee345800908ae171c34186750cf61a041948ce5026e115c2e3867b0cea1a2c34080090d060ca4672813504f5127e02a802f0f7a127a194c32908ae00242e383390622046413d86751e2a47b42b18f7284f70ca422b800906720d1408c85c70b3e1684003911108b601f402a802f04f63b7c7c0850486531a2c194800890630c444f644578c5a51c422d85191a2e064a194c6af1352151c42b855906663b620bec13502f909be0838a1c81db18843b140098012001ca3b845728d603b44d58b1516561b2489c40eda8ee0024aac82390c5a1a2c0768da5050e09bc298832922d608b464c426f84de03b46d28647050e0b2419b883108ae51dc00495590472001c3588ab7273a2fcca3b862d0d1630ec61f9465045a26a461193e1080e39fa137c00728ee002422b946b0d6e209c3c1882f100603b46d28647106255644708621173e2fb42688d7917d209bc5f940eda8ee002422b946b000e03b45458e8a81db0024a3b95590472115ca3a8007273a03b44d68ab588b2114446549ad801251dcaac823908ae20c4a3a8007273a03b4a3586b1135a15e453649adaab209ba076d11117e62b3c0768c3a906351dc004845728d6001c35a88270f0620c42a289ac906320c400394770012115ca3586b5104e1e0caac88e1135a18849ce8ae1067e51841168c3a935b2dd45f648e1986e5182418d4770012115ca35800710621ad44148779227a52d4565483190622ad222bc009000e26b44d58ad30996115c6d28647003a131c491464788b23734a2244c796061884587445795a6131c2658009135a26acaac80070d62115c9ce8adb08b2115488888e110ee191a56dcb4304de2c4a22bc45708aa3002569c009135a26ac9ef4ab9821e40849d086b4956f0cfc5704647a73a2b7c602809304223c9a137c33f1b1a191c542826f1a1d2a166b4845b119526b600389ac9247043c9b148f7821e4b1c46940ed845a08440498f18801317ac004405781be0a6a004c0ed0c62002400386b128ee369468782c90082080c977831911ee130c4918057150a13445818b0d161e3d9c7ab4a8596322ba45a08f670d6d015e261869505a2)))) (q (q (ReplayFast.packedGroup 6 0x190632085f4852b02e414a4ad198a608b459c4747800e4cea215c6250732339c107898b1a1e36943198257012252dc3a3842a8a3714dc28d4acb842e35f255bca0704b628aa54dc3cd0d5634aa549c20f151b1a54290878110662a2e00386b6895b12b42598200828f38e44a581471cf6053471541479296051c7084a858406064a539d2d327e529ae3178a059ab2015c03e4a03a46e0bca4f6d0a3086a42a24e9c01b011e023482789e8874b0eb41d282370a2113ee27d91ae80ab01542e3427b8d5e173413d802e846f04dc40987d9046d26de31885a10432171a15cc681269a0ae24d5ce2d0615204e3578812931f2ee42a08baa92e3376c393426b85c64dd20f4c1e904d5254e2a5880892733c4c56a49338a8a302a492ca0714920464529809d2049248e2f58dbd123f376c68448e18c5a160483f956517f91af608786bd23324a6a181c629089d0bae3118302825b1b44910812d01f9015602a872684d70bac13548ada32606d2444c10f187922060878c3890e3043c566485d842a4f6a42bc4651cca2022423c107140d204e171956c852f0a5c14d81fd08ad2006374836e8fd31b343648a288f93082476e47bf8a8a2fd23d2c08d01120a5a0c1cf4303051e26002910083cf4a5c0f3841e8ee7080401747619d56518a39ec8010e5b00b49b04709843e004235ec1911ccd1ae6003838f0022083c214861f22422c7233bc011041e4bfa105c20b2aa911fe1cc847e8b5f043c17985af117119c608181910365191e0f189ac85d713e4667840e84d707a409a84ed04d6263a030c2eb00c117169b186530cbe1e222c6c5fb1c3915fe2a487c88af300ac6e845678cee1af22adc6d106ca1b3c2248d510dba12846d8801b0026566465b451f9b7e3ba228dc6c9176914162328cba89071fa4a20444f8a8215fa222c63118250e261c481188383070477c441f859219c21abc6ab06ad0d762ce8e3e864711949144011800e0042137d40f0df5098e10a91208457132c55c40d78d1a5162008c01101ae369481f80db10ed079681f898b0c8a116c31d40d780220d1406b909f06ba111472240d780220d140f28011067e0024a0980d70d2a2c6c5468e4d15fa18a455640d7801247a4a098cc10af2035a0f2ca850021035e3668a9a8023001c008406d8456204a008c01101ae002403681e5213e224c77341e5a80630343f38c6311262f9c6368cc109a213545a48693164e0794539406da8063b94449909f04c50046008826f0906152c036426f84de035c1c78bf3182e043c2cc861f13a509be06b8009181a224c3f3891f1cae098e3f38923186907963828c7281af079400880090d62343c6d28257083e035c18c833904c6427c3128ebb04de4e2a131c2630fd61c34414878d0ef2113c93c8323020e332a227ca251712317c5c040d7a52e45a406b8468883f107c84f841f0a0a1c3441487790c4a004475d82ad181e0c4457b441f8a0a00446d282871a1e095c16481e50e1a20a43c6800928264e74935844f0fd6107c5b793c517ed107e20f831125dd141600881e50e1a20a43bc86910d8e0ce4282868d289e14c428d801103ca0ce4282868d289e14c43f5870d104e447434886c71982002435c851f17ee55d458d451f8c422d14aba8c4c8a0b1c3441487790d221b1ca0585050a37330430f8625181e2c72282d40b0d221b1c0048cc1089f1ae47698e6127dd0bee2a584670ab63dc4227850483cb1c3441487790022343c6d2851b03ca0bec28f84830d22159c2c684cf021608549e9458d9d762da22b3ca1d2b0a290228fc2fb071f189484f42fb8022343c6d2851b03ca0024241826385f64ab49d78a2528fa2de20f2c6b104c6079419c831883cb4a5c0f28453071d146e6d28287207e343c0f482b5229a24349b24483866e18bc1648d0f1b4a222493582870f4a327a20fc62115ea2d1214ac5e91df63302008c011001247a484f40118012004414a891f177a2b9c1088971017244446638f1d0622249453942958022002414a80b90e1a20a43bc86c7090647a420f8211217a0bca241c70d10521de434886c705f63304501821126190a5605c829486db0f242e64295957647a47524011800e0024008836d052a25c410a91fb0bd231bc2d942958012004414a836d89061c3441487790a360db455d451b8e1a20a43bc86910d8e146c3148d37165e148459e451b95b214f454686c723d231b224fd07126510046008849f001247ec10a85e912e22a4c6428ac2893f0044004848396923d6457344458d2a48da008c01100121c344148779090611141ae86d72739120e38688290d8e120c36b939089071c34414877905f64e74501862911a62c6a222cac711a62a3220fd4130fdd0db689e8b1a86d747240b7849a8023004414ac70d10521de41ae909e8023152c3468009052a2e84a66870d10521de49ce8927203a004214ac2951bf90d9e070950a86bb303c7224307aba64b4a096c68b0da2239c23392211cca04b213dc13719c9082e0248bba82fb1194273885c81eb19ec2e34009a8ee05f42f580f5060e0d840048339068205f4003862d0c8e0b24105827a81eb00240be830706ca0d8407a43298d0219ec775430782fa18b4a2295591a2e0fe40c9427b823254f413d43038c6a166c4db427b92223eea135c31103d203d20bec009068a038e0be82c901c5) (q (ReplayFast.packedGroup 6 0x4fca001c32301ce000c078807501a2429c0ad816d022d034606881291e590346855801b01ce0c8c00180750f12130c06883ff1cf24284852837507aa04fc75480c9083a1c5c39093250f3209c42d485ad20ce013c8a58f4d208642540d182750202403c84c90ad039a0ac437e412980920c8c8e98003a14a04a48538003008605b602788a8825303441ea813f134a0fc473c90a3028605b2001cfe1214a23ac09f80d107aa0fcc85189cf0f4e45846ca900f0f124284191860d02d2410c0dd812924960bd400181d113871074484c2871e59074606883d5139e1e9c3e787a30f3a1e248508375027e09841cf85090d720aa426f81d113b923ae7f080d107aa0c8c09f879f0e2e374c6ca89c28f3f39e409f8ea902d91e2606883d5027e0fe41f58e79214650dc85295cf02863cb2361c01b215505b6796885314ea22a2068c0d102da0c8c9cb416d81a2242485083230a0e05b40b890431cf21b0c06883230a0e05c473c890916f51b0e01a80cf027e039c03887170f4242eca8390a304ff27b46e240d1a14e034419186c31dc208543c4906681a3040c19186c3214e361452580d114da039c6c58df320ce09fc79640d18c3a242485090a70f3e39e41f2803506461b0c4bb813f05924a5c84c815501a23f845b0807111d61c5c6dc900e949725dca05915b28fe0b3c8dc8b429467412473c490992120c8c46249c3a4be403a45dcea911763cb2484c323230923ae0798ff08f3f039c8244323827e039c47590a1138642941ba879f21761174a8390a912120c8c4d288ef09ce35a45194323a152428c23b813f214e0f5c4d9832320851e7e47589c3214a0f54850837508ee04fc8a68f2d007210741ce879b0f3e1e8438f89cf1d52428c1f98e789387039c21d845d1386138c85349c381ce10ec22e88eb08ee130c910841b22f200ac1b8914d1e5a428c26183d5027e0ffc6bd90431366292c85448eba86e23ac1fc8e7901ce270c851848f214e0144852813f029242dc79648eb81ce270c851848f214e014409f94991a321dc485290b71e5a052403c8e7883933654807414f829239e20a6c3dd215505261ef814386ee10bc98e8ea8827f039c09e813f2086050c73c814d0292071c0f5814d028639e40a490a7029e3e9409e80f11e55053609f9043027a039c2c881c903d5050e09e88eb027e410c0a185892152429c09e8851214205341f990ab2146277c3d1879d1af636ac7d2959120cd050e09f9043028635ec7d24ba1856e42520a1d0a7027e410c0a191511fc124a627081188e7b4a3439e414d827a2e8209fc13d01ce24a473c814d1fc204fc6b68fa4829b04f44948e7911d624a473c80e7214e053403a8fa49743039c03e492983b201a40a88ce1214e129c03481d902963e9467080f1027a24a48078b9f822a01240d18f2c925301a40ec8151214e24a44f690a9037a052c7d28ce101e2033c02c80e70116344c796808103be4e949388509212a029c1538cfb21592e5e0d49042970306948074a77835229dc7d24b7ba1420f9c8554b799cf2428c5b7c3e121552d361f490aa94ef068c80780f32165292e0d18d3b201d27762bb90a89253128c670489789463f82073c0e11cf2039c75a9098904b06a47d246f3a0e65202366cd051a061bb2301c8971495154e05c91fa87830f04211d3470f1d0c86087810714610b665ab8cf31945067e0cf8c9080db01b45cb860303cf0cfc4c584412a4501b60f38b4d064231fc34c860316f218c434582d90d9a0cdc138842318a626a480f8c651872234c60886390eee188488e8783248a205c37982f71e66154c036442383ce2d343018b79064231fc318868b0322099c5bd882518ca30e410789291242369402087cc8643180c5bc86310d160cdc0f38b4d13ba1b3c1908c39203e314c0c888cf0f1e464480e8cbf24e629dc081820f11c23c5c68786a708ca139c1d783a720ea08249d4432183ce2d343018b790c621a2c19b8b6f05b22774469877d0eee1ee49228b7b18a63044190818910ee15a463d84592bae18845ee84010726108a5bdc1e7169a234c3bb92450322233a5bccc7118f62de410a81e7169a0b6482e930e96f331c430187eb18a6064446781e7169a1e3c8c88c0e915b14fc083901d03be22b2575c2f128021dfc2db89b98f8e37c2301caeb18f6188c36481e7169a180c1e248818c52206a0f3c339172e30440f38aeb0c52180c366877b03ce2bac19c9515172d079e19c8b9705a60cdc16489b906220d1441881e70686095c18f878f232249e444087eb135926e619c8b9705a629dc08392790eee1dfc92287ed064206240c88c530fd630e4aa68c651d3226e25bac53915592dbe29f853918ca26a46294b69a55a1ae45294b4b81ba37d25a4c10f16592d066108bfb07262f1259fc6932206147259ec1df1ff52cbe0428d1c9637085458a4b19a98a29fa58ac21115c92c3e00c93c1194600649e0802d162a32641b08b0f00324f041238c9e962b1b6c671956904692c3e00c93c1196d2c3633986db232e32dc35f817b18ed2c0e36c926d19812ba62508e3a8f831de43e08ae88b5f1f043bc8f0f0a8616ba57ec62325612bde107801095eb041c0ef957e95d30bbc33293848437086c10c802e806300c40384ae78c5a340256dc1ff1bb92b6602f8087085e489a563c211158d2b4e029804d2aa9) (ReplayFast.packedGroup 6 0x12c401c4117a15200c400690a501d210bc85183f3096204060018fa503b206049718090814f429c0018b4d1cf2029c08e90a0814f029c42840f980b20f9406791eb006903a601890a72152076400690a500063e9407381d7087e118c84a80cb214200f423c837501d239e40c3805907ca033c01a87170e321c6c3cc879d073a10747968089063a42b45978843037206ec284900f1fc21ea407c834b1f4d03a60018fa5215203a485681f9012103a600180cb2152075c073843f08c600c40ec80e90612022c04484a481d34254153800d214a184431980031f4a429c850847921560f8c07490a307e62cd424d8bb681d3240c2e7863c8197000c7d295cf012100c6854843f00621614073845c812306a479640378196033c6c88f2c80631284851800d214a000c7d283d50946273c0188fe0801b003482180e901a23cb2018d1631d350036073800d13923cb2006c0370e6e024400690a1006e04fc73c80c900621284854807522c21c74052cd57215500c673c800d214200dc0018fa5027e428c47780310e2e1e846e98dc5014a27b471a889681ff25a439c87ab1b8900360068037806e3cb4074c0e7139100de0018fa5172e000c7d28b81006e39e409f90a701fe428c1ef8ea90e3a1f3c38c879d0e2e1e8420080e92152000c7d285250826428423c837325ca0f0c26e83a1086e17dc59f40ff880200dc07490a901fe26c480740ff800606947d24037a7ba00da050c3810886459c0508d3b1f860662050c3810886459c07f89b1097500de00180370142428201bd0a3214e040408b8fe107ae00dc8554117a14e000c7d2813f01ce057403b8047214247c439f4101a146429c0018fa5027e0f5405090a1215611e401b8fe102ba040485489df0f4e1f3c0d284dd201e02e4a9c41018b12454201bd0a306e6000c7d2847900be076401b8081027e039c6c280eb01e642a40e5810125ca0f0c05285d31c6a437443487330e720b5484a879d0fa207c41d08a6509b9040623c80370f461e9c3ce87cf073a136c29e84210af903ce6f3916313bd03a673c80c9214a000c7d28e79006604fc073843b01d211741ea80710e2e1e84a1b90a72142277c9ee90a281d310ec73c80e90aea429c0018fa5006604fc85083e508f244b2074c37b082903361478070814f12c40c0407580063e9409f84a700e900361fb93dd087600346e5904280733a6c7f0400da14610ec0738039014e39e41fe89bf08ba42a40068908814f00e485180031f4a01a405387170f4206a479689732b9e149485088ef04fd029e06780031f4a00cc851813f16de01c201cc00300723e92050c37b008e0fe47de400d886a10ec2ba808f000604fc073809101a2410c2c881c510c6429c14e80a70142070c7f082b5073603e484a909904ea065c18d834b19de39e41ef80310e2e1d743d0800d1b4d029e85380810876023c05380cd07364262053c43500be489c05392250a12277c20990a081a3000c412407593de3f8201cc1a1201d000e03a800301a2103c01c8fe101e201d48508101214e3fbc73c83e5022d034601c8fe100ea428408090a7000615d409f871d0f9e103c7f78e7907ca137c03a80391fc2000c20780f12202004201cc13f01a203cc8078129007237943cf403981ce034401c90a307e603a46898f2c825301d48508101214e04761f190aa81a301d48508101214e039c06883d507ca28ca068c12100ea000c068900f0252053c73c8043081e04720a7d043020201a40c28b9e825303448078101214e000c2ba813f01ce365439c91610fa21c7426d8477022e35cc73c4117827e22ea068c05b01a242a40e1811703ba01d408085fd244204640b48e790636142401c90a301ce10f4431811d053a000c2ba813f0092013c796906701023aa40648717014e1d7421c923f174242b208bc101214e048401c90a300ea42840018575027e039c82181171cf2061401a871d0f9e136c23b811881a3048401c90a300ea040400180e70e4a1fc408c80d1030a045e02194f281a316240014035806a382201cc003007201d420740398202429c09f80e71a263cb406890a500723f847f7814e80730344852842f01ce344c79680752142107401c83730202429c1eb80030aea04fc6e282610f461e9c284879d22c21f3c1cf8d9509be403c35c80f305520d340ce40d181ce344c79683bd0006045c7f080d113da162482181a32b4a403a08bc101214e01d485083d7000604fc7f78e791d521c5c3d089df215216240ea8a772085034608090a700ea42841eb80030aea04fc6e287a722c21f3c6ca84df201e0044079910080eb000c0948547022e428c068807508264292068c1172146040485383df01a1045e0948491022e231203ac0e71b9a3cb40018101214e15d4217837702b639e403a8d6d1fc205a482183bf0196241c3d3415b81ce37347968101214e04fc0a441298252428c08090a7239239e41ef91c91cf2573c7968051027e3aa438b871d1ba61f3c0ad8477023a03c407981c91fc1056e08090a7000615d409f84da8253045c4628489227e1aac0288d871b2e0eec3618482822f045cae78f2c822f03c47f080f3201e04fc07483d507de449473c40e981e23f84079900f037e03a408090a7027e492c8b0871d0346410c8b28e79169a3aa2080c00309da24a2068d1c91cf1000e19180031e42))) (q (ReplayFast.packedGroup 6 0x1c498d8b25227a1df43ac82110c5a54dc814881504aa000c5d8806f062e293a051d31b0c5a1a2c6a0859d28ee38ec430849c80e30244616940b185601c405c939d0c4630a2038cc2b164a01c4549947680e330ac5928c2700e23d5a048cc290422024416992730eee4914aa34091867e2dda038c8290ef244f201ec6a1184d00ee8cb862d28ee51042ce83ad07da38342f84031807a00ec0018815119202e403685d10062214c124864d1d6100f60388135007600c44298039007a204c3ed892306ca495453a80759ffa416a038c03b007a1abc3eb830e807b00ec00182f50062022c046807f0112023c00d8f471d5e431c87b902b01920a94429803d0c9a3fac87e81bf01de10ca01ec135006200ec464803d0006023400d90c7054a3abc0448f470192022c815808f21ee017440a88530c9a00dc4e9904f094e12c444690f921f613540e0403d811e006c04689d710a61934827403b80720f540fd803b0b960f3445882f5007a022c047801b21ee43bc81595b10f4e4584424830d1fd500f6345803b0b3a00e40fd88b10062328ca7e8511288100ee01c920924ee02d40fd83a5264e00e40fd92830b76526c3284039806251149e194770c5a0eb401c803b11520b0409b8206807700e49e19477288a00c41b08193060a3b6a01cc03127861684a3b823903260d8445440338326081401980391d9e092c848403984a209347394033a1c23a8c1279080806300cc40a868b288a4f0ca3b83ef075a0fec340867b0cea4d4c01887272ae204bc67f8319242a037c7bb4031806651141fd93c307de4d4c3168009102a02340118089003627cc01888c302c654f2019c033008a00e439383f9264d00e602284d8806f175c748403387f200cc1568dda806700cc2788cd31ab2205401b831880670fcc01940378052115c1ad8fff1bb500ce014804501c248540979014806317242e183ad025602a4393400d815e0ac49524003806610f4855801b000600c4821839b10a5000e01890430e6e472401983f30062410c00680031f4a00dc7f0815d22a24b8c37a8f2d274a2e0201bc0031f4a429c8508479001a42941ba803d00660fcc018904301ce42ac1f180411e5a10741ce879b1ba6379c47a90a8806700cc85180312086003485280031f4a04fc01b85750b2216242c790a7215200e401d815d1cf205241ef8f2d139e573c3d390a10f9e492201dc00d214a000c7d2953922ae1bd4807850d1ddd00e60189043006e00cc01c80030b22163c7d2915710ea0d044864039826a00ca01bc031208600cc0e3800d214a428c0018fa5027e039c8a881eb1cf20584853814907be3cb44e795cf0f4e42843e7847909ba50240084033806600dc7f0800d214a428c03889cf00721ccc0cd8eb30a1200ec854850d201e00c482181c507aa066400a9235029a429a01dd0a3001a42941bb842f1fc200dc03883c70b9600ec02fc44d132500ee851800d214a0ddc2178fe1006e01c41e380390e66066c206859b1d66273c1ea803300063e94075805f010e039c6c290ad11a21754305850f20ce00ec37f81f300ea142c807407580be0034852808700063e94075837700761bfc0f6832f2a3500e600690a521463f8401b8071139e0f541bb842f0066000c7d280eb00be00c48218087027e039c71a812712d236540db82f52152403c2879067007600e420687b10e0607c484a84691c960cbc2b691ec8073039c045831d001a360c01c407180063e94075800d214a0ddc217813f01ce360c3d187a703364584206812712d2365417a90a9201e022c18e803991a2268c725832f0dee3902019cfe12146003485280031f4a04fc73c803316f200e44e7403780063e947f0800d214a428c217813f006e428420e8f2d050e39e4477803d1b8a00e63d387ab22c21c7c8948e34806f428c018904301ce573c79680371cf234f41fc88f5097d00de00690a5027e2dbc0a14031806206f400690a500063e9409f80cb214200f405180a5006e0f541fe83f11cf2428c06780710e362b6201bc0031f4a024405280a3019600c40de800d214a000c7d28075214600dc56c80cd244600e44774075814a028c00690a5006210c40de8087094e01d47f0916100b6029c39a40cd814600c40de800d214a00dc3e58ad88073059401c40a7819e3642052c0a3001a429406590a1006210c40de808700063e9485380f91cf2068480780a50a12029c9d28100814f00348528087019642840188431037a028c07c8e7900063e9423c8375027e0f541f989b321450296853800d214a00c406590a1010e10c40de80a301f239e41ba895b0fbe066c4e1840a8147028c0018fa50196428401e800d214a04fc0528fe1014e39e406880e9094e428c47780cc81d339e4850803103b2000c7d2813f214e061c2bb847907ca28d42f08a3081a3000c7d280cb214200f400690a5006210c409f83d500e21c5c38e87a10f9e371485183f1214e15dc92440a7814a3f84053909901a24254153864d215903460528fe1014e42640018fa503520a2479640a781ce0a7c1519095215a023467d40a5819642840018fa500623a6c0528e7901a23cb402080031f4a03ac00690a5086204fc1ea83f301fe428a052d1610e3a028c06590a1027e0292018c1d9001a42940018fa5215200c485380e9085e428c05381171cf200cc70487171ba6) (q (ReplayFast.packedGroup 6 0x3fdc357846510123ee447f802903f6443c2f64149905208542f9414596ba2e245b6814515f6051e1ca86250c0e085445b8c0e828b05145c78b5d17122db41ca86250c0e08542dc87fd0f020bcc0878107007613fc511414596da0e3c5c44143971e2bec11686950bfe2334a30413fa81600ec1078815106e4adc5ae84c31446265408592d7071a5104511806f17161804511803b02160464713412b866e0b2430b412999b62e22093c521041e0022080cddf07b63762071c55d067e151c07181010a4e10ec7b685470aba0cfc07181010a4e10540158197015a18ea080c4751e15038e2ae854725f214ac13784732081033ea178998813b033c548406b868a1ae202cc20323ae0a4a006c68b0c5a00344d486f5066e114caa4400da5aa0164080800d02910166080800d08aa049c095813f029a046452981470252038c644814308b618b43458575013a076c0a2806b178a01641f08fcd1ec2129c7e2406b82ca101c0b44059886201640438bfb18ae2f145a08c210aaa10140358de30fc20b5416b409d94a604642d88f8f1f1a411419b809d014a20fc49c850d233e18aa094c129129605449d28f8f0a1a3d920a3c1270256294c08c813f029a038c22a800d020238940a58e23028e04a49d2850d1c1d052e08c8a531c363224316868b0b16401209fc62d1a0204ac09380e3001a040409f81490232294c710413f8c5a34040958127001a040409f81490232294c7c5413f801a1154093812b0286038c3168d01195a04fc0a781010d16052c0a2815102b62f140a4811917723f24768858b25162d920adc3e1029204647e48fc1094e3d720a7c5b1147a29ec5248a5f14fe0f9c1f4862129521edc3da87c30ffe23749028a5700da0d5c12f413f828618b4680812b024e115408094df027e415c0a78a3d07ce0f848728ec521d1053e0a581451f6e0e247f3413f824e04fa0a1c14f020218b4680814320be038c764845b0256049c18c815b287a115c20f415b813a3d44074814b02a23f2c49491128287038c006815b0202049c095814d02da050c713416d9cbe040c0d08141274a393a0adc12702560534083810102b63e44093800d0285056e093812b029a038c65b845b08aa05440ad854b0b1604647e7415b8c5a1a2c1dd928b066e0274301815b02d301bc5d5415b82b605960378be082b73cd42038bcd15a9053e071862d1a0204ac093800d02023abc82d90f7029a052c0a18fba829b3c6c53d414382920462095c127020218b4004812b252e0cdc164831927f20a5a09fc345063104ae229845b11960024093891f028604ac5a7845501c6001c093800d020204fc0a7814d0b262f6429884d712ea2a8c9ce414d80124a54107800709861ad44148779029a0bca0a7c1010293152c8dd413f828604ac5a784550012083c093800d04be001c75f814912ea04fca734149800e1ad499688a08257050c006825f0c5a16740959441001211548e5414388aa038c0038cb70012049c316868b02921674a20812b29fa04540a1414988aa002419c80e3024e040448f81490c5a0df40049367000e32dc3458ddb239a21840ce8d210d5e1a1c2de87bd06423b020a6c7e3021651d20a4c1270012247c4ac414392b2523a09fc9fb273904a652f8c21099a2f12093c4ed0c5a049c095800d08aa0064094412baa86170a093c4550c5a003408085930a96116c071906f02561704a38821d1dee049c0bf412b88aa00342cf81298b3a34849d34127a07e33ec4c540e388aa0034080862d0d16038c09385c3288a19ec3418675008e42142a584f90b25049e22a804508b601e2071c4551dda2144a22400d8ac2038c6fd855f001a548c2ab400d8abe158c316859d0d560e14321800d0ca1038ea4992d50ac21154054808d083e02240098025043a038c4d0896313d23ca4461411d965244f456441178b362bf2080c62d0b1e1a2c08086df06bd0406316868b228e111c1b2865081ff167c2e340f98a8a2202074d5a71491039ea248c7481bf1a2c9eb403783fa4b0a001c0370005034658d9088819f084c5a340cd8a862ae2065c1791ae103268b48dca814b294c23d40a3862207a2048c6810b7a126201ec383096d00ee051803b158a2c9419b80a5184e54dc01e8c250bf60854164862f012240a4836403d80762b143188b25014a54dc613803d066e0324527881517621804037943d04723a144ca8a0481932c94052953700762b1401e831717d6000a052c03d102a00ec562862f007a30a45d880a5184a02d67b580a7a6aa38ec0299050814b2c94303935a8123309c01e809106de0c5c1898a4f164a1a6ca9b82d105ee06bc3c240918122028e98d803c8123309c59292092a6e02445278dab01462ec4300806f1d09028e40a803c81232c94a9b9209007a0c5c001403d807a30ac003940b185a02449ce403d814630940388b25185625ac004820f224217fc01e40a398561ae4038c07106722dda038cc2b01720d1461680710e190246614862117d101c6414878d0ef200ec56282d324e6083c6878257063d00eea05803b184a189c109807118560a5435c4071807630943138091185a1b1ca05931b078a2c9201dc071102a00ec038931b0c5a09c45d88601184e3504a20947715d2028c02991cd1bb61b446a78d6f278247fc40f8c1a807701c413880a50d3e028c01d8b0c814b) (ReplayFast.packedGroup 6 0x18bc164929719d20a5a12fc4651a55095636c8d8f049f1e0457c423993b6476404d422b85a2362465f414b82962872102c4e52815052e11c814b09ca287c11580bb040a28b427781e90d8e113c3108a28847320dc0a5422ba5aa052a102c22b017608142ee8a1e840b08ac05d814b0d3a14040f4800d144a038c51082050a6a29f4514422b943a28a431087e90a7e052c10288672636282c42e83c528fe28944fb8ee30d42159c08d4207a8b61052102c14b04560814512856703d2081c3008a26840f0814512822b0296219c34f84f701761a84a3b8a2d041e081c514422b829608145128a1f106e286c2618601144e5104a3b838d13c908160a586071435052e1158a25029628b45158a29040a003405d422b845628aa0a5ca2b02962894115c215000e10a430f8a28845302e435b414b868a282c0a58a2a84330e4c0f442138b2e303c10a85fb2125081e10389fb042614fc5564213840a1b2451589f7143a286c7aa8303143d081e10286c9040e28ac50e86211fc63d5450f4207840a1b2410392730c425152103ca4924e61ddc88e931b1316283c3199468840b001c1038621040a00441098a1c840b1b4c10386210c3e08143bc800713f60044522886f041e08643868e6122420bb44138a41141e0b3c88e82b9254e291c31a92cb2012153c7ec8a428427083ca784207800e1b24348893e840b1a44003939a83f3043c0f9c21505e616d44dc877e83d307a451d41ed9bf21af20f4c1ed02b6187c0f4801d263628347aa85d9146107b60f4801d03da07cc4fc862326360f1450641f38c5a07a498d811b289602d208dd43d0c5a003498d811a83db003429f8a3483d328f4003886b003a07a451f800f0d42003451c8a350d2624fc3108a2e83d3001c3868829296a28ba0f3c2170c4e2ab20f1c6cb1fc50776a1186271595076e2a0847e836f19d40db41a38a6e068a0e8c6291a9907363468920806b0f9401a41c981ca23d20e3c5a5108903f61d480fc838711bc6cd41c1881e14120dfcf6f1ee506ee3ab836a836f19b419441af8a8623da0d1c621295106864b284c8833b0f5471e4187821e06160c8897c8303041c29f8c0882db00340ad416982b605a40b68181141a0034584810705e61dfc3f6883709862cf20c0c62d001a083c10894770b862a0c2d0811a82db28340068b0916262c4418c82ad020e2a0c1088c4482d3056c589800d256e2c4448e801d098e1d1a0adc15b1faa00740b4878112861b620b4c1691616056c25c416581721c320adc15b16be1b4c593862f02d22c2c34c816517ae1a2449d853102da2ecc3f58921177e2f244a68551134e1bc20b6c1691616056c5af816517ae043c31786d3127614c4168801d129a456a0b2cb27000e1c34414816517a905a698d8bd517ae2c9c34880b90d6e20a40b2d4b51749056e0b282d3164e056c93987770f0605a498d8b0b0d320bdc114816d062e265410f8a37106a0b2408386c482db05940ad92730eee4c6c5858783113622545e9416982ca056c9398777248a05a41898cdf21be3e64307811882d32c2c79982571a1e2aac1e08bd482b7056c98d8b0b041e0b246d28d0f0082095c101913525de1e3c18b9191203a28da0b2c31b164e2f5c0c680b915ee53c20adc2111555029e318943d014e046c22c898b088240fc557411b9a3252640958d5d03ce0d62053c2ad0c6251042ce811b063238ec201944b014d046ea2091c9131618c43798643207e110415682c9066e056c08d80c5249a2c1406d8e0b0e46124477b411b823652620adc1e30cb50526a05822b0075051618c82ac82872654535413f8c424b32096d44b007504a60289444817704b4094813f171e050c5c480bb2b2e00ea05dc129027e2e3c0a18b892882167409680bb08ee22c448588a4828702ec57d860504c504fe40a812c825302ec0968b8b102a050a05dc12d017620545c740bb827e00ec48280b9025205145c491fb02b62a6441480bb17221b1c2d74145825202e409f940b02c904a605c8b8b0d261adc41487f5027e00ec0a2820f16da0024094414581721adc4148779027e4c3401d413f825a13ec5c7813f028a2e240a4815b817247ec54c89050a3a1c345c580bb1721051609684fb171e02e4acb85eb1716083c3498a02827f04b4482813f171223847a2413f825a13ec5c780b90cee2db2096c12d02b62e3a096c12d028a05a45c5813f28ed05a65ae8601256e05a451181450c5a04b45ae806f18ee04fc738416982b62e3c7218181041e05b40b441818c5a05120b6c14516ba4d543008b8a82d304b401d810f02b62e3c0a28b5d02da06040b48a2318ee01bc7134181828a18c41088a9882db04b408c803b021e056c5c78169825a00ec5ae816907262db20b4c12d281600ec8009393062a53d20adc12d281600ec7af93de825b3d545c78b5d0c1204b40ad8b8b0d261ad44148b8d296a2db20adcf55171e2d74304812d0d7620a43bc8f55171e05142ce8009041e056c3568b5d0c120bb41678b5916fe059648286a117222db460e8b8c82b73d545c78b5d0c1204b40a28afb0d2a1ad40a7c8290ef2049a096c12d1c862e3a096c4c316ba135c511812d15f605140a5ca93001104b60a28009041e1194345890501721abc09a8e7516c204b436e9063040253f416782c505da05f43c083cf1066380c5c5412d825a))))) (q (q (q (ReplayFast.packedGroup 6 0x119435780bf006200f40248f55009a18dc02ac995196d01363968d2e809300f419b846500924fc402586e700ed0126232868d009200c4357911b0079012601e803f0092119436e93f100aa01342708f4105c5015633d86af0162499c65182ff0c81013636886cf0d5e35449bf899d132a03aa024c07b0dba1b44367803f007a0bd423283bd079e0f448bc8049081e12642498d5124c6129c686899523ba32346a28ca31966323c17f843101de2d5c64c936905160d8c7e38c9f247647e2024c465007a1b749f88031076900fe01e8031017e39d47fb8449007e01241e7804d0d9e1b444958d50809b39d41e786af08ca1a34100928d000a1da40be40499fee39d4224868d11fe0f4c36e92e6807f3fdc73a84e7026a00f401880bf0d5e1194346872b079234bc33d855b05da125201ec03d1cea01241f5803e809300f42738135017e1abc19b84650d1a47c424981130dce1b7414c8edd038608243fb403f807a3fdc73a844909ce04d40188337206a56843a9837910121fdc01786e7009a011c14d839b02fd00f601f804909c6119401e84931f72008a01ec03f0092138c01880bf0d5e0cdc232868d0dce1b742a5854920c604a41a78c7d00aa169c0e182b300790156271846520060acc5b3404989c600c405f86af066e119434694cb02e22d8c5e586e70dba0eac06382990f8a0b5a01fc4650d1a00fc024805709321b74732805480af012405f84650d1a015c118805b0da62b8202bc049006237bc1da804d1b49012619b80bf007e256401886af08ca1a34317804909321b7483182d70032346476e833919b1012601f80311eaa02fc02b86370091015e357868d06fe418a024c33708ca1b6c36e8cb70932011c02b403f8c5e00fc00b804908ae27ca02dc2cb131500fe0a180bf007e418c01884650d1a06fc02d85a70bc6262a02dc091017e00fc8318143066e1a342d2805b1e1106fe04886af007e0cdc232868d00b612f20a1c0bf007e024419b86af0d1a070c02dc48d0dd900fe048833700ae050c20782f508ca1b7464a8ca7191a124c01f805b037e0dc49318d0d191e212407787330dfe07bc0f88c990eaa326a0dfc6d10d9e11940df81f5087e35420facca30da21abc23284c112ce45e491982ff26d2327a0dfcc8d19461b4435782f50b9606fc260917905fe498c64c9369191e07bc64f82a1045d06fe368867b0d5e128417f910f0be9050e01886af08ca123c25e8379076904de028802282530a5c10540eba4ae328a048c33712fe005c02483392aa900c605f80eb20c600c42d0805588ae343a018c0bf01d6418c2de80550b3e119406f8031126e024481f821a81231abc19c81bf04d500c60188055017e03ac83183371fb62d842468e0a80ab00c43578dbd07520ae402a8fdb038101566de80bf01d6418c2d08631066e0ce4105403180620cdc1318337017e03ac83185a108ca037ca94859f0d1a1abc67281370122152cae2827b0286086c16281390c62015404b81eb252d024634686af017e119407580df19ca04dc8318631066e04a424c809105320b12094c0eb0d1a1abc05f846501be339409b90630b4254a408a804f025103ae33d86dd269a12bc17b84e72abe07d417b84e109ce1b74257867b269a097417f83010d9e0bd48e88cad01d632345ab8c9926d2021c9318ce9193e323c0cf923b054203bc8fc9233085a548a12ec6d10c624d220fac2f709c2139c36e84af0cf64d343688f550b9647440fa8413288107d665186d305ea32b418082ff04ba323464c8c9f054203ac99c9263136e323ca8d822f03ea326a075cca305fe3264656825d193e0a841808c8d010e1b4417a8c8901d60d8c0cf923b23f248cc218910f19650bde36e84af0cf64d3405f846517960b8c7a083011236156c176d14d24210b8e65191cf00f1008e011811485af169c6978297802e1f2205fc0bf05fa4a5a05fc2df05c202fc14b84e71a721a0c9a6862f05920b5a14bc01900260cdc2328fb90dce2b4c0be91f11a96082a05fc2e305c240fc01780bf12b2254c4c440bf866e0b8416f8297068a18bc80f8647017e3b1c1118edc85af0b8416f867f0d5e0cdc232868d130a02fc66c42978d0618c481f82e30cfe0b142e383371a0e01de164829680af4b8c02b807682e30e8c5b140f7978a07a45b28af5179d031e1fb86af026e0b5a011c023026e1abc16b802302e23d6a011c1711a3e031c238813705c600ac00a802300521abc78880f70af256fc17b855b05d90bde06380051bb616fc19b95cf052d0bb606f874e818f56840b8801523a211c409b82e300561abc34582ed0fb2204c65180df018d0bb63458171002a474409b82e30056008c01486af1fca3c4407b8b61130640dc2ad8d1485af0fac7884171862205c417181370056005401480230fee1abc7889529079a0eca0b8c2e30052008c0158471002a13c46d181710d16328c06f827a85ab15a45d7892e8583167c1c542b986aa40fc947803885631b648ad878105a60bcc1088a9e8553232417f8030854f33d467b86ec854b1b1c1e241ff83fe07f419891828487090c9f24295893e475212fc29504bd0a8e32c866103b50a7e10a821115750a760838a10852b262408c83d32a42119450c425f84be04620a9c1df02a50a3e2a08215051318941cc8aea84ff00a400a918d0d5109be3648b0284c7) (ReplayFast.packedGroup 6 0x20a43c69300824f003405341259d6e23f2084c78d26021de404b8127118d03be980890e81d74d5c90991e0818f075c38340bf882e4fcc2398f3a812f025c96a8097017e03bc4f3809723c2203c406879501d6230498080c7122a260436981cc81d74784407876f0c3e03aa077c76d0a8a2582075c081010a40f2063c08301021d2475b40bf801a272a04bc0870106025c05f80eb133e031c4c08f010fba1d2c0408eb6818f025c05f80eb133e14cc0418081018e27c407781b10e82491408440ef817e025c075899f0a6603bc44880c713e21a340418087010a049428b851508be15dc27386a7009a0cfc6558a6f2035049604b80bf01d6031c4f887dd0f2a0426980833f1229031e04b80bf01d6267c29986cb0106021c79787d3018e20e2077c0bf012e03ac4cf8081115a2bd44798339122903ae41b92b701d603bc08484e510e504260778533010e020c08485150a2e1984797854f106e021c04284e5130e0cfc6cf88fd0c664c043c888050c3625ea084c0830fba1d2c0c040ef906e130c0878d2881d74adc0408879263622b446c40bf812e26d44c688370986139495b803b10fe042c6944097812e03ac08480bf021203bc199853f0eda407c09292b710e5049629f88370986020c040810f1d6e1d143e1848109de4adc10c886c82134c6c41b84c3010602040928477281604a40ef8109035a1d148c887c3246104a60418081253e237a092c837024a4c6c41b84e5010222b446a412589ca00ea077c083010e020404280ef137602ec4d793010f221e4c4028749269e3adc096832681df0204077931b118e22b495b886481df03bc29f8083010a43ca077c0ef0c3a47a498d898b024a3de400b8238824b0b2419b93fa81df187407782c9131650f468084451ef24fe479b40efa6360204077862311da22b495b888a81df4c6c0408899115a4adc42c40eb936a14fc04b89f10d8e020c04080ef1182049436c883b1d121d2c3dd8981036603ac43d41259182188c4f340ef812e27c436380ef0fd62602077c08301023a24063c9610c42279a04bc0830102031c04b833f122a4c043c887930f721d2429f8eb703661db44c08103126e03ac346854922da2302075c38d010e07444b04097812e03ac077833f068a231a077c09701d64adc04193010f261d240c0931b10bd03ae04088ad067e4adc43284232601025e41b80970da2020c075854910b64f2c4ea8859113a45640c040eb8a7e020c04080ef036603ac3a240ef8d3a01fc083810f10e6229c18b8337069103ae3e19191106e130c65f82ef0cca11f41a288d4818f020c04089b5068a237c4a78545253e02fe95b887e812f08143b640918aa61ae203dc68d0a0e25dc6e44077897e39bc25d405f85b60a4a026c883005f0cfc02684e70d4e1b3c002803d08ca1a34720807722da017c4f98ff9040201ec08981110e7a227c017407b9a7e1a3435386cf09ce3c5c02988bf0b7a035c56d836502fd017e273807700be0b1c4478dcd1e2d01de35386cf000a00f4232868d0dce18c47dc88bf0925017e3678337050e022427386a7007a119434689ab06160a4c04b8201130a00bc097811102fd00be346802f05d21c9ca4a404d807a0c6419b86a708ca1a3419f8e410c5e0b244d59296800b0134002803d0289015e533829a809b138c41b4005809a00f419b84650d1a38dc002930316c613f43738111082e0b243d2805702fa26dc63e86e700ee397439e805f281101de19b829b0252344c02fc6a723b1015e373833707920b04396914d053500161d484651c6e013434680050d4e446c27180050d821a9c1d183a908ca38dc02683370d1a015c1e583cd00be358403b80af19b2343a03bcdcd0cd60abc15a829080bf1a9c19b83531ac209fc0cc805a80af138c00286c10d4e0e8c1d484651c6e0cdc25e812f274a015c6b0805b805e0b9c99e4057800a1a9c23284e3096e15bc25e8dff1c6e00f419b868d1c8209e476e86e729961d348bb807a800b138c01e80571bfe001402f80c300b5017e1d184e300ae37fc002805f07520cdc6b081110922138c6ff83a308ca38dc026803d066e1fdc173826518fa1f1476e80770e9a45dc19d880100f60b1c3b8882c80f704944004077a6a608ec106405f88ca38dc01e833729961b9c14c8edd1c960cac15a835904ca555c017400589c6015c6ff83a30752119471b804d007a1a3400286ab0e562d9c100812f0e2200bc8af82790ae6256463e8222800b138c02b8dff0752119471b803d066e017ca6580630dce001467693a5044633740fe91d922920c2a002c06312b2138c6ff84651c6e00f419b85730186088c00281fe80bf0ea423284e300ae0444346804d0e7a19e403b84bf00be262a03bc3a908ca38dc11184e30746013401e868d095a3784635823880b747648a48dcd08c60a4202bc3a908ca38dc6cb404d89c600f419b84650da61b6c36786730cf619fc36886dd114612549818fb90746104c06191db009a385402d8d131dba0a6c0c5820300ad016e36884130d9e1b4c2b581fb2292015e9b483ef1bfd0136271803d0d9e1b4c061867308ca19fc33d84951536548c4c5403d88ca1abc05f8031007a00fc02484e3009a19ec41a8494809b00f434680bf006200fc024804d0d5e1194443404da6062d8c36e804f20c62c84271846512fe400a024c03f0d1a)) (q (ReplayFast.packedGroup 6 0x3ae4de84d1128d01ce2328b67079a400c0758139160a02dc4738572804302e435d84c304521a4c347870d0d6251943b08369026a0aa41e69003038e4ee4010866f0cfa11b425589ff142a02cc42a8073026229641ff412d801a1c22094c3110d66002208dc68d040236cc8ce8496822f4ff43d641099606194c32f9238806f00dc3ba40f3982a2b0412d8b728047256469c802281df439c5f190ee81d708cc2f740e987320854312828f0cc619942db93b103b5036663c8c6104ce2e5205ec6270b650296978869d232e1b3c34492810c7e12ac8b940a183ae4a02035c07900d6028400780a5102a313c3178ad5042e2fec62b80bd0c5e2b5410b8c570dce532ca1d9302817b2aa461040a580f201ac050800f102a26846278e7d00da02f4328863318ae187c10a80830fe61ff43cb87810b1a49cc0528b38817b0afc0368c570c3e08542fd80830ffa1d6c3c0825324e62b44052c34f1709028605080a5156902864968bc50d42199c5e0863302362f0c5538117067e2d6a035c0a100d60024035892d0d422f04349820f151a2c1c19c80968143001c05080110f7e083c052852f13363b7c13740a588a2116481f863a80d7028403580070022083c3df8bf7189a52c405240a1801a11540074097800e1adc414877924e62e0ca5a8b6a80fb069c141407980f2316c03e8815178d01e603c8ad7012e0244628409780fa2f1c04b8007017a308c7288097000e448459d807d178e0bcc3c088330d6e1a4c1548c54812f01e41088ad680f3001c03c8c51012e308c73080a0817b043c73082f309d248da052c6211605025e03e8005178d01e610a80792242308c01e8b3a80fb025c03e8c5b0c121aec41487f5014a314410a935718b1029603e8c5b0c12025c35d88290ef2029405e820f0a4102f603e800918b5029603e8c5b001201f462d8609012e1aec4148779041e49cc5c38339167501f606c862d07aa0364052931b16760b4441b80bd1ed60e3427284eb1846502c03e40d998a2029403c944b184502f62798d41014b029495b8a6100de315430083d50c5a31dc05e82f50d4502f698d8b3a814f042c3e040979c86316c265860909a2308c6248959081e040c1c680970d723a4c01e8ad6814b314403c8f55184502860068c48812f0034628407d94c253aca50407988ee01e4747807c80f311dc03c407d902a2f1c1cb860703e6042c530807d0c1e2cea03ec607042a3a1c62c40799846043c7478c5b0d7224d405c84e90b8a1adc36a85af105101d603a827704fa366203acd5b04ea357a021c0e1008201f403c85190086439c7dd809721f601d487780a1014a43e2050c373027a11e41eb80f313663fac0ae905a80eb025c87d80790086005428c807d0082029c8738fbb21f23d1c03a815d1fd6379c399819b034a40ac0e281990142142487b841d06ea10c420540a780f2010c7dd807d008202967a381772061025e03c80430a320054009807d00823eec8738f47206606940bb81cb205643e40cb81991a76142487b841d012e43bc1eb8260812f072c224833b0189021652980b916d101fe10a8c74805f0034699402d949200b45348a7b005e29fc03f8a5f163218848988657152901fe0168a6914f602145388a490a7a01fc364854908ce1faca678a06805f01fc04b85490faa10040174097829a00be03f802f01d2021403f802f140e29ec53880bd067e2ada042c07f010a00bc03f80850fd6297c53d8a490c4200b45348a7f1632146c898913700da19948c88f9328ed02160168a69149214f453d86c9140e22048c88085156e0ce489e8a16810b292453d86c904221cba03fca7b14921884529802d28161b242138a7b14921884529802d2816295c85f8a4914ae0e341cc944514e100b60428097029a00b450380e900fe294c08c8925014a02bc058809f01b248f400b8fb11f3a09a41398fac80ff00b45038097029a292453d86c90f16103a016c097029a297c042807f0c5e152c34681cd251636fc0a58191191e34d41438419005a3a3203fc07f001a29c203fca57149201fc53d4097801a29c410a800d14e2292453d8aa914ae0bec2ac8fd8810b083c04b87fd0f02021404b87fd0f02083c19c8521142d025e0068a7114f6083c696838d1492339c2078a56810f003410f4085a4e6052a041c5fb109d02060818ec280ff08545544037812e00dc03f8007010602049db88e48107025c0038083006e1ae40758165068a27aa041c07f012e020c35c88e50d2a00dc5454083842a020604b803702ca01fc1a289d080ff00dc04b807f000e51dc042407f806e025c03f8081006e025c0068f57064e167404189bb222e2514a3c88a50c860aa48264083812e1a4404140858d6e1a4c19340839516025a040c6a11eae0c9a01bc829006e021c3b38081010a020c3f580a7116647a41088282814f201c3b38081010a478474188bc8107201c3a180a723c2020c0408eb712f5029e04180811d6e25ba043c8290f0e201c04b80a7010e1ae2053c083010a26444e289552246198409f4087900e1e348f0833901dd00de0848339001a029c04b862d024a021c01b8008810f025c0038087010a432a092cf4903ed042641487870e86020c0438081021204a4316800d017604b419b834512323cbc480901f024904b604b8009113a1d9c0408085041e0a0c311890e8253) (q (ReplayFast.packedGroup 6 0x19a4346866f02f212f400e8c86806b00d46578151001e053c345868d006a30bc04c8c9d1926093465a403581321a2c3468069020205446da80351bad0546250801a8203003c1f3801b00d212846f54069801e01a40a880991b5e092c0808d6a82a3003c1f080991b76092c0808d74806b0de498281508037006c345868d076200d20a8c251049635d201ac01b02ce00d400783e707b6026437081510ca2377c122824b1b2625b46ba4151813236ea01ac0991b5a09446ec401b82aa006c04c86e10ca20fc422c803520a9006e334866f096e19a433784bb0132059c00d8db704a237b201ac3012b6e33ea00dc167006a115422c81550036057c6a9401b82ce0264370865108b2006c1288d43089605946bf403587d6026401a95cd04a236b201ac099006a36d41288dea806b15dc0a880350e3a1d440ae415582ce05c404c902f02c2055422a8099205e03940e981ea82c30264817868b0d121a34007816100f616441d8816d1b91058604c902f02ab1b8c37286e102aa058446b82a682e319a433784bb20aa0fc40078167115619a433784bb20aa0fc40b380990d161a346d48dc106f24c141258d6282db0f946e041678cd219bc0b384bb02ce41541f880990dc2194465a816d0bce059464b416d996a1a2c344863682cf0264344868d0dc2059c0b58caf094e05b428384590ca232d400d8cfa82db1a2c3468455001e0ec40a7c14f196905ae04c8c9d0dca1a2434686e102f2321c07894a524aa320c14d8c9304fa25240ce816988aa003a0b3cca102ce05644574155813205640aa902e82bb06f470f415b87c60f9c6574075813201d46688cc504e63332028c6e30dca1b84007815b02ba01440bc86cc82cb0264124824719390576345868d07d632e2080c0530d161a3439683b880d301a40a7810082b70fa41f28dd8829f053c6ea8ca8829f0f641f08ca481ef02e418c40998d160b2410f868906c2373c6b1800716350246345868d06a20244500401f963633aa00ec0511971003e00792d5001e4adc007801f001e20dc272821503d20c84179877f0fda0074007883709862cf45d1401d842a0bcc3c0940b003a3bd200fc0b502b5003e007801f013205b400e85a90d720084414894d0fdd026600780990dae056a04cc00d003f23ec00780f70132007400f802110522a8c3f7401f801e056c003801f0d2a053c35b40f78132049c0ad4099801e007435c8021105220ac07b881b0132187c2d7803d176d03de36b800e803f05140b4400f801e0ce458882d102ba03dc0ad801f042a2f840b5823e82bb03dc0ad8ab10c4e2c4400f8bc5003a2eac29b83c481ef2c440938ab1003e2f140068bcf0a6600745f086230789003e0ae8ab1001e049c0c6400f82ba2ac4093815d1562007c0078be502ca2f3c5b28bc503da03dc01f8bb882cb056c00f8bc5005e2eac29b816482bb2d9400f8bc502ba00345e785330322244c5f0415d803e2f140ad8627042e2dd200fc1711622007c0068bcf0a7e0574558801d175618a43bd82d1281a2ac20b8c01f001a2f3c29f815d1562084419c8b65155a188c5f0401f82ba2ac40ad801d003e2ee42338549299e15145d5416596ca0854556415d97c2049c0ad8bab0fd62ee44c780650856043c3fd87fd0f8e1e0445c414d829a16a40ae800f2816181c1cb81f882bb051440a8889029a03a460a414d828a30f441b814d1a1613bc01d814d14aa16a40078145187a4c6c5958c0f295e054a0a6c145256e30f2039c4cb00e5034610f80d08297444c88a850d207105160a581270289033626580cc8297012c0a2c345028a0cfc44f852e828b1c2419b862f1ac20b244c58441067e18ec22d8a5d0021050e57b9120827f18fc4c540b5816a0d8408640b5906e205498d862d09ca02d4093804b0c5a1944220800d1a321922096c0211d01026e1858f79002e026c02b4127824e40fc4c58441025a11642ef412d824e0ce4a1e951b025904c626884c5184104b6318800d02550416a058094817b02e40844095842e02f2025c04b025a18b46258095068a00cc367868b0d4e0cfc082887708b20b3484280530325012e31685c9251e012c0568876809718b42e4928f0b8219d409f8ddb0e4e012c3458681026257240968095001a0b7422c8d670e4504feae480c50c32478a09ccc6915ba0a0405d412d8c5a1a9c8e486cf0d1617242e086811c8d025631690731a2e025435041298e4e170a070c62d0b86003469f836680671a9c096862d075e11941a2833f020a1a8443b82cd0ca218cc07086cf0d1604a4019412d8c5a1b3c34586a708ca04b48be85c88263013c094412d801a04b4322833f068a041443b84591ace119424c91f109ca3c5c19f8345020a21dc1668319252104b619f8345020a18b46b48571090d04a636792c481d7008441480b90fde4e74365807880e7134401d402181721aec386802100e603ac051845512e903ae01e812d004101ce010800d01721aec11486930d1e194c32a856501c6537c22a85dd183e003c52884d717f201845cd92b280430d1405c86bb09861c340108131007a01cc075812904b207a426a8bd080e704c401080b90d76130c11486930e1a0f540398c6709aa29e45ef89e311c104c6010803d01721aec26182290d261c3409884d1027201cc576809118e504e60ad8091156504c6631809115bd) (ReplayFast.packedGroup 6 0x31e0008e76815f0004a7b40a78002144a04cc001208d025e000928a8123000432740858002080203ec0010dd901e6000868680e73b0ca3f8e4c808708545634033800204bc25a8772803746f48398203046a087405783370615002e03d800b003601ec093800b001e00340398007028a2d3c35a814924de20a43bc811d00662cac5d38a86806720bc40188290ef2001c0a2822d19863f4489e86971c5d002e03d80790c5a312c005859d000e038465b8c06801701ec31695650d6201e4019800f0012001c690807d0086143c2de800b138203ba021c07b0c5a01e4019807d2aca3484003800d0b82038465b950b00020d847298043091643e203ec2cd2a0501e6093807a808701ec00784c3008601e203dc6b9028a1f9c0038011041e44845a289271c622c0a021c00f000e130c00680730012143c4ca80b1028a1194021816302de10948f88bad00ed01e649e8e1907ba0fa47534075874e0ebc2e6406b89a6003a023c6250d8e363c1278ef4808b0e341ca84f5001d00d60238035008a051403c869115ee025a01ad31b006901160228127189e085401a8047170a01ac19b82c9106200b408392790efa1fe403a808480d700d41a2806b189e011c5c282d31d9601ec0168099019d01ee01a80471d962e140358c4f068601ec4d68c2080f70b4c053406b824e0112023c3390069011601a8339008a01b456a8035170a011c6278345001a01e4a1782eb18ad011e022806d15aa189c10b8f7a808b2b5401a8339170a01140068c4f0c4e085c939877d0eee1dac9228c5704b60c9403e8aac808b2e14a17804503ce313a022cb8528ee083c62b8623155900ee002800e806b00ec01a8045008e2ce46278c2105a201ec623809105a201ac36380a78c72026630f8c56812304c41cb8de280f700d4610807500f502169ab8c5680f700d40878b3911a61df43bf87f90f8e0a8c5fd407588aa01a6303800e80a30e6457181da808b0114023c03b0d722ccc0038142808b00ec01a8b39189e01146278047285e315c60791910d92187c40d40478002303c3bb9245059218bc19b854b289e2e14799825727f5011601a8b3905a22b5410b80450a421df43fc8047001e13d4a688c56808b00d456a8b39285e085c31385210efa1fe402286ef00d6011e30393c918ad00ee01d8001006a0034a17812715aa18b459c89c7008e15349458ecb0789011e0938ad5138e00cc022cef1078900ee0a280790022083c0938045151a00343df88db16622a2458b803b09a2135400788e11425011600681270022083c0a280790d221b1c003912116462cc4544853b166d00ee31491c4806b20dc27592b7102a003c41b84c309ca0114598803b05a2378c1cb8034808b20dc272940b008e20540078045106d011e41b84e5102a003c2618a4d14260b446f18397016a296a022c4c31dde054c39d8779014e32fc5914035816a310a00fc893181a4d5c60b401d8732363a00dd44128ee049ca47400180a2006c37086e5003a007c345821f008a35240fe8f31000219bc04c80570e6219a44cb801b0dc21b9400f868b043e01146a4809900ae0354946831c803f000400d83fd003e05e46f58099006a36d41268d70806b05e400fc68d008e046437080990dca01a414d80350d161a2400f4069808e356400d4047803a006c04c86e30dca1b840b78ceb19e2093436640018036026437286e1008e38040004047a24e006a000c01b0082006c00e806902de058c0bd8035008e000406580350d161a2458d4001813233ac678827d0001011e007801b0d1619a4344868d0cde2b945668871072e33e40238cb9097901a601a801d0036026434586e50d121a34370899525c60a6c5298069003d00d600d807500f600d41fe8dea806b007400d803502ea1a2407b407b803a006c5a5803480eb01d400e801b006a05d474a84c3003619a433791fc80eb007400d80350e5205d406e863301321b94370854f039621a4149807521b21624048407581321b94370801d003600d439480dd039621a414981750d1a01ec042875f00e902160a28a09099e2b3a03dc085003600d403d8d7b19f901ee00e801b00f600d2042c01d003600d439480dd039621a42a78175018e021403dc58707fa01ea063c63302f24362042c0990dca1b84149868d028a05e46da8d711b4209cc504810b159d00d6003808502f200d42a78145003a18cc00d884d018e05ec6f540c78d1a2502042c01d0dc61b943708069000e1b3201ac01b0cd219bc01a83fd23f901a600d868d02de046201ac03500d101ee00d86890d1a05ec28340698d1a003c039801d003619a43378e5500d205ec0b184ba80d31a2c344868d0a0e37ac0428cfc806b007400d86e30eae164a00ec01b003a0ff401a801b0cd219bc69288b4806b006c334868d0cde22d4ace80f11a3500766e7800f00361a2c346801d1b860f741ec8dc916a6370200ec01d0d1201ec007801b0dc61b9437080351b820f8c6e489a502ee0a9c6a381a90082335201ac01b0d161a34ae0401d8d161a243468455001e373c1d88dc1000e3b5200dc01d0036026437186e10ca210fc22a84590069014604c86e10ca100d637c82bd018d007601a8069003900d601a800f003a0fa4028401d806a0074645816b02f2321c0ac8ca0803b003c01a84c302420074652815b1969007601a84c30d16)))) (q (q (ReplayFast.packedGroup 6 0x7ca4692888097001c7838aac8077001ca18803b187a00845cc82d3003e523431c403b80760084025800715de2e6400f948d182a50c404986d91e4a1d2c273838d05563c5c33880348097001c2a28c148077001c0108b99000e00b4083800d1e0e50c49504021800e0084634800d000e00bc0108c69182a05a4003814700630ce45a840218672001c5a880070aea3c1c00f8aef291a50c41e2401f80160046093804a8017001c0088c69000e002c19f8b988023001c03f802f0d9e15d40a68011067e2e64939877d0eee1fe4922808300da0d14352928116a2208c0c48191006a1524233852d0002522a008c0071a65002e2ee800701c600d40c38c3c80131b4c16f8078800f002c00380110062007c0088009000e239c368800b0022376c8e68116803f00d4005853900420042005c007001600140088007001600241d4805f113e2d8c1d49327009e25c2003c011000e167401d862d001651e437988c8800f051403890c10076007ca058011000e049c03d80ad0172188c3b140b9a81643045a78007017241dc3b140b9800e3304a2686290e262c72056d0c1000e02b45788a8f0e262a72056c12d105e200ca0580ad01da3ce456140ad954235e4540407b800e01ec55e8aed03563a9203dd0c12816001c3b181ab039d01c600881270076017e008862d001616ac056402b8052005401582368077004400f940b00430514093802110521de4004820f067249cc8608a970fdd007e00680118e12001c0a2801100e2017c61a803b08aa007a01dc0cd001d007e0388c63003e01ec268803a80f701c40038c630fce2a945f3401f80e22afa008c0710022007c618805f807a01ea00fc01100e21a14008816900e2001c03d80cd007a30c2008c3370172017c317811d0022083c0a280070e1a20a43fa8071110a007c08440b980be001c38688290ef21b4c19a80cb14c614c4008820f00f602f4179810f27dd017e038805f000e1c3441494b517fd017e0a280b900be004419b91d9058632f420f405f8172034401a86d10c5e0cdc357846d0592017c15a80dc81a3001c9b640b9867201ea056c45108b2176a00fc00700e2007ca788cd7172501c635c80d50d72004406883370c5e008441487f5017216a4107935701b22fbc3128071023a02b2038c0211052083c05c87f526ae03645f785e90d62238c03840d9841e02e4010882926560e643fa93570ef249cc19c8b7081ab00f4068c5a90e11031e4af8034815b051407586d708d501361c9800e807f15fc49b402f807e30cc08785431a6600bc0ae403f807e00d43f580ad15c900fe01f802f172a00b40838d3305a6013463c86c70a72456a056c03f005e2e54016810724f246440268c790d8e03e4605403f805e2e540638035032202b4572803f09f237f42918455001e302c88880931e0603441f18f0481a342f46f440c7815a2b9401f84f9009a31e43639221071a3c9460540ad807e00bc5ca82d3009a31e44e6833707220c445a38959020625f417781910eee278401a40638a960cdc0e6839103761f3201fc02f172a0b4c630803f005a018c0838af505de00d43bf87eb0fda068459e4063807e00b40178b951de6041c7be92a0807f00fc5a3804d005e036401a846d172a31e434c80ad018e1524031810302bd031e007802f01aa2e5201fc0ad062200fc31b82ad01a100fe01f80ad001e00bc5ca89cd018e03566198ee11daa2072063c6d10a92048201fc3110d5e04f4630802f172a013463c8035195607b40c88d311866119401f941702362c5480340ad98c213c40568135018e0f34395935308da0352063c0ad062204d463081b7018e035601a8311005e2e540268c79139a06440f68cab186634c42328e751c6e0db483140c7826a0c440db806d0d5e13c40178b95009a31e47e180c70a9e0b843888c332b0a1ddc88e92cb18e902b6026802f18f22d1c34c80d9006a02b4036822d0456040c0878063186502b60178b95009a31e45a382d308da13c4a0a870f0e5500be017804d01cd00be01a8539015a0ce45a382d1009a31e4363802f22b618e40818959186502b619c8b47009a31e40ad902d18661a64478404d98ea0cfc5ca80ad006a14e40c880d50ac2244c572804d0a9a03ba06ac2d3015a00d435386c9068a1bec9408b470c6601b434d859b119e4aec3c78ae5101601342308c32815b273443b80ad1ad21a9c367846d0ad20cfc1a2928101aa4a4c000841481cf05547798c790d8e039c0168d33020e0592073c1551de631e436380e71866043c0b2815502c23df2073c13d282e15242338c0b02aa3bcc63c86d1084a3ee4081811118ea34cca5a884b0d8e2734a3f915b168e0b3c08580e682ab31e40aa81630d8e24cc0b2d47f2991039e073806c82c7151c0658f7c82c331e43638c0b18c214f469986d90f02032c19c8b4711a630cc2a4815a82bf25f493c81890eee1c54294415da5422e520adc15b18f250cc3638ae506722d1c7be83c482b731e4816803d02b62d1c425881682b7302ca5a8c7482ab040c083810f14e22574619415389d64dda0a8c21703b900060008306829f00046d9405f8002017a0a4c0011aa9050e00084ac8263000453941218002215a08ec0011351042e00087648203000419640f780024012077c00112ad03760008cd881ab000428f40cf80024de2065c001289d) (q (ReplayFast.packedGroup 6 0x2401e810b000e014447c8fd723e2130c78b802d007a0394365854b0a6220ec3f6805f167a02e202fc0e50d9614c440d91911e2e04b40164051807a00c60a38009007a042c00380e50d96152c298803101a23b0c12a8103017d00c60038031067202ec0ae8f1d00a20c44016405183be041c04e9193277d00c60858aac8027002407286eb007a022c0128013011210441128f55010600c406e80f902450026050800927d213fc09b404785c602aa004c0a10012000408b809b007a001c23294cf0136040c02f810b2541002600380a1007a119400485950136011c207838d026e3fdc07786cb02160142023c03d0136001c0508103000201ac981838d026e1c140368151015a034410a804680d7000401e809b0da603cc04180b9015a02ac363802d00d642d430e809681e7000404d800708ca189c10b94b902bd028623294bf10821264003802d071a03cc31380a10012165410b85b70ffa1e04096c107277d028604d8001022e0282079d4bf08ca12641c6803d000202b436380070216085409640bf871a2d8c029403b821e00ea048c40701e501c6109807a808b4e7c32e92ce806b007c19c80ef021200b4022831901360ccc07180cf00e200d40ec809106dd01c604d802d1c9202fa01ac16100e20e1c0c48034813b3a7c0ae81b4808b003400380d5013a2aa40229438817f038c05f803482c3008404980d482bf03b440d4045808a03320aec05f0126018a084c455217a04240ae800d0082001c0a3811d043e189c03483b100ca16e484187fd06221e04290815482bb140c41b4061820e0182084d0bd25aa042209fcecd051a393a073c149289604fa053c0e7014d056e04d8ec280b3026c02c4049803e1664365809b1b1e208402487b9034505261c68149000e0004ae78057006e042c10f812d0d8e331c03f8093015904b604d825480b304b402c415380d2001a0a4c13f2b9e18b4a3b859d23920104430943705b215ea09fcf55027e04c4036413f9eaa01b41d485fb000d0256068807f0d8e0252004c6af0011003e1ef800e80df01bc00741318c02003a095c3e7001d04961f4800e824314242a6411b8a1215ca088c509083100d62958034820314b401a40ef8ab200d2073c195006903962a4803481c7151c01a40db88da00d2067c6d10069032e34d91a0818b049c09240c3a53215ca030c5a900c102ae09088fe8097012c07540a5a8fe0352050d4cf000d026e08880e71b0214e401a405d902a4adc74a4053872a003a028c1471b1d000619f83450001004604282e88003004441b84e50001002e70982491f290006008869d000220dc3ab86be8003014400880b5001608ec00080530a9a03bc10f819280a3227c43e40018022205400880010d3a002c367926500a20b52000c69d0d9e000410340518292414a008c00b00da004403180d50082034489e87770f062252008c01100a2015e020814680a3001c312800b00da3dd40038c0f24e60142005c0a5027e18fc02b8557028e087c9978347068a0cfc35292810d9e0404005822713b204c473186a50d9e12ac06787e480b351fc0104057a65e02846b482dc80a717740a9800d000e014c0f280d1042e054c07180d9003e187c0f1803480a7054c0718035003e101c0a9801f001a001c22a94df1b1a003c029806d0c6617e47504053803e003c2d480e31b1a537c2ee80350c6601b42fc804102360fd4024c21701a100fe2008407006a192c01f40418c5e0cdc020903f0592262c9fd845308b60adc062833d0135010601b812702b6019400382c90c5e007c0258599131604aca85863304ae036c30a90e31b4900de0ad80490fd60cdc31780530a96298c89d80cb003e056c5878035066e0b2431782712422030c02c80410836328c64f8c99195a0d8c150805d081248ec0cf803680a70cdc81f82c9024e18bc0ae80db01ca369402b89db01561cb4029817d06310576164815b0c5e542a0adc62f08b2262c81f845105920cdc2ed809a805f01fc06a826700c5001e003802e8273001c09c40f3800e03ca0aac007169100b6003802c829b001c158409d800e0272036c00700d9051e0038b1a828b001c41f412d800e211a08ec00710e1019600380648237001c76a4117800e2e72088c0071f69042e0038f7c8213001c52940f9800e3812076c007291903ae003943081cf001c60140dd800e258a06cc00717e103560038b1e81a3001c56040cd800e2cb205ec007159902e60038adc815b001c5794083800e230a03fc007183101ee0038b5480f3001c6204063800e2dca02fc007153d01460038afe8077001c5be4031800e245a010c0071521007e0038031173200ec01a8185000e00ec01a805118d2007c0108031173232041338889007a2d42028c007004218bc0188b99007600d44f48191030a22240838063005900c6003803b0b6200c4168801f291a017c028915a8097001c025405f800e040c444895900a200ec02f803080e3407408388e880bf001c00f8c810d3200d454a8c6880a3001c010804b824e34ca018c007006100ee003803b1dfa30f4010801f291a049c0178c151a664cda01dc7eb0043001c5778021173200ec0178f7d042e012c02f80350f66001c0108b9915de00ec7be802f042e49cc3bf87c70efa1fe461e888900a2305202fc00715de00ec017821700422e6493987811efa) (ReplayFast.packedGroup 6 0xec47cd81191fae39540b98f1f1cd2422c0a2812503e500260098011041e0004025800900820012009c0110082021ca0540118022502c02080010096004c10880ad0d8e0474002814c80270044020800500263e6400ad40b00962ab401d40139aca502c0258080802301040068109000e015c7cc8011000a046405180e901aa007c06883c100c50046006805702123e640208fd7028a3c72004c1170db21e04004400f800a045a004d27300760bca002c009001a001c000833900060ccc08480050d96003c06a80d900fe32fc16884610d321ddc3858599003d003e00680070002000c00780bd004211841cc81ae801f1b2c08580070136000c10b800f0cc60b4400e80cc801f001c10b81090aea026c001828905e201e406681450efa1ddc3bf86990ed61e0c3a48285036a06cc15f81d90372034c0c7836f05f20c6409e85828013012c00186d306720ccc00880010136005c00483bb003e03b400381471d862aa4007400980060ce4008809b0032004c001812100120064373809b002a036c00186d306720044625803901be083c03682f30eee1e0c0654019800203b2004c0030136000419c8011002e176436380ad001251941088044802f02f41528078802b051c7614013878a0472008c09b02aa0354000807b0d8e00844409191002e0bca007c10f01b100260878078800b038c0778e290069000e7aa80050006054c7aa8003006e000400380050136002402980948013026c003938d003d000e316800312b2001400484652aca003c8f88f17288a51049938499004a19d42d080b101823484a858979133a04ec00a8d10801f18b40028f550006256400784e7005a00440738c7701920502008c0111eaa003c273848b0c5a0014000800312b2002423284a9027600a407d8013278619ec093806701d6008c68c80e704d254f404c823c802712140a480548023000c4ac80052931003e1d7862d2aca00040018959000a3d54004915701ca004c00c85bd01c2003c355956b0022046c0e5952e8023001400189590c5a55948ab80e500321b742328085097612dc01980a90021003e0019157000a25643169565075e03940048f55002600642de80e11a42003c0bf81c9097d003e002800312b218b4ab283af22ae03940048f550026006436e8001025e04cc00d800f004b000468c8f0d0c922cd2007c0e503c218b4ab28d2100da16f4070820f0dd60ebc00080b70162457c10d950b23060afc098813915ce007c017814b027e00fc007910c8037050c8af811a80330004a3b93c31a4216841ae8b61274e457c099811a802718b400994772ae60c6481488a8802716f4070802d00820c644a88ddb1dfd000e7aa80190006010448f40119a22542a001c00d0002006400985a30b7e16f4273804f000a0024232809700360384001950b10a652640588159023e2b9c061807680073d5400280130b4600642df80970b7a0384027800900360e9c3808011013201b4690864d0005006600c8005288a123c12040198012367408980f100263d5400f80190b421c9c04580268033004c00480191b3a168c1d38133022603c423280250116204425980c5107900967aa801f0026002400c8d9d0b460e9c089815709ce026c36980f1020600142328027004a0b94a28805b01ae037c25984b511f203ac03680c7022200ac01886c9014900c620380931e9e381c0078f4a80573d54056851b01a1009e36485a3074e3d542328e150c26023406e8101080e1e2c0418631066e3b7200cc0190dd2002413c80f10252006437483af0b91006600c800904f203c41d78b00803318b4009801900f9004e002800908ca1b9c3758491091a004c01389f501fe1a0c33a85a10b3a00ac13c87f704bd00ae0048d9d1e7e05f2013c01301e2124437586e70012013c2e086832b6a1c9a009c48d000a2d840094011801211943558c07015e0042009c4910dce1702002c00909c6000400283a91b7a12bc2c085eb0dd6179434185a1009e070407895b5004d001600084e308ca00ac8018b6703aa00144ac915701ca114408d400580562d9c23284e3200607541e686ab00123d5400380050216000454d80f11d5a38dc22a8ebd07fe1144a1b838d092201240618013014e27f2015cf55000201b400480050216001c0a3809b00e21b1c2718255126201ca011c0ad0d8e016200bc2110041004e045808f002d002600480b500263fdc73a844901460d1401185a301ca0d0c08d40238026139c1a2800901463fdc73a84490672148c188813507520ebc1d381832916124402380178166030a009c009007a004c00b83a9074e55cc01188f92b8a00ac067811105b21c0468a402b801218b41d3846500ea1eb4953802b01fa122c07b40238046005e004862d08ca00f435780090026005c01685c701fe16842ce80310672017c5b191d100a1017e0098009022a12342f5857880630024232803d0d5e004c00b85c70b3a006424c811507760d6c01540198db603d200bcddb043a045404286dd0931004e0048017002636f200bc009006200f400b8339003200b423293f1132a2064028c0e504da0444083806f003e385c0488e2080630ebca224013809e17aa004cf550026005c23280090dba00f404f86af010a00c2009c009007a042c00986dd0d5e1194028820f0442053c0be802d01ca1b2c083815a80a3))) (q (ReplayFast.packedGroup 3 0x4ab4082891080130004005821f062e000c08c8313106e004c00b8e9d076e00247d0829d255a0a544884009800200540058317000604641898007001209446718f96802f00040058317000604647cd800721190056000800b062e000c08c8e13000e39c2009c00100160c4c41b84c31c9a1ebc00640118002002c18982ba801f0004164800b00ba0c4c5428d0e801b000c02140058002205400180048017043400040098486002a003c00100d202d49564005800202d41d84001800601040028009000201040078005000e502c025814c8013010408e800704220052003c455013600340208009043e051c003810900ca) (q (ReplayFast.packedGroup 2 0x2c18b80030232002405a898b00ba0b2400780110d8a4ab403080010006002c18b80090592017408c800f131600443628007000a42bc86b82451d71002600080b50012004c006804d053d004e00080090016087c18b8003023220dc009800702561d5c70940138002002c10f8317000604646bb8fa10212) (ReplayFast.packedGroup 0 0x88150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37281 : (runProg 6 (evenMask 217) (s37281,get4 s37281 0) p37281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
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
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h95 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R Z7305 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4777,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5734 u102 102) u117 117),Z1871,Z1871⟩,⟨(R u20 Z2676 20),Z6719,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4024,Z7521,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),Z5208,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u58 58),(R Z5871 u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2961 121),Z6814,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4391,Z7800,Z436⟩,⟨(R u95 Z1373 95),Z5430,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2285,Z6160,Z2285,Z2285⟩,⟨Z3320,Z6926,Z3320,Z3320⟩⟩,⟨⟨Z595,Z4583,Z595,Z595⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2482 104),Z6408,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3570,Z7070,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,Z7347,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4818,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1943,Z5766,Z1943,Z1943⟩,⟨(R u62 Z2780 62),Z6742,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4208,(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5234,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2220 107),(R Z5990 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6837 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,(R Z4472 u102 102),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5463 u102 102),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z653 14),Z4644,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1736,(R Z5655 u102 102),Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z6478,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7093 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7412,(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R Z4849 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5788,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u120 Z2857 120),Z6766,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4247,Z7639,(R u71 Z331 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5266 u102 102),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u107 Z2241 107),Z6040,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3120 u128 128),Z6866,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z548,Z4508,Z548,Z548⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z5490 u117 117),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u62 Z2365 62),Z6304,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z6990 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),Z4675,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5682,Z1788,Z1788⟩,⟨(R Z2607 u116 116),(R Z6538 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3708,Z7152,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R Z7484 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z4882,Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z6793,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4344,(R Z7732 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2269 107),(R Z6096 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3204 126),Z6893,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z579,(R Z4547 u102 102),Z579,Z579⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5527,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u107 Z2433 107),Z6360,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3521,Z7050,Z3521,Z3521⟩⟩,⟨⟨(R Z783 u32 32),Z4707,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1828,(R Z5703 u117 117),Z1828,Z1828⟩,⟨Z2655,Z6652,Z2655,Z2655⟩,⟨Z3753,(R Z7217 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,Z7313,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4783,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R (R Z5739 u102 102) u117 117),Z1885,Z1885⟩,⟨(R u20 Z2686 20),Z6727,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4031,(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨Z2171,Z5960,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6818,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4403,(R Z7813 u116 116),(R u14 Z453 14)⟩,⟨(R u95 Z1379 95),Z5447,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2295,Z6172,Z2295,Z2295⟩,⟨Z3326,Z6933,Z3326,Z3326⟩⟩,⟨⟨Z599,Z4588,Z599,Z599⟩,⟨(R u65 Z1704 65),Z5566,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2489 104),Z6420,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3579,Z7075,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7358 u28 28),(R u65 Z31 65)⟩,⟨Z917,(R Z4822 u117 117),Z917,Z917⟩,⟨Z1949,(R Z5770 u117 117),Z1949,Z1949⟩,⟨(R u62 Z2792 62),Z6748,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4216,(R Z7594 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5251,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2225 107),Z6002,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3057 121),(R Z6842 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4476,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1481,Z5468,Z1481,Z1481⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨Z3385,Z6959,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z663 14),Z4654,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1752,(R (R Z5659 u102 102) u117 117),Z1752,Z1752⟩,⟨Z2560,(R Z6494 u28 28),Z2560,Z2560⟩,⟨Z3649,Z7103,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7419,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z4857 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2021 71),Z5822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2877 u117 117),Z6772,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4316,Z7663,(R u7 Z335 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5272,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2255,Z6048,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6872 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z555,(R Z4516 u102 102),Z555,Z555⟩,⟨(R u96 (R u95 Z1589 95) 96),Z5498,(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨(R u126 Z2380 126),(R Z6312 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R Z7014 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4686,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u107 Z1793 107),Z5687,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2612 u116 116),(R Z6554 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3715,Z7159,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4002,Z7495,Z141⟩,⟨(R Z1072 u117 117),Z4887,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5848 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z6798,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4350,(R Z7748 u28 28),Z387⟩,⟨(R Z1282 u90 90),(R Z5303 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2273 107),Z6112,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3208 126),Z6898,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z583,Z4562,Z583,Z583⟩,⟨(R u96 Z1644 96),(R Z5532 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u107 Z2439 107),Z6372,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3530,Z7055,Z3530,Z3530⟩⟩,⟨⟨(R u96 Z803 96),(R Z4716 u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1838,(R Z5710 u102 102),Z1838,Z1838⟩,⟨Z2659,Z6672,Z2659,Z2659⟩,⟨Z3759,(R Z7253 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,Z7325,(R u65 Z19 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4803,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1897,(R Z5745 u102 102),Z1897,Z1897⟩,⟨Z2735,Z6733,Z2735,Z2735⟩⟩,⟨⟨Z247,Z4043,(R Z7566 u116 116),Z247⟩,⟨Z1123,Z5220,Z1123,Z1123⟩,⟨Z2180,Z5972,Z2180,Z2180⟩,⟨(R u57 Z3019 57),Z6823,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z470,(R Z4408 u117 117),(R Z7828 u116 116),Z470⟩,⟨(R u96 Z1426 96),Z5452,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2316,Z6188,Z2316,Z2316⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z609 14),Z4627,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1720,Z5571,Z1720,Z1720⟩,⟨(R u104 Z2498 104),Z6440,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3594,(R Z7080 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7381 u116 116),(R u1 Z36 1)⟩,⟨Z958,Z4839,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5775 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),(R Z6754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4230,Z7612,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2233 107),Z6016,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z525,Z4488,Z525,Z525⟩,⟨Z1498,Z5481,Z1498,Z1498⟩,⟨Z2348,(R Z6256 u28 28),Z2348,Z2348⟩,⟨Z3422,Z6965,Z3422,Z3422⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4660 u117 117),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1759 u102 102),Z5665,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2581 u58 58),Z6508,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3665,Z7122,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7438,(R u65 Z70 65)⟩,⟨(R u20 Z989 20),Z4862,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5827,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6780,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4328 u102 102),(R Z7690 u28 28),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5285,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,Z6058,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z564,(R Z4528 u102 102),Z564,Z564⟩,⟨(R u95 Z1594 95),(R Z5504 u117 117),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2404,Z6340,Z2404,Z2404⟩,⟨Z3472,(R Z7025 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),Z4691,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),Z5692,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,(R (R Z6564 u28 28) u116 116),Z2620,Z2620⟩,⟨Z3732,(R Z7170 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z163,Z4010,Z7501,Z163⟩,⟨Z1076,Z4892,Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5855,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2953 121),(R Z6804 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4362,(R Z7753 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5309 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2277 107),Z6126,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3232 u64 64),(R Z6915 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z587,Z4568,Z587,Z587⟩,⟨Z1659,(R (R Z5538 u102 102) u117 117),Z1659,Z1659⟩,⟨(R u107 Z2446 107),Z6386,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3545,Z7060,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z4731,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1849 104),(R Z5715 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2663 u116 116),Z6708,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3764,Z7293,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7337,(R u65 Z23 65)⟩,⟨Z897,Z4812,Z897,Z897⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5752 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2744,Z6737,Z2744,Z2744⟩⟩,⟨⟨(R Z294 u78 78),Z4195,(R Z7578 u28 28),(R Z294 u78 78)⟩,⟨Z1127,Z5228,Z1127,Z1127⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨(R u57 Z3031 57),Z6831,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4419,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5457 u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2322,Z6212,Z2322,Z2322⟩,⟨Z3352,Z6946,Z3352,Z3352⟩⟩,⟨⟨(R Z647 u78 78),Z4632,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1729,(R Z5582 u117 117),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6450,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7085 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7393 u116 116),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z4844,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z5781,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z6760,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z327 71),Z4235,(R Z7621 u116 116),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5261 u102 102),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u107 Z2237 107),Z6028,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6861 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4496,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5486,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6288 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3430,Z6978,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4670,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u102 102),Z5670,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2586 u58 58),Z6524,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3675,(R Z7133 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R Z7449 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,Z4867,Z1028,Z1028⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5834 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z2941 57),Z6786,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4339,Z7714,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5292,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2263 u43 43),Z6076,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6888,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z575,(R Z4535 u102 102),Z575,Z575⟩,⟨(R u95 Z1605 95),Z5522,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u107 Z2428 107),Z6352,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,Z7040,Z3512,Z3512⟩⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨Z1821,Z5697,Z1821,Z1821⟩,⟨Z2634,(R Z6622 u116 116),Z2634,Z2634⟩,⟨Z3738,(R Z7192 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4019,(R Z7510 u116 116),(R Z190 u84 84)⟩,⟨Z1083,Z4897,Z1083,Z1083⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4380 u102 102),(R (R Z7764 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5421,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2281,Z6138,Z2281,Z2281⟩,⟨(R u95 Z3257 95),Z6921,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z591,(R Z4574 u117 117),Z591,Z591⟩,⟨(R u65 Z1689 65),Z5545,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6396 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3564,(R Z7066 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),Z4772,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1857 104),(R Z5727 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2669,Z6715,Z2669,Z2669⟩,⟨Z3780,Z7299,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7308,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4778,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R Z5736 u102 102),Z1876,Z1876⟩,⟨Z2680,Z6720,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4026,(R Z7523 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z5210,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2163,Z5954,Z2163,Z2163⟩,⟨(R u121 Z2962 121),Z6815,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4392,(R Z7801 u116 116),Z440⟩,⟨(R u95 Z1374 95),(R Z5443 u102 102),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2287,(R Z6162 u116 116),Z2287,Z2287⟩,⟨Z3321,Z6928,Z3321,Z3321⟩⟩,⟨⟨Z596,Z4584,Z596,Z596⟩,⟨(R u65 Z1700 65),(R Z5562 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6410 u28 28),Z2484,Z2484⟩,⟨Z3572,Z7071,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R Z7354 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4819,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z5767,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2781 62),Z6744,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4211 u102 102),(R Z7590 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5247 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2222 107),(R Z5992 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3048 121),Z6838,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,Z4473,Z514,Z514⟩,⟨(R (R Z1471 u30 30) u31 31),Z5465,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2334,Z6234,Z2334,Z2334⟩,⟨Z3380,Z6955,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z654 14),Z4646,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1740,(R Z5656 u102 102),Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6484,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7413 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z4851 u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),Z6767,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R Z7641 u116 116),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R Z5267 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6867 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨(R u96 (R u95 Z1585 95) 96),Z5492,(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6306,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3452,(R Z6995 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u43 43),(R Z5683 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2608 u116 116),(R Z6542 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3710,Z7154,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,Z7489,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z4883,Z1051,Z1051⟩,⟨(R u57 Z2102 57),Z5842,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),Z6794,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4346,(R Z7741 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2270 107),Z6100,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3205 126),Z6894,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z580,(R Z4548 u102 102),Z580,Z580⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5528 u117 117),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u107 Z2434 107),(R Z6362 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3525,(R Z7051 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u96 Z790 96),Z4708,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1832,(R Z5704 u117 117),Z1832,Z1832⟩,⟨Z2656,Z6660,Z2656,Z2656⟩,⟨Z3754,Z7221,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7314,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4799,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5741 u102 102),Z1893,Z1893⟩,⟨Z2722,(R Z6729 u116 116),Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4035 u117 117),Z7542,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨Z2173,Z5962,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4404,Z7814,(R u26 Z456 26)⟩,⟨Z1381,Z5448,Z1381,Z1381⟩,⟨Z2304,Z6176,Z2304,Z2304⟩,⟨Z3327,Z6934,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z603 14),Z4622,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨(R u104 Z2491 104),Z6424,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3589,Z7076,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7360 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),Z4824,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1950 u40 40),Z5772,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2795 u56 56),Z6749,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4224,(R (R Z7595 u28 28) u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5252,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2226 107),Z6004,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6844 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4482,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u95 Z1484 95),(R Z5469 u117 117),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨Z3386,Z6960,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z667 14),Z4655,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1753,(R Z5661 u102 102),Z1753,Z1753⟩,⟨Z2573,(R Z6496 u28 28),Z2573,Z2573⟩,⟨Z3651,(R Z7105 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R Z7421 u116 116),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R Z4858 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2022 71),Z5823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6773,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4322,(R Z7676 u116 116),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R Z5273 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2256,Z6052,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6879 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,(R Z4524 u102 102),Z557,Z557⟩,⟨(R u95 Z1590 95),(R Z5499 u117 117),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u126 Z2386 126),Z6324,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7016,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),Z4687,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1796 107),Z5688,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2613,(R Z6556 u28 28),Z2613,Z2613⟩,⟨Z3725,(R Z7161 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z156,Z4004,Z7497,Z156⟩,⟨(R Z1073 u117 117),Z4888,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5849 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2950 121),Z6799,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4354 u117 117),(R Z7750 u28 28),(R u1 Z389 1)⟩,⟨(R u26 Z1296 26),Z5305,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2274 107),Z6114,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3209 126),(R Z6899 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z584,Z4564,Z584,Z584⟩,⟨(R u96 Z1646 96),(R Z5534 u102 102),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u107 Z2440 107),Z6374,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,Z7056,Z3531,Z3531⟩⟩,⟨⟨(R Z806 u78 78),(R Z4719 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u104 Z1845 104),(R Z5711 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2660 u116 116),(R Z6694 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3760,(R (R Z7255 u28 28) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7326,(R u65 Z20 65)⟩,⟨(R u20 Z877 20),Z4805,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1919 u102 102),(R Z5746 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2740,Z6734,Z2740,Z2740⟩⟩,⟨⟨(R u14 Z267 14),Z4044,Z7567,(R u14 Z267 14)⟩,⟨Z1124,Z5221,Z1124,Z1124⟩,⟨Z2183,Z5974,Z2183,Z2183⟩,⟨(R u57 Z3020 57),Z6825,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z481,Z4414,(R Z7838 u116 116),Z481⟩,⟨(R u96 Z1427 96),Z5453,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2318,Z6192,Z2318,Z2318⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩,⟨⟨Z625,Z4628,Z625,Z625⟩,⟨Z1723,(R Z5573 u117 117),Z1723,Z1723⟩,⟨(R Z2503 u128 128),(R Z6442 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3595,Z7081,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z7385,(R u1 Z37 1)⟩,⟨Z961,Z4841,Z961,Z961⟩,⟨(R u7 Z1993 7),Z5777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6756,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4231,Z7614,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5257,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2234 107),Z6020,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3079,Z6856,Z3079,Z3079⟩⟩,⟨⟨(R u107 Z526 107),Z4492,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5482,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u62 Z2351 62),Z6268,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z6969 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4666,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1760 u102 102),Z5666,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2582 u58 58),Z6512,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3670,Z7124,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R Z7442 u116 116),(R u65 Z71 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z4863,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5830,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2938 57),Z6781,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4330,(R Z7691 u28 28),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5288 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2260,Z6060,Z2260,Z2260⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4530 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u95 Z1595 95),(R Z5505 u117 117),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2409,(R Z6342 u116 116),Z2409,Z2409⟩,⟨Z3473,(R Z7032 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4692,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1814,Z5693,Z1814,Z1814⟩,⟨Z2623,(R Z6568 u28 28),Z2623,Z2623⟩,⟨Z3733,Z7182,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z182,Z4011,(R Z7502 u28 28),Z182⟩,⟨Z1077,Z4893,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z5856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),Z6805,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4363,(R Z7755 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5312,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2278 107),Z6128,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6918,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z588,Z4570,Z588,Z588⟩,⟨(R u1 Z1663 1),(R Z5540 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,Z6392,Z2451,Z2451⟩,⟨Z3546,Z7061,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z819 1),Z4732,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 Z1851 104),(R Z5716 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2664 u116 116),(R Z6712 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3775,Z7294,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z7339,(R u65 Z24 65)⟩,⟨Z909,Z4814,Z909,Z909⟩,⟨(R Z1923 u117 117),Z5761,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2745,(R Z6738 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4196,Z7582,(R (R Z295 u78 78) u102 102)⟩,⟨Z1128,Z5229,Z1128,Z1128⟩,⟨Z2188,Z5984,Z2188,Z2188⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4420,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1447,(R Z5458 u102 102),Z1447,Z1447⟩,⟨Z2325,Z6220,Z2325,Z2325⟩,⟨Z3353,Z6947,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u78 78),(R Z4636 u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1731,(R Z5583 u117 117),Z1731,Z1731⟩,⟨(R u57 Z2518 57),(R Z6456 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7087,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,Z7399,(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z4845 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5782,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2839,Z6761,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),Z4236,Z7622,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5262 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2238 107),Z6031,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6862,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z540,(R Z4499 u117 117),Z540,Z540⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5487,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u62 Z2360 62),Z6292,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,(R Z6980 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),Z4671,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u102 102),Z5671,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2593,(R Z6526 u116 116),Z2593,Z2593⟩,⟨Z3677,(R (R Z7135 u28 28) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4877,Z1032,Z1032⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5837,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z2942 57),Z6787,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4340,(R Z7716 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1253 57),(R Z5294 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2264 u43 43),Z6080,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3197 126),Z6889,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z576,(R (R Z4539 u102 102) u117 117),Z576,Z576⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5524,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2429,Z6354,Z2429,Z2429⟩,⟨Z3515,(R Z7043 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z759 14),Z4703,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1822,(R Z5698 u117 117),Z1822,Z1822⟩,⟨Z2635,Z6632,Z2635,Z2635⟩,⟨Z3739,Z7196,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4020,(R Z7512 u28 28),(R Z191 u84 84)⟩,⟨Z1086,(R Z4899 u117 117),Z1086,Z1086⟩,⟨(R Z2157 u58 58),(R Z5864 u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2958 121),Z6810,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4382,(R (R Z7766 u28 28) u116 116),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),Z5424,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,Z6148,Z2282,Z2282⟩,⟨(R Z3258 u128 128),(R Z6922 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z592,(R Z4575 u117 117),Z592,Z592⟩,⟨(R u65 Z1692 65),(R Z5547 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z6400,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3566,Z7067,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z4773 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,(R Z5730 u102 102),Z1859,Z1859⟩,⟨(R u20 Z2670 20),Z6716,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3782,Z7300,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,Z7309,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4780 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1877,(R Z5737 u102 102),Z1877,Z1877⟩,⟨(R u20 Z2681 20),Z6724,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4028,(R Z7525 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5211 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2164,Z5956,Z2164,Z2164⟩,⟨(R u121 Z2963 121),(R Z6816 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4396,Z7804,(R u14 Z447 14)⟩,⟨Z1375,Z5444,Z1375,Z1375⟩,⟨Z2288,(R Z6164 u116 116),Z2288,Z2288⟩,⟨Z3322,(R Z6930 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z597,Z4586,Z597,Z597⟩,⟨(R u65 Z1701 65),Z5564,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2485 104),(R Z6411 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3574,(R Z7072 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7355 u28 28),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4820,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1946 u40 40),Z5768,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 Z2789 62),Z6745,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4212 u102 102),(R Z7591 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5248,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2223 107),Z5998,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3055 121),(R Z6840 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4474,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),Z5466,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,Z6236,Z2336,Z2336⟩,⟨Z3382,Z6956,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z657 14),Z4648,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1741,(R Z5657 u102 102),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z6488 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7097 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7416,(R u65 Z64 65)⟩,⟨(R u20 Z976 20),(R Z4853 u102 102),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2018 71),Z5818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),Z6768,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4252,(R Z7646 u28 28),(R u71 Z333 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5270,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2253,Z6046,Z2253,Z2253⟩,⟨Z3124,Z6868,Z3124,Z3124⟩⟩,⟨⟨Z551,Z4511,Z551,Z551⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z5495 u117 117),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6308,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3454,(R Z6997 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z733 71),(R Z4679 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u43 43),Z5685,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2610 u116 116),(R Z6544 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3712,Z7155,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,Z7490,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z4884,Z1054,Z1054⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5845,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4347,(R Z7742 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2271 107),Z6106,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z581,(R Z4552 u102 102),Z581,Z581⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5530,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2435,(R Z6363 u28 28),Z2435,Z2435⟩,⟨Z3527,Z7053,Z3527,Z3527⟩⟩,⟨⟨(R u96 Z794 96),(R Z4714 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1833,Z5707,Z1833,Z1833⟩,⟨Z2657,Z6664,Z2657,Z2657⟩,⟨Z3756,Z7232,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7320,(R u1 Z17 1)⟩,⟨Z859,Z4801,Z859,Z859⟩,⟨Z1894,(R Z5742 u102 102),Z1894,Z1894⟩,⟨Z2723,Z6731,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4036 u117 117),(R Z7544 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,Z5216,Z1113,Z1113⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6821,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4406 u117 117),(R Z7821 u116 116),(R u14 Z458 14)⟩,⟨(R u95 Z1384 95),Z5449,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2310,Z6180,Z2310,Z2310⟩,⟨Z3331,(R Z6936 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z605 14),Z4623,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1712,(R Z5568 u117 117),Z1712,Z1712⟩,⟨Z2493,Z6428,Z2493,Z2493⟩,⟨Z3591,Z7078,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R Z7361 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),Z4825,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6751,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4226,(R Z7596 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5253,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2228 107),Z6008,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3059 121),(R Z6845 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,Z4484,Z522,Z522⟩,⟨(R u95 Z1485 95),Z5471,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2346,Z6248,Z2346,Z2346⟩,⟨Z3388,(R Z6961 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z674 14),(R Z4658 u117 117),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1754,(R Z5662 u102 102),Z1754,Z1754⟩,⟨Z2576,Z6502,Z2576,Z2576⟩,⟨Z3661,Z7112,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7428,(R u65 Z68 65)⟩,⟨(R u20 Z983 20),Z4860,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2023 71),(R Z5824 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6775,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4324,(R Z7683 u116 116),(R u7 Z337 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5275,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2257,Z6054,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6881 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z559,(R Z4526 u102 102),Z559,Z559⟩,⟨(R u95 Z1591 95),Z5501,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6328,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3469,(R Z7020 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),Z4688,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1799 107),(R Z5689 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2618,(R Z6560 u28 28),Z2618,Z2618⟩,⟨Z3727,Z7167,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4007 u102 102),(R Z7499 u116 116),(R u20 Z158 20)⟩,⟨(R Z1074 u117 117),Z4889,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5852,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2951 121),Z6800,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4355 u117 117),(R Z7751 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5306,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2275 107),Z6116,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6900,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z585,Z4566,Z585,Z585⟩,⟨(R u96 Z1649 96),(R Z5535 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2441,Z6376,Z2441,Z2441⟩,⟨Z3533,Z7057,Z3533,Z3533⟩⟩,⟨⟨Z811,(R Z4720 u117 117),Z811,Z811⟩,⟨Z1846,(R Z5712 u102 102),Z1846,Z1846⟩,⟨(R Z2661 u116 116),(R Z6702 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3762,(R Z7281 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7332,(R u65 Z21 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4809 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5748 u102 102) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2741,Z6735,Z2741,Z2741⟩⟩,⟨⟨Z270,Z4046,(R Z7568 u28 28),Z270⟩,⟨Z1125,Z5223,Z1125,Z1125⟩,⟨Z2185,Z5976,Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z6826,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4415,(R Z7849 u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨Z1430,(R Z5454 u102 102),Z1430,Z1430⟩,⟨Z2319,(R Z6196 u28 28),Z2319,Z2319⟩,⟨Z3341,Z6942,Z3341,Z3341⟩⟩,⟨⟨Z644,Z4630,Z644,Z644⟩,⟨Z1724,Z5575,Z1724,Z1724⟩,⟨Z2507,(R Z6444 u116 116),Z2507,Z2507⟩,⟨Z3596,Z7082,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7386 u116 116),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z4842,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z5778,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6757,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R Z7616 u116 116),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5258 u102 102),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u107 Z2235 107),(R Z6022 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6857,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4494,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u126 Z1535 126),Z5483,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),Z6272,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R Z6972 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4667,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1761 u102 102),Z5667,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2584 u58 58),Z6518,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3671,(R Z7126 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z87,Z3914,(R Z7446 u28 28),Z87⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4864 u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5831,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2939 57),Z6782,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4331,(R (R Z7695 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5290,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2261,(R Z6062 u28 28),Z2261,Z2261⟩,⟨(R u62 Z3181 62),Z6886,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z573,(R Z4531 u102 102),Z573,Z573⟩,⟨(R u95 Z1597 95),Z5508,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R Z2423 u43 43),(R Z6344 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,Z7037,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R Z4695 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z5694 u117 117),Z1818,Z1818⟩,⟨Z2630,Z6602,Z2630,Z2630⟩,⟨Z3735,Z7184,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4012,Z7506,(R Z188 u84 84)⟩,⟨Z1079,(R Z4894 u117 117),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5858 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4364,(R Z7756 u28 28),(R u65 Z421 65)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2279,(R Z6130 u28 28),Z2279,Z2279⟩,⟨(R (R Z3234 u31 31) u64 64),Z6919,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z589,Z4571,Z589,Z589⟩,⟨(R u1 Z1666 1),(R Z5541 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z6394 u116 116),Z2454,Z2454⟩,⟨Z3550,Z7062,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),Z4769,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z5725 u102 102),Z1853,Z1853⟩,⟨Z2665,Z6713,Z2665,Z2665⟩,⟨Z3776,Z7295,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7341 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4815 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z5762,Z1931,Z1931⟩,⟨Z2772,Z6740,Z2772,Z2772⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4199,Z7584,(R (R Z297 u78 78) u102 102)⟩,⟨Z1129,(R Z5231 u117 117),Z1129,Z1129⟩,⟨(R u107 Z2217 107),Z5986,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3045 121),Z6833,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4469 u102 102),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1464,(R (R Z5460 u102 102) u117 117),Z1464,Z1464⟩,⟨Z2326,Z6224,Z2326,Z2326⟩,⟨Z3355,(R Z6949 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u78 78),Z4642,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1734,Z5586,Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7089,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7405,(R u1 Z44 1)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5784 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2848 u56 56),(R Z6762 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4239 u117 117),(R Z7628 u116 116),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5263 u102 102),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u107 Z2239 107),Z6032,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6863,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z546,(R Z4500 u117 117),Z546,Z546⟩,⟨(R u96 (R u95 Z1582 95) 96),Z5488,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u62 Z2362 62),Z6296,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3437,Z6986,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),Z4672,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨Z2596,(R Z6528 u116 116),Z2596,Z2596⟩,⟨Z3679,Z7145,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R Z7466 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z4879 u117 117),Z1044,Z1044⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5838,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z2943 57),Z6789,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R Z7721 u116 116),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),Z5296,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2266 u43 43),Z6092,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3198 126),Z6890,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z577,(R (R Z4540 u102 102) u117 117),Z577,Z577⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5525,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2430,Z6356,Z2430,Z2430⟩,⟨Z3517,Z7047,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z769 14),Z4704,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1826,Z5700,Z1826,Z1826⟩,⟨Z2651,Z6644,Z2651,Z2651⟩,⟨Z3741,Z7198,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4022,Z7518,(R Z192 u84 84)⟩,⟨Z1088,(R Z4900 u117 117),Z1088,Z1088⟩,⟨(R Z2159 u58 58),(R Z5865 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2959 121),Z6811,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4383,(R (R Z7768 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R u95 Z1368 95),Z5425,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2283,Z6154,Z2283,Z2283⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4576 u117 117),Z593,Z593⟩,⟨(R u65 Z1694 65),Z5549,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6404,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3568,Z7068,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),Z4774,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1862 104),(R Z5731 u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2674,Z6717,Z2674,Z2674⟩,⟨Z3783,Z7301,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7310 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4782,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z5738 u102 102),Z1879,Z1879⟩,⟨(R u20 Z2682 20),Z6725,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R Z7527 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5212,Z1103,Z1103⟩,⟨Z2167,Z5958,Z2167,Z2167⟩,⟨(R u121 Z2964 121),Z6817,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4400,Z7812,(R u26 (R u14 Z452 14) 26)⟩,⟨(R u95 Z1378 95),Z5446,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2294,Z6168,Z2294,Z2294⟩,⟨Z3323,Z6932,Z3323,Z3323⟩⟩,⟨⟨Z598,Z4587,Z598,Z598⟩,⟨(R u65 Z1703 65),Z5565,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R Z6412 u28 28),Z2487,Z2487⟩,⟨Z3575,Z7074,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7356 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4821,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),Z5769,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2790 62),(R Z6746 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R Z7593 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5250,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2224 107),Z6000,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4475,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u95 Z1476 95),Z5467,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2342,Z6240,Z2342,Z2342⟩,⟨Z3384,(R Z6957 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z661 14),Z4650,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1746,(R Z5658 u102 102),Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6492,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z7101,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7417,(R u65 Z65 65)⟩,⟨(R u20 Z977 20),(R Z4854 u102 102),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z6769 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,Z4315,(R (R Z7650 u28 28) u116 116),Z334⟩,⟨(R u96 Z1222 96),Z5271,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2254,Z6047,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6871,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z553,Z4512,Z553,Z553⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5497,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u126 Z2377 126),(R Z6310 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R (R Z6999 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z736 71),(R Z4680 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1791 u43 43),Z5686,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2611,(R Z6548 u28 28),Z2611,Z2611⟩,⟨Z3713,(R Z7156 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3996,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R Z4885 u117 117),Z1070,Z1070⟩,⟨(R u121 Z2115 121),Z5846,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6796 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4348,(R (R Z7746 u28 28) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1280 121),Z5302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2272 107),Z6108,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3207 126),Z6897,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z582,Z4560,Z582,Z582⟩,⟨(R u96 Z1643 96),Z5531,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u107 Z2438 107),(R Z6364 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3528,Z7054,Z3528,Z3528⟩⟩,⟨⟨(R u96 Z801 96),(R Z4715 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1834,(R Z5709 u102 102),Z1834,Z1834⟩,⟨Z2658,(R Z6668 u116 116),Z2658,Z2658⟩,⟨Z3757,(R Z7251 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨Z864,(R Z4802 u102 102),Z864,Z864⟩,⟨Z1895,(R (R Z5743 u102 102) u117 117),Z1895,Z1895⟩,⟨Z2729,Z6732,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4042,(R Z7562 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5218 u117 117),Z1114,Z1114⟩,⟨Z2177,Z5968,Z2177,Z2177⟩,⟨Z3018,Z6822,Z3018,Z3018⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4407 u117 117),Z7827,(R u26 (R u14 Z459 14) 26)⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨Z2313,Z6184,Z2313,Z2313⟩,⟨Z3333,Z6938,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z606 14),Z4624,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1718,Z5570,Z1718,Z1718⟩,⟨(R u104 Z2495 104),Z6436,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3593,Z7079,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z7379,(R u65 Z34 65)⟩,⟨Z943,(R Z4838 u102 102),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6752,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4228,(R Z7610 u116 116),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5254 u117 117),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2232 107),Z6014,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4486,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u95 Z1487 95),Z5472,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨Z3390,Z6964,Z3390,Z3390⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4659 u117 117),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1758,Z5664,Z1758,Z1758⟩,⟨Z2579,Z6506,Z2579,Z2579⟩,⟨Z3663,Z7114,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,Z7437,(R u65 Z69 65)⟩,⟨(R u20 Z986 20),Z4861,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z2061 104),Z5826,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6777 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4326 u102 102),(R Z7689 u28 28),(R u7 Z339 7)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨Z2258,Z6056,Z2258,Z2258⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6883 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z561,(R Z4527 u102 102),Z561,Z561⟩,⟨(R u95 Z1592 95),Z5502,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2401,Z6336,Z2401,Z2401⟩,⟨Z3471,Z7023,Z3471,Z3471⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4690,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u107 Z1805 107),Z5691,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,(R (R Z6562 u28 28) u116 116),Z2619,Z2619⟩,⟨Z3729,(R Z7168 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4008 u102 102),Z7500,(R u20 Z161 20)⟩,⟨(R Z1075 u117 117),(R Z4890 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5853 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2952 121),Z6802,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u117 117),(R (R Z7752 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2276 107),Z6120,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3211,Z6901,Z3211,Z3211⟩⟩,⟨⟨Z586,Z4567,Z586,Z586⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5536 u102 102),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u107 Z2444 107),Z6380,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3534,(R Z7058 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R (R Z5713 u102 102) u117 117),Z1848,Z1848⟩,⟨(R Z2662 u116 116),(R Z6704 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,(R Z7288 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨(R u26 Z882 26),Z4811,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5749 u102 102) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2743,Z6736,Z2743,Z2743⟩⟩,⟨⟨Z285,Z4048,Z7572,Z285⟩,⟨Z1126,(R Z5224 u102 102),Z1126,Z1126⟩,⟨Z2186,Z5978,Z2186,Z2186⟩,⟨(R u57 Z3029 57),(R Z6829 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4416,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1439 96),(R Z5456 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2320,Z6208,Z2320,Z2320⟩,⟨Z3351,(R Z6944 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z646 u78 78),Z4631,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1726,Z5579,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7387,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z4843,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5779 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6758,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z326 71),Z4234,Z7620,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5260 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2236 107),(R Z6024 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6859,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4495,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5484 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u62 Z2356 62),Z6284,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6976,Z3427,Z3427⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨Z1762,(R Z5668 u117 117),Z1762,Z1762⟩,⟨(R Z2585 u58 58),Z6522,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3674,(R Z7131 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,Z3955,(R Z7447 u28 28),Z88⟩,⟨Z1023,Z4866,Z1023,Z1023⟩,⟨(R u104 Z2074 104),(R Z5833 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z2940 57),(R Z6783 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4332,(R Z7710 u116 116),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5291,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2262,(R Z6064 u28 28),Z2262,Z2262⟩,⟨(R u62 Z3191 62),Z6887,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z574,(R Z4534 u102 102),Z574,Z574⟩,⟨(R u95 Z1598 95),(R Z5521 u102 102),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R Z2427 u43 43),Z6348,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3505,Z7038,Z3505,Z3505⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4696 u117 117),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1820,Z5696,Z1820,Z1820⟩,⟨Z2632,Z6614,Z2632,Z2632⟩,⟨Z3737,(R Z7186 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z189,Z4018,Z7508,Z189⟩,⟨Z1082,Z4896,Z1082,Z1082⟩,⟨Z2136,(R Z5859 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4376,(R (R Z7757 u28 28) u116 116),(R u65 Z422 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5420 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2280,(R Z6132 u28 28),Z2280,Z2280⟩,⟨(R u95 Z3256 95),Z6920,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z590,Z4572,Z590,Z590⟩,⟨(R u1 Z1672 1),Z5544,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R Z6395 u116 116),Z2461,Z2461⟩,⟨Z3563,Z7064,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),Z4770,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1855 104),(R Z5726 u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2668,Z6714,Z2668,Z2668⟩,⟨Z3778,(R Z7297 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,Z7346,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4816,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1934,Z5763,Z1934,Z1934⟩,⟨(R u62 Z2777 62),Z6741,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4200,(R Z7586 u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),Z5233,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2219 107),Z5988,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3046 121),Z6835,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4471 u102 102),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5462 u102 102),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2328,(R Z6228 u116 116),Z2328,Z2328⟩,⟨Z3359,Z6951,Z3359,Z3359⟩⟩,⟨⟨Z651,Z4643,Z651,Z651⟩,⟨Z1735,(R Z5653 u102 102),Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7091,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7411,(R u1 Z45 1)⟩,⟨(R u20 Z971 20),Z4848,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5785 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u120 Z2856 120),Z6764,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4240 u117 117),(R Z7632 u116 116),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5264 u102 102) u117 117),Z1182,Z1182⟩,⟨(R u107 Z2240 107),Z6038,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6865,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z547,Z4506,Z547,Z547⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5489,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6300,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3445,Z6988,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),Z5681,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2605,Z6532,Z2605,Z2605⟩,⟨Z3707,(R Z7150 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R Z7477 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z4881,Z1046,Z1046⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2944 57),(R Z6791 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4343,(R Z7728 u116 116),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),Z5297,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2267 u43 43),(R Z6094 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3199 126),(R Z6891 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z578,(R Z4546 u102 102),Z578,Z578⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5526,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u107 Z2432 107),Z6358,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z771 14),Z4706,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1827,Z5701,Z1827,Z1827⟩,⟨Z2652,(R Z6646 u116 116),Z2652,Z2652⟩,⟨Z3752,(R Z7200 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z194,Z4023,(R Z7520 u116 116),Z194⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨(R Z2161 u58 58),Z5868,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2960 121),Z6812,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4384,Z7799,(R u65 Z431 65)⟩,⟨(R u95 Z1372 95),Z5429,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2284,Z6156,Z2284,Z2284⟩,⟨Z3319,Z6925,Z3319,Z3319⟩⟩,⟨⟨Z594,Z4582,Z594,Z594⟩,⟨(R u65 Z1695 65),Z5559,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6406,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3569,Z7069,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),Z4776,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u116 116),(R Z5732 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u20 Z2675 20),Z6718,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3784,Z7303,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37281 ok37281)
